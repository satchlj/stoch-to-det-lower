import StochToDet1960.LPCore

namespace StochToDet1960

/-!
A compact, decimal encoding for the generated LP certificates.  Decoding is
inside Lean; the resulting regions are still checked by `Region.Valid` with
`native_decide`.  The compact representation keeps the elaborator from
materializing hundreds of thousands of numeral syntax nodes.
-/

def nonnegativeNat? (z : Int) : Option Nat :=
  if 0 ≤ z then some z.toNat else none

def fin12? (z : Int) : Option (Fin 12) := do
  let n ← nonnegativeNat? z
  if h : n < 12 then some ⟨n, h⟩ else none

def takeInts (n : Nat) (xs : List Int) : Option (Array Int × List Int) :=
  if n ≤ xs.length then some ((xs.take n).toArray, xs.drop n) else none

def decodeDual (xs : List Int) : Option (DualCert × List Int) := do
  let nn :: nc :: nf :: nm :: rest := xs | none
  let nn ← nonnegativeNat? nn
  let nc ← nonnegativeNat? nc
  let nf ← nonnegativeNat? nf
  let nm ← nonnegativeNat? nm
  let (norm, rest) ← takeInts nn rest
  let (cons, rest) ← takeInts nc rest
  let (fixed, rest) ← takeInts nf rest
  let (mass, rest) ← takeInts nm rest
  pure (⟨norm, cons, fixed, mass⟩, rest)

def decodeTree : Nat → List Int → Option (Tree × List Int)
  | 0, _ => none
  | fuel + 1, tag :: rest =>
      if tag = 0 then
        some (.prune, rest)
      else if tag = 1 then do
        let (cert, rest) ← decodeDual rest
        pure (.dual cert, rest)
      else if tag = 2 then
        some (.exact, rest)
      else if tag = 3 then do
        let i :: j :: rest := rest | none
        let i ← fin12? i
        let j ← fin12? j
        let (zero, rest) ← decodeTree fuel rest
        let (one, rest) ← decodeTree fuel rest
        pure (.branch i j zero one, rest)
      else
        none
  | _ + 1, [] => none

def decodeRegion (fuel : Nat) (xs : List Int) : Option (Region × List Int) := do
  let lo :: hi :: left :: right :: slope :: constant :: rest := xs | none
  let lo ← nonnegativeNat? lo
  let hi ← nonnegativeNat? hi
  let left ← if left = 0 then some false else if left = 1 then some true else none
  let right ← if right = 0 then some false else if right = 1 then some true else none
  let (tree, rest) ← decodeTree fuel rest
  pure (⟨lo, hi, left, right, slope, constant, tree⟩, rest)

def decodeRegions : Nat → Nat → List Int → Option (List Region × List Int)
  | _, 0, xs => some ([], xs)
  | 0, _ + 1, _ => none
  | fuel + 1, count + 1, xs => do
      let (region, xs) ← decodeRegion fuel xs
      let (regions, xs) ← decodeRegions fuel count xs
      pure (region :: regions, xs)

def decodeCertificate? (data : String) : Option (Array Region) := do
  let words := (data.splitOn " ").filter (· ≠ "")
  let ints ← words.mapM String.toInt?
  let count :: rest := ints | none
  let count ← nonnegativeNat? count
  let (regions, rest) ← decodeRegions ints.length count rest
  if rest.isEmpty then some regions.toArray else none

def decodeCertificate (data : String) : Array Region :=
  (decodeCertificate? data).getD #[]

end StochToDet1960
