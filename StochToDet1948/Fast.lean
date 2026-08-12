import StochToDet1948.Certificate
import Mathlib.Data.Rat.Floor

namespace StochToDet1948

open Finset

def fpScale : ℕ := 4194304
def probDen : ℕ := 68719476736

def floorNat (q : ℚ) : ℕ := Int.toNat ⌊q⌋
def ceilNat (q : ℚ) : ℕ := Int.toNat ⌈q⌉

def rowNum (i : Fin 5) (s : ℕ) : ℕ :=
  ∑ j : Fin 5, if s.testBit j then pNum i j else 0

def colNum (j : Fin 5) (s : ℕ) : ℕ :=
  ∑ i : Fin 5, if s.testBit i then pNum i j else 0

def entropyLoN (n : ℕ) : ℕ :=
  floorNat (negMulLogLoRat (n / probDen) * fpScale)

def priceHiN (i j : Fin 5) : ℕ :=
  ceilNat (priceRat (i, j) * logHiNearRat 2 * fpScale)

def rowPriceN (i : Fin 5) (s : ℕ) : ℕ :=
  ∑ j : Fin 5, if s.testBit j then priceHiN i j else 0

def negLogHiN (k : ℕ) : ℕ :=
  let b : ℚ := (2 * k + 1) / 32768
  let e := bucketRat b
  ceilNat ((e * logHiNearRat 2 - logLoNearRat (2 ^ e * b)) * fpScale)

def rowState (m i : ℕ) : ℕ := (m >>> (5 * i)) &&& 31

def colState (m j : ℕ) : ℕ :=
  Nat.bit (m.testBit j) <| Nat.bit (m.testBit (5 + j)) <|
  Nat.bit (m.testBit (10 + j)) <| Nat.bit (m.testBit (15 + j)) <|
  Nat.bit (m.testBit (20 + j)) 0

def get (a : Array ℕ) (i : ℕ) : ℕ := a[i]!

def tightMask (m : ℕ) : Bool :=
  m = 33047056 || m = 33505808 || m = 33317648 || m = 32404352 ||
  m = 32471552 || m = 32472000 || m = 1082431 || m = 236783 ||
  m = 1150079 || m = 1082879 || m = 48623 || m = 507375 || m = 33554431

def rowPTableData : Array ℕ :=
  Array.ofFn fun q : Fin 160 => rowNum ⟨q / 32, by omega⟩ (q % 32)
def rowHTableData : Array ℕ :=
  Array.ofFn fun q : Fin 160 => entropyLoN (rowNum ⟨q / 32, by omega⟩ (q % 32))
def rowPriceTableData : Array ℕ :=
  Array.ofFn fun q : Fin 160 => rowPriceN ⟨q / 32, by omega⟩ (q % 32)
def colHTableData : Array ℕ :=
  Array.ofFn fun q : Fin 160 => entropyLoN (colNum ⟨q / 32, by omega⟩ (q % 32))
def logTableData : Array ℕ := Array.ofFn fun k : Fin 16384 => negLogHiN k

def totalUpperN (x : ℕ) : ℕ :=
  if x = 0 then 0 else
  let k := min (x >>> 22) 16383
  let prod := x * negLogHiN k
  let prodCeil := (prod + probDen - 1) / probDen
  prodCeil + (2 * k + 1) * 128 - (x >>> 14)

def totalUpperNImpl (x : ℕ) : ℕ :=
  if x = 0 then 0 else
  let k := min (x >>> 22) 16383
  let prod := x * get logTableData k
  let prodCeil := (prod + probDen - 1) / probDen
  prodCeil + (2 * k + 1) * 128 - (x >>> 14)

def checkMaskImpl (m : ℕ) : Bool :=
  if tightMask m then true else
  let r0 := rowState m 0; let r1 := rowState m 1; let r2 := rowState m 2
  let r3 := rowState m 3; let r4 := rowState m 4
  let total := get rowPTableData (32 * 0 + r0) + get rowPTableData (32 * 1 + r1) +
    get rowPTableData (32 * 2 + r2) + get rowPTableData (32 * 3 + r3) +
    get rowPTableData (32 * 4 + r4)
  let price := get rowPriceTableData (32 * 0 + r0) + get rowPriceTableData (32 * 1 + r1) +
    get rowPriceTableData (32 * 2 + r2) + get rowPriceTableData (32 * 3 + r3) +
    get rowPriceTableData (32 * 4 + r4)
  let rows := get rowHTableData (32 * 0 + r0) + get rowHTableData (32 * 1 + r1) +
    get rowHTableData (32 * 2 + r2) + get rowHTableData (32 * 3 + r3) +
    get rowHTableData (32 * 4 + r4)
  let cols := get colHTableData (32 * 0 + colState m 0) +
    get colHTableData (32 * 1 + colState m 1) +
    get colHTableData (32 * 2 + colState m 2) +
    get colHTableData (32 * 3 + colState m 3) +
    get colHTableData (32 * 4 + colState m 4)
  decide (price + totalUpperNImpl total ≤ 2 * (rows + cols))

def checkMask (m : ℕ) : Bool :=
  if tightMask m then true else decide (
    (∑ i : Fin 5, rowPriceN i (rowState m i)) +
      totalUpperN (∑ i : Fin 5, rowNum i (rowState m i)) ≤
    2 * ((∑ i : Fin 5, entropyLoN (rowNum i (rowState m i))) +
      ∑ j : Fin 5, entropyLoN (colNum j (colState m j))))

def checkLoop : ℕ → ℕ → Bool
  | _, 0 => true
  | m, fuel + 1 =>
      if checkMaskImpl m then checkLoop (m + 1) fuel else false

def fastCertificate (start fuel : ℕ) : Bool :=
  checkLoop start fuel

end StochToDet1948
