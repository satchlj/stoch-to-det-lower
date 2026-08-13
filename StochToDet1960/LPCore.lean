import StochToDet1960.Fixed

namespace StochToDet1960

open Finset

structure Fix where
  i : Fin 12
  j : Fin 12
  value : Bool
deriving DecidableEq, Repr, Inhabited

structure DualCert where
  norm : Array Int
  cons : Array Int
  fixed : Array Int
  mass : Array Int
deriving Repr

inductive Tree where
  | prune
  | dual (cert : DualCert)
  | exact
  | branch (i j : Fin 12) (zero one : Tree)
deriving Repr

structure Region where
  lo : Nat
  hi : Nat
  left : Bool
  right : Bool
  slope : Int
  constant : Int
  tree : Tree
deriving Repr

def getI (a : Array Int) (i : Nat) : Int := a[i]!

def cornerCode (left right : Bool) : Nat := 2 * left.toNat + right.toNat

def fixCode (f : Fix) : Nat := 12 * f.i + f.j

def insertFix (f : Fix) : List Fix → List Fix
  | [] => [f]
  | g :: gs => if fixCode f < fixCode g then f :: g :: gs else g :: insertFix f gs

def assigned (fixed : List Fix) (i j : Fin 12) : Bool :=
  fixed.any fun f => f.i = i && f.j = j

def fixedSelected (fixed : List Fix) : Nat :=
  ∑ w : Cell, if fixed.any (fun f => f.i = w.1 && f.j = w.2 && f.value)
    then pNum w.1 w.2 else 0

def fixedExcluded (fixed : List Fix) : Nat :=
  ∑ w : Cell, if fixed.any (fun f => f.i = w.1 && f.j = w.2 && !f.value)
    then pNum w.1 w.2 else 0

def structuralPrune (r : Region) (fixed : List Fix) : Prop :=
  r.hi < fixedSelected fixed ∨ probDen - fixedExcluded fixed < r.lo

def tableIndex (i : Fin 12) (s : Fin 4096) : Nat := 4096 * i + s

def tableP (i : Fin 12) (s : Fin 4096) : Nat := get rowPTableData (tableIndex i s)
def tableH (i : Fin 12) (s : Fin 4096) : Nat := get rowHTableData (tableIndex i s)
def tablePrice (i : Fin 12) (s : Fin 4096) : Nat :=
  get rowPriceTableData (tableIndex i s)

def rowCostN (r : Region) (i : Fin 12) (s : Fin 4096) : Int :=
  2 * (tableH i s : Int) + r.slope * tableP i s / probDen - tablePrice i s

def colCostN (j : Fin 12) (s : Fin 4096) : Int := 2 * (tableH j s : Int)

def fixedRhs (fixed : List Fix) (c : DualCert) (i : Fin 12) (s : Fin 4096) : Int :=
  ∑ k ∈ Finset.range fixed.length,
    let f := fixed[k]!
    if f.i = i && s.val.testBit f.j then getI c.fixed k else 0

def rowRhsD (fixed : List Fix) (c : DualCert) (i : Fin 12) (s : Fin 4096) : Int :=
  (probDen : Int) * getI c.norm i +
  (probDen : Int) * (∑ j : Fin 12, if s.val.testBit j then getI c.cons (12 * i + j) else 0) +
  (probDen : Int) * fixedRhs fixed c i s +
  (getI c.mass 0 - getI c.mass 1) * tableP i s

def colRhsD (c : DualCert) (j : Fin 12) (s : Fin 4096) : Int :=
  (probDen : Int) * getI c.norm (12 + j) -
  (probDen : Int) * (∑ i : Fin 12, if s.val.testBit i then getI c.cons (12 * i + j) else 0)

def dualObjectiveD (r : Region) (fixed : List Fix) (c : DualCert) : Int :=
  (probDen : Int) * (r.constant +
    ∑ i : Fin 12, getI c.norm i + ∑ j : Fin 12, getI c.norm (12 + j)) +
  (probDen : Int) * (∑ k ∈ Finset.range fixed.length,
    if fixed[k]!.value then getI c.fixed k else 0) +
  getI c.mass 0 * r.hi - getI c.mass 1 * r.lo

def DualCert.Valid (r : Region) (fixed : List Fix) (c : DualCert) : Prop :=
  c.norm.size = 24 ∧ c.cons.size = 144 ∧ c.fixed.size = fixed.length ∧ c.mass.size = 2 ∧
  getI c.mass 0 ≤ 0 ∧ getI c.mass 1 ≤ 0 ∧ 0 ≤ dualObjectiveD r fixed c ∧
  (∀ i : Fin 12, ∀ s : Fin 4096,
    rowRhsD fixed c i s ≤ (probDen : Int) * rowCostN r i s) ∧
  (∀ j : Fin 12, ∀ s : Fin 4096,
    colRhsD c j s ≤ (probDen : Int) * colCostN j s)

def fixedValue (fixed : List Fix) (i j : Fin 12) : Bool :=
  match fixed.find? (fun f => f.i = i && f.j = j) with
  | some f => f.value
  | none => false

def rowStateFixed (fixed : List Fix) (i : Fin 12) : Fin 4096 :=
  ⟨(∑ j : Fin 12, if fixedValue fixed i j then 2 ^ (j : Nat) else 0) % 4096,
    Nat.mod_lt _ (by decide)⟩

def colStateFixed (fixed : List Fix) (j : Fin 12) : Fin 4096 :=
  ⟨(∑ i : Fin 12, if fixedValue fixed i j then 2 ^ (i : Nat) else 0) % 4096,
    Nat.mod_lt _ (by decide)⟩

def exactLowerN (r : Region) (fixed : List Fix) : Int :=
  r.constant +
  ∑ i : Fin 12, rowCostN r i (rowStateFixed fixed i) +
  ∑ j : Fin 12, colCostN j (colStateFixed fixed j)

def fixedComplete (fixed : List Fix) : Prop :=
  ∀ i : Fin 12, ∀ j : Fin 12, assigned fixed i j = true

def Tree.Valid (r : Region) : Tree → List Fix → Prop
  | .prune, fixed => structuralPrune r fixed
  | .dual c, fixed => c.Valid r fixed
  | .exact, fixed => fixedComplete fixed ∧ 0 ≤ exactLowerN r fixed
  | .branch i j zero one, fixed =>
      assigned fixed i j = false ∧
      zero.Valid r (insertFix ⟨i, j, false⟩ fixed) ∧
      one.Valid r (insertFix ⟨i, j, true⟩ fixed)

def Tree.NoExact : Tree → Prop
  | .prune => True
  | .dual _ => True
  | .exact => False
  | .branch _ _ zero one => zero.NoExact ∧ one.NoExact

def Tree.decidableNoExact (t : Tree) : Decidable t.NoExact :=
  match t with
  | .prune => isTrue trivial
  | .dual _ => isTrue trivial
  | .exact => isFalse id
  | .branch _ _ zero one =>
      let d0 := zero.decidableNoExact
      let d1 := one.decidableNoExact
      @instDecidableAnd zero.NoExact one.NoExact d0 d1
termination_by t

instance (t : Tree) : Decidable t.NoExact := t.decidableNoExact

def Tree.decidableValid (r : Region) (t : Tree) (fixed : List Fix) :
    Decidable (t.Valid r fixed) :=
  match t with
  | .prune => by
      change Decidable (r.hi < fixedSelected fixed ∨ probDen - fixedExcluded fixed < r.lo)
      infer_instance
  | .dual c => by
      change Decidable (
        c.norm.size = 24 ∧ c.cons.size = 144 ∧ c.fixed.size = fixed.length ∧
        c.mass.size = 2 ∧ getI c.mass 0 ≤ 0 ∧ getI c.mass 1 ≤ 0 ∧
        0 ≤ dualObjectiveD r fixed c ∧
        (∀ i : Fin 12, ∀ s : Fin 4096,
          rowRhsD fixed c i s ≤ (probDen : Int) * rowCostN r i s) ∧
        (∀ j : Fin 12, ∀ s : Fin 4096,
          colRhsD c j s ≤ (probDen : Int) * colCostN j s))
      infer_instance
  | .exact => by
      change Decidable ((∀ i : Fin 12, ∀ j : Fin 12, assigned fixed i j = true) ∧
        0 ≤ exactLowerN r fixed)
      infer_instance
  | .branch i j zero one => by
      change Decidable (assigned fixed i j = false ∧
        zero.Valid r (insertFix ⟨i, j, false⟩ fixed) ∧
        one.Valid r (insertFix ⟨i, j, true⟩ fixed))
      letI : Decidable (zero.Valid r (insertFix ⟨i, j, false⟩ fixed)) :=
        zero.decidableValid r (insertFix ⟨i, j, false⟩ fixed)
      letI : Decidable (one.Valid r (insertFix ⟨i, j, true⟩ fixed)) :=
        one.decidableValid r (insertFix ⟨i, j, true⟩ fixed)
      infer_instance
termination_by t

instance (r : Region) (t : Tree) (fixed : List Fix) : Decidable (t.Valid r fixed) :=
  t.decidableValid r fixed

def initialFixed (r : Region) : List Fix :=
  insertFix ⟨0, 0, r.left⟩ (insertFix ⟨11, 11, r.right⟩ [])

def Region.Valid (r : Region) : Prop :=
  probDen / 4 ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ probDen ∧
  r.slope = tangentSlopeN r.lo r.hi ∧
  r.constant = tangentConstantN r.lo r.hi ∧
  r.tree.Valid r (initialFixed r) ∧ r.tree.NoExact

instance (r : Region) : Decidable r.Valid := by
  unfold Region.Valid
  letI : Decidable (r.tree.Valid r (initialFixed r)) :=
    r.tree.decidableValid r (initialFixed r)
  infer_instance

end StochToDet1960
