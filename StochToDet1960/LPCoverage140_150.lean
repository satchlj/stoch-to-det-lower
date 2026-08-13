import StochToDet1960.LPCertificate140_150

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions140_150Edges : Fin 11 → Nat := ![267401227875123,268808602758676,270215977642229,271623352525783,273030727409336,274438102292889,275845477176442,277252852059996,278660226943549,280067601827102,281474976710656]

def certificateRegions140_150Region (k : Fin 10) (left right : Bool) : Region :=
  certificateRegions140_150[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions140_150.size = 40 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions140_150Region_spec (k : Fin 10) (left right : Bool) :
    (certificateRegions140_150Region k left right).lo =
      certificateRegions140_150Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions140_150Region k left right).hi =
      certificateRegions140_150Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions140_150Region k left right).left = left ∧
    (certificateRegions140_150Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions140_150_covers (n : Nat)
    (hlo : 267401227875123 ≤ n) (hhi : n ≤ 281474976710656)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 10)
      (hklo : certificateRegions140_150Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions140_150Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions140_150Region_spec k left right
    have hm : certificateRegions140_150Region k left right ∈ certificateRegions140_150 := by
      unfold certificateRegions140_150Region
      exact Array.getElem_mem _
    have hv := certificateRegions140_150_valid (certificateRegions140_150Region k left right) hm
    refine ⟨certificateRegions140_150Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 268808602758676
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions140_150Edges] using h0
    · simpa [certificateRegions140_150Edges] using hlo
  by_cases h1 : n ≤ 270215977642229
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions140_150Edges] using h1
    · simpa [certificateRegions140_150Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 271623352525783
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions140_150Edges] using h2
    · simpa [certificateRegions140_150Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 273030727409336
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions140_150Edges] using h3
    · simpa [certificateRegions140_150Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  by_cases h4 : n ≤ 274438102292889
  · apply choose ⟨4, by decide⟩
    · simpa [certificateRegions140_150Edges] using h4
    · simpa [certificateRegions140_150Edges] using Nat.le_of_lt (lt_of_not_ge h3)
  by_cases h5 : n ≤ 275845477176442
  · apply choose ⟨5, by decide⟩
    · simpa [certificateRegions140_150Edges] using h5
    · simpa [certificateRegions140_150Edges] using Nat.le_of_lt (lt_of_not_ge h4)
  by_cases h6 : n ≤ 277252852059996
  · apply choose ⟨6, by decide⟩
    · simpa [certificateRegions140_150Edges] using h6
    · simpa [certificateRegions140_150Edges] using Nat.le_of_lt (lt_of_not_ge h5)
  by_cases h7 : n ≤ 278660226943549
  · apply choose ⟨7, by decide⟩
    · simpa [certificateRegions140_150Edges] using h7
    · simpa [certificateRegions140_150Edges] using Nat.le_of_lt (lt_of_not_ge h6)
  by_cases h8 : n ≤ 280067601827102
  · apply choose ⟨8, by decide⟩
    · simpa [certificateRegions140_150Edges] using h8
    · simpa [certificateRegions140_150Edges] using Nat.le_of_lt (lt_of_not_ge h7)
  apply choose ⟨9, by decide⟩
  · simpa [certificateRegions140_150Edges] using hhi
  · simpa [certificateRegions140_150Edges] using Nat.le_of_lt (lt_of_not_ge h8)

end StochToDet1960
