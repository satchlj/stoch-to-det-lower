import StochToDet1960.LPCertificate80_90

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions80_90Edges : Fin 11 → Nat := ![182958734861926,184366109745479,185773484629032,187180859512586,188588234396139,189995609279692,191402984163246,192810359046799,194217733930352,195625108813905,197032483697459]

def certificateRegions80_90Region (k : Fin 10) (left right : Bool) : Region :=
  certificateRegions80_90[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions80_90.size = 40 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions80_90Region_spec (k : Fin 10) (left right : Bool) :
    (certificateRegions80_90Region k left right).lo =
      certificateRegions80_90Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions80_90Region k left right).hi =
      certificateRegions80_90Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions80_90Region k left right).left = left ∧
    (certificateRegions80_90Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions80_90_covers (n : Nat)
    (hlo : 182958734861926 ≤ n) (hhi : n ≤ 197032483697459)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 10)
      (hklo : certificateRegions80_90Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions80_90Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions80_90Region_spec k left right
    have hm : certificateRegions80_90Region k left right ∈ certificateRegions80_90 := by
      unfold certificateRegions80_90Region
      exact Array.getElem_mem _
    have hv := certificateRegions80_90_valid (certificateRegions80_90Region k left right) hm
    refine ⟨certificateRegions80_90Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 184366109745479
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions80_90Edges] using h0
    · simpa [certificateRegions80_90Edges] using hlo
  by_cases h1 : n ≤ 185773484629032
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions80_90Edges] using h1
    · simpa [certificateRegions80_90Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 187180859512586
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions80_90Edges] using h2
    · simpa [certificateRegions80_90Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 188588234396139
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions80_90Edges] using h3
    · simpa [certificateRegions80_90Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  by_cases h4 : n ≤ 189995609279692
  · apply choose ⟨4, by decide⟩
    · simpa [certificateRegions80_90Edges] using h4
    · simpa [certificateRegions80_90Edges] using Nat.le_of_lt (lt_of_not_ge h3)
  by_cases h5 : n ≤ 191402984163246
  · apply choose ⟨5, by decide⟩
    · simpa [certificateRegions80_90Edges] using h5
    · simpa [certificateRegions80_90Edges] using Nat.le_of_lt (lt_of_not_ge h4)
  by_cases h6 : n ≤ 192810359046799
  · apply choose ⟨6, by decide⟩
    · simpa [certificateRegions80_90Edges] using h6
    · simpa [certificateRegions80_90Edges] using Nat.le_of_lt (lt_of_not_ge h5)
  by_cases h7 : n ≤ 194217733930352
  · apply choose ⟨7, by decide⟩
    · simpa [certificateRegions80_90Edges] using h7
    · simpa [certificateRegions80_90Edges] using Nat.le_of_lt (lt_of_not_ge h6)
  by_cases h8 : n ≤ 195625108813905
  · apply choose ⟨8, by decide⟩
    · simpa [certificateRegions80_90Edges] using h8
    · simpa [certificateRegions80_90Edges] using Nat.le_of_lt (lt_of_not_ge h7)
  apply choose ⟨9, by decide⟩
  · simpa [certificateRegions80_90Edges] using hhi
  · simpa [certificateRegions80_90Edges] using Nat.le_of_lt (lt_of_not_ge h8)

end StochToDet1960
