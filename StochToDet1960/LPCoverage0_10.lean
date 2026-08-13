import StochToDet1960.LPCertificate0_10

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions0_10Edges : Fin 11 → Nat := ![70368744177664,71776119061217,73183493944770,74590868828323,75998243711877,77405618595430,78812993478983,80220368362536,81627743246090,83035118129643,84442493013196]

def certificateRegions0_10Region (k : Fin 10) (left right : Bool) : Region :=
  certificateRegions0_10[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions0_10.size = 40 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions0_10Region_spec (k : Fin 10) (left right : Bool) :
    (certificateRegions0_10Region k left right).lo =
      certificateRegions0_10Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions0_10Region k left right).hi =
      certificateRegions0_10Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions0_10Region k left right).left = left ∧
    (certificateRegions0_10Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions0_10_covers (n : Nat)
    (hlo : 70368744177664 ≤ n) (hhi : n ≤ 84442493013196)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 10)
      (hklo : certificateRegions0_10Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions0_10Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions0_10Region_spec k left right
    have hm : certificateRegions0_10Region k left right ∈ certificateRegions0_10 := by
      unfold certificateRegions0_10Region
      exact Array.getElem_mem _
    have hv := certificateRegions0_10_valid (certificateRegions0_10Region k left right) hm
    refine ⟨certificateRegions0_10Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 71776119061217
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions0_10Edges] using h0
    · simpa [certificateRegions0_10Edges] using hlo
  by_cases h1 : n ≤ 73183493944770
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions0_10Edges] using h1
    · simpa [certificateRegions0_10Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 74590868828323
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions0_10Edges] using h2
    · simpa [certificateRegions0_10Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 75998243711877
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions0_10Edges] using h3
    · simpa [certificateRegions0_10Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  by_cases h4 : n ≤ 77405618595430
  · apply choose ⟨4, by decide⟩
    · simpa [certificateRegions0_10Edges] using h4
    · simpa [certificateRegions0_10Edges] using Nat.le_of_lt (lt_of_not_ge h3)
  by_cases h5 : n ≤ 78812993478983
  · apply choose ⟨5, by decide⟩
    · simpa [certificateRegions0_10Edges] using h5
    · simpa [certificateRegions0_10Edges] using Nat.le_of_lt (lt_of_not_ge h4)
  by_cases h6 : n ≤ 80220368362536
  · apply choose ⟨6, by decide⟩
    · simpa [certificateRegions0_10Edges] using h6
    · simpa [certificateRegions0_10Edges] using Nat.le_of_lt (lt_of_not_ge h5)
  by_cases h7 : n ≤ 81627743246090
  · apply choose ⟨7, by decide⟩
    · simpa [certificateRegions0_10Edges] using h7
    · simpa [certificateRegions0_10Edges] using Nat.le_of_lt (lt_of_not_ge h6)
  by_cases h8 : n ≤ 83035118129643
  · apply choose ⟨8, by decide⟩
    · simpa [certificateRegions0_10Edges] using h8
    · simpa [certificateRegions0_10Edges] using Nat.le_of_lt (lt_of_not_ge h7)
  apply choose ⟨9, by decide⟩
  · simpa [certificateRegions0_10Edges] using hhi
  · simpa [certificateRegions0_10Edges] using Nat.le_of_lt (lt_of_not_ge h8)

end StochToDet1960
