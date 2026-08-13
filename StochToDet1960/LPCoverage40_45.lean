import StochToDet1960.LPCertificate40_45

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions40_45Edges : Fin 6 → Nat := ![126663739519795,128071114403348,129478489286901,130885864170455,132293239054008,133700613937561]

def certificateRegions40_45Region (k : Fin 5) (left right : Bool) : Region :=
  certificateRegions40_45[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions40_45.size = 20 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions40_45Region_spec (k : Fin 5) (left right : Bool) :
    (certificateRegions40_45Region k left right).lo =
      certificateRegions40_45Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions40_45Region k left right).hi =
      certificateRegions40_45Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions40_45Region k left right).left = left ∧
    (certificateRegions40_45Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions40_45_covers (n : Nat)
    (hlo : 126663739519795 ≤ n) (hhi : n ≤ 133700613937561)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 5)
      (hklo : certificateRegions40_45Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions40_45Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions40_45Region_spec k left right
    have hm : certificateRegions40_45Region k left right ∈ certificateRegions40_45 := by
      unfold certificateRegions40_45Region
      exact Array.getElem_mem _
    have hv := certificateRegions40_45_valid (certificateRegions40_45Region k left right) hm
    refine ⟨certificateRegions40_45Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 128071114403348
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions40_45Edges] using h0
    · simpa [certificateRegions40_45Edges] using hlo
  by_cases h1 : n ≤ 129478489286901
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions40_45Edges] using h1
    · simpa [certificateRegions40_45Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 130885864170455
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions40_45Edges] using h2
    · simpa [certificateRegions40_45Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 132293239054008
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions40_45Edges] using h3
    · simpa [certificateRegions40_45Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  apply choose ⟨4, by decide⟩
  · simpa [certificateRegions40_45Edges] using hhi
  · simpa [certificateRegions40_45Edges] using Nat.le_of_lt (lt_of_not_ge h3)

end StochToDet1960
