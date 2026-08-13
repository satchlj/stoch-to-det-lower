import StochToDet1960.LPCertificate53_55

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions53_55Edges : Fin 3 → Nat := ![144959613005987,146366987889541,147774362773094]

def certificateRegions53_55Region (k : Fin 2) (left right : Bool) : Region :=
  certificateRegions53_55[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions53_55.size = 8 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions53_55Region_spec (k : Fin 2) (left right : Bool) :
    (certificateRegions53_55Region k left right).lo =
      certificateRegions53_55Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions53_55Region k left right).hi =
      certificateRegions53_55Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions53_55Region k left right).left = left ∧
    (certificateRegions53_55Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions53_55_covers (n : Nat)
    (hlo : 144959613005987 ≤ n) (hhi : n ≤ 147774362773094)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 2)
      (hklo : certificateRegions53_55Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions53_55Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions53_55Region_spec k left right
    have hm : certificateRegions53_55Region k left right ∈ certificateRegions53_55 := by
      unfold certificateRegions53_55Region
      exact Array.getElem_mem _
    have hv := certificateRegions53_55_valid (certificateRegions53_55Region k left right) hm
    refine ⟨certificateRegions53_55Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 146366987889541
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions53_55Edges] using h0
    · simpa [certificateRegions53_55Edges] using hlo
  apply choose ⟨1, by decide⟩
  · simpa [certificateRegions53_55Edges] using hhi
  · simpa [certificateRegions53_55Edges] using Nat.le_of_lt (lt_of_not_ge h0)

end StochToDet1960
