import StochToDet1960.LPCertificate50_51

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions50_51Edges : Fin 2 → Nat := ![140737488355328,142144863238881]

def certificateRegions50_51Region (k : Fin 1) (left right : Bool) : Region :=
  certificateRegions50_51[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions50_51.size = 4 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions50_51Region_spec (k : Fin 1) (left right : Bool) :
    (certificateRegions50_51Region k left right).lo =
      certificateRegions50_51Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions50_51Region k left right).hi =
      certificateRegions50_51Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions50_51Region k left right).left = left ∧
    (certificateRegions50_51Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions50_51_covers (n : Nat)
    (hlo : 140737488355328 ≤ n) (hhi : n ≤ 142144863238881)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 1)
      (hklo : certificateRegions50_51Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions50_51Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions50_51Region_spec k left right
    have hm : certificateRegions50_51Region k left right ∈ certificateRegions50_51 := by
      unfold certificateRegions50_51Region
      exact Array.getElem_mem _
    have hv := certificateRegions50_51_valid (certificateRegions50_51Region k left right) hm
    refine ⟨certificateRegions50_51Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  apply choose ⟨0, by decide⟩
  · simpa [certificateRegions50_51Edges] using hhi
  · simpa [certificateRegions50_51Edges] using hlo

end StochToDet1960
