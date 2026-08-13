import StochToDet1960.LPCertificate49_50

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions49_50Edges : Fin 2 → Nat := ![139330113471774,140737488355328]

def certificateRegions49_50Region (k : Fin 1) (left right : Bool) : Region :=
  certificateRegions49_50[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions49_50.size = 4 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions49_50Region_spec (k : Fin 1) (left right : Bool) :
    (certificateRegions49_50Region k left right).lo =
      certificateRegions49_50Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions49_50Region k left right).hi =
      certificateRegions49_50Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions49_50Region k left right).left = left ∧
    (certificateRegions49_50Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions49_50_covers (n : Nat)
    (hlo : 139330113471774 ≤ n) (hhi : n ≤ 140737488355328)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 1)
      (hklo : certificateRegions49_50Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions49_50Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions49_50Region_spec k left right
    have hm : certificateRegions49_50Region k left right ∈ certificateRegions49_50 := by
      unfold certificateRegions49_50Region
      exact Array.getElem_mem _
    have hv := certificateRegions49_50_valid (certificateRegions49_50Region k left right) hm
    refine ⟨certificateRegions49_50Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  apply choose ⟨0, by decide⟩
  · simpa [certificateRegions49_50Edges] using hhi
  · simpa [certificateRegions49_50Edges] using hlo

end StochToDet1960
