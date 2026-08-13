import StochToDet1960.LPCertificate48_49

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions48_49Edges : Fin 2 → Nat := ![137922738588221,139330113471774]

def certificateRegions48_49Region (k : Fin 1) (left right : Bool) : Region :=
  certificateRegions48_49[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions48_49.size = 4 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions48_49Region_spec (k : Fin 1) (left right : Bool) :
    (certificateRegions48_49Region k left right).lo =
      certificateRegions48_49Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions48_49Region k left right).hi =
      certificateRegions48_49Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions48_49Region k left right).left = left ∧
    (certificateRegions48_49Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions48_49_covers (n : Nat)
    (hlo : 137922738588221 ≤ n) (hhi : n ≤ 139330113471774)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 1)
      (hklo : certificateRegions48_49Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions48_49Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions48_49Region_spec k left right
    have hm : certificateRegions48_49Region k left right ∈ certificateRegions48_49 := by
      unfold certificateRegions48_49Region
      exact Array.getElem_mem _
    have hv := certificateRegions48_49_valid (certificateRegions48_49Region k left right) hm
    refine ⟨certificateRegions48_49Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  apply choose ⟨0, by decide⟩
  · simpa [certificateRegions48_49Edges] using hhi
  · simpa [certificateRegions48_49Edges] using hlo

end StochToDet1960
