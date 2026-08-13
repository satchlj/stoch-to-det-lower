import StochToDet1960.LPCertificate51_52

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions51_52Edges : Fin 2 → Nat := ![142144863238881,143552238122434]

def certificateRegions51_52Region (k : Fin 1) (left right : Bool) : Region :=
  certificateRegions51_52[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions51_52.size = 4 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions51_52Region_spec (k : Fin 1) (left right : Bool) :
    (certificateRegions51_52Region k left right).lo =
      certificateRegions51_52Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions51_52Region k left right).hi =
      certificateRegions51_52Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions51_52Region k left right).left = left ∧
    (certificateRegions51_52Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions51_52_covers (n : Nat)
    (hlo : 142144863238881 ≤ n) (hhi : n ≤ 143552238122434)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 1)
      (hklo : certificateRegions51_52Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions51_52Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions51_52Region_spec k left right
    have hm : certificateRegions51_52Region k left right ∈ certificateRegions51_52 := by
      unfold certificateRegions51_52Region
      exact Array.getElem_mem _
    have hv := certificateRegions51_52_valid (certificateRegions51_52Region k left right) hm
    refine ⟨certificateRegions51_52Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  apply choose ⟨0, by decide⟩
  · simpa [certificateRegions51_52Edges] using hhi
  · simpa [certificateRegions51_52Edges] using hlo

end StochToDet1960
