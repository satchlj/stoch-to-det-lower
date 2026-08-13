import StochToDet1960.LPCertificate45_47

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions45_47Edges : Fin 3 → Nat := ![133700613937561,135107988821114,136515363704668]

def certificateRegions45_47Region (k : Fin 2) (left right : Bool) : Region :=
  certificateRegions45_47[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions45_47.size = 8 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions45_47Region_spec (k : Fin 2) (left right : Bool) :
    (certificateRegions45_47Region k left right).lo =
      certificateRegions45_47Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions45_47Region k left right).hi =
      certificateRegions45_47Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions45_47Region k left right).left = left ∧
    (certificateRegions45_47Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions45_47_covers (n : Nat)
    (hlo : 133700613937561 ≤ n) (hhi : n ≤ 136515363704668)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 2)
      (hklo : certificateRegions45_47Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions45_47Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions45_47Region_spec k left right
    have hm : certificateRegions45_47Region k left right ∈ certificateRegions45_47 := by
      unfold certificateRegions45_47Region
      exact Array.getElem_mem _
    have hv := certificateRegions45_47_valid (certificateRegions45_47Region k left right) hm
    refine ⟨certificateRegions45_47Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 135107988821114
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions45_47Edges] using h0
    · simpa [certificateRegions45_47Edges] using hlo
  apply choose ⟨1, by decide⟩
  · simpa [certificateRegions45_47Edges] using hhi
  · simpa [certificateRegions45_47Edges] using Nat.le_of_lt (lt_of_not_ge h0)

end StochToDet1960
