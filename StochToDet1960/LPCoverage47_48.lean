import StochToDet1960.LPCertificate47_48

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions47_48Edges : Fin 2 → Nat := ![136515363704668,137922738588221]

def certificateRegions47_48Region (k : Fin 1) (left right : Bool) : Region :=
  certificateRegions47_48[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions47_48.size = 4 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions47_48Region_spec (k : Fin 1) (left right : Bool) :
    (certificateRegions47_48Region k left right).lo =
      certificateRegions47_48Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions47_48Region k left right).hi =
      certificateRegions47_48Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions47_48Region k left right).left = left ∧
    (certificateRegions47_48Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions47_48_covers (n : Nat)
    (hlo : 136515363704668 ≤ n) (hhi : n ≤ 137922738588221)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 1)
      (hklo : certificateRegions47_48Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions47_48Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions47_48Region_spec k left right
    have hm : certificateRegions47_48Region k left right ∈ certificateRegions47_48 := by
      unfold certificateRegions47_48Region
      exact Array.getElem_mem _
    have hv := certificateRegions47_48_valid (certificateRegions47_48Region k left right) hm
    refine ⟨certificateRegions47_48Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  apply choose ⟨0, by decide⟩
  · simpa [certificateRegions47_48Edges] using hhi
  · simpa [certificateRegions47_48Edges] using hlo

end StochToDet1960
