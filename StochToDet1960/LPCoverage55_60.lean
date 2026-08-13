import StochToDet1960.LPCertificate55_60

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions55_60Edges : Fin 6 → Nat := ![147774362773094,149181737656647,150589112540200,151996487423754,153403862307307,154811237190860]

def certificateRegions55_60Region (k : Fin 5) (left right : Bool) : Region :=
  certificateRegions55_60[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions55_60.size = 20 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions55_60Region_spec (k : Fin 5) (left right : Bool) :
    (certificateRegions55_60Region k left right).lo =
      certificateRegions55_60Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions55_60Region k left right).hi =
      certificateRegions55_60Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions55_60Region k left right).left = left ∧
    (certificateRegions55_60Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions55_60_covers (n : Nat)
    (hlo : 147774362773094 ≤ n) (hhi : n ≤ 154811237190860)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 5)
      (hklo : certificateRegions55_60Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions55_60Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions55_60Region_spec k left right
    have hm : certificateRegions55_60Region k left right ∈ certificateRegions55_60 := by
      unfold certificateRegions55_60Region
      exact Array.getElem_mem _
    have hv := certificateRegions55_60_valid (certificateRegions55_60Region k left right) hm
    refine ⟨certificateRegions55_60Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 149181737656647
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions55_60Edges] using h0
    · simpa [certificateRegions55_60Edges] using hlo
  by_cases h1 : n ≤ 150589112540200
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions55_60Edges] using h1
    · simpa [certificateRegions55_60Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 151996487423754
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions55_60Edges] using h2
    · simpa [certificateRegions55_60Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 153403862307307
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions55_60Edges] using h3
    · simpa [certificateRegions55_60Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  apply choose ⟨4, by decide⟩
  · simpa [certificateRegions55_60Edges] using hhi
  · simpa [certificateRegions55_60Edges] using Nat.le_of_lt (lt_of_not_ge h3)

end StochToDet1960
