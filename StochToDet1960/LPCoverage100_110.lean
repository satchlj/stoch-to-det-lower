import StochToDet1960.LPCertificate100_110

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions100_110Edges : Fin 11 → Nat := ![211106232532992,212513607416545,213920982300098,215328357183651,216735732067205,218143106950758,219550481834311,220957856717864,222365231601418,223772606484971,225179981368524]

def certificateRegions100_110Region (k : Fin 10) (left right : Bool) : Region :=
  certificateRegions100_110[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions100_110.size = 40 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions100_110Region_spec (k : Fin 10) (left right : Bool) :
    (certificateRegions100_110Region k left right).lo =
      certificateRegions100_110Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions100_110Region k left right).hi =
      certificateRegions100_110Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions100_110Region k left right).left = left ∧
    (certificateRegions100_110Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions100_110_covers (n : Nat)
    (hlo : 211106232532992 ≤ n) (hhi : n ≤ 225179981368524)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 10)
      (hklo : certificateRegions100_110Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions100_110Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions100_110Region_spec k left right
    have hm : certificateRegions100_110Region k left right ∈ certificateRegions100_110 := by
      unfold certificateRegions100_110Region
      exact Array.getElem_mem _
    have hv := certificateRegions100_110_valid (certificateRegions100_110Region k left right) hm
    refine ⟨certificateRegions100_110Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 212513607416545
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions100_110Edges] using h0
    · simpa [certificateRegions100_110Edges] using hlo
  by_cases h1 : n ≤ 213920982300098
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions100_110Edges] using h1
    · simpa [certificateRegions100_110Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 215328357183651
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions100_110Edges] using h2
    · simpa [certificateRegions100_110Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 216735732067205
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions100_110Edges] using h3
    · simpa [certificateRegions100_110Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  by_cases h4 : n ≤ 218143106950758
  · apply choose ⟨4, by decide⟩
    · simpa [certificateRegions100_110Edges] using h4
    · simpa [certificateRegions100_110Edges] using Nat.le_of_lt (lt_of_not_ge h3)
  by_cases h5 : n ≤ 219550481834311
  · apply choose ⟨5, by decide⟩
    · simpa [certificateRegions100_110Edges] using h5
    · simpa [certificateRegions100_110Edges] using Nat.le_of_lt (lt_of_not_ge h4)
  by_cases h6 : n ≤ 220957856717864
  · apply choose ⟨6, by decide⟩
    · simpa [certificateRegions100_110Edges] using h6
    · simpa [certificateRegions100_110Edges] using Nat.le_of_lt (lt_of_not_ge h5)
  by_cases h7 : n ≤ 222365231601418
  · apply choose ⟨7, by decide⟩
    · simpa [certificateRegions100_110Edges] using h7
    · simpa [certificateRegions100_110Edges] using Nat.le_of_lt (lt_of_not_ge h6)
  by_cases h8 : n ≤ 223772606484971
  · apply choose ⟨8, by decide⟩
    · simpa [certificateRegions100_110Edges] using h8
    · simpa [certificateRegions100_110Edges] using Nat.le_of_lt (lt_of_not_ge h7)
  apply choose ⟨9, by decide⟩
  · simpa [certificateRegions100_110Edges] using hhi
  · simpa [certificateRegions100_110Edges] using Nat.le_of_lt (lt_of_not_ge h8)

end StochToDet1960
