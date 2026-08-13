import StochToDet1960.LPCertificate10_20

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions10_20Edges : Fin 11 → Nat := ![84442493013196,85849867896750,87257242780303,88664617663856,90071992547409,91479367430963,92886742314516,94294117198069,95701492081623,97108866965176,98516241848729]

def certificateRegions10_20Region (k : Fin 10) (left right : Bool) : Region :=
  certificateRegions10_20[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions10_20.size = 40 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions10_20Region_spec (k : Fin 10) (left right : Bool) :
    (certificateRegions10_20Region k left right).lo =
      certificateRegions10_20Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions10_20Region k left right).hi =
      certificateRegions10_20Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions10_20Region k left right).left = left ∧
    (certificateRegions10_20Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions10_20_covers (n : Nat)
    (hlo : 84442493013196 ≤ n) (hhi : n ≤ 98516241848729)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 10)
      (hklo : certificateRegions10_20Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions10_20Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions10_20Region_spec k left right
    have hm : certificateRegions10_20Region k left right ∈ certificateRegions10_20 := by
      unfold certificateRegions10_20Region
      exact Array.getElem_mem _
    have hv := certificateRegions10_20_valid (certificateRegions10_20Region k left right) hm
    refine ⟨certificateRegions10_20Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 85849867896750
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions10_20Edges] using h0
    · simpa [certificateRegions10_20Edges] using hlo
  by_cases h1 : n ≤ 87257242780303
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions10_20Edges] using h1
    · simpa [certificateRegions10_20Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 88664617663856
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions10_20Edges] using h2
    · simpa [certificateRegions10_20Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 90071992547409
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions10_20Edges] using h3
    · simpa [certificateRegions10_20Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  by_cases h4 : n ≤ 91479367430963
  · apply choose ⟨4, by decide⟩
    · simpa [certificateRegions10_20Edges] using h4
    · simpa [certificateRegions10_20Edges] using Nat.le_of_lt (lt_of_not_ge h3)
  by_cases h5 : n ≤ 92886742314516
  · apply choose ⟨5, by decide⟩
    · simpa [certificateRegions10_20Edges] using h5
    · simpa [certificateRegions10_20Edges] using Nat.le_of_lt (lt_of_not_ge h4)
  by_cases h6 : n ≤ 94294117198069
  · apply choose ⟨6, by decide⟩
    · simpa [certificateRegions10_20Edges] using h6
    · simpa [certificateRegions10_20Edges] using Nat.le_of_lt (lt_of_not_ge h5)
  by_cases h7 : n ≤ 95701492081623
  · apply choose ⟨7, by decide⟩
    · simpa [certificateRegions10_20Edges] using h7
    · simpa [certificateRegions10_20Edges] using Nat.le_of_lt (lt_of_not_ge h6)
  by_cases h8 : n ≤ 97108866965176
  · apply choose ⟨8, by decide⟩
    · simpa [certificateRegions10_20Edges] using h8
    · simpa [certificateRegions10_20Edges] using Nat.le_of_lt (lt_of_not_ge h7)
  apply choose ⟨9, by decide⟩
  · simpa [certificateRegions10_20Edges] using hhi
  · simpa [certificateRegions10_20Edges] using Nat.le_of_lt (lt_of_not_ge h8)

end StochToDet1960
