import StochToDet1960.LPCertificate120_130

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions120_130Edges : Fin 11 → Nat := ![239253730204057,240661105087610,242068479971164,243475854854717,244883229738270,246290604621824,247697979505377,249105354388930,250512729272483,251920104156037,253327479039590]

def certificateRegions120_130Region (k : Fin 10) (left right : Bool) : Region :=
  certificateRegions120_130[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions120_130.size = 40 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions120_130Region_spec (k : Fin 10) (left right : Bool) :
    (certificateRegions120_130Region k left right).lo =
      certificateRegions120_130Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions120_130Region k left right).hi =
      certificateRegions120_130Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions120_130Region k left right).left = left ∧
    (certificateRegions120_130Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions120_130_covers (n : Nat)
    (hlo : 239253730204057 ≤ n) (hhi : n ≤ 253327479039590)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 10)
      (hklo : certificateRegions120_130Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions120_130Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions120_130Region_spec k left right
    have hm : certificateRegions120_130Region k left right ∈ certificateRegions120_130 := by
      unfold certificateRegions120_130Region
      exact Array.getElem_mem _
    have hv := certificateRegions120_130_valid (certificateRegions120_130Region k left right) hm
    refine ⟨certificateRegions120_130Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 240661105087610
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions120_130Edges] using h0
    · simpa [certificateRegions120_130Edges] using hlo
  by_cases h1 : n ≤ 242068479971164
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions120_130Edges] using h1
    · simpa [certificateRegions120_130Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 243475854854717
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions120_130Edges] using h2
    · simpa [certificateRegions120_130Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 244883229738270
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions120_130Edges] using h3
    · simpa [certificateRegions120_130Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  by_cases h4 : n ≤ 246290604621824
  · apply choose ⟨4, by decide⟩
    · simpa [certificateRegions120_130Edges] using h4
    · simpa [certificateRegions120_130Edges] using Nat.le_of_lt (lt_of_not_ge h3)
  by_cases h5 : n ≤ 247697979505377
  · apply choose ⟨5, by decide⟩
    · simpa [certificateRegions120_130Edges] using h5
    · simpa [certificateRegions120_130Edges] using Nat.le_of_lt (lt_of_not_ge h4)
  by_cases h6 : n ≤ 249105354388930
  · apply choose ⟨6, by decide⟩
    · simpa [certificateRegions120_130Edges] using h6
    · simpa [certificateRegions120_130Edges] using Nat.le_of_lt (lt_of_not_ge h5)
  by_cases h7 : n ≤ 250512729272483
  · apply choose ⟨7, by decide⟩
    · simpa [certificateRegions120_130Edges] using h7
    · simpa [certificateRegions120_130Edges] using Nat.le_of_lt (lt_of_not_ge h6)
  by_cases h8 : n ≤ 251920104156037
  · apply choose ⟨8, by decide⟩
    · simpa [certificateRegions120_130Edges] using h8
    · simpa [certificateRegions120_130Edges] using Nat.le_of_lt (lt_of_not_ge h7)
  apply choose ⟨9, by decide⟩
  · simpa [certificateRegions120_130Edges] using hhi
  · simpa [certificateRegions120_130Edges] using Nat.le_of_lt (lt_of_not_ge h8)

end StochToDet1960
