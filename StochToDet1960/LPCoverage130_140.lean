import StochToDet1960.LPCertificate130_140

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions130_140Edges : Fin 11 → Nat := ![253327479039590,254734853923143,256142228806696,257549603690250,258956978573803,260364353457356,261771728340910,263179103224463,264586478108016,265993852991569,267401227875123]

def certificateRegions130_140Region (k : Fin 10) (left right : Bool) : Region :=
  certificateRegions130_140[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions130_140.size = 40 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions130_140Region_spec (k : Fin 10) (left right : Bool) :
    (certificateRegions130_140Region k left right).lo =
      certificateRegions130_140Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions130_140Region k left right).hi =
      certificateRegions130_140Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions130_140Region k left right).left = left ∧
    (certificateRegions130_140Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions130_140_covers (n : Nat)
    (hlo : 253327479039590 ≤ n) (hhi : n ≤ 267401227875123)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 10)
      (hklo : certificateRegions130_140Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions130_140Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions130_140Region_spec k left right
    have hm : certificateRegions130_140Region k left right ∈ certificateRegions130_140 := by
      unfold certificateRegions130_140Region
      exact Array.getElem_mem _
    have hv := certificateRegions130_140_valid (certificateRegions130_140Region k left right) hm
    refine ⟨certificateRegions130_140Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 254734853923143
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions130_140Edges] using h0
    · simpa [certificateRegions130_140Edges] using hlo
  by_cases h1 : n ≤ 256142228806696
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions130_140Edges] using h1
    · simpa [certificateRegions130_140Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 257549603690250
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions130_140Edges] using h2
    · simpa [certificateRegions130_140Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 258956978573803
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions130_140Edges] using h3
    · simpa [certificateRegions130_140Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  by_cases h4 : n ≤ 260364353457356
  · apply choose ⟨4, by decide⟩
    · simpa [certificateRegions130_140Edges] using h4
    · simpa [certificateRegions130_140Edges] using Nat.le_of_lt (lt_of_not_ge h3)
  by_cases h5 : n ≤ 261771728340910
  · apply choose ⟨5, by decide⟩
    · simpa [certificateRegions130_140Edges] using h5
    · simpa [certificateRegions130_140Edges] using Nat.le_of_lt (lt_of_not_ge h4)
  by_cases h6 : n ≤ 263179103224463
  · apply choose ⟨6, by decide⟩
    · simpa [certificateRegions130_140Edges] using h6
    · simpa [certificateRegions130_140Edges] using Nat.le_of_lt (lt_of_not_ge h5)
  by_cases h7 : n ≤ 264586478108016
  · apply choose ⟨7, by decide⟩
    · simpa [certificateRegions130_140Edges] using h7
    · simpa [certificateRegions130_140Edges] using Nat.le_of_lt (lt_of_not_ge h6)
  by_cases h8 : n ≤ 265993852991569
  · apply choose ⟨8, by decide⟩
    · simpa [certificateRegions130_140Edges] using h8
    · simpa [certificateRegions130_140Edges] using Nat.le_of_lt (lt_of_not_ge h7)
  apply choose ⟨9, by decide⟩
  · simpa [certificateRegions130_140Edges] using hhi
  · simpa [certificateRegions130_140Edges] using Nat.le_of_lt (lt_of_not_ge h8)

end StochToDet1960
