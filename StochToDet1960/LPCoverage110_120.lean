import StochToDet1960.LPCertificate110_120

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions110_120Edges : Fin 11 → Nat := ![225179981368524,226587356252078,227994731135631,229402106019184,230809480902737,232216855786291,233624230669844,235031605553397,236438980436951,237846355320504,239253730204057]

def certificateRegions110_120Region (k : Fin 10) (left right : Bool) : Region :=
  certificateRegions110_120[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions110_120.size = 40 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions110_120Region_spec (k : Fin 10) (left right : Bool) :
    (certificateRegions110_120Region k left right).lo =
      certificateRegions110_120Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions110_120Region k left right).hi =
      certificateRegions110_120Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions110_120Region k left right).left = left ∧
    (certificateRegions110_120Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions110_120_covers (n : Nat)
    (hlo : 225179981368524 ≤ n) (hhi : n ≤ 239253730204057)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 10)
      (hklo : certificateRegions110_120Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions110_120Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions110_120Region_spec k left right
    have hm : certificateRegions110_120Region k left right ∈ certificateRegions110_120 := by
      unfold certificateRegions110_120Region
      exact Array.getElem_mem _
    have hv := certificateRegions110_120_valid (certificateRegions110_120Region k left right) hm
    refine ⟨certificateRegions110_120Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 226587356252078
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions110_120Edges] using h0
    · simpa [certificateRegions110_120Edges] using hlo
  by_cases h1 : n ≤ 227994731135631
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions110_120Edges] using h1
    · simpa [certificateRegions110_120Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 229402106019184
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions110_120Edges] using h2
    · simpa [certificateRegions110_120Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 230809480902737
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions110_120Edges] using h3
    · simpa [certificateRegions110_120Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  by_cases h4 : n ≤ 232216855786291
  · apply choose ⟨4, by decide⟩
    · simpa [certificateRegions110_120Edges] using h4
    · simpa [certificateRegions110_120Edges] using Nat.le_of_lt (lt_of_not_ge h3)
  by_cases h5 : n ≤ 233624230669844
  · apply choose ⟨5, by decide⟩
    · simpa [certificateRegions110_120Edges] using h5
    · simpa [certificateRegions110_120Edges] using Nat.le_of_lt (lt_of_not_ge h4)
  by_cases h6 : n ≤ 235031605553397
  · apply choose ⟨6, by decide⟩
    · simpa [certificateRegions110_120Edges] using h6
    · simpa [certificateRegions110_120Edges] using Nat.le_of_lt (lt_of_not_ge h5)
  by_cases h7 : n ≤ 236438980436951
  · apply choose ⟨7, by decide⟩
    · simpa [certificateRegions110_120Edges] using h7
    · simpa [certificateRegions110_120Edges] using Nat.le_of_lt (lt_of_not_ge h6)
  by_cases h8 : n ≤ 237846355320504
  · apply choose ⟨8, by decide⟩
    · simpa [certificateRegions110_120Edges] using h8
    · simpa [certificateRegions110_120Edges] using Nat.le_of_lt (lt_of_not_ge h7)
  apply choose ⟨9, by decide⟩
  · simpa [certificateRegions110_120Edges] using hhi
  · simpa [certificateRegions110_120Edges] using Nat.le_of_lt (lt_of_not_ge h8)

end StochToDet1960
