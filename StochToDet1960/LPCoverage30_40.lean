import StochToDet1960.LPCertificate30_40

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions30_40Edges : Fin 11 → Nat := ![112589990684262,113997365567815,115404740451368,116812115334922,118219490218475,119626865102028,121034239985582,122441614869135,123848989752688,125256364636241,126663739519795]

def certificateRegions30_40Region (k : Fin 10) (left right : Bool) : Region :=
  certificateRegions30_40[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions30_40.size = 40 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions30_40Region_spec (k : Fin 10) (left right : Bool) :
    (certificateRegions30_40Region k left right).lo =
      certificateRegions30_40Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions30_40Region k left right).hi =
      certificateRegions30_40Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions30_40Region k left right).left = left ∧
    (certificateRegions30_40Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions30_40_covers (n : Nat)
    (hlo : 112589990684262 ≤ n) (hhi : n ≤ 126663739519795)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 10)
      (hklo : certificateRegions30_40Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions30_40Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions30_40Region_spec k left right
    have hm : certificateRegions30_40Region k left right ∈ certificateRegions30_40 := by
      unfold certificateRegions30_40Region
      exact Array.getElem_mem _
    have hv := certificateRegions30_40_valid (certificateRegions30_40Region k left right) hm
    refine ⟨certificateRegions30_40Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 113997365567815
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions30_40Edges] using h0
    · simpa [certificateRegions30_40Edges] using hlo
  by_cases h1 : n ≤ 115404740451368
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions30_40Edges] using h1
    · simpa [certificateRegions30_40Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 116812115334922
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions30_40Edges] using h2
    · simpa [certificateRegions30_40Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 118219490218475
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions30_40Edges] using h3
    · simpa [certificateRegions30_40Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  by_cases h4 : n ≤ 119626865102028
  · apply choose ⟨4, by decide⟩
    · simpa [certificateRegions30_40Edges] using h4
    · simpa [certificateRegions30_40Edges] using Nat.le_of_lt (lt_of_not_ge h3)
  by_cases h5 : n ≤ 121034239985582
  · apply choose ⟨5, by decide⟩
    · simpa [certificateRegions30_40Edges] using h5
    · simpa [certificateRegions30_40Edges] using Nat.le_of_lt (lt_of_not_ge h4)
  by_cases h6 : n ≤ 122441614869135
  · apply choose ⟨6, by decide⟩
    · simpa [certificateRegions30_40Edges] using h6
    · simpa [certificateRegions30_40Edges] using Nat.le_of_lt (lt_of_not_ge h5)
  by_cases h7 : n ≤ 123848989752688
  · apply choose ⟨7, by decide⟩
    · simpa [certificateRegions30_40Edges] using h7
    · simpa [certificateRegions30_40Edges] using Nat.le_of_lt (lt_of_not_ge h6)
  by_cases h8 : n ≤ 125256364636241
  · apply choose ⟨8, by decide⟩
    · simpa [certificateRegions30_40Edges] using h8
    · simpa [certificateRegions30_40Edges] using Nat.le_of_lt (lt_of_not_ge h7)
  apply choose ⟨9, by decide⟩
  · simpa [certificateRegions30_40Edges] using hhi
  · simpa [certificateRegions30_40Edges] using Nat.le_of_lt (lt_of_not_ge h8)

end StochToDet1960
