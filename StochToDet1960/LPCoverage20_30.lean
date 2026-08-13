import StochToDet1960.LPCertificate20_30

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions20_30Edges : Fin 11 → Nat := ![98516241848729,99923616732282,101330991615836,102738366499389,104145741382942,105553116266496,106960491150049,108367866033602,109775240917155,111182615800709,112589990684262]

def certificateRegions20_30Region (k : Fin 10) (left right : Bool) : Region :=
  certificateRegions20_30[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions20_30.size = 40 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions20_30Region_spec (k : Fin 10) (left right : Bool) :
    (certificateRegions20_30Region k left right).lo =
      certificateRegions20_30Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions20_30Region k left right).hi =
      certificateRegions20_30Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions20_30Region k left right).left = left ∧
    (certificateRegions20_30Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions20_30_covers (n : Nat)
    (hlo : 98516241848729 ≤ n) (hhi : n ≤ 112589990684262)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 10)
      (hklo : certificateRegions20_30Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions20_30Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions20_30Region_spec k left right
    have hm : certificateRegions20_30Region k left right ∈ certificateRegions20_30 := by
      unfold certificateRegions20_30Region
      exact Array.getElem_mem _
    have hv := certificateRegions20_30_valid (certificateRegions20_30Region k left right) hm
    refine ⟨certificateRegions20_30Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 99923616732282
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions20_30Edges] using h0
    · simpa [certificateRegions20_30Edges] using hlo
  by_cases h1 : n ≤ 101330991615836
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions20_30Edges] using h1
    · simpa [certificateRegions20_30Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 102738366499389
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions20_30Edges] using h2
    · simpa [certificateRegions20_30Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 104145741382942
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions20_30Edges] using h3
    · simpa [certificateRegions20_30Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  by_cases h4 : n ≤ 105553116266496
  · apply choose ⟨4, by decide⟩
    · simpa [certificateRegions20_30Edges] using h4
    · simpa [certificateRegions20_30Edges] using Nat.le_of_lt (lt_of_not_ge h3)
  by_cases h5 : n ≤ 106960491150049
  · apply choose ⟨5, by decide⟩
    · simpa [certificateRegions20_30Edges] using h5
    · simpa [certificateRegions20_30Edges] using Nat.le_of_lt (lt_of_not_ge h4)
  by_cases h6 : n ≤ 108367866033602
  · apply choose ⟨6, by decide⟩
    · simpa [certificateRegions20_30Edges] using h6
    · simpa [certificateRegions20_30Edges] using Nat.le_of_lt (lt_of_not_ge h5)
  by_cases h7 : n ≤ 109775240917155
  · apply choose ⟨7, by decide⟩
    · simpa [certificateRegions20_30Edges] using h7
    · simpa [certificateRegions20_30Edges] using Nat.le_of_lt (lt_of_not_ge h6)
  by_cases h8 : n ≤ 111182615800709
  · apply choose ⟨8, by decide⟩
    · simpa [certificateRegions20_30Edges] using h8
    · simpa [certificateRegions20_30Edges] using Nat.le_of_lt (lt_of_not_ge h7)
  apply choose ⟨9, by decide⟩
  · simpa [certificateRegions20_30Edges] using hhi
  · simpa [certificateRegions20_30Edges] using Nat.le_of_lt (lt_of_not_ge h8)

end StochToDet1960
