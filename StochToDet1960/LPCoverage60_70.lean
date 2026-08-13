import StochToDet1960.LPCertificate60_70

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions60_70Edges : Fin 11 → Nat := ![154811237190860,156218612074414,157625986957967,159033361841520,160440736725073,161848111608627,163255486492180,164662861375733,166070236259287,167477611142840,168884986026393]

def certificateRegions60_70Region (k : Fin 10) (left right : Bool) : Region :=
  certificateRegions60_70[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions60_70.size = 40 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions60_70Region_spec (k : Fin 10) (left right : Bool) :
    (certificateRegions60_70Region k left right).lo =
      certificateRegions60_70Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions60_70Region k left right).hi =
      certificateRegions60_70Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions60_70Region k left right).left = left ∧
    (certificateRegions60_70Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions60_70_covers (n : Nat)
    (hlo : 154811237190860 ≤ n) (hhi : n ≤ 168884986026393)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 10)
      (hklo : certificateRegions60_70Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions60_70Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions60_70Region_spec k left right
    have hm : certificateRegions60_70Region k left right ∈ certificateRegions60_70 := by
      unfold certificateRegions60_70Region
      exact Array.getElem_mem _
    have hv := certificateRegions60_70_valid (certificateRegions60_70Region k left right) hm
    refine ⟨certificateRegions60_70Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 156218612074414
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions60_70Edges] using h0
    · simpa [certificateRegions60_70Edges] using hlo
  by_cases h1 : n ≤ 157625986957967
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions60_70Edges] using h1
    · simpa [certificateRegions60_70Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 159033361841520
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions60_70Edges] using h2
    · simpa [certificateRegions60_70Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 160440736725073
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions60_70Edges] using h3
    · simpa [certificateRegions60_70Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  by_cases h4 : n ≤ 161848111608627
  · apply choose ⟨4, by decide⟩
    · simpa [certificateRegions60_70Edges] using h4
    · simpa [certificateRegions60_70Edges] using Nat.le_of_lt (lt_of_not_ge h3)
  by_cases h5 : n ≤ 163255486492180
  · apply choose ⟨5, by decide⟩
    · simpa [certificateRegions60_70Edges] using h5
    · simpa [certificateRegions60_70Edges] using Nat.le_of_lt (lt_of_not_ge h4)
  by_cases h6 : n ≤ 164662861375733
  · apply choose ⟨6, by decide⟩
    · simpa [certificateRegions60_70Edges] using h6
    · simpa [certificateRegions60_70Edges] using Nat.le_of_lt (lt_of_not_ge h5)
  by_cases h7 : n ≤ 166070236259287
  · apply choose ⟨7, by decide⟩
    · simpa [certificateRegions60_70Edges] using h7
    · simpa [certificateRegions60_70Edges] using Nat.le_of_lt (lt_of_not_ge h6)
  by_cases h8 : n ≤ 167477611142840
  · apply choose ⟨8, by decide⟩
    · simpa [certificateRegions60_70Edges] using h8
    · simpa [certificateRegions60_70Edges] using Nat.le_of_lt (lt_of_not_ge h7)
  apply choose ⟨9, by decide⟩
  · simpa [certificateRegions60_70Edges] using hhi
  · simpa [certificateRegions60_70Edges] using Nat.le_of_lt (lt_of_not_ge h8)

end StochToDet1960
