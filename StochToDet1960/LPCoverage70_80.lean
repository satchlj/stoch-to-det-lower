import StochToDet1960.LPCertificate70_80

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions70_80Edges : Fin 11 → Nat := ![168884986026393,170292360909946,171699735793500,173107110677053,174514485560606,175921860444160,177329235327713,178736610211266,180143985094819,181551359978373,182958734861926]

def certificateRegions70_80Region (k : Fin 10) (left right : Bool) : Region :=
  certificateRegions70_80[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions70_80.size = 40 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions70_80Region_spec (k : Fin 10) (left right : Bool) :
    (certificateRegions70_80Region k left right).lo =
      certificateRegions70_80Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions70_80Region k left right).hi =
      certificateRegions70_80Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions70_80Region k left right).left = left ∧
    (certificateRegions70_80Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions70_80_covers (n : Nat)
    (hlo : 168884986026393 ≤ n) (hhi : n ≤ 182958734861926)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 10)
      (hklo : certificateRegions70_80Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions70_80Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions70_80Region_spec k left right
    have hm : certificateRegions70_80Region k left right ∈ certificateRegions70_80 := by
      unfold certificateRegions70_80Region
      exact Array.getElem_mem _
    have hv := certificateRegions70_80_valid (certificateRegions70_80Region k left right) hm
    refine ⟨certificateRegions70_80Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 170292360909946
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions70_80Edges] using h0
    · simpa [certificateRegions70_80Edges] using hlo
  by_cases h1 : n ≤ 171699735793500
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions70_80Edges] using h1
    · simpa [certificateRegions70_80Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 173107110677053
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions70_80Edges] using h2
    · simpa [certificateRegions70_80Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 174514485560606
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions70_80Edges] using h3
    · simpa [certificateRegions70_80Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  by_cases h4 : n ≤ 175921860444160
  · apply choose ⟨4, by decide⟩
    · simpa [certificateRegions70_80Edges] using h4
    · simpa [certificateRegions70_80Edges] using Nat.le_of_lt (lt_of_not_ge h3)
  by_cases h5 : n ≤ 177329235327713
  · apply choose ⟨5, by decide⟩
    · simpa [certificateRegions70_80Edges] using h5
    · simpa [certificateRegions70_80Edges] using Nat.le_of_lt (lt_of_not_ge h4)
  by_cases h6 : n ≤ 178736610211266
  · apply choose ⟨6, by decide⟩
    · simpa [certificateRegions70_80Edges] using h6
    · simpa [certificateRegions70_80Edges] using Nat.le_of_lt (lt_of_not_ge h5)
  by_cases h7 : n ≤ 180143985094819
  · apply choose ⟨7, by decide⟩
    · simpa [certificateRegions70_80Edges] using h7
    · simpa [certificateRegions70_80Edges] using Nat.le_of_lt (lt_of_not_ge h6)
  by_cases h8 : n ≤ 181551359978373
  · apply choose ⟨8, by decide⟩
    · simpa [certificateRegions70_80Edges] using h8
    · simpa [certificateRegions70_80Edges] using Nat.le_of_lt (lt_of_not_ge h7)
  apply choose ⟨9, by decide⟩
  · simpa [certificateRegions70_80Edges] using hhi
  · simpa [certificateRegions70_80Edges] using Nat.le_of_lt (lt_of_not_ge h8)

end StochToDet1960
