import StochToDet1960.LPCertificate90_100

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificateRegions90_100Edges : Fin 11 → Nat := ![197032483697459,198439858581012,199847233464565,201254608348119,202661983231672,204069358115225,205476732998778,206884107882332,208291482765885,209698857649438,211106232532992]

def certificateRegions90_100Region (k : Fin 10) (left right : Bool) : Region :=
  certificateRegions90_100[4 * k + cornerCode left right]'(by
    have hk := k.isLt
    have hs : certificateRegions90_100.size = 40 := by native_decide
    rw [hs]
    cases left <;> cases right <;> simp [cornerCode] <;> omega)

theorem certificateRegions90_100Region_spec (k : Fin 10) (left right : Bool) :
    (certificateRegions90_100Region k left right).lo =
      certificateRegions90_100Edges ⟨k.val, by omega⟩ ∧
    (certificateRegions90_100Region k left right).hi =
      certificateRegions90_100Edges ⟨k.val + 1, by omega⟩ ∧
    (certificateRegions90_100Region k left right).left = left ∧
    (certificateRegions90_100Region k left right).right = right := by
  native_decide +revert

theorem certificateRegions90_100_covers (n : Nat)
    (hlo : 197032483697459 ≤ n) (hhi : n ≤ 211106232532992)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  have choose (k : Fin 10)
      (hklo : certificateRegions90_100Edges ⟨k.val, by omega⟩ ≤ n)
      (hkhi : n ≤ certificateRegions90_100Edges ⟨k.val + 1, by omega⟩) :
      ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
        r.left = left ∧ r.right = right := by
    have hs := certificateRegions90_100Region_spec k left right
    have hm : certificateRegions90_100Region k left right ∈ certificateRegions90_100 := by
      unfold certificateRegions90_100Region
      exact Array.getElem_mem _
    have hv := certificateRegions90_100_valid (certificateRegions90_100Region k left right) hm
    refine ⟨certificateRegions90_100Region k left right, hv, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
    · rw [hs.1]
      exact hklo
    · rw [hs.2.1]
      exact hkhi
  by_cases h0 : n ≤ 198439858581012
  · apply choose ⟨0, by decide⟩
    · simpa [certificateRegions90_100Edges] using h0
    · simpa [certificateRegions90_100Edges] using hlo
  by_cases h1 : n ≤ 199847233464565
  · apply choose ⟨1, by decide⟩
    · simpa [certificateRegions90_100Edges] using h1
    · simpa [certificateRegions90_100Edges] using Nat.le_of_lt (lt_of_not_ge h0)
  by_cases h2 : n ≤ 201254608348119
  · apply choose ⟨2, by decide⟩
    · simpa [certificateRegions90_100Edges] using h2
    · simpa [certificateRegions90_100Edges] using Nat.le_of_lt (lt_of_not_ge h1)
  by_cases h3 : n ≤ 202661983231672
  · apply choose ⟨3, by decide⟩
    · simpa [certificateRegions90_100Edges] using h3
    · simpa [certificateRegions90_100Edges] using Nat.le_of_lt (lt_of_not_ge h2)
  by_cases h4 : n ≤ 204069358115225
  · apply choose ⟨4, by decide⟩
    · simpa [certificateRegions90_100Edges] using h4
    · simpa [certificateRegions90_100Edges] using Nat.le_of_lt (lt_of_not_ge h3)
  by_cases h5 : n ≤ 205476732998778
  · apply choose ⟨5, by decide⟩
    · simpa [certificateRegions90_100Edges] using h5
    · simpa [certificateRegions90_100Edges] using Nat.le_of_lt (lt_of_not_ge h4)
  by_cases h6 : n ≤ 206884107882332
  · apply choose ⟨6, by decide⟩
    · simpa [certificateRegions90_100Edges] using h6
    · simpa [certificateRegions90_100Edges] using Nat.le_of_lt (lt_of_not_ge h5)
  by_cases h7 : n ≤ 208291482765885
  · apply choose ⟨7, by decide⟩
    · simpa [certificateRegions90_100Edges] using h7
    · simpa [certificateRegions90_100Edges] using Nat.le_of_lt (lt_of_not_ge h6)
  by_cases h8 : n ≤ 209698857649438
  · apply choose ⟨8, by decide⟩
    · simpa [certificateRegions90_100Edges] using h8
    · simpa [certificateRegions90_100Edges] using Nat.le_of_lt (lt_of_not_ge h7)
  apply choose ⟨9, by decide⟩
  · simpa [certificateRegions90_100Edges] using hhi
  · simpa [certificateRegions90_100Edges] using Nat.le_of_lt (lt_of_not_ge h8)

end StochToDet1960
