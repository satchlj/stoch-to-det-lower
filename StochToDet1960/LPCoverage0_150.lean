import StochToDet1960.LPCoverage0_60
import StochToDet1960.LPCoverage60_150

namespace StochToDet1960

theorem certificateRegions0_150_covers (n : Nat)
    (hlo : 70368744177664 ≤ n) (hhi : n ≤ 281474976710656)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  by_cases h60 : n ≤ 154811237190860
  · exact certificateRegions0_60_covers n hlo h60 left right
  exact certificateRegions60_150_covers n
    (Nat.le_of_lt (lt_of_not_ge h60)) hhi left right

end StochToDet1960
