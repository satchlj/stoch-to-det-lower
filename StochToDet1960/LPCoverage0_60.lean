import StochToDet1960.LPCoverage0_50
import StochToDet1960.LPCoverage50_51
import StochToDet1960.LPCoverage51_52
import StochToDet1960.LPCoverage52_60

namespace StochToDet1960

theorem certificateRegions0_60_covers (n : Nat)
    (hlo : 70368744177664 ≤ n) (hhi : n ≤ 154811237190860)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  by_cases h50 : n ≤ 140737488355328
  · exact certificateRegions0_50_covers n hlo h50 left right
  by_cases h51 : n ≤ 142144863238881
  · exact certificateRegions50_51_covers n
      (Nat.le_of_lt (lt_of_not_ge h50)) h51 left right
  by_cases h52 : n ≤ 143552238122434
  · exact certificateRegions51_52_covers n
      (Nat.le_of_lt (lt_of_not_ge h51)) h52 left right
  exact certificateRegions52_60_covers n
    (Nat.le_of_lt (lt_of_not_ge h52)) hhi left right

end StochToDet1960
