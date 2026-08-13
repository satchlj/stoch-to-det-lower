import StochToDet1960.LPCoverage0_40
import StochToDet1960.LPCoverage40_50

namespace StochToDet1960

theorem certificateRegions0_50_covers (n : Nat)
    (hlo : 70368744177664 ≤ n) (hhi : n ≤ 140737488355328)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  by_cases h40 : n ≤ 126663739519795
  · exact certificateRegions0_40_covers n hlo h40 left right
  exact certificateRegions40_50_covers n
    (Nat.le_of_lt (lt_of_not_ge h40)) hhi left right

end StochToDet1960
