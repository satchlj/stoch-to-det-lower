import StochToDet1960.LPCoverage40_45
import StochToDet1960.LPCoverage45_47
import StochToDet1960.LPCoverage47_48
import StochToDet1960.LPCoverage48_49
import StochToDet1960.LPCoverage49_50

namespace StochToDet1960

theorem certificateRegions40_50_covers (n : Nat)
    (hlo : 126663739519795 ≤ n) (hhi : n ≤ 140737488355328)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  by_cases h45 : n ≤ 133700613937561
  · exact certificateRegions40_45_covers n hlo h45 left right
  by_cases h47 : n ≤ 136515363704668
  · exact certificateRegions45_47_covers n
      (Nat.le_of_lt (lt_of_not_ge h45)) h47 left right
  by_cases h48 : n ≤ 137922738588221
  · exact certificateRegions47_48_covers n
      (Nat.le_of_lt (lt_of_not_ge h47)) h48 left right
  by_cases h49 : n ≤ 139330113471774
  · exact certificateRegions48_49_covers n
      (Nat.le_of_lt (lt_of_not_ge h48)) h49 left right
  exact certificateRegions49_50_covers n
    (Nat.le_of_lt (lt_of_not_ge h49)) hhi left right

end StochToDet1960
