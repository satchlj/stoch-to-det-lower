import StochToDet1960.LPCoverage52_53
import StochToDet1960.LPCoverage53_55
import StochToDet1960.LPCoverage55_60

namespace StochToDet1960

theorem certificateRegions52_60_covers (n : Nat)
    (hlo : 143552238122434 ≤ n) (hhi : n ≤ 154811237190860)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  by_cases h53 : n ≤ 144959613005987
  · exact certificateRegions52_53_covers n hlo h53 left right
  by_cases h55 : n ≤ 147774362773094
  · exact certificateRegions53_55_covers n
      (Nat.le_of_lt (lt_of_not_ge h53)) h55 left right
  exact certificateRegions55_60_covers n
    (Nat.le_of_lt (lt_of_not_ge h55)) hhi left right

end StochToDet1960
