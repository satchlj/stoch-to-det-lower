import StochToDet1960.LPCoverage0_10
import StochToDet1960.LPCoverage10_20
import StochToDet1960.LPCoverage20_30
import StochToDet1960.LPCoverage30_40

namespace StochToDet1960

theorem certificateRegions0_40_covers (n : Nat)
    (hlo : 70368744177664 ≤ n) (hhi : n ≤ 126663739519795)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  by_cases h0 : n ≤ 84442493013196
  · exact certificateRegions0_10_covers n hlo h0 left right
  by_cases h1 : n ≤ 98516241848729
  · exact certificateRegions10_20_covers n (Nat.le_of_lt (lt_of_not_ge h0)) h1 left right
  by_cases h2 : n ≤ 112589990684262
  · exact certificateRegions20_30_covers n (Nat.le_of_lt (lt_of_not_ge h1)) h2 left right
  exact certificateRegions30_40_covers n (Nat.le_of_lt (lt_of_not_ge h2)) hhi left right

end StochToDet1960
