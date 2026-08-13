import StochToDet1960.LPCoverage60_70
import StochToDet1960.LPCoverage70_80
import StochToDet1960.LPCoverage80_90
import StochToDet1960.LPCoverage90_100
import StochToDet1960.LPCoverage100_110
import StochToDet1960.LPCoverage110_120
import StochToDet1960.LPCoverage120_130
import StochToDet1960.LPCoverage130_140
import StochToDet1960.LPCoverage140_150

namespace StochToDet1960

theorem certificateRegions60_150_covers (n : Nat)
    (hlo : 154811237190860 ≤ n) (hhi : n ≤ 281474976710656)
    (left right : Bool) :
    ∃ r : Region, r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧
      r.left = left ∧ r.right = right := by
  by_cases h70 : n ≤ 168884986026393
  · exact certificateRegions60_70_covers n hlo h70 left right
  by_cases h80 : n ≤ 182958734861926
  · exact certificateRegions70_80_covers n
      (Nat.le_of_lt (lt_of_not_ge h70)) h80 left right
  by_cases h90 : n ≤ 197032483697459
  · exact certificateRegions80_90_covers n
      (Nat.le_of_lt (lt_of_not_ge h80)) h90 left right
  by_cases h100 : n ≤ 211106232532992
  · exact certificateRegions90_100_covers n
      (Nat.le_of_lt (lt_of_not_ge h90)) h100 left right
  by_cases h110 : n ≤ 225179981368524
  · exact certificateRegions100_110_covers n
      (Nat.le_of_lt (lt_of_not_ge h100)) h110 left right
  by_cases h120 : n ≤ 239253730204057
  · exact certificateRegions110_120_covers n
      (Nat.le_of_lt (lt_of_not_ge h110)) h120 left right
  by_cases h130 : n ≤ 253327479039590
  · exact certificateRegions120_130_covers n
      (Nat.le_of_lt (lt_of_not_ge h120)) h130 left right
  by_cases h140 : n ≤ 267401227875123
  · exact certificateRegions130_140_covers n
      (Nat.le_of_lt (lt_of_not_ge h130)) h140 left right
  exact certificateRegions140_150_covers n
    (Nat.le_of_lt (lt_of_not_ge h140)) hhi left right

end StochToDet1960
