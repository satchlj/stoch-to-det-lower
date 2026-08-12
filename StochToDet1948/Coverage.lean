import StochToDet1948.Shard0
import StochToDet1948.Shard1
import StochToDet1948.Shard2
import StochToDet1948.Shard3
import StochToDet1948.Shard4
import StochToDet1948.Shard5
import StochToDet1948.Shard6
import StochToDet1948.Shard7
import StochToDet1948.Implementation

namespace StochToDet1948

theorem checkLoop_spec (start fuel : ℕ) (h : checkLoop start fuel = true) :
    ∀ n < fuel, checkMaskImpl (start + n) = true := by
  induction fuel generalizing start with
  | zero => simp
  | succ fuel ih =>
      unfold checkLoop at h
      split at h
      next hc =>
        intro n hn
        obtain rfl | n := n
        · simpa using hc
        · have hn' : n < fuel := by omega
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (start + 1) h n hn'
      next hc => simp at h

theorem all_masks_checked (m : ℕ) (hm : m < 33554432) :
    checkMask m = true := by
  have s0 := shard0; have s1 := shard1; have s2 := shard2; have s3 := shard3
  have s4 := shard4; have s5 := shard5; have s6 := shard6; have s7 := shard7
  unfold fastCertificate at s0 s1 s2 s3 s4 s5 s6 s7
  have hi : checkMaskImpl m = true := by
    by_cases h0 : m < 4194304
    · simpa only [Nat.zero_add] using checkLoop_spec 0 4194304 s0 m h0
    by_cases h1 : m < 8388608
    · have h := checkLoop_spec 4194304 4194304 s1 (m - 4194304) (by omega)
      rw [show 4194304 + (m - 4194304) = m by omega] at h
      exact h
    by_cases h2 : m < 12582912
    · have h := checkLoop_spec 8388608 4194304 s2 (m - 8388608) (by omega)
      rw [show 8388608 + (m - 8388608) = m by omega] at h
      exact h
    by_cases h3 : m < 16777216
    · have h := checkLoop_spec 12582912 4194304 s3 (m - 12582912) (by omega)
      rw [show 12582912 + (m - 12582912) = m by omega] at h
      exact h
    by_cases h4 : m < 20971520
    · have h := checkLoop_spec 16777216 4194304 s4 (m - 16777216) (by omega)
      rw [show 16777216 + (m - 16777216) = m by omega] at h
      exact h
    by_cases h5 : m < 25165824
    · have h := checkLoop_spec 20971520 4194304 s5 (m - 20971520) (by omega)
      rw [show 20971520 + (m - 20971520) = m by omega] at h
      exact h
    by_cases h6 : m < 29360128
    · have h := checkLoop_spec 25165824 4194304 s6 (m - 25165824) (by omega)
      rw [show 25165824 + (m - 25165824) = m by omega] at h
      exact h
    have h := checkLoop_spec 29360128 4194304 s7 (m - 29360128) (by omega)
    rw [show 29360128 + (m - 29360128) = m by omega] at h
    exact h
  rwa [checkMaskImpl_eq] at hi

end StochToDet1948
