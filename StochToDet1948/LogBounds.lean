import StochToDet1948.Data
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace StochToDet1948

open Finset

noncomputable def logSeries (y : ℝ) : ℝ :=
  2 * ∑ i ∈ Finset.range 16, y ^ (2 * i + 1) / (2 * (i : ℝ) + 1)

noncomputable def logLoNear (x : ℝ) : ℝ := logSeries ((x - 1) / (x + 1))
noncomputable def logHiNear (x : ℝ) : ℝ :=
  let y := (x - 1) / (x + 1)
  logSeries y + 2 * (y ^ 33 / (1 - y ^ 2))

theorem log_near_bounds {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    logLoNear x ≤ Real.log x ∧ Real.log x ≤ logHiNear x := by
  let y := (x - 1) / (x + 1)
  have hden : 0 < x + 1 := by linarith
  have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx1) hden.le
  have hy1 : y < 1 := (div_lt_one hden).2 (by linarith)
  have hid : (1 + y) / (1 - y) = x := by
    dsimp [y]
    field_simp
    ring
  constructor
  · have h := Real.sum_range_le_log_div hy0 hy1 16
    rw [hid] at h
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
    simpa [logLoNear, logSeries, y] using h'
  · have h := Real.log_div_le_sum_range_add hy0 hy1 16
    rw [hid] at h
    norm_num at h
    dsimp [y] at h
    dsimp [logHiNear, logSeries, y]
    let A := ∑ i ∈ Finset.range 16,
      ((x - 1) / (x + 1)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)
    let B := ((x - 1) / (x + 1)) ^ 33 / (1 - ((x - 1) / (x + 1)) ^ 2)
    change 1 / 2 * Real.log x ≤ A + B at h
    change Real.log x ≤ 2 * A + 2 * B
    linarith

noncomputable def negMulLogLo (k : ℕ) (x : ℝ) : ℝ :=
  -x * (logHiNear ((2 : ℝ) ^ k * x) - k * logLoNear 2)

noncomputable def negMulLogHi (k : ℕ) (x : ℝ) : ℝ :=
  -x * (logLoNear ((2 : ℝ) ^ k * x) - k * logHiNear 2)

theorem negMulLog_bounds {k : ℕ} {x : ℝ} (hx : 0 < x)
    (hscale1 : 1 ≤ (2 : ℝ) ^ k * x) (hscale2 : (2 : ℝ) ^ k * x ≤ 2) :
    negMulLogLo k x ≤ Real.negMulLog x ∧ Real.negMulLog x ≤ negMulLogHi k x := by
  have htwo := log_near_bounds (x := (2 : ℝ)) (by norm_num) (by norm_num)
  have hr := log_near_bounds hscale1 hscale2
  have hpow : Real.log ((2 : ℝ) ^ k * x) = k * Real.log 2 + Real.log x := by
    rw [Real.log_mul (pow_ne_zero _ (by norm_num)) hx.ne', Real.log_pow]
  have hlo : logLoNear ((2 : ℝ) ^ k * x) - k * logHiNear 2 ≤ Real.log x := by
    have hk := mul_le_mul_of_nonneg_left htwo.2 (Nat.cast_nonneg k)
    rw [hpow] at hr
    linarith [hr.1]
  have hhi : Real.log x ≤ logHiNear ((2 : ℝ) ^ k * x) - k * logLoNear 2 := by
    have hk := mul_le_mul_of_nonneg_left htwo.1 (Nat.cast_nonneg k)
    rw [hpow] at hr
    linarith [hr.2]
  rw [Real.negMulLog]
  constructor
  · change -x * (logHiNear ((2 : ℝ) ^ k * x) - k * logLoNear 2) ≤ -x * Real.log x
    exact mul_le_mul_of_nonpos_left hhi (neg_nonpos.mpr hx.le)
  · change -x * Real.log x ≤ -x *
      (logLoNear ((2 : ℝ) ^ k * x) - k * logHiNear 2)
    exact mul_le_mul_of_nonpos_left hlo (neg_nonpos.mpr hx.le)

noncomputable def bucket (x : ℝ) : ℕ :=
  if 1 / 2 ≤ x then 1 else if 1 / 4 ≤ x then 2 else
  if 1 / 8 ≤ x then 3 else if 1 / 16 ≤ x then 4 else
  if 1 / 32 ≤ x then 5 else if 1 / 64 ≤ x then 6 else
  if 1 / 128 ≤ x then 7 else if 1 / 256 ≤ x then 8 else
  if 1 / 512 ≤ x then 9 else if 1 / 1024 ≤ x then 10 else
  if 1 / 2048 ≤ x then 11 else if 1 / 4096 ≤ x then 12 else
  if 1 / 8192 ≤ x then 13 else if 1 / 16384 ≤ x then 14 else
  if 1 / 32768 ≤ x then 15 else 16

set_option maxHeartbeats 1000000 in
private theorem bucket_scale {x : ℝ} (hx0 : 1 / 65536 ≤ x) (hx1 : x ≤ 1) :
    1 ≤ (2 : ℝ) ^ bucket x * x ∧ (2 : ℝ) ^ bucket x * x ≤ 2 := by
  by_cases h1 : 1 / 2 ≤ x
  · rw [show bucket x = 1 by unfold bucket; rw [if_pos h1]]; norm_num; constructor <;> nlinarith
  by_cases h2 : 1 / 4 ≤ x
  · rw [show bucket x = 2 by unfold bucket; rw [if_neg h1, if_pos h2]]; norm_num; constructor <;> nlinarith
  by_cases h3 : 1 / 8 ≤ x
  · rw [show bucket x = 3 by unfold bucket; rw [if_neg h1, if_neg h2, if_pos h3]]; norm_num; constructor <;> nlinarith
  by_cases h4 : 1 / 16 ≤ x
  · rw [show bucket x = 4 by unfold bucket; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]]; norm_num; constructor <;> nlinarith
  by_cases h5 : 1 / 32 ≤ x
  · rw [show bucket x = 5 by unfold bucket; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]]; norm_num; constructor <;> nlinarith
  by_cases h6 : 1 / 64 ≤ x
  · rw [show bucket x = 6 by unfold bucket; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]]; norm_num; constructor <;> nlinarith
  by_cases h7 : 1 / 128 ≤ x
  · rw [show bucket x = 7 by unfold bucket; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]]; norm_num; constructor <;> nlinarith
  by_cases h8 : 1 / 256 ≤ x
  · rw [show bucket x = 8 by unfold bucket; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_pos h8]]; norm_num; constructor <;> nlinarith
  by_cases h9 : 1 / 512 ≤ x
  · rw [show bucket x = 9 by unfold bucket; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_pos h9]]; norm_num; constructor <;> nlinarith
  by_cases h10 : 1 / 1024 ≤ x
  · rw [show bucket x = 10 by unfold bucket; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_pos h10]]
    norm_num; constructor <;> nlinarith
  by_cases h11 : 1 / 2048 ≤ x
  · rw [show bucket x = 11 by unfold bucket; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_pos h11]]
    norm_num; constructor <;> nlinarith
  by_cases h12 : 1 / 4096 ≤ x
  · rw [show bucket x = 12 by unfold bucket; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_pos h12]]
    norm_num; constructor <;> nlinarith
  by_cases h13 : 1 / 8192 ≤ x
  · rw [show bucket x = 13 by unfold bucket; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_pos h13]]
    norm_num; constructor <;> nlinarith
  by_cases h14 : 1 / 16384 ≤ x
  · rw [show bucket x = 14 by unfold bucket; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_pos h14]]
    norm_num; constructor <;> nlinarith
  by_cases h15 : 1 / 32768 ≤ x
  · rw [show bucket x = 15 by unfold bucket; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_pos h15]]
    norm_num; constructor <;> nlinarith
  rw [show bucket x = 16 by unfold bucket; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15]]
  norm_num; constructor <;> nlinarith

noncomputable def negMulLogAutoLo (x : ℝ) : ℝ :=
  if x = 0 then 0 else negMulLogLo (bucket x) x

noncomputable def negMulLogAutoHi (x : ℝ) : ℝ :=
  if x = 0 then 0 else negMulLogHi (bucket x) x

theorem negMulLog_auto_bounds {x : ℝ} (hx0 : x = 0 ∨ 1 / 65536 ≤ x) (hx1 : x ≤ 1) :
    negMulLogAutoLo x ≤ Real.negMulLog x ∧ Real.negMulLog x ≤ negMulLogAutoHi x := by
  rcases hx0 with rfl | hx0
  · simp [negMulLogAutoLo, negMulLogAutoHi]
  · have hx : 0 < x := lt_of_lt_of_le (by norm_num) hx0
    rcases bucket_scale hx0 hx1 with ⟨hlo, hhi⟩
    simpa [negMulLogAutoLo, negMulLogAutoHi, hx.ne'] using
      negMulLog_bounds hx hlo hhi

noncomputable def nHLo {α : Type*} [Fintype α] (m : α → ℝ) : ℝ :=
  ∑ a, negMulLogAutoLo (m a)

noncomputable def nHHi {α : Type*} [Fintype α] (m : α → ℝ) : ℝ :=
  ∑ a, negMulLogAutoHi (m a)

theorem nH_bounds {α : Type*} [Fintype α] (m : α → ℝ)
    (hm0 : ∀ a, m a = 0 ∨ 1 / 65536 ≤ m a) (hm1 : ∀ a, m a ≤ 1) :
    nHLo m ≤ nH m ∧ nH m ≤ nHHi m := by
  constructor
  · exact Finset.sum_le_sum fun a _ => (negMulLog_auto_bounds (hm0 a) (hm1 a)).1
  · exact Finset.sum_le_sum fun a _ => (negMulLog_auto_bounds (hm0 a) (hm1 a)).2

end StochToDet1948
