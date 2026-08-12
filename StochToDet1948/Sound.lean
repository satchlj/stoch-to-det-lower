import StochToDet1948.Coverage
import Mathlib.Algebra.Order.Floor.Div

namespace StochToDet1948

open Finset
open scoped BigOperators

@[simp] theorem cast_logLoNearRat (x : ℚ) :
    ((logLoNearRat x : ℚ) : ℝ) = logLoNear (x : ℝ) := by
  simp [logLoNearRat, logLoNear, logSeriesRat, logSeries]

@[simp] theorem cast_logHiNearRat (x : ℚ) :
    ((logHiNearRat x : ℚ) : ℝ) = logHiNear (x : ℝ) := by
  simp [logHiNearRat, logHiNear, logSeriesRat, logSeries]

theorem cast_bucketRat (x : ℚ) : bucketRat x = bucket (x : ℝ) := by
  have h2 : (((1 : ℚ) / 2 : ℚ) : ℝ) = (1 : ℝ) / 2 := by norm_num
  have h4 : (((1 : ℚ) / 4 : ℚ) : ℝ) = (1 : ℝ) / 4 := by norm_num
  have h8 : (((1 : ℚ) / 8 : ℚ) : ℝ) = (1 : ℝ) / 8 := by norm_num
  have h16 : (((1 : ℚ) / 16 : ℚ) : ℝ) = (1 : ℝ) / 16 := by norm_num
  have h32 : (((1 : ℚ) / 32 : ℚ) : ℝ) = (1 : ℝ) / 32 := by norm_num
  have h64 : (((1 : ℚ) / 64 : ℚ) : ℝ) = (1 : ℝ) / 64 := by norm_num
  have h128 : (((1 : ℚ) / 128 : ℚ) : ℝ) = (1 : ℝ) / 128 := by norm_num
  have h256 : (((1 : ℚ) / 256 : ℚ) : ℝ) = (1 : ℝ) / 256 := by norm_num
  have h512 : (((1 : ℚ) / 512 : ℚ) : ℝ) = (1 : ℝ) / 512 := by norm_num
  have h1024 : (((1 : ℚ) / 1024 : ℚ) : ℝ) = (1 : ℝ) / 1024 := by norm_num
  have h2048 : (((1 : ℚ) / 2048 : ℚ) : ℝ) = (1 : ℝ) / 2048 := by norm_num
  have h4096 : (((1 : ℚ) / 4096 : ℚ) : ℝ) = (1 : ℝ) / 4096 := by norm_num
  have h8192 : (((1 : ℚ) / 8192 : ℚ) : ℝ) = (1 : ℝ) / 8192 := by norm_num
  have h16384 : (((1 : ℚ) / 16384 : ℚ) : ℝ) = (1 : ℝ) / 16384 := by norm_num
  have h32768 : (((1 : ℚ) / 32768 : ℚ) : ℝ) = (1 : ℝ) / 32768 := by norm_num
  unfold bucketRat bucket
  simp only [← h2, ← h4, ← h8, ← h16, ← h32, ← h64, ← h128, ← h256,
    ← h512, ← h1024, ← h2048, ← h4096, ← h8192, ← h16384, ← h32768, Rat.cast_le]

@[simp] theorem cast_negMulLogLoRat (x : ℚ) :
    ((negMulLogLoRat x : ℚ) : ℝ) = negMulLogAutoLo (x : ℝ) := by
  by_cases hx : x = 0
  · simp [hx, negMulLogLoRat, negMulLogAutoLo]
  · have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx
    simp [negMulLogLoRat, negMulLogAutoLo, negMulLogLo, hx, hxR,
      cast_bucketRat, cast_logLoNearRat, cast_logHiNearRat]

@[simp] theorem cast_negMulLogHiRat (x : ℚ) :
    ((negMulLogHiRat x : ℚ) : ℝ) = negMulLogAutoHi (x : ℝ) := by
  by_cases hx : x = 0
  · simp [hx, negMulLogHiRat, negMulLogAutoHi]
  · have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx
    simp [negMulLogHiRat, negMulLogAutoHi, negMulLogHi, hx, hxR,
      cast_bucketRat, cast_logLoNearRat, cast_logHiNearRat]

theorem floorNat_le (q : ℚ) (hq : 0 ≤ q) : (floorNat q : ℚ) ≤ q := by
  change (⌊q⌋₊ : ℚ) ≤ q
  exact Nat.floor_le hq

theorem le_ceilNat (q : ℚ) : q ≤ (ceilNat q : ℚ) := by
  change q ≤ (⌈q⌉₊ : ℚ)
  exact Nat.le_ceil q

theorem entropyLoN_sound (n : ℕ) (hn0 : n = 0 ∨ 1048576 ≤ n) (hn1 : n ≤ probDen) :
    (entropyLoN n : ℝ) / fpScale ≤ Real.negMulLog ((n : ℝ) / probDen) := by
  let q : ℚ := negMulLogLoRat (n / probDen) * fpScale
  by_cases hq : 0 ≤ q
  · have hf := floorNat_le q hq
    have hlo := (negMulLog_auto_bounds (x := (n : ℝ) / probDen) (by
      rcases hn0 with rfl | hn0
      · exact Or.inl (by norm_num)
      · apply Or.inr
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 65536)
          (by norm_num [probDen] : (0 : ℝ) < probDen)]
        have hh := Nat.mul_le_mul_right 65536 hn0
        norm_num [probDen] at hh ⊢
        exact_mod_cast hh) (by
        rw [div_le_one (by norm_num [probDen] : (0 : ℝ) < probDen)]
        exact_mod_cast hn1)).1
    change (floorNat q : ℝ) / fpScale ≤ _
    have hcast : ((q : ℚ) : ℝ) = negMulLogAutoLo ((n : ℝ) / probDen) * fpScale := by
      simp [q, probDen]
    have hfR : (floorNat q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hf
    calc
      (floorNat q : ℝ) / fpScale ≤ (q : ℝ) / fpScale :=
        div_le_div_of_nonneg_right hfR (by norm_num [fpScale])
      _ = negMulLogAutoLo ((n : ℝ) / probDen) := by rw [hcast]; norm_num [fpScale]
      _ ≤ Real.negMulLog ((n : ℝ) / probDen) := hlo
      
  · have hfloor : floorNat q = 0 := by
      change ⌊q⌋₊ = 0
      exact FloorSemiring.floor_of_neg (lt_of_not_ge hq)
    change (floorNat q : ℝ) / fpScale ≤ _
    rw [hfloor]
    simp only [Nat.cast_zero, zero_div]
    apply Real.negMulLog_nonneg
    · positivity
    · rw [div_le_one (by norm_num [probDen] : (0 : ℝ) < probDen)]
      exact_mod_cast hn1

theorem priceHiN_sound (i j : Fin 5) :
    witnessPrice (i, j) ≤ (priceHiN i j : ℝ) / fpScale := by
  have hp : 0 ≤ (priceRat (i, j) : ℝ) := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> norm_num [priceRat, priceNum]
  have hlog := (log_near_bounds (x := (2 : ℝ)) (by norm_num) (by norm_num)).2
  have hmul := mul_le_mul_of_nonneg_left hlog hp
  have hc := le_ceilNat (priceRat (i, j) * logHiNearRat 2 * fpScale)
  have hcR : (priceRat (i, j) : ℝ) * logHiNear 2 * fpScale ≤ (priceHiN i j : ℝ) := by
    have hc' : (((priceRat (i, j) * logHiNearRat 2 * fpScale : ℚ)) : ℝ) ≤
        (ceilNat (priceRat (i, j) * logHiNearRat 2 * fpScale) : ℝ) := by
      exact_mod_cast hc
    simpa [priceHiN] using hc'
  unfold witnessPrice
  calc
    (priceNum i j : ℝ) / 4503599627370496 * Real.log 2 =
        (priceRat (i, j) : ℝ) * Real.log 2 := by simp [priceRat]
    _ ≤ (priceRat (i, j) : ℝ) * logHiNear 2 := hmul
    _ ≤ (priceHiN i j : ℝ) / fpScale := by
      apply (le_div_iff₀ (by norm_num [fpScale] : (0 : ℝ) < fpScale)).2
      simpa [mul_assoc] using hcR

private theorem negMulLog_le_cross {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.negMulLog a ≤ -a * Real.log b - a + b := by
  by_cases ha0 : a = 0
  · simp [ha0, hb.le]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog ha
    have hlog_eq : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div hb.ne' ha0, Real.log_div ha0 hb.ne']
      ring
    have hKL : a - b ≤ a * Real.log (a / b) := by
      calc
        a - b = -(b - a) := by ring
        _ = -(a * (b / a - 1)) := by field_simp
        _ ≤ -(a * Real.log (b / a)) := neg_le_neg hmul
        _ = a * Real.log (a / b) := by rw [hlog_eq]; ring
    rw [Real.log_div ha0 hb.ne'] at hKL
    rw [Real.negMulLog]
    ring_nf at hKL ⊢
    linarith

theorem negLogHiN_sound (k : ℕ) (hk : k < 16384) :
    -Real.log (((2 * k + 1 : ℕ) : ℝ) / 32768) ≤ (negLogHiN k : ℝ) / fpScale := by
  let bq : ℚ := (2 * k + 1) / 32768
  let br : ℝ := ((2 * k + 1 : ℕ) : ℝ) / 32768
  have hb : 0 < br := by positivity
  have hb1 : br ≤ 1 := by
    dsimp [br]
    rw [div_le_one (by norm_num : (0 : ℝ) < 32768)]
    exact_mod_cast (by omega : 2 * k + 1 ≤ 32768)
  have hb0 : (1 : ℝ) / 65536 ≤ br := by
    dsimp [br]
    have hk0 : (0 : ℝ) ≤ k := by positivity
    norm_num [div_eq_mul_inv] at ⊢
    nlinarith
  have hhi := (negMulLog_auto_bounds (x := br) (Or.inr hb0) hb1).2
  have hbcast : (bq : ℝ) = br := by simp [bq, br]
  have hbq0 : bq ≠ 0 := by
    intro h
    have : br = 0 := by simpa [hbcast] using congrArg (fun q : ℚ => (q : ℝ)) h
    linarith
  have hform : negMulLogHiRat bq = bq *
      (bucketRat bq * logHiNearRat 2 - logLoNearRat (2 ^ bucketRat bq * bq)) := by
    simp [negMulLogHiRat, hbq0]
    ring
  have happrox : -Real.log br ≤
      ((bucketRat bq * logHiNearRat 2 - logLoNearRat (2 ^ bucketRat bq * bq) : ℚ) : ℝ) := by
    have hcastHi : ((negMulLogHiRat bq : ℚ) : ℝ) = negMulLogAutoHi br := by
      rw [cast_negMulLogHiRat, hbcast]
    rw [← hcastHi, hform, Rat.cast_mul, hbcast] at hhi
    rw [Real.negMulLog, show -br * Real.log br = br * (-Real.log br) by ring] at hhi
    apply (mul_le_mul_iff_left₀ hb).mp
    simpa [mul_comm] using hhi
  have hc := le_ceilNat ((bucketRat bq * logHiNearRat 2 -
    logLoNearRat (2 ^ bucketRat bq * bq)) * fpScale)
  have hcR : ((bucketRat bq * logHiNearRat 2 -
      logLoNearRat (2 ^ bucketRat bq * bq) : ℚ) : ℝ) * fpScale ≤
      (negLogHiN k : ℝ) := by
    have hc' : ((((bucketRat bq * logHiNearRat 2 -
        logLoNearRat (2 ^ bucketRat bq * bq)) * fpScale : ℚ)) : ℝ) ≤
        (ceilNat ((bucketRat bq * logHiNearRat 2 -
          logLoNearRat (2 ^ bucketRat bq * bq)) * fpScale) : ℝ) := by
      exact_mod_cast hc
    simpa [negLogHiN, bq] using hc'
  refine happrox.trans ?_
  apply (le_div_iff₀ (by norm_num [fpScale] : (0 : ℝ) < fpScale)).2
  simpa [negLogHiN, bq, mul_assoc] using hcR

private theorem fp_mul_ceil (n L : ℕ) :
    (n : ℝ) / 68719476736 * ((L : ℝ) / 4194304) ≤
      (((n * L + 68719476736 - 1) / 68719476736 : ℕ) : ℝ) / 4194304 := by
  let C := (n * L + 68719476736 - 1) / 68719476736
  have hN : n * L ≤ C * 68719476736 := by
    have h := le_smul_ceilDiv (α := ℕ) (b := n * L) (a := 68719476736)
      (by decide : 0 < (68719476736 : ℕ))
    rw [nsmul_eq_mul, Nat.ceilDiv_eq_add_pred_div] at h
    exact h.trans_eq (Nat.mul_comm _ _)
  have hR : (n : ℝ) * L / 68719476736 ≤ C := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 68719476736)).2
    exact_mod_cast hN
  change (n : ℝ) / 68719476736 * ((L : ℝ) / 4194304) ≤ (C : ℝ) / 4194304
  calc
    (n : ℝ) / 68719476736 * ((L : ℝ) / 4194304) =
        ((n : ℝ) * L / 68719476736) / 4194304 := by ring
    _ ≤ (C : ℝ) / 4194304 := div_le_div_of_nonneg_right hR (by norm_num)

private theorem fp_floor (n : ℕ) :
    (((n >>> 14) : ℕ) : ℝ) / 4194304 ≤ (n : ℝ) / 68719476736 := by
  have h : (n / 16384) * 16384 ≤ n := Nat.div_mul_le_self _ _
  rw [Nat.shiftRight_eq_div_pow]
  norm_num only [Nat.reducePow]
  have hR : ((n / 16384 : ℕ) : ℝ) * 16384 ≤ n := by exact_mod_cast h
  have hd := div_le_div_of_nonneg_right hR (by norm_num : (0 : ℝ) ≤ 68719476736)
  calc
    ((n / 16384 : ℕ) : ℝ) / 4194304 =
        (((n / 16384 : ℕ) : ℝ) * 16384) / 68719476736 := by ring
    _ ≤ (n : ℝ) / 68719476736 := hd

private theorem fp_midpoint (k : ℕ) :
    ((((2 * k + 1) * 128 : ℕ) : ℝ) / 4194304) =
      ((2 * k + 1 : ℕ) : ℝ) / 32768 := by
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem totalUpperCore_sound (n k L : ℕ) (hn : n ≤ probDen) (hk : k < 16384)
    (hlog : -Real.log (((2 * k + 1 : ℕ) : ℝ) / 32768) ≤ (L : ℝ) / fpScale) :
    Real.negMulLog ((n : ℝ) / probDen) ≤
      ((((n * L + probDen - 1) / probDen + (2 * k + 1) * 128 - (n >>> 14) : ℕ) : ℝ) /
        fpScale) := by
  let C := (n * L + probDen - 1) / probDen
  let B := (2 * k + 1) * 128
  let X := n >>> 14
  let x : ℝ := (n : ℝ) / probDen
  let b : ℝ := ((2 * k + 1 : ℕ) : ℝ) / 32768
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one (by norm_num [probDen] : (0 : ℝ) < probDen)]
    exact_mod_cast hn
  have hb : 0 < b := by positivity
  have htangent := negMulLog_le_cross hx0 hb
  have hnonneg := Real.negMulLog_nonneg hx0 hx1
  have hprod : x * ((L : ℝ) / fpScale) ≤ (C : ℝ) / fpScale := by
    simpa [x, C, probDen, fpScale] using fp_mul_ceil n L
  have hfloor : (X : ℝ) / fpScale ≤ x := by
    simpa [X, x, probDen, fpScale] using fp_floor n
  have hbscale : (B : ℝ) / fpScale = b := by
    simpa [B, b, fpScale] using fp_midpoint k
  have htangent0 : 0 ≤ x * (-Real.log b) - x + b := by
    have ht : Real.negMulLog x ≤ x * (-Real.log b) - x + b := by
      convert htangent using 1 <;> ring
    linarith
  have hbaseR : (X : ℝ) ≤ (C + B : ℕ) := by
    apply (div_le_div_iff_of_pos_right (by norm_num [fpScale] : (0 : ℝ) < fpScale)).mp
    calc
      (X : ℝ) / fpScale ≤ x := hfloor
      _ ≤ x * (-Real.log b) + b := by
        linarith
      _ ≤ x * ((L : ℝ) / fpScale) + b := by
        have := mul_le_mul_of_nonneg_left hlog hx0
        linarith
      _ ≤ (C : ℝ) / fpScale + b := by linarith
      _ = ((C + B : ℕ) : ℝ) / fpScale := by
        rw [Nat.cast_add, add_div, hbscale]
  have hbase : X ≤ C + B := by exact_mod_cast hbaseR
  have hfinal : Real.negMulLog x ≤ ((C + B - X : ℕ) : ℝ) / fpScale := by
    calc
      Real.negMulLog x ≤ x * (-Real.log b) - x + b := by simpa [sub_eq_add_neg] using htangent
      _ ≤ x * ((L : ℝ) / fpScale) - (X : ℝ) / fpScale + b := by
        have := mul_le_mul_of_nonneg_left hlog hx0
        linarith
      _ ≤ (C : ℝ) / fpScale - (X : ℝ) / fpScale + b := by linarith
      _ = ((C + B - X : ℕ) : ℝ) / fpScale := by
        rw [Nat.cast_sub hbase, Nat.cast_add, sub_div, add_div, hbscale]
        ring
  change Real.negMulLog x ≤ ((C + B - X : ℕ) : ℝ) / fpScale
  exact hfinal

theorem totalUpperN_sound (n : ℕ) (hn : n ≤ probDen) :
    Real.negMulLog ((n : ℝ) / probDen) ≤ (totalUpperN n : ℝ) / fpScale := by
  by_cases hn0 : n = 0
  · simp [hn0, totalUpperN]
  let k := min (n >>> 22) 16383
  have hk : k < 16384 := by simp [k]
  have hlog : -Real.log (((2 * k + 1 : ℕ) : ℝ) / 32768) ≤
      (negLogHiN k : ℝ) / fpScale := negLogHiN_sound k hk
  have h := totalUpperCore_sound n k (negLogHiN k) hn hk hlog
  unfold totalUpperN
  rw [if_neg hn0]
  exact h

end StochToDet1948
