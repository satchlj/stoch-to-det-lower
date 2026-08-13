import StochToDet1960.NumericCertificate
import stoch_to_det.Main

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open Finset
open scoped BigOperators
open stoch_to_det
open StochToDet1948

theorem witnessP_range (w : Cell) :
    (1 : ℝ) / 65536 ≤ witnessP w ∧ witnessP w ≤ 1 := by
  rcases w with ⟨i, j⟩
  constructor
  · unfold witnessP
    calc
      (1 : ℝ) / 65536 = (4294967296 : ℝ) / 281474976710656 := by norm_num
      _ ≤ (pNum i j : ℝ) / 281474976710656 := by
        apply div_le_div_of_nonneg_right
        · exact_mod_cast pNum_min i j
        · norm_num
  · have h := (pNum_range i j).2
    unfold witnessP
    rw [div_le_one (by norm_num : (0 : ℝ) < 281474976710656)]
    exact_mod_cast h

theorem witnessPX_range (i : Fin 12) :
    (1 : ℝ) / 65536 ≤ mX witnessP i ∧ mX witnessP i ≤ 1 := by
  have hpmf : IsPMF (mX witnessP) := isPMF_push witnessP_isPMF
  constructor
  · exact (witnessP_range (i, 0)).1.trans (by
      unfold mX push
      exact Finset.single_le_sum (fun w _ => witnessP_isPMF.nonneg w) (by simp))
  · have hle : mX witnessP i ≤ mass (mX witnessP) := by
      unfold mass
      exact Finset.single_le_sum (fun j _ => hpmf.nonneg j) (Finset.mem_univ _)
    simpa [hpmf.total] using hle

theorem witnessPY_range (j : Fin 12) :
    (1 : ℝ) / 65536 ≤ mY witnessP j ∧ mY witnessP j ≤ 1 := by
  have hpmf : IsPMF (mY witnessP) := isPMF_push witnessP_isPMF
  constructor
  · exact (witnessP_range (0, j)).1.trans (by
      unfold mY push
      exact Finset.single_le_sum (fun w _ => witnessP_isPMF.nonneg w) (by simp))
  · have hle : mY witnessP j ≤ mass (mY witnessP) := by
      unfold mass
      exact Finset.single_le_sum (fun i _ => hpmf.nonneg i) (Finset.mem_univ _)
    simpa [hpmf.total] using hle

theorem hardLower_le_logT (hdual : DualValid witnessP witnessPrice) :
    hardLowerNat ≤ Real.log 2 * T witnessP := by
  have hd := T_lower_of_dual witnessP witnessP_isPMF witnessPrice hdual
  have hd' := (div_le_iff₀ (Real.log_pos one_lt_two)).mp hd
  have hP := (nH_bounds witnessP (fun w => Or.inr (witnessP_range w).1)
    (fun w => (witnessP_range w).2)).2
  have hX := (nH_bounds (mX witnessP) (fun i => Or.inr (witnessPX_range i).1)
    (fun i => (witnessPX_range i).2)).2
  have hY := (nH_bounds (mY witnessP) (fun j => Or.inr (witnessPY_range j).1)
    (fun j => (witnessPY_range j).2)).2
  change nH witnessP ≤ nHHi witnessP at hP
  change nH (mX witnessP) ≤ nHHi (mX witnessP) at hX
  change nH (mY witnessP) ≤ nHHi (mY witnessP) at hY
  have hp : (0 : ℝ) ≤ ∑ w : Cell, (priceRat w : ℝ) := by
    exact Finset.sum_nonneg fun w _ => by
      rw [Rat.cast_nonneg]
      unfold priceRat
      positivity
  have hlog := (log_near_bounds (x := (2 : ℝ)) (by norm_num) (by norm_num)).1
  have hprice := mul_le_mul_of_nonneg_left hlog hp
  have hsum : (∑ w : Cell, witnessPrice w) =
      (∑ w : Cell, (priceRat w : ℝ)) * Real.log 2 := by
    calc
      _ = ∑ w : Cell, (priceRat w : ℝ) * Real.log 2 := by
        apply Finset.sum_congr rfl
        intro w _
        simp [witnessPrice, priceRat]
      _ = _ := by rw [Finset.sum_mul]
  unfold hardLowerNat
  rw [hsum] at hd'
  rw [mul_comm (T witnessP) (Real.log 2)] at hd'
  have hcastSum : (((∑ w : Cell, priceRat w : ℚ)) : ℝ) =
      ∑ w : Cell, (priceRat w : ℝ) := by
    push_cast
    rfl
  rw [hcastSum]
  calc
    (∑ w : Cell, (priceRat w : ℝ)) * logLoNear 2 - nHHi witnessP -
        nHHi (mX witnessP) - nHHi (mY witnessP) ≤
      (∑ w : Cell, (priceRat w : ℝ)) * Real.log 2 - nH witnessP -
        nH (mX witnessP) - nH (mY witnessP) := by linarith
    _ ≤ Real.log 2 * T witnessP := by simpa using hd'

theorem tau_pos_of_dual (hdual : DualValid witnessP witnessPrice) :
    0 < tau witnessP := by
  have hprod : 0 < Real.log 2 * T witnessP :=
    hardLowerNat_pos.trans_le (hardLower_le_logT hdual)
  have hT : 0 < T witnessP := by
    rcases (mul_pos_iff.mp hprod) with h | h
    · exact h.2
    · exact False.elim (not_lt_of_ge (Real.log_pos one_lt_two).le h.1)
  have hne : tau witnessP ≠ 0 := by
    intro h
    rw [T_eq_zero_of_tau_eq_zero witnessP_isPMF h] at hT
    exact lt_irrefl 0 hT
  exact lt_of_le_of_ne (tau_nonneg witnessP) (Ne.symm hne)

theorem lower_bound_196_of_dual (hdual : DualValid witnessP witnessPrice) :
    (196 / 100 : ℝ) ≤ T witnessP / tau witnessP := by
  let r : ℝ := 196 / 100
  have htau : Real.log 2 * tau witnessP ≤ softUpperNat :=
    (mul_le_mul_of_nonneg_left (tau_le_score softWitness)
      (Real.log_pos one_lt_two).le).trans soft_score_upper
  have hr : 0 ≤ r := by norm_num [r]
  have hmul := mul_le_mul_of_nonneg_left htau hr
  apply (le_div_iff₀ (tau_pos_of_dual hdual)).2
  apply (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp
  calc
    (r * tau witnessP) * Real.log 2 = r * (Real.log 2 * tau witnessP) := by ring
    _ ≤ r * softUpperNat := hmul
    _ ≤ hardLowerNat := by simpa [r] using numerical_gap.le
    _ ≤ T witnessP * Real.log 2 := by
      simpa [mul_comm] using hardLower_le_logT hdual

theorem lower_bound_1960073_of_dual (hdual : DualValid witnessP witnessPrice) :
    (1960073 / 1000000 : ℝ) ≤ T witnessP / tau witnessP := by
  let r : ℝ := 1960073 / 1000000
  have htau : Real.log 2 * tau witnessP ≤ softUpperNat :=
    (mul_le_mul_of_nonneg_left (tau_le_score softWitness)
      (Real.log_pos one_lt_two).le).trans soft_score_upper
  have hr : 0 ≤ r := by norm_num [r]
  have hmul := mul_le_mul_of_nonneg_left htau hr
  apply (le_div_iff₀ (tau_pos_of_dual hdual)).2
  apply (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp
  calc
    (r * tau witnessP) * Real.log 2 = r * (Real.log 2 * tau witnessP) := by ring
    _ ≤ r * softUpperNat := hmul
    _ ≤ hardLowerNat := by simpa [r] using numerical_gap_1960073.le
    _ ≤ T witnessP * Real.log 2 := by
      simpa [mul_comm] using hardLower_le_logT hdual

theorem lower_bound_1960073002187_of_dual (hdual : DualValid witnessP witnessPrice) :
    (1960073002187 / 1000000000000 : ℝ) ≤ T witnessP / tau witnessP := by
  let r : ℝ := 1960073002187 / 1000000000000
  have htau : Real.log 2 * tau witnessP ≤ softUpperNat :=
    (mul_le_mul_of_nonneg_left (tau_le_score softWitness)
      (Real.log_pos one_lt_two).le).trans soft_score_upper
  have hr : 0 ≤ r := by norm_num [r]
  have hmul := mul_le_mul_of_nonneg_left htau hr
  apply (le_div_iff₀ (tau_pos_of_dual hdual)).2
  apply (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp
  calc
    (r * tau witnessP) * Real.log 2 = r * (Real.log 2 * tau witnessP) := by ring
    _ ≤ r * softUpperNat := hmul
    _ ≤ hardLowerNat := by simpa [r] using numerical_gap_1960073002187.le
    _ ≤ T witnessP * Real.log 2 := by
      simpa [mul_comm] using hardLower_le_logT hdual

end StochToDet1960
