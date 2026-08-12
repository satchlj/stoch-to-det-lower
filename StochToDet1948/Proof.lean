import StochToDet1948.Sound
import Batteries.Data.Nat.Lemmas
import stoch_to_det.Main
namespace StochToDet1948

open stoch_to_det

def maskSet (m : ℕ) (w : Cell) : Bool := m.testBit (5 * w.1 + w.2)
def maskOf (a : Cell → Bool) : ℕ := Nat.ofBits fun q : Fin 25 =>
  a (⟨q / 5, by omega⟩, ⟨q % 5, Nat.mod_lt _ (by omega)⟩)

theorem maskOf_lt (a : Cell → Bool) : maskOf a < 33554432 := by
  simpa [maskOf] using Nat.ofBits_lt_two_pow (fun q : Fin 25 =>
    a (⟨q / 5, by omega⟩, ⟨q % 5, Nat.mod_lt _ (by omega)⟩))

theorem maskSet_maskOf (a : Cell → Bool) (w : Cell) : maskSet (maskOf a) w = a w := by
  rw [maskSet, maskOf, Nat.testBit_ofBits_lt]
  · congr 2 <;> apply Fin.ext <;> simp <;> omega
  · omega

theorem rowState_testBit (m : ℕ) (i j : Fin 5) :
    (rowState m i).testBit j = maskSet m (i,j) := by
  unfold rowState maskSet
  rw [Nat.testBit_and]
  have h : (31 : ℕ).testBit (j : ℕ) = true := by fin_cases j <;> decide
  rw [h, Bool.and_true]
  simp only [Nat.testBit, Nat.shiftRight_add]

theorem colState_testBit (m : ℕ) (i j : Fin 5) :
    (colState m j).testBit i = maskSet m (i,j) := by
  fin_cases i <;> simp only [colState, maskSet]
  all_goals simp only [Nat.testBit_bit_zero, Nat.testBit_bit_succ]
  all_goals congr 1 <;> omega

def totalNum (m : ℕ) : ℕ := ∑ i : Fin 5, rowNum i (rowState m i)
def selectedPriceN (m : ℕ) : ℕ := ∑ i : Fin 5, rowPriceN i (rowState m i)
def selectedRowsN (m : ℕ) : ℕ := ∑ i : Fin 5, entropyLoN (rowNum i (rowState m i))
def selectedColsN (m : ℕ) : ℕ := ∑ j : Fin 5, entropyLoN (colNum j (colState m j))

theorem coarse_integer (m : ℕ) (hm : m < 33554432) (ht : tightMask m = false) :
    selectedPriceN m + totalUpperN (totalNum m) ≤
      2 * (selectedRowsN m + selectedColsN m) := by
  have h := all_masks_checked m hm
  unfold checkMask at h
  rw [ht] at h
  have h' := of_decide_eq_true h
  simpa [selectedPriceN, totalNum, selectedRowsN, selectedColsN] using h'

theorem rowNum_range : ∀ (i : Fin 5) (s : Fin 32),
    (rowNum i s = 0 ∨ 1048576 ≤ rowNum i s) ∧ rowNum i s ≤ probDen := by native_decide
theorem colNum_range : ∀ (j : Fin 5) (s : Fin 32),
    (colNum j s = 0 ∨ 1048576 ≤ colNum j s) ∧ colNum j s ≤ probDen := by native_decide

theorem rowNum_eq (m : ℕ) (i : Fin 5) :
    rowNum i (rowState m i) = ∑ j : Fin 5, if maskSet m (i,j) then pNum i j else 0 := by
  simp only [rowNum, rowState_testBit]

theorem colNum_eq (m : ℕ) (j : Fin 5) :
    colNum j (colState m j) = ∑ i : Fin 5, if maskSet m (i,j) then pNum i j else 0 := by
  simp only [colNum, colState_testBit]

noncomputable def rowMass (m : ℕ) (i : Fin 5) : ℝ :=
  ∑ j : Fin 5, if maskSet m (i,j) then witnessP (i,j) else 0
noncomputable def colMass (m : ℕ) (j : Fin 5) : ℝ :=
  ∑ i : Fin 5, if maskSet m (i,j) then witnessP (i,j) else 0
noncomputable def totalMass (m : ℕ) : ℝ := ∑ i : Fin 5, rowMass m i
noncomputable def priceMass (m : ℕ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, if maskSet m (i,j) then witnessPrice (i,j) else 0

theorem rowMass_eq (m : ℕ) (i : Fin 5) :
    rowMass m i = (rowNum i (rowState m i) : ℝ) / probDen := by
  rw [rowNum_eq]
  simp only [rowMass, witnessP, Nat.cast_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [probDen]

theorem colMass_eq (m : ℕ) (j : Fin 5) :
    colMass m j = (colNum j (colState m j) : ℝ) / probDen := by
  rw [colNum_eq]
  simp only [colMass, witnessP, Nat.cast_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [probDen]

theorem totalMass_eq (m : ℕ) : totalMass m = (totalNum m : ℝ) / probDen := by
  simp [totalMass, totalNum, rowMass_eq, Finset.sum_div]

theorem totalNum_le (m : ℕ) : totalNum m ≤ probDen := by
  rw [totalNum]
  calc
    ∑ i : Fin 5, rowNum i (rowState m i) ≤ ∑ i : Fin 5, ∑ j : Fin 5, pNum i j := by
      gcongr with i
      rw [rowNum_eq]
      gcongr with j
      split <;> omega
    _ = probDen := by native_decide

theorem totalNum_range (m : ℕ) : totalNum m = 0 ∨ 1048576 ≤ totalNum m := by
  have h0 : rowNum 0 (rowState m 0) = 0 ∨ 1048576 ≤ rowNum 0 (rowState m 0) := by
    simpa using (rowNum_range (0 : Fin 5) ⟨rowState m 0, rowState_lt m 0⟩).1
  have h1 : rowNum 1 (rowState m 1) = 0 ∨ 1048576 ≤ rowNum 1 (rowState m 1) := by
    simpa using (rowNum_range (1 : Fin 5) ⟨rowState m 1, rowState_lt m 1⟩).1
  have h2 : rowNum 2 (rowState m 2) = 0 ∨ 1048576 ≤ rowNum 2 (rowState m 2) := by
    simpa using (rowNum_range (2 : Fin 5) ⟨rowState m 2, rowState_lt m 2⟩).1
  have h3 : rowNum 3 (rowState m 3) = 0 ∨ 1048576 ≤ rowNum 3 (rowState m 3) := by
    simpa using (rowNum_range (3 : Fin 5) ⟨rowState m 3, rowState_lt m 3⟩).1
  have h4 : rowNum 4 (rowState m 4) = 0 ∨ 1048576 ≤ rowNum 4 (rowState m 4) := by
    simpa using (rowNum_range (4 : Fin 5) ⟨rowState m 4, rowState_lt m 4⟩).1
  simp [totalNum, Fin.sum_univ_succ]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> omega

theorem num_real_range (n : ℕ) (hn0 : n = 0 ∨ 1048576 ≤ n) (hn1 : n ≤ probDen) :
    ((n : ℝ) / probDen = 0 ∨ (1 : ℝ) / 65536 ≤ (n : ℝ) / probDen) ∧
      (n : ℝ) / probDen ≤ 1 := by
  constructor
  · rcases hn0 with rfl | hn0
    · exact Or.inl (by norm_num)
    · apply Or.inr
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 65536)
        (by norm_num [probDen] : (0 : ℝ) < probDen)]
      have h := Nat.mul_le_mul_right 65536 hn0
      norm_num [probDen] at h ⊢
      exact_mod_cast h
  · rw [div_le_one (by norm_num [probDen] : (0 : ℝ) < probDen)]
    exact_mod_cast hn1

theorem cast_rowMassRat (m : ℕ) (i : Fin 5) :
    ((rowMassRat (maskSet m) i : ℚ) : ℝ) = rowMass m i := by
  unfold rowMassRat rowMass pRat witnessP
  simp
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

theorem cast_colMassRat (m : ℕ) (j : Fin 5) :
    ((colMassRat (maskSet m) j : ℚ) : ℝ) = colMass m j := by
  unfold colMassRat colMass pRat witnessP
  simp
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem cast_totalMassRat (m : ℕ) :
    ((totalMassRat (maskSet m) : ℚ) : ℝ) = totalMass m := by
  unfold totalMassRat totalMass rowMass pRat witnessP
  rw [Fintype.sum_prod_type]
  simp
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

theorem rowMass_range (m : ℕ) (i : Fin 5) :
    (rowMass m i = 0 ∨ (1 : ℝ) / 65536 ≤ rowMass m i) ∧ rowMass m i ≤ 1 := by
  rw [rowMass_eq]
  exact num_real_range _
    (rowNum_range i ⟨rowState m i, rowState_lt m i⟩).1
    (rowNum_range i ⟨rowState m i, rowState_lt m i⟩).2

theorem colMass_range (m : ℕ) (j : Fin 5) :
    (colMass m j = 0 ∨ (1 : ℝ) / 65536 ≤ colMass m j) ∧ colMass m j ≤ 1 := by
  rw [colMass_eq]
  exact num_real_range _
    (colNum_range j ⟨colState m j, colState_lt m j⟩).1
    (colNum_range j ⟨colState m j, colState_lt m j⟩).2

theorem totalMass_range (m : ℕ) :
    (totalMass m = 0 ∨ (1 : ℝ) / 65536 ≤ totalMass m) ∧ totalMass m ≤ 1 := by
  rw [totalMass_eq]
  exact num_real_range _ (totalNum_range m) (totalNum_le m)

noncomputable def realCut (m : ℕ) : ℝ :=
  2 * ∑ i : Fin 5, Real.negMulLog (rowMass m i) +
  2 * ∑ j : Fin 5, Real.negMulLog (colMass m j) -
  Real.negMulLog (totalMass m)

theorem cast_cutLower_le (m : ℕ) :
    ((cutLowerRat (maskSet m) : ℚ) : ℝ) ≤ realCut m := by
  have hr : (∑ i : Fin 5, negMulLogAutoLo (rowMass m i)) ≤
      ∑ i : Fin 5, Real.negMulLog (rowMass m i) := by
    apply Finset.sum_le_sum
    intro i _
    exact (negMulLog_auto_bounds (rowMass_range m i).1 (rowMass_range m i).2).1
  have hc : (∑ j : Fin 5, negMulLogAutoLo (colMass m j)) ≤
      ∑ j : Fin 5, Real.negMulLog (colMass m j) := by
    apply Finset.sum_le_sum
    intro j _
    exact (negMulLog_auto_bounds (colMass_range m j).1 (colMass_range m j).2).1
  have ht := (negMulLog_auto_bounds (totalMass_range m).1 (totalMass_range m).2).2
  unfold cutLowerRat realCut
  push_cast
  simp only [cast_negMulLogLoRat, cast_negMulLogHiRat,
    cast_rowMassRat, cast_colMassRat, cast_totalMassRat]
  linarith

theorem priceMass_le (m : ℕ) :
    priceMass m ≤ (selectedPriceN m : ℝ) / fpScale := by
  calc
    priceMass m ≤ ∑ i : Fin 5, ∑ j : Fin 5,
        if maskSet m (i,j) then (priceHiN i j : ℝ) / fpScale else 0 := by
      unfold priceMass
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : maskSet m (i,j) = true
      · simp only [h, if_true]; exact priceHiN_sound i j
      · simp [h]
    _ = (selectedPriceN m : ℝ) / fpScale := by
      rw [selectedPriceN, Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [rowPriceN, Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [rowState_testBit]
      split <;> simp

theorem rows_lower (m : ℕ) :
    (selectedRowsN m : ℝ) / fpScale ≤ ∑ i : Fin 5, Real.negMulLog (rowMass m i) := by
  rw [selectedRowsN, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [rowMass_eq]
  exact entropyLoN_sound _
    (rowNum_range i ⟨rowState m i, rowState_lt m i⟩).1
    (rowNum_range i ⟨rowState m i, rowState_lt m i⟩).2

theorem cols_lower (m : ℕ) :
    (selectedColsN m : ℝ) / fpScale ≤ ∑ j : Fin 5, Real.negMulLog (colMass m j) := by
  rw [selectedColsN, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  rw [colMass_eq]
  exact entropyLoN_sound _
    (colNum_range j ⟨colState m j, colState_lt m j⟩).1
    (colNum_range j ⟨colState m j, colState_lt m j⟩).2

theorem total_upper (m : ℕ) :
    Real.negMulLog (totalMass m) ≤ (totalUpperN (totalNum m) : ℝ) / fpScale := by
  rw [totalMass_eq]
  exact totalUpperN_sound _ (totalNum_le m)

theorem coarse_real (m : ℕ) (hm : m < 33554432) (ht : tightMask m = false) :
    priceMass m ≤ realCut m := by
  have hI := coarse_integer m hm ht
  have hIR : ((selectedPriceN m + totalUpperN (totalNum m) : ℕ) : ℝ) ≤
      ((2 * (selectedRowsN m + selectedColsN m) : ℕ) : ℝ) := by exact_mod_cast hI
  have hscaled := div_le_div_of_nonneg_right hIR (by positivity : (0 : ℝ) ≤ fpScale)
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hscaled
  have hp := priceMass_le m
  have ht' := total_upper m
  have hr := rows_lower m
  have hc := cols_lower m
  unfold realCut
  have hscaled' : (selectedPriceN m : ℝ) / fpScale +
      (totalUpperN (totalNum m) : ℝ) / fpScale ≤
      2 * ((selectedRowsN m : ℝ) / fpScale + (selectedColsN m : ℝ) / fpScale) := by
    calc
      (selectedPriceN m : ℝ) / fpScale + (totalUpperN (totalNum m) : ℝ) / fpScale =
          ((selectedPriceN m : ℝ) + totalUpperN (totalNum m)) / fpScale := by ring
      _ ≤ 2 * ((selectedRowsN m : ℝ) + selectedColsN m) / fpScale := hscaled
      _ = 2 * ((selectedRowsN m : ℝ) / fpScale +
          (selectedColsN m : ℝ) / fpScale) := by ring
  linarith

theorem tight_rational (m : ℕ) (ht : tightMask m = true) :
    priceMassRat (maskSet m) ≤ cutLowerRat (maskSet m) := by
  unfold tightMask at ht
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals native_decide

def ratPrice (m : ℕ) : ℚ :=
  ∑ i : Fin 5, ∑ j : Fin 5, if maskSet m (i,j) then priceRat (i,j) else 0

theorem priceRat_nonneg (w : Cell) : 0 ≤ priceRat w := by
  rcases w with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [priceRat, priceNum]

theorem ratPrice_nonneg (m : ℕ) : 0 ≤ ratPrice m := by
  unfold ratPrice
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split <;> simp [priceRat_nonneg]

theorem priceMass_eq_ratPrice (m : ℕ) :
    priceMass m = ((ratPrice m : ℚ) : ℝ) * Real.log 2 := by
  have hcast : ((ratPrice m : ℚ) : ℝ) =
      ∑ i : Fin 5, ∑ j : Fin 5,
        if maskSet m (i,j) then (priceRat (i,j) : ℝ) else 0 := by
    unfold ratPrice
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp
  rw [hcast]
  simp_rw [Finset.sum_mul]
  unfold priceMass
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [witnessPrice, priceRat]

theorem priceMass_le_cast_priceMassRat (m : ℕ) :
    priceMass m ≤ ((priceMassRat (maskSet m) : ℚ) : ℝ) := by
  have hlog := (log_near_bounds (x := (2 : ℝ)) (by norm_num) (by norm_num)).2
  have hp : (0 : ℝ) ≤ (ratPrice m : ℚ) := by exact_mod_cast ratPrice_nonneg m
  rw [priceMass_eq_ratPrice]
  have hcast : ((priceMassRat (maskSet m) : ℚ) : ℝ) =
      (ratPrice m : ℝ) * logHiNear 2 := by
    unfold priceMassRat ratPrice
    rw [show (∑ w : Cell, if maskSet m w then priceRat w else 0) =
        ∑ i : Fin 5, ∑ j : Fin 5, if maskSet m (i,j) then priceRat (i,j) else 0 by
      rw [Fintype.sum_prod_type]]
    simp
  rw [hcast]
  have h := mul_le_mul_of_nonneg_left hlog hp
  exact h

theorem tight_real (m : ℕ) (ht : tightMask m = true) : priceMass m ≤ realCut m := by
  calc
    priceMass m ≤ ((priceMassRat (maskSet m) : ℚ) : ℝ) := priceMass_le_cast_priceMassRat m
    _ ≤ ((cutLowerRat (maskSet m) : ℚ) : ℝ) := by exact_mod_cast tight_rational m ht
    _ ≤ realCut m := cast_cutLower_le m

theorem all_real (m : ℕ) (hm : m < 33554432) : priceMass m ≤ realCut m := by
  cases ht : tightMask m
  · exact coarse_real m hm ht
  · exact tight_real m ht

theorem cutCost_maskSet (m : ℕ) : cutCost witnessP (maskSet m) = realCut m := by
  unfold cutCost realCut nH rowMass colMass totalMass
  have hr : push Prod.fst (cut witnessP (maskSet m)) = fun i =>
      ∑ j : Fin 5, if maskSet m (i,j) then witnessP (i,j) else 0 := by
    funext i
    unfold push cut
    simp only [Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp
  have hc : push Prod.snd (cut witnessP (maskSet m)) = fun j =>
      ∑ i : Fin 5, if maskSet m (i,j) then witnessP (i,j) else 0 := by
    funext j
    unfold push cut
    simp only [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp
  have ht : mass (cut witnessP (maskSet m)) =
      ∑ i : Fin 5, ∑ j : Fin 5, if maskSet m (i,j) then witnessP (i,j) else 0 := by
    unfold mass cut
    rw [Fintype.sum_prod_type]
  rw [hr, hc, ht]
  simp [rowMass]

theorem priceMass_maskSet (m : ℕ) :
    (∑ w : Cell, if maskSet m w then witnessPrice w else 0) = priceMass m := by
  unfold priceMass
  rw [Fintype.sum_prod_type]

theorem witnessPrice_valid : DualValid witnessP witnessPrice := by
  intro a
  let m := maskOf a
  have h := all_real m (maskOf_lt a)
  rw [← cutCost_maskSet, ← priceMass_maskSet] at h
  have heq : maskSet m = a := by funext w; exact maskSet_maskOf a w
  simpa only [heq] using h

noncomputable def hardLowerNat : ℝ :=
  (∑ w : Cell, priceRat w) * logLoNear 2 - nHHi witnessP -
    nHHi (mX witnessP) - nHHi (mY witnessP)

theorem witnessP_range (w : Cell) :
    (1 : ℝ) / 65536 ≤ witnessP w ∧ witnessP w ≤ 1 := by
  rcases w with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [witnessP, pNum]

theorem witnessPX_range (i : Fin 5) :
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

theorem witnessPY_range (j : Fin 5) :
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

theorem hardLower_le_logT : hardLowerNat ≤ Real.log 2 * T witnessP := by
  have hd := T_lower_of_dual witnessP witnessP_isPMF witnessPrice witnessPrice_valid
  have hd' := (div_le_iff₀ (Real.log_pos one_lt_two)).mp hd
  have hP := (nH_bounds witnessP (fun w => Or.inr (witnessP_range w).1)
    (fun w => (witnessP_range w).2)).2
  have hX := (nH_bounds (mX witnessP) (fun i => Or.inr (witnessPX_range i).1)
    (fun i => (witnessPX_range i).2)).2
  have hY := (nH_bounds (mY witnessP) (fun j => Or.inr (witnessPY_range j).1)
    (fun j => (witnessPY_range j).2)).2
  have hp : (0 : ℝ) ≤ ∑ w : Cell, priceRat w := by
    exact_mod_cast Finset.sum_nonneg fun w _ => priceRat_nonneg w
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
  calc
    ((∑ w : Cell, priceRat w : ℚ) : ℝ) * logLoNear 2 - nHHi witnessP -
        nHHi (mX witnessP) - nHHi (mY witnessP) ≤
      ((∑ w : Cell, priceRat w : ℚ) : ℝ) * Real.log 2 - nH witnessP -
        nH (mX witnessP) - nH (mY witnessP) := by linarith
    _ ≤ Real.log 2 * T witnessP := by simpa using hd'

def kRat (w : Cell) : ℚ := kNum w.1 w.2 / 1099511627776
def qRat (w : Fin 2 × Cell) : ℚ :=
  pRat w.2 * if w.1 = 0 then 1 - kRat w.2 else kRat w.2

def pushRat {Ω γ : Type*} [Fintype Ω] [Fintype γ] [DecidableEq γ]
    (f : Ω → γ) (q : Ω → ℚ) (a : γ) : ℚ := ∑ w with f w = a, q w

def nHLoRat {α : Type*} [Fintype α] (q : α → ℚ) : ℚ := ∑ a, negMulLogLoRat (q a)
def nHHiRat {α : Type*} [Fintype α] (q : α → ℚ) : ℚ := ∑ a, negMulLogHiRat (q a)

def softUpperRat : ℚ :=
  nHHiRat (pushRat (fun w : Fin 2 × Cell => (w.2.1, w.1)) qRat) +
  nHHiRat (pushRat (fun w : Fin 2 × Cell => (w.2.2, w.1)) qRat) -
  nHLoRat (pushRat (fun w : Fin 2 × Cell => (w.2.1, w.2.2, w.1)) qRat) -
  nHLoRat (pushRat (fun w : Fin 2 × Cell => w.1) qRat) +
  nHHiRat (pushRat (fun w : Fin 2 × Cell => (w.1, w.2.2)) qRat) +
  nHHiRat (pushRat (fun w : Fin 2 × Cell => (w.2.1, w.2.2)) qRat) -
  nHLoRat (pushRat (fun w : Fin 2 × Cell => (w.1, w.2.1, w.2.2)) qRat) -
  nHLoRat (pushRat (fun w : Fin 2 × Cell => w.2.2) qRat) +
  nHHiRat (pushRat (fun w : Fin 2 × Cell => (w.1, w.2.1)) qRat) +
  nHHiRat (pushRat (fun w : Fin 2 × Cell => (w.2.2, w.2.1)) qRat) -
  nHLoRat (pushRat (fun w : Fin 2 × Cell => (w.1, w.2.2, w.2.1)) qRat) -
  nHLoRat (pushRat (fun w : Fin 2 × Cell => w.2.1) qRat)

def hardLowerRat : ℚ :=
  (∑ w : Cell, priceRat w) * logLoNearRat 2 - nHHiRat pRat -
    nHHiRat (pushRat Prod.fst pRat) - nHHiRat (pushRat Prod.snd pRat)

@[simp] theorem cast_pRat (w : Cell) : ((pRat w : ℚ) : ℝ) = witnessP w := by
  simp [pRat, witnessP]

@[simp] theorem cast_qRat (w : Fin 2 × Cell) : ((qRat w : ℚ) : ℝ) = witnessQ w := by
  simp [qRat, kRat, witnessQ, witnessK]
  split <;> simp [pRat, witnessP]

theorem cast_pushRat {Ω γ : Type*} [Fintype Ω] [Fintype γ] [DecidableEq γ]
    (f : Ω → γ) (q : Ω → ℚ) (a : γ) :
    ((pushRat f q a : ℚ) : ℝ) = push f (fun w => (q w : ℝ)) a := by
  unfold pushRat push
  push_cast
  rfl

theorem cast_nHLoRat {α : Type*} [Fintype α] (q : α → ℚ) :
    ((nHLoRat q : ℚ) : ℝ) = nHLo (fun a => (q a : ℝ)) := by
  unfold nHLoRat nHLo
  push_cast
  simp

theorem cast_nHHiRat {α : Type*} [Fintype α] (q : α → ℚ) :
    ((nHHiRat q : ℚ) : ℝ) = nHHi (fun a => (q a : ℝ)) := by
  unfold nHHiRat nHHi
  push_cast
  simp

theorem cast_push_qRat {γ : Type*} [Fintype γ] [DecidableEq γ]
    (f : Fin 2 × Cell → γ) :
    (fun a => ((pushRat f qRat a : ℚ) : ℝ)) = push f witnessQ := by
  funext a
  rw [cast_pushRat]
  congr 2
  funext w
  exact cast_qRat w

theorem cast_push_pRat {γ : Type*} [Fintype γ] [DecidableEq γ]
    (f : Cell → γ) :
    (fun a => ((pushRat f pRat a : ℚ) : ℝ)) = push f witnessP := by
  funext a
  rw [cast_pushRat]
  congr 2
  funext w
  exact cast_pRat w

theorem cast_softUpperRat : ((softUpperRat : ℚ) : ℝ) = softUpperNat := by
  unfold softUpperRat softUpperNat
  push_cast
  simp only [cast_nHLoRat, cast_nHHiRat]
  simp only [cast_push_qRat]

theorem cast_hardLowerRat : ((hardLowerRat : ℚ) : ℝ) = hardLowerNat := by
  unfold hardLowerRat hardLowerNat
  push_cast
  simp only [cast_logLoNearRat, cast_nHHiRat]
  simp only [cast_pRat, cast_push_pRat]
  rfl

theorem numerical_gap_rat :
    (1948590306 / 1000000000 : ℚ) * softUpperRat < hardLowerRat := by native_decide

theorem numerical_gap :
    (1948590306 / 1000000000 : ℝ) * softUpperNat < hardLowerNat := by
  rw [← cast_softUpperRat, ← cast_hardLowerRat]
  have h : (((1948590306 / 1000000000 : ℚ) * softUpperRat : ℚ) : ℝ) <
      (hardLowerRat : ℝ) := by exact_mod_cast numerical_gap_rat
  norm_num only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] at h
  convert h using 1 <;> norm_num

theorem hardLowerNat_pos : 0 < hardLowerNat := by
  rw [← cast_hardLowerRat]
  exact_mod_cast (by native_decide : (0 : ℚ) < hardLowerRat)

theorem tau_pos : 0 < tau witnessP := by
  have hprod : 0 < Real.log 2 * T witnessP :=
    hardLowerNat_pos.trans_le hardLower_le_logT
  have hT : 0 < T witnessP := by
    rcases (mul_pos_iff.mp hprod) with h | h
    · exact h.2
    · exact False.elim (not_lt_of_ge (Real.log_pos one_lt_two).le h.1)
  have hne : tau witnessP ≠ 0 := by
    intro h
    rw [T_eq_zero_of_tau_eq_zero witnessP_isPMF h] at hT
    exact lt_irrefl 0 hT
  exact lt_of_le_of_ne (tau_nonneg witnessP) (Ne.symm hne)

theorem lower_bound_1948590306 :
    (1948590306 / 1000000000 : ℝ) ≤ T witnessP / tau witnessP := by
  let r : ℝ := 1948590306 / 1000000000
  have htau : Real.log 2 * tau witnessP ≤ softUpperNat :=
    (mul_le_mul_of_nonneg_left (tau_le_score softWitness)
      (Real.log_pos one_lt_two).le).trans soft_score_upper
  have hr : 0 ≤ r := by norm_num [r]
  have hmul := mul_le_mul_of_nonneg_left htau hr
  apply (le_div_iff₀ tau_pos).2
  apply (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp
  calc
    (r * tau witnessP) * Real.log 2 = r * (Real.log 2 * tau witnessP) := by ring
    _ ≤ r * softUpperNat := hmul
    _ ≤ hardLowerNat := by simpa [r] using numerical_gap.le
    _ ≤ T witnessP * Real.log 2 := by simpa [mul_comm] using hardLower_le_logT

theorem exists_lower_bound_1948590306 :
    ∃ p : Fin 5 × Fin 5 → ℝ, IsPMF p ∧
      (1948590306 / 1000000000 : ℝ) ≤ T p / tau p :=
  ⟨witnessP, witnessP_isPMF, lower_bound_1948590306⟩

end StochToDet1948
