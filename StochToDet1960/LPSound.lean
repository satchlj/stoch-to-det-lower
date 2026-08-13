import StochToDet1960.LPCore

namespace StochToDet1960

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Finset
open scoped BigOperators
open stoch_to_det
open StochToDet1948

def pack12 (b : Fin 12 → Bool) : Nat :=
  Nat.bit (b 0) <| Nat.bit (b 1) <| Nat.bit (b 2) <| Nat.bit (b 3) <|
  Nat.bit (b 4) <| Nat.bit (b 5) <| Nat.bit (b 6) <| Nat.bit (b 7) <|
  Nat.bit (b 8) <| Nat.bit (b 9) <| Nat.bit (b 10) <| Nat.bit (b 11) 0

theorem pack12_lt (b : Fin 12 → Bool) : pack12 b < 4096 := by
  unfold pack12
  native_decide +revert

@[simp] theorem pack12_testBit (b : Fin 12 → Bool) (j : Fin 12) :
    (pack12 b).testBit j = b j := by
  fin_cases j <;> simp [pack12, Nat.testBit_bit_zero, Nat.testBit_bit_succ]

def maskRowState (a : Cell → Bool) (i : Fin 12) : Fin 4096 :=
  ⟨pack12 (fun j => a (i, j)), pack12_lt _⟩

def maskColState (a : Cell → Bool) (j : Fin 12) : Fin 4096 :=
  ⟨pack12 (fun i => a (i, j)), pack12_lt _⟩

@[simp] theorem maskRowState_testBit (a : Cell → Bool) (i j : Fin 12) :
    (maskRowState a i).val.testBit j = a (i, j) := by
  simpa [maskRowState] using pack12_testBit (fun j => a (i, j)) j

@[simp] theorem maskColState_testBit (a : Cell → Bool) (i j : Fin 12) :
    (maskColState a j).val.testBit i = a (i, j) := by
  simpa [maskColState] using pack12_testBit (fun i => a (i, j)) i

def maskNum (a : Cell → Bool) : Nat :=
  ∑ w : Cell, if a w then pNum w.1 w.2 else 0

def Compatible (a : Cell → Bool) (fixed : List Fix) : Prop :=
  ∀ f ∈ fixed, a (f.i, f.j) = f.value

theorem fixedSelected_le_maskNum {a : Cell → Bool} {fixed : List Fix}
    (h : Compatible a fixed) : fixedSelected fixed ≤ maskNum a := by
  unfold fixedSelected maskNum
  apply Finset.sum_le_sum
  intro w _
  split
  next hw =>
    simp only [List.any_eq_true] at hw
    obtain ⟨f, hf, hmatch⟩ := hw
    simp only [Bool.and_eq_true] at hmatch
    obtain ⟨⟨hfi, hfj⟩, hfv⟩ := hmatch
    have hfi' : f.i = w.1 := of_decide_eq_true hfi
    have hfj' : f.j = w.2 := of_decide_eq_true hfj
    have ha := h f hf
    have haw : a w = true := by
      rw [← Prod.eta w, ← hfi', ← hfj', ha, hfv]
    simp [haw]
  next => omega

theorem fixedExcluded_le_complement {a : Cell → Bool} {fixed : List Fix}
    (h : Compatible a fixed) : fixedExcluded fixed ≤ probDen - maskNum a := by
  have htotal : maskNum a +
      (∑ w : Cell, if a w then 0 else pNum w.1 w.2) = probDen := by
    unfold maskNum
    rw [← Finset.sum_add_distrib]
    calc
      (∑ w : Cell, ((if a w then pNum w.1 w.2 else 0) +
          if a w then 0 else pNum w.1 w.2)) = ∑ w : Cell, pNum w.1 w.2 := by
        apply Finset.sum_congr rfl
        intro w _
        cases h : a w <;> simp [h]
      _ = probDen := by
        norm_num [probDen, pNum, Fintype.sum_prod_type, Fin.sum_univ_succ]
  have hle : fixedExcluded fixed ≤
      ∑ w : Cell, if a w then 0 else pNum w.1 w.2 := by
    unfold fixedExcluded
    apply Finset.sum_le_sum
    intro w _
    split
    next hw =>
      simp only [List.any_eq_true] at hw
      obtain ⟨f, hf, hmatch⟩ := hw
      simp only [Bool.and_eq_true] at hmatch
      obtain ⟨⟨hfi, hfj⟩, hfv⟩ := hmatch
      have hfi' : f.i = w.1 := of_decide_eq_true hfi
      have hfj' : f.j = w.2 := of_decide_eq_true hfj
      have ha := h f hf
      simp only [Bool.not_eq_true'] at hfv
      have haw : a w = false := by
        rw [← Prod.eta w, ← hfi', ← hfj', ha, hfv]
      simp [haw]
    next => omega
  omega

theorem maskNum_le_probDen (a : Cell → Bool) : maskNum a ≤ probDen := by
  unfold maskNum
  calc
    (∑ w : Cell, if a w then pNum w.1 w.2 else 0) ≤
        ∑ w : Cell, pNum w.1 w.2 := by
      apply Finset.sum_le_sum
      intro w _
      split <;> omega
    _ = probDen := by
      norm_num [probDen, pNum, Fintype.sum_prod_type, Fin.sum_univ_succ]

private theorem get_ofFn {n : Nat} (f : Fin n → Nat) (q : Nat) (hq : q < n) :
    get (Array.ofFn f) q = f ⟨q, hq⟩ := by
  unfold get
  rw [getElem!_pos _ _ (by simpa using hq), Array.getElem_ofFn]

private theorem div4096 (i s : Nat) (hs : s < 4096) :
    (4096 * i + s) / 4096 = i := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs]
  omega

private theorem mod4096 (i s : Nat) (hs : s < 4096) :
    (4096 * i + s) % 4096 = s := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

theorem tableP_eq_rowNum (i : Fin 12) (s : Fin 4096) : tableP i s = rowNum i s := by
  rw [tableP, tableIndex, rowPTableData, get_ofFn]
  · simp only [div4096 i s s.isLt, mod4096 i s s.isLt]
  · omega

theorem tableP_maskRow (a : Cell → Bool) (i : Fin 12) :
    tableP i (maskRowState a i) = ∑ j, if a (i, j) then pNum i j else 0 := by
  rw [tableP_eq_rowNum]
  simp [rowNum, maskRowState_testBit]

theorem maskNum_eq_rows (a : Cell → Bool) :
    maskNum a = ∑ i, tableP i (maskRowState a i) := by
  simp [maskNum, tableP_maskRow, Fintype.sum_prod_type]

theorem tableH_maskRow (a : Cell → Bool) (i : Fin 12) :
    tableH i (maskRowState a i) = entropyLoN (tableP i (maskRowState a i)) := by
  rw [tableH, tableIndex, rowHTableData, get_ofFn]
  · simp only [div4096 i _ (maskRowState a i).isLt,
      mod4096 i _ (maskRowState a i).isLt]
    rw [tableP_eq_rowNum]
  · omega

theorem tablePrice_maskRow (a : Cell → Bool) (i : Fin 12) :
    tablePrice i (maskRowState a i) =
      ∑ j, if a (i, j) then priceHiN i j else 0 := by
  rw [tablePrice, tableIndex, rowPriceTableData, get_ofFn]
  · simp only [div4096 i _ (maskRowState a i).isLt,
      mod4096 i _ (maskRowState a i).isLt]
    simp [rowPriceN, maskRowState_testBit]
  · omega

theorem pNum_symm (i j : Fin 12) : pNum i j = pNum j i := by
  native_decide +revert

theorem tableH_maskCol (a : Cell → Bool) (j : Fin 12) :
    tableH j (maskColState a j) =
      entropyLoN (∑ i, if a (i, j) then pNum i j else 0) := by
  have hidx : 4096 * (j : Nat) + (maskColState a j : Nat) < 49152 := by
    have hj := j.isLt
    have hs := (maskColState a j).isLt
    omega
  rw [tableH, tableIndex, rowHTableData, get_ofFn _ _ hidx]
  simp only [div4096 j _ (maskColState a j).isLt,
    mod4096 j _ (maskColState a j).isLt]
  congr 1
  simp only [rowNum, maskColState_testBit]
  apply Finset.sum_congr rfl
  intro i _
  rw [pNum_symm]

def discreteLowerN (r : Region) (a : Cell → Bool) : Int :=
  r.constant + ∑ i, rowCostN r i (maskRowState a i) +
    ∑ j, colCostN j (maskColState a j)

theorem mem_insertFix {f g : Fix} {fixed : List Fix} :
    g ∈ insertFix f fixed ↔ g = f ∨ g ∈ fixed := by
  induction fixed with
  | nil => simp [insertFix]
  | cons q qs ih =>
      unfold insertFix
      split
      · simp
      · simp [ih, or_assoc, or_left_comm]

theorem compatible_insert {a : Cell → Bool} {fixed : List Fix} {f : Fix}
    (h : Compatible a fixed) (hf : a (f.i, f.j) = f.value) :
    Compatible a (insertFix f fixed) := by
  intro g hg
  rw [mem_insertFix] at hg
  rcases hg with rfl | hg
  · exact hf
  · exact h g hg

theorem fixedRhs_sum (a : Cell → Bool) (fixed : List Fix) (c : DualCert) :
    (∑ i : Fin 12, fixedRhs fixed c i (maskRowState a i)) =
      ∑ k ∈ Finset.range fixed.length,
        if a (fixed[k]!.i, fixed[k]!.j) then getI c.fixed k else 0 := by
  simp only [fixedRhs, maskRowState_testBit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < fixed.length := Finset.mem_range.mp hk
  rw [Finset.sum_eq_single (fixed[k]!.i)]
  · simp
  · intro i _ hne
    rw [if_neg]
    intro heq
    simp only [Bool.and_eq_true] at heq
    have hdec := heq.1
    exact hne (of_decide_eq_true hdec).symm
  · simp

theorem fixedRhs_sum_of_compatible {a : Cell → Bool} {fixed : List Fix} {c : DualCert}
    (h : Compatible a fixed) :
    (∑ i : Fin 12, fixedRhs fixed c i (maskRowState a i)) =
      ∑ k ∈ Finset.range fixed.length,
        if fixed[k]!.value then getI c.fixed k else 0 := by
  rw [fixedRhs_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < fixed.length := Finset.mem_range.mp hk
  have hm : fixed[k]! ∈ fixed := by simp [List.getElem!_eq_getElem?_getD, hk']
  rw [h fixed[k]! hm]

theorem consistency_cancel (a : Cell → Bool) (c : DualCert) :
    (∑ i : Fin 12, ∑ j : Fin 12,
      if (maskRowState a i).val.testBit j then getI c.cons (12 * i + j) else 0) =
    ∑ j : Fin 12, ∑ i : Fin 12,
      if (maskColState a j).val.testBit i then getI c.cons (12 * i + j) else 0 := by
  simp only [maskRowState_testBit, maskColState_testBit]
  rw [Finset.sum_comm]

theorem rowRhs_sum (r : Region) (a : Cell → Bool) (fixed : List Fix) (c : DualCert) :
    (∑ i : Fin 12, rowRhsD fixed c i (maskRowState a i)) =
      (probDen : Int) * (∑ i : Fin 12, getI c.norm i) +
      (probDen : Int) * (∑ i : Fin 12, ∑ j : Fin 12,
        if a (i, j) then getI c.cons (12 * i + j) else 0) +
      (probDen : Int) * (∑ i : Fin 12, fixedRhs fixed c i (maskRowState a i)) +
      (getI c.mass 0 - getI c.mass 1) * maskNum a := by
  simp only [rowRhsD, maskRowState_testBit, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, maskNum_eq_rows]
  norm_cast

theorem colRhs_sum (a : Cell → Bool) (c : DualCert) :
    (∑ j : Fin 12, colRhsD c j (maskColState a j)) =
      (probDen : Int) * (∑ j : Fin 12, getI c.norm (12 + j)) -
      (probDen : Int) * (∑ j : Fin 12, ∑ i : Fin 12,
        if a (i, j) then getI c.cons (12 * i + j) else 0) := by
  simp only [colRhsD, maskColState_testBit, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]

theorem dual_leaf_sound {r : Region} {a : Cell → Bool} {fixed : List Fix}
    {c : DualCert} (hc : c.Valid r fixed) (hlo : r.lo ≤ maskNum a)
    (hhi : maskNum a ≤ r.hi) (hcomp : Compatible a fixed) :
    0 ≤ discreteLowerN r a := by
  rcases hc with ⟨_, _, _, _, hz0, hz1, hobj, hrow, hcol⟩
  have hrows := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    hrow i (maskRowState a i))
  have hcols := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    hcol j (maskColState a j))
  rw [rowRhs_sum r a fixed c] at hrows
  rw [colRhs_sum a c] at hcols
  rw [← Finset.mul_sum] at hrows hcols
  rw [fixedRhs_sum_of_compatible hcomp] at hrows
  have hcancel := consistency_cancel a c
  simp only [maskRowState_testBit, maskColState_testBit] at hcancel
  unfold dualObjectiveD at hobj
  unfold discreteLowerN
  have hden : (0 : Int) < probDen := by norm_num [probDen]
  have hm : (r.lo : Int) ≤ maskNum a ∧ (maskNum a : Int) ≤ r.hi := by
    exact ⟨Int.ofNat_le.mpr hlo, Int.ofNat_le.mpr hhi⟩
  nlinarith

theorem dual_leaf_sound_margin {r : Region} {a : Cell → Bool} {fixed : List Fix}
    {c : DualCert} {b : Int} (hc : c.Valid r fixed)
    (hmargin : (probDen : Int) * b ≤ dualObjectiveD r fixed c)
    (hlo : r.lo ≤ maskNum a) (hhi : maskNum a ≤ r.hi)
    (hcomp : Compatible a fixed) :
    b ≤ discreteLowerN r a := by
  rcases hc with ⟨_, _, _, _, hz0, hz1, _, hrow, hcol⟩
  have hrows := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    hrow i (maskRowState a i))
  have hcols := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    hcol j (maskColState a j))
  rw [rowRhs_sum r a fixed c] at hrows
  rw [colRhs_sum a c] at hcols
  rw [← Finset.mul_sum] at hrows hcols
  rw [fixedRhs_sum_of_compatible hcomp] at hrows
  have hcancel := consistency_cancel a c
  simp only [maskRowState_testBit, maskColState_testBit] at hcancel
  unfold dualObjectiveD at hmargin
  unfold discreteLowerN
  have hden : (0 : Int) < probDen := by norm_num [probDen]
  have hm : (r.lo : Int) ≤ maskNum a ∧ (maskNum a : Int) ≤ r.hi := by
    exact ⟨Int.ofNat_le.mpr hlo, Int.ofNat_le.mpr hhi⟩
  nlinarith

theorem tree_sound {r : Region} {t : Tree} {fixed : List Fix} {a : Cell → Bool}
    (hv : t.Valid r fixed) (hne : t.NoExact) (hlo : r.lo ≤ maskNum a)
    (hhi : maskNum a ≤ r.hi) (hcomp : Compatible a fixed) :
    0 ≤ discreteLowerN r a := by
  induction t generalizing fixed with
  | prune =>
      rcases hv with hprune | hprune
      · have := fixedSelected_le_maskNum hcomp
        omega
      · have := fixedExcluded_le_complement hcomp
        have := maskNum_le_probDen a
        omega
  | dual c => exact dual_leaf_sound hv hlo hhi hcomp
  | exact => simp [Tree.NoExact] at hne
  | branch i j zero one ih0 ih1 =>
      rcases hv with ⟨_, hv0, hv1⟩
      rcases hne with ⟨hne0, hne1⟩
      cases ha : a (i, j)
      · exact ih0 hv0 hne0 (compatible_insert hcomp ha)
      · exact ih1 hv1 hne1 (compatible_insert hcomp ha)

theorem compatible_initial {r : Region} {a : Cell → Bool}
    (hleft : a (0, 0) = r.left) (hright : a (11, 11) = r.right) :
    Compatible a (initialFixed r) := by
  apply compatible_insert
  · apply compatible_insert
    · intro f hf
      simp at hf
    · exact hright
  · exact hleft

theorem region_sound {r : Region} {a : Cell → Bool} (hv : r.Valid)
    (hlo : r.lo ≤ maskNum a) (hhi : maskNum a ≤ r.hi)
    (hleft : a (0, 0) = r.left) (hright : a (11, 11) = r.right) :
    0 ≤ discreteLowerN r a := by
  rcases hv with ⟨_, _, _, _, _, htree, hne⟩
  exact tree_sound htree hne hlo hhi (compatible_initial hleft hright)

theorem logLowerRat_sound {b : ℚ} (hb0 : (1 : ℚ) / 4 ≤ b) (hb1 : b ≤ 1) :
    (logLowerRat b : ℝ) ≤ Real.log (b : ℝ) := by
  have hb0R : (1 : ℝ) / 4 ≤ (b : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).2 hb0
  have hb1R : (b : ℝ) ≤ 1 := by
    simpa using (Rat.cast_le (K := ℝ)).2 hb1
  have hbpos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le (by norm_num) hb0R
  have hscale : 1 ≤ (2 : ℝ) ^ bucketRat b * (b : ℝ) ∧
      (2 : ℝ) ^ bucketRat b * (b : ℝ) ≤ 2 := by
    by_cases hhalf : (1 : ℚ) / 2 ≤ b
    · have hhalfR : (1 : ℝ) / 2 ≤ (b : ℝ) := by
        simpa using (Rat.cast_le (K := ℝ)).2 hhalf
      have hk : bucketRat b = 1 := by
        unfold bucketRat
        rw [if_pos (by simpa [div_eq_mul_inv] using hhalf)]
      rw [hk]
      norm_num
      constructor <;> nlinarith
    · have hhalfR : (b : ℝ) < (1 : ℝ) / 2 := by
        simpa using (Rat.cast_lt (K := ℝ)).2 (lt_of_not_ge hhalf)
      have hk : bucketRat b = 2 := by
        unfold bucketRat
        rw [if_neg (by simpa [div_eq_mul_inv] using hhalf),
          if_pos (by simpa [div_eq_mul_inv] using hb0)]
      rw [hk]
      norm_num
      constructor <;> nlinarith
  have hr := log_near_bounds hscale.1 hscale.2
  have htwo := log_near_bounds (x := (2 : ℝ)) (by norm_num) (by norm_num)
  have hpow : Real.log ((2 : ℝ) ^ bucketRat b * (b : ℝ)) =
      bucketRat b * Real.log 2 + Real.log (b : ℝ) := by
    rw [Real.log_mul (pow_ne_zero _ (by norm_num)) hbpos.ne', Real.log_pow]
  have hk := mul_le_mul_of_nonneg_left htwo.2 (Nat.cast_nonneg (bucketRat b))
  rw [hpow] at hr
  have hmain : logLoNear ((2 : ℝ) ^ bucketRat b * (b : ℝ)) -
      bucketRat b * logHiNear 2 ≤ Real.log (b : ℝ) := by linarith [hr.1]
  simpa [logLowerRat] using hmain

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

theorem tangentSlopeN_sound {lo hi : Nat} (hlo : probDen / 4 ≤ lo)
    (hle : lo ≤ hi) (hhi : hi ≤ probDen) :
    (tangentSlopeN lo hi : ℝ) / fpScale ≤
      Real.log (((lo + hi : Nat) : ℝ) / (2 * probDen)) + 1 := by
  let b : ℚ := (lo + hi : ℚ) / (2 * probDen)
  have hb0 : (1 : ℚ) / 4 ≤ b := by
    dsimp [b]
    norm_num [probDen] at hlo hhi
    have hs : 140737488355328 ≤ lo + hi := by omega
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 4)
      (by norm_num [probDen] : (0 : ℚ) < 2 * probDen)]
    norm_num [probDen]
    have hs4 := Nat.mul_le_mul_right 4 hs
    norm_num at hs4
    exact_mod_cast hs4
  have hb1 : b ≤ 1 := by
    dsimp [b]
    norm_num [probDen] at hhi
    have hs : lo + hi ≤ 562949953421312 := by omega
    rw [div_le_one (by norm_num [probDen] : (0 : ℚ) < 2 * probDen)]
    norm_num [probDen]
    exact_mod_cast hs
  have hfloor : ((⌊(logLowerRat b + 1) * fpScale⌋ : Int) : ℚ) ≤
      (logLowerRat b + 1) * fpScale := Int.floor_le _
  have hfloorR : ((⌊(logLowerRat b + 1) * fpScale⌋ : Int) : ℝ) ≤
      ((logLowerRat b + 1) * fpScale : ℚ) := by exact_mod_cast hfloor
  have hlog := logLowerRat_sound hb0 hb1
  rw [show tangentSlopeN lo hi = ⌊(logLowerRat b + 1) * fpScale⌋ by rfl]
  have hscale : (0 : ℝ) < fpScale := by norm_num [fpScale]
  apply (div_le_iff₀ hscale).2
  push_cast at hfloorR
  have hbcast : (b : ℝ) = ((lo + hi : Nat) : ℝ) / (2 * probDen) := by
    simp [b]
  rw [← hbcast]
  nlinarith

theorem tangentConstantN_sound (lo hi : Nat) :
    (tangentConstantN lo hi : ℝ) / fpScale ≤
      -(((lo + hi : Nat) : ℝ) / (2 * probDen)) := by
  let b : ℚ := (lo + hi : ℚ) / (2 * probDen)
  have hceil : b * fpScale ≤ ((⌈b * fpScale⌉ : Int) : ℚ) := Int.le_ceil _
  have hceilR : ((b * fpScale : ℚ) : ℝ) ≤ ((⌈b * fpScale⌉ : Int) : ℝ) := by
    exact_mod_cast hceil
  rw [show tangentConstantN lo hi = -⌈b * fpScale⌉ by rfl]
  rw [Int.cast_neg]
  have hscale : (0 : ℝ) < fpScale := by norm_num [fpScale]
  apply (div_le_iff₀ hscale).2
  push_cast at hceilR
  have hbcast : (b : ℝ) = ((lo + hi : Nat) : ℝ) / (2 * probDen) := by
    simp [b]
  rw [← hbcast]
  nlinarith

theorem cut_mass_eq (a : Cell → Bool) :
    mass (cut witnessP a) = (maskNum a : ℝ) / probDen := by
  unfold mass cut witnessP maskNum
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  cases ha : a w <;> simp [ha, probDen]

theorem cut_row_eq (a : Cell → Bool) (i : Fin 12) :
    push Prod.fst (cut witnessP a) i =
      (tableP i (maskRowState a i) : ℝ) / probDen := by
  rw [tableP_maskRow]
  unfold push cut witnessP
  rw [Nat.cast_sum, Finset.sum_div]
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro j _
    cases ha : a (i, j) <;> simp [ha, probDen]
  · intro j _ hne
    simp [hne]
  · simp

theorem cut_col_eq (a : Cell → Bool) (j : Fin 12) :
    push Prod.snd (cut witnessP a) j =
      ((∑ i, if a (i, j) then pNum i j else 0 : Nat) : ℝ) / probDen := by
  unfold push cut witnessP
  rw [Nat.cast_sum, Finset.sum_div]
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Prod.snd, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro i _
  cases ha : a (i, j) <;> simp [ha, probDen]

theorem tableP_range (i : Fin 12) (s : Fin 4096) :
    (tableP i s = 0 ∨ 4294967296 ≤ tableP i s) ∧ tableP i s ≤ probDen := by
  rw [tableP_eq_rowNum]
  exact rowNum_range i s

theorem row_entropy_sound (a : Cell → Bool) (i : Fin 12) :
    (tableH i (maskRowState a i) : ℝ) / fpScale ≤
      Real.negMulLog (push Prod.fst (cut witnessP a) i) := by
  rw [tableH_maskRow, cut_row_eq]
  exact entropyLoN_sound _ (tableP_range _ _).1 (tableP_range _ _).2

theorem colNum_eq_rowNum (a : Cell → Bool) (j : Fin 12) :
    (∑ i, if a (i, j) then pNum i j else 0) = rowNum j (maskColState a j) := by
  simp only [rowNum, maskColState_testBit]
  apply Finset.sum_congr rfl
  intro i _
  rw [pNum_symm]

theorem col_entropy_sound (a : Cell → Bool) (j : Fin 12) :
    (tableH j (maskColState a j) : ℝ) / fpScale ≤
      Real.negMulLog (push Prod.snd (cut witnessP a) j) := by
  rw [tableH_maskCol, cut_col_eq, colNum_eq_rowNum]
  exact entropyLoN_sound _ (rowNum_range _ _).1 (rowNum_range _ _).2

theorem int_div_cast_le (z : Int) (n : Nat) :
    ((z * (n : Int) / (probDen : Int) : Int) : ℝ) ≤
      (z : ℝ) * (n : ℝ) / probDen := by
  have h := Int.ediv_mul_le (z * (n : Int))
    (by norm_num [probDen] : (probDen : Int) ≠ 0)
  have hR : (((z * (n : Int) / (probDen : Int)) * probDen : Int) : ℝ) ≤
      ((z * (n : Int) : Int) : ℝ) := by exact_mod_cast h
  apply (le_div_iff₀ (by norm_num [probDen] : (0 : ℝ) < probDen)).2
  push_cast at hR ⊢
  nlinarith

theorem selected_price_sound (a : Cell → Bool) :
    (∑ w : Cell, if a w then witnessPrice w else 0) ≤
      ((∑ i : Fin 12, tablePrice i (maskRowState a i) : Nat) : ℝ) / fpScale := by
  rw [Fintype.sum_prod_type, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [tablePrice_maskRow, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  cases ha : a (i, j)
  · simp [ha]
  · simpa [ha] using priceHiN_sound i j

theorem row_entropy_sum_sound (a : Cell → Bool) :
    ((∑ i : Fin 12, tableH i (maskRowState a i) : Nat) : ℝ) / fpScale ≤
      nH (push Prod.fst (cut witnessP a)) := by
  unfold nH
  rw [Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_le_sum (fun i _ => row_entropy_sound a i)

theorem col_entropy_sum_sound (a : Cell → Bool) :
    ((∑ j : Fin 12, tableH j (maskColState a j) : Nat) : ℝ) / fpScale ≤
      nH (push Prod.snd (cut witnessP a)) := by
  unfold nH
  rw [Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_le_sum (fun j _ => col_entropy_sound a j)

theorem tangent_term_sound {r : Region} {a : Cell → Bool} (hv : r.Valid) :
    (r.constant : ℝ) / fpScale +
        (∑ i : Fin 12,
          ((r.slope * (tableP i (maskRowState a i) : Int) / (probDen : Int) : Int) : ℝ)) /
          fpScale ≤
      -Real.negMulLog (mass (cut witnessP a)) := by
  rcases hv with ⟨hquarter, hlohi, hhi, hslope, hconstant, _, _⟩
  have hs := tangentSlopeN_sound hquarter hlohi hhi
  have hc := tangentConstantN_sound r.lo r.hi
  rw [hslope, hconstant] at ⊢
  let t : ℝ := (maskNum a : ℝ) / probDen
  let b : ℝ := ((r.lo + r.hi : Nat) : ℝ) / (2 * probDen)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hb0 : 0 < b := by
    dsimp [b]
    have hloPos : 0 < r.lo := lt_of_lt_of_le (by norm_num [probDen]) hquarter
    apply div_pos
    · have hsumPos : 0 < r.lo + r.hi := by omega
      exact_mod_cast hsumPos
    · norm_num [probDen]
  have hdiv :
      (∑ i : Fin 12,
        (((tangentSlopeN r.lo r.hi) *
          (tableP i (maskRowState a i) : Int) / (probDen : Int) : Int) : ℝ)) ≤
        (tangentSlopeN r.lo r.hi : ℝ) * (maskNum a : ℝ) / probDen := by
    calc
      _ ≤ ∑ i : Fin 12, (tangentSlopeN r.lo r.hi : ℝ) *
          (tableP i (maskRowState a i) : ℝ) / probDen :=
        Finset.sum_le_sum (fun i _ => int_div_cast_le _ _)
      _ = (tangentSlopeN r.lo r.hi : ℝ) * (maskNum a : ℝ) / probDen := by
        rw [maskNum_eq_rows, Nat.cast_sum]
        rw [← Finset.sum_div, ← Finset.mul_sum]
  have hdivScaled := div_le_div_of_nonneg_right hdiv
    (by norm_num [fpScale] : (0 : ℝ) ≤ fpScale)
  change (tangentSlopeN r.lo r.hi : ℝ) / fpScale ≤ Real.log b + 1 at hs
  change (tangentConstantN r.lo r.hi : ℝ) / fpScale ≤ -b at hc
  have hst := mul_le_mul_of_nonneg_right hs ht0
  have hdivScaled' :
      (∑ i : Fin 12,
        (((tangentSlopeN r.lo r.hi) *
          (tableP i (maskRowState a i) : Int) / (probDen : Int) : Int) : ℝ)) /
          fpScale ≤
        ((tangentSlopeN r.lo r.hi : ℝ) / fpScale) * t := by
    dsimp [t]
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdivScaled
  have hline : (Real.log b + 1) * t - b ≤ -Real.negMulLog t := by
    have hcross := negMulLog_le_cross ht0 hb0
    linarith
  have htEq : mass (cut witnessP a) = t := by
    rw [cut_mass_eq]
  have hbEq : (((r.lo + r.hi : Nat) : ℝ) / (2 * probDen)) = b := rfl
  rw [htEq]
  nlinarith [hdivScaled', hst, hc, hline]

theorem discreteLower_le_cut_slack {r : Region} {a : Cell → Bool} (hv : r.Valid) :
    (∑ w : Cell, if a w then witnessPrice w else 0) +
        (discreteLowerN r a : Real) / fpScale ≤ cutCost witnessP a := by
  have hp := selected_price_sound a
  have hr := row_entropy_sum_sound a
  have hc := col_entropy_sum_sound a
  have ht := tangent_term_sound (r := r) (a := a) hv
  push_cast at hp hr hc
  unfold discreteLowerN rowCostN colCostN
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  let C : Real := r.constant
  let HR : Real := ∑ i : Fin 12, (tableH i (maskRowState a i) : Real)
  let HC : Real := ∑ j : Fin 12, (tableH j (maskColState a j) : Real)
  let DV : Real := ∑ i : Fin 12,
    ((r.slope * (tableP i (maskRowState a i) : Int) / (probDen : Int) : Int) : Real)
  let P : Real := ∑ i : Fin 12, (tablePrice i (maskRowState a i) : Real)
  change (∑ w : Cell, if a w then witnessPrice w else 0) ≤ P / fpScale at hp
  change HR / fpScale ≤ nH (push Prod.fst (cut witnessP a)) at hr
  change HC / fpScale ≤ nH (push Prod.snd (cut witnessP a)) at hc
  change C / fpScale + DV / fpScale ≤ -Real.negMulLog (mass (cut witnessP a)) at ht
  change (∑ w : Cell, if a w then witnessPrice w else 0) +
      (C + (2 * HR + DV - P) + 2 * HC) / fpScale ≤ cutCost witnessP a
  have hfixed :
      (∑ w : Cell, if a w then witnessPrice w else 0) +
          (C + (2 * HR + DV - P) + 2 * HC) / fpScale ≤
        C / fpScale + 2 * (HR / fpScale) + DV / fpScale + 2 * (HC / fpScale) := by
    calc
      _ ≤ P / fpScale + (C + (2 * HR + DV - P) + 2 * HC) / fpScale :=
        add_le_add hp (le_refl _)
      _ = _ := by ring
  unfold cutCost
  linarith

theorem region_dual_sound {r : Region} {a : Cell → Bool} (hv : r.Valid)
    (hlo : r.lo ≤ maskNum a) (hhi : maskNum a ≤ r.hi)
    (hleft : a (0, 0) = r.left) (hright : a (11, 11) = r.right) :
    (∑ w : Cell, if a w then witnessPrice w else 0) ≤ cutCost witnessP a := by
  have hdisc := region_sound hv hlo hhi hleft hright
  have hdiscCast : (0 : ℝ) ≤ (discreteLowerN r a : ℝ) := by exact_mod_cast hdisc
  have hdiscR : (0 : ℝ) ≤ (discreteLowerN r a : ℝ) / fpScale :=
    div_nonneg hdiscCast (Nat.cast_nonneg _)
  unfold discreteLowerN rowCostN colCostN at hdiscR
  push_cast at hdiscR
  have hp := selected_price_sound a
  have hr := row_entropy_sum_sound a
  have hc := col_entropy_sum_sound a
  have ht := tangent_term_sound (r := r) (a := a) hv
  push_cast at hp hr hc
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hdiscR
  have hscale : (0 : ℝ) < fpScale := by norm_num [fpScale]
  let C : ℝ := r.constant
  let HR : ℝ := ∑ i : Fin 12, (tableH i (maskRowState a i) : ℝ)
  let HC : ℝ := ∑ j : Fin 12, (tableH j (maskColState a j) : ℝ)
  let DV : ℝ := ∑ i : Fin 12,
    ((r.slope * (tableP i (maskRowState a i) : Int) / (probDen : Int) : Int) : ℝ)
  let P : ℝ := ∑ i : Fin 12, (tablePrice i (maskRowState a i) : ℝ)
  change 0 ≤ (C + (2 * HR + DV - P) + 2 * HC) / fpScale at hdiscR
  change (∑ w : Cell, if a w then witnessPrice w else 0) ≤ P / fpScale at hp
  change HR / fpScale ≤ nH (push Prod.fst (cut witnessP a)) at hr
  change HC / fpScale ≤ nH (push Prod.snd (cut witnessP a)) at hc
  change C / fpScale + DV / fpScale ≤ -Real.negMulLog (mass (cut witnessP a)) at ht
  have hnumer : 0 ≤ C + (2 * HR + DV - P) + 2 * HC := by
    rcases (div_nonneg_iff.mp hdiscR) with h | h
    · exact h.1
    · linarith [h.2, hscale]
  have hfixed : P / fpScale ≤
      C / fpScale + 2 * (HR / fpScale) + DV / fpScale + 2 * (HC / fpScale) := by
    calc
      P / fpScale ≤ (C + 2 * HR + DV + 2 * HC) / fpScale :=
        (div_le_div_iff_of_pos_right hscale).2 (by linarith [hnumer])
      _ = C / fpScale + 2 * (HR / fpScale) + DV / fpScale +
          2 * (HC / fpScale) := by ring
  unfold cutCost
  linarith

theorem nH_joint_add_mass_le_marginals {m : Cell → ℝ} (hm : IsFinMeas m) :
    nH m + Real.negMulLog (mass m) ≤
      nH (push Prod.fst m) + nH (push Prod.snd m) := by
  have hmi := MI_nonneg_of_isFinMeas hm Prod.fst Prod.snd
  have hpair : push (fun w : Cell => (w.1, w.2)) m = m := by
    funext w
    unfold push
    simp [Finset.sum_filter]
  unfold MI Hvar at hmi
  rw [hpair] at hmi
  have hrow := H_eq_negMulLog (isFinMeas_push hm : IsFinMeas (push Prod.fst m))
  have hcol := H_eq_negMulLog (isFinMeas_push hm : IsFinMeas (push Prod.snd m))
  have hjoint := H_eq_negMulLog hm
  rw [mass_push] at hrow hcol
  have hlog := mul_nonneg (Real.log_pos one_lt_two).le hmi
  rw [mul_sub, mul_add, hrow, hcol, hjoint] at hlog
  unfold nH
  rw [Real.negMulLog]
  linarith

theorem log2LoN_sound : (log2LoN : ℝ) / fpScale ≤ Real.log 2 := by
  have hq : (0 : ℚ) ≤ logLoNearRat 2 * fpScale := by
    norm_num [logLoNearRat, logSeriesRat, log2LoN, fpScale]
  have hf := floorNat_le (logLoNearRat 2 * fpScale) hq
  have hfR : (log2LoN : ℝ) ≤ logLoNear 2 * fpScale := by
    have := show (floorNat (logLoNearRat 2 * fpScale) : ℝ) ≤
        ((logLoNearRat 2 * fpScale : ℚ) : ℝ) by exact_mod_cast hf
    simpa [log2LoN] using this
  have hlo := (log_near_bounds (x := (2 : ℝ)) (by norm_num) (by norm_num)).1
  apply (div_le_iff₀ (by norm_num [fpScale] : (0 : ℝ) < fpScale)).2
  nlinarith

theorem nat_div_cast_le (n L : Nat) :
    ((n * L / probDen : Nat) : ℝ) ≤ (n : ℝ) * (L : ℝ) / probDen := by
  have h := Nat.div_mul_le_self (n * L) probDen
  have hR : ((n * L / probDen : Nat) : ℝ) * probDen ≤ (n : ℝ) * L := by
    exact_mod_cast h
  apply (le_div_iff₀ (by norm_num [probDen] : (0 : ℝ) < probDen)).2
  exact hR

theorem ln4MassLoN_sound (n : Nat) :
    (ln4MassLoN n : ℝ) / fpScale ≤
      Real.log 4 * ((n : ℝ) / probDen) := by
  have hd := nat_div_cast_le n log2LoN
  have hdScaled := div_le_div_of_nonneg_right hd
    (by norm_num [fpScale] : (0 : ℝ) ≤ fpScale)
  have hdScaled' : ((n * log2LoN / probDen : Nat) : ℝ) / fpScale ≤
      ((n : ℝ) / probDen) * ((log2LoN : ℝ) / fpScale) := by
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdScaled
  have hlog := log2LoN_sound
  have hn : (0 : ℝ) ≤ (n : ℝ) / probDen := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog hn
  unfold ln4MassLoN
  push_cast
  have hfour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hfour]
  calc
    2 * ((n * log2LoN / probDen : Nat) : ℝ) / fpScale =
        2 * (((n * log2LoN / probDen : Nat) : ℝ) / fpScale) := by ring
    _ ≤ 2 * (((n : ℝ) / probDen) * ((log2LoN : ℝ) / fpScale)) := by
      gcongr
    _ ≤ 2 * (((n : ℝ) / probDen) * Real.log 2) := by gcongr
    _ = 2 * Real.log 2 * ((n : ℝ) / probDen) := by ring

theorem cell_price_density (i j : Fin 12) :
    witnessPrice (i, j) ≤
      2 * Real.negMulLog (witnessP (i, j)) +
        Real.log 4 * witnessP (i, j) := by
  have hp := priceHiN_sound i j
  have he := entropyLoN_sound (pNum i j) (pNum_range i j).1 (pNum_range i j).2
  have hm := ln4MassLoN_sound (pNum i j)
  have hfixed := price_densityN i j
  have hcast : (priceHiN i j : ℝ) ≤
      2 * entropyLoN (pNum i j) + ln4MassLoN (pNum i j) := by exact_mod_cast hfixed
  have hfixedR := div_le_div_of_nonneg_right hcast
    (by norm_num [fpScale] : (0 : ℝ) ≤ fpScale)
  calc
    witnessPrice (i, j) ≤ (priceHiN i j : ℝ) / fpScale := hp
    _ ≤ (2 * (entropyLoN (pNum i j) : ℝ) +
        (ln4MassLoN (pNum i j) : ℝ)) / fpScale := hfixedR
    _ = 2 * ((entropyLoN (pNum i j) : ℝ) / fpScale) +
        (ln4MassLoN (pNum i j) : ℝ) / fpScale := by push_cast; ring
    _ ≤ 2 * Real.negMulLog ((pNum i j : ℝ) / probDen) +
        Real.log 4 * ((pNum i j : ℝ) / probDen) := by gcongr
    _ = 2 * Real.negMulLog (witnessP (i, j)) + Real.log 4 * witnessP (i, j) := by
      rfl

theorem cut_isFinMeas (a : Cell → Bool) : IsFinMeas (cut witnessP a) := by
  intro w
  unfold cut
  split
  · exact witnessP_isPMF.nonneg w
  · exact le_rfl

theorem selected_price_density (a : Cell → Bool) :
    (∑ w : Cell, if a w then witnessPrice w else 0) ≤
      2 * nH (cut witnessP a) + Real.log 4 * mass (cut witnessP a) := by
  calc
    (∑ w : Cell, if a w then witnessPrice w else 0) ≤
        ∑ w : Cell, (2 * Real.negMulLog (cut witnessP a w) +
          Real.log 4 * cut witnessP a w) := by
      apply Finset.sum_le_sum
      intro w _
      rcases w with ⟨i, j⟩
      cases ha : a (i, j)
      · simp [ha, cut]
      · simpa [ha, cut] using cell_price_density i j
    _ = 2 * nH (cut witnessP a) + Real.log 4 * mass (cut witnessP a) := by
      unfold nH mass
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem log4_mul_le_negMulLog {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) :
    Real.log 4 * t ≤ Real.negMulLog t := by
  by_cases htzero : t = 0
  · simp [htzero]
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htzero)
    have hlog : Real.log t ≤ Real.log (1 / 4) := Real.log_le_log htpos ht
    have hquarter : Real.log (1 / 4) = -Real.log 4 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
      ring
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr ht0)
    rw [hquarter] at hmul
    rw [Real.negMulLog]
    nlinarith

theorem small_mass_dual_sound {a : Cell → Bool} (hmass : maskNum a ≤ probDen / 4) :
    (∑ w : Cell, if a w then witnessPrice w else 0) ≤ cutCost witnessP a := by
  have hp := selected_price_density a
  have hjoint := nH_joint_add_mass_le_marginals (cut_isFinMeas a)
  have hmass0 : 0 ≤ mass (cut witnessP a) := by
    unfold mass
    exact Finset.sum_nonneg (fun w _ => cut_isFinMeas a w)
  have hmass4 : mass (cut witnessP a) ≤ (1 : ℝ) / 4 := by
    rw [cut_mass_eq]
    apply (div_le_iff₀ (by norm_num [probDen] : (0 : ℝ) < probDen)).2
    have hmass' : maskNum a ≤ 70368744177664 := by simpa [probDen] using hmass
    have hmassR : (maskNum a : ℝ) ≤ 70368744177664 := by exact_mod_cast hmass'
    calc
      (maskNum a : ℝ) ≤ 70368744177664 := hmassR
      _ = (1 : ℝ) / 4 * probDen := by norm_num [probDen]
  have ht := log4_mul_le_negMulLog hmass0 hmass4
  unfold cutCost
  linarith

theorem witnessPrice_valid_of_large_cover
    (hcover : ∀ n : Nat, probDen / 4 ≤ n → n ≤ probDen →
      ∀ left right : Bool, ∃ r : Region,
        r.Valid ∧ r.lo ≤ n ∧ n ≤ r.hi ∧ r.left = left ∧ r.right = right) :
    DualValid witnessP witnessPrice := by
  intro a
  by_cases hsmall : maskNum a ≤ probDen / 4
  · exact small_mass_dual_sound hsmall
  · have hlarge : probDen / 4 ≤ maskNum a := by omega
    obtain ⟨r, hv, hlo, hhi, hleft, hright⟩ :=
      hcover (maskNum a) hlarge (maskNum_le_probDen a) (a (0, 0)) (a (11, 11))
    exact region_dual_sound hv hlo hhi hleft.symm hright.symm

end StochToDet1960
