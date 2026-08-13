import stoch_to_det.Envelope

namespace StochToDet1960

open Finset
open scoped BigOperators
open stoch_to_det

abbrev Cell := Fin 12 × Fin 12

noncomputable def nH {α : Type*} [Fintype α] (m : α → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (m a)

noncomputable def fiber {γ : Type*} [DecidableEq γ]
    (p : Cell → ℝ) (Γ : Cell → γ) (z : γ) : Cell → ℝ :=
  fun w => if Γ w = z then p w else 0

noncomputable def blockCost {γ : Type*} [Fintype γ] [DecidableEq γ]
    (p : Cell → ℝ) (Γ : Cell → γ) (z : γ) : ℝ :=
  2 * nH (push Prod.fst (fiber p Γ z)) +
  2 * nH (push Prod.snd (fiber p Γ z)) -
  Real.negMulLog (mass (fiber p Γ z))

private lemma log_two_mul_Hvar {Ω γ : Type*} [Fintype Ω] [Fintype γ]
    [DecidableEq γ] (p : Ω → ℝ) (hp : IsPMF p) (f : Ω → γ) :
    Real.log 2 * Hvar f p = nH (push f p) := by
  exact H_eq_negMulLog (isPMF_push hp).isFinMeas |>.trans (by simp [(isPMF_push hp).total, nH])

private lemma row_fibers {γ : Type*} [Fintype γ] [DecidableEq γ]
    (p : Cell → ℝ) (Γ : Cell → γ) :
    (∑ z, nH (push Prod.fst (fiber p Γ z))) =
      nH (push (fun w => (w.1, Γ w)) p) := by
  unfold nH
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  simp only [push, fiber, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x' _
  by_cases h : x' = z <;> simp [h]

private lemma col_fibers {γ : Type*} [Fintype γ] [DecidableEq γ]
    (p : Cell → ℝ) (Γ : Cell → γ) :
    (∑ z, nH (push Prod.snd (fiber p Γ z))) =
      nH (push (fun w => (w.2, Γ w)) p) := by
  unfold nH
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  simp only [push, fiber, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y' _
  by_cases h : y' = z <;> simp [h]

private lemma mass_fibers {γ : Type*} [Fintype γ] [DecidableEq γ]
    (p : Cell → ℝ) (Γ : Cell → γ) :
    (∑ z, Real.negMulLog (mass (fiber p Γ z))) = nH (push Γ p) := by
  simp [nH, mass, push, fiber, Finset.sum_filter, Fintype.sum_prod_type]

theorem log_two_mul_detScore_eq_blocks {γ : Type*} [Fintype γ] [DecidableEq γ]
    (p : Cell → ℝ) (hp : IsPMF p) (Γ : Cell → γ) :
    Real.log 2 * detScore p Γ =
      (∑ z, blockCost p Γ z) - nH p - nH (mX p) - nH (mY p) := by
  have htriple : Hvar (fun w : Cell => (w.1, w.2, Γ w)) p = H p := by
    have h := Hvar_eq_of_leftInverse hp (fun w : Cell => w)
      (fun w : Cell => (w.1, w.2, Γ w)) (fun w => (w.1, w.2.1)) (by intro w; rfl)
    have hid : push (fun w : Cell => w) p = p := by
      funext w
      simp [push, Finset.sum_filter]
    simpa [Hvar, Function.comp_def, hid] using h
  have hxswap : Hvar (fun w : Cell => (Γ w, w.1)) p =
      Hvar (fun w : Cell => (w.1, Γ w)) p := by
    symm
    simpa using Hvar_equiv hp (fun w : Cell => (Γ w, w.1))
      (Equiv.prodComm γ (Fin 12))
  have hyswap : Hvar (fun w : Cell => (Γ w, w.2)) p =
      Hvar (fun w : Cell => (w.2, Γ w)) p := by
    symm
    simpa using Hvar_equiv hp (fun w : Cell => (Γ w, w.2))
      (Equiv.prodComm γ (Fin 12))
  have hform : detScore p Γ =
      2 * Hvar (fun w : Cell => (w.1, Γ w)) p +
      2 * Hvar (fun w : Cell => (w.2, Γ w)) p - H p - Hvar Γ p -
      H (mX p) - H (mY p) := by
    unfold detScore condMI condH
    rw [htriple, hxswap, hyswap]
    change _ = 2 * Hvar (fun w : Cell => (w.1, Γ w)) p +
      2 * Hvar (fun w : Cell => (w.2, Γ w)) p - H p - Hvar Γ p -
      Hvar Prod.fst p - Hvar Prod.snd p
    ring
  rw [hform]
  have hpX : IsPMF (mX p) := isPMF_push hp
  have hpY : IsPMF (mY p) := isPMF_push hp
  calc
    Real.log 2 *
          (2 * Hvar (fun w : Cell => (w.1, Γ w)) p +
            2 * Hvar (fun w : Cell => (w.2, Γ w)) p - H p - Hvar Γ p -
            H (mX p) - H (mY p)) =
        2 * (Real.log 2 * Hvar (fun w : Cell => (w.1, Γ w)) p) +
        2 * (Real.log 2 * Hvar (fun w : Cell => (w.2, Γ w)) p) -
        Real.log 2 * H p - Real.log 2 * Hvar Γ p -
        Real.log 2 * H (mX p) - Real.log 2 * H (mY p) := by ring
    _ = 2 * nH (push (fun w : Cell => (w.1, Γ w)) p) +
        2 * nH (push (fun w : Cell => (w.2, Γ w)) p) - nH p -
        nH (push Γ p) - nH (mX p) - nH (mY p) := by
      rw [log_two_mul_Hvar p hp, log_two_mul_Hvar p hp,
        H_eq_negMulLog hp.isFinMeas, log_two_mul_Hvar p hp,
        H_eq_negMulLog hpX.isFinMeas, H_eq_negMulLog hpY.isFinMeas]
      simp [hp.total, hpX.total, hpY.total, nH]
    _ = (∑ z, blockCost p Γ z) - nH p - nH (mX p) - nH (mY p) := by
      rw [← row_fibers p Γ, ← col_fibers p Γ, ← mass_fibers p Γ]
      simp only [blockCost, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      ring

noncomputable def cut (p : Cell → ℝ) (a : Cell → Bool) : Cell → ℝ :=
  fun w => if a w then p w else 0

noncomputable def cutCost (p : Cell → ℝ) (a : Cell → Bool) : ℝ :=
  2 * nH (push Prod.fst (cut p a)) + 2 * nH (push Prod.snd (cut p a)) -
    Real.negMulLog (mass (cut p a))

def DualValid (p : Cell → ℝ) (price : Cell → ℝ) : Prop :=
  ∀ a : Cell → Bool, (∑ w, if a w then price w else 0) ≤ cutCost p a

theorem T_lower_of_dual (p : Cell → ℝ) (hp : IsPMF p) (price : Cell → ℝ)
    (hprice : DualValid p price) :
    ((∑ w, price w) - nH p - nH (mX p) - nH (mY p)) / Real.log 2 ≤ T p := by
  rw [T_eq_iInf_detScore_codes hp]
  refine le_ciInf fun Γ => ?_
  apply (div_le_iff₀ (Real.log_pos one_lt_two)).2
  rw [mul_comm (detScore p Γ)]
  rw [log_two_mul_detScore_eq_blocks p hp Γ]
  have hz (z : Fin (Fintype.card Cell)) :
      (∑ w, if Γ w = z then price w else 0) ≤ blockCost p Γ z := by
    have hcut : cut p (fun w => decide (Γ w = z)) = fiber p Γ z := by
      funext w
      simp [cut, fiber]
    simpa [cutCost, blockCost, hcut] using hprice (fun w => decide (Γ w = z))
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hz z
  have hpartition : (∑ z, ∑ w, if Γ w = z then price w else 0) = ∑ w, price w := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    simp
  rw [hpartition] at hsum
  linarith

noncomputable def scoreNat {γ : Type*} [Fintype γ] [DecidableEq γ]
    (q : γ × Cell → ℝ) : ℝ :=
  nH (push (fun w => (w.2.1, w.1)) q) +
  nH (push (fun w => (w.2.2, w.1)) q) -
  nH (push (fun w => (w.2.1, w.2.2, w.1)) q) -
  nH (push (fun w => w.1) q) +
  nH (push (fun w => (w.1, w.2.2)) q) +
  nH (push (fun w => (w.2.1, w.2.2)) q) -
  nH (push (fun w => (w.1, w.2.1, w.2.2)) q) -
  nH (push (fun w => w.2.2) q) +
  nH (push (fun w => (w.1, w.2.1)) q) +
  nH (push (fun w => (w.2.2, w.2.1)) q) -
  nH (push (fun w => (w.1, w.2.2, w.2.1)) q) -
  nH (push (fun w => w.2.1) q)

theorem log_two_mul_score_eq_scoreNat {p : Cell → ℝ} (V : Latent p) :
    Real.log 2 * V.score = scoreNat V.joint := by
  have hq : IsPMF V.joint := V.joint_isPMF
  unfold Latent.score condMI scoreNat
  ring_nf
  repeat' rw [log_two_mul_Hvar V.joint hq]

section Joint

variable {γ : Type} [Fintype γ] [DecidableEq γ]

noncomputable def jointPrior (q : γ × Cell → ℝ) (v : γ) : ℝ := ∑ z, q (v, z)

noncomputable def latentOfJoint (p : Cell → ℝ) (q : γ × Cell → ℝ)
    (hq : IsPMF q) (hprior : ∀ v, 0 < jointPrior q v)
    (hmarg : ∀ z, ∑ v, q (v, z) = p z) : Latent p where
  ι := γ
  fin := inferInstance
  dec := inferInstance
  prior := jointPrior q
  comp := fun v z => q (v, z) / jointPrior q v
  prior_isPMF := by
    constructor
    · intro v
      exact Finset.sum_nonneg fun z _ => hq.nonneg (v, z)
    · unfold mass jointPrior
      simpa [mass, Fintype.sum_prod_type] using hq.total
  comp_isPMF := by
    intro v
    constructor
    · intro z
      exact div_nonneg (hq.nonneg (v, z)) (hprior v).le
    · unfold mass jointPrior
      rw [← Finset.sum_div]
      exact div_self (hprior v).ne'
  mixture := by
    intro z
    have hterm (v : γ) : jointPrior q v * (q (v, z) / jointPrior q v) = q (v, z) := by
      field_simp [(hprior v).ne']
    simp_rw [hterm]
    exact hmarg z

@[simp] theorem latentOfJoint_joint (p : Cell → ℝ) (q : γ × Cell → ℝ)
    (hq : IsPMF q) (hprior : ∀ v, 0 < jointPrior q v)
    (hmarg : ∀ z, ∑ v, q (v, z) = p z) :
    (latentOfJoint p q hq hprior hmarg).joint = q := by
  funext w
  change jointPrior q w.1 * (q w / jointPrior q w.1) = q w
  field_simp [(hprior w.1).ne']

end Joint

end StochToDet1960
