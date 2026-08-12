import StochToDet1948.LogBounds

namespace StochToDet1948

open Finset
open scoped BigOperators
open stoch_to_det

private theorem witnessQ_min (w : Fin 2 × Cell) : (1 : ℝ) / 65536 ≤ witnessQ w := by
  rcases w with ⟨v, i, j⟩
  fin_cases v <;> fin_cases i <;> fin_cases j <;>
    norm_num [witnessQ, witnessP, witnessK, pNum, kNum]

private theorem push_range {γ : Type*} [Fintype γ] [DecidableEq γ]
    (f : Fin 2 × Cell → γ) (hf : Function.Surjective f) (a : γ) :
    (1 : ℝ) / 65536 ≤ push f witnessQ a ∧ push f witnessQ a ≤ 1 := by
  obtain ⟨w, rfl⟩ := hf a
  constructor
  · refine (witnessQ_min w).trans ?_
    unfold push
    exact Finset.single_le_sum (fun u _ => witnessQ_isPMF.nonneg u) (by simp)
  · have hpmf := isPMF_push (f := f) witnessQ_isPMF
    have hle : push f witnessQ (f w) ≤ mass (push f witnessQ) := by
      unfold mass
      exact Finset.single_le_sum (fun b _ => hpmf.nonneg b) (Finset.mem_univ _)
    simpa [hpmf.total] using hle

private theorem pushed_nH_bounds {γ : Type*} [Fintype γ] [DecidableEq γ]
    (f : Fin 2 × Cell → γ) (hf : Function.Surjective f) :
    nHLo (push f witnessQ) ≤ nH (push f witnessQ) ∧
      nH (push f witnessQ) ≤ nHHi (push f witnessQ) := by
  apply nH_bounds
  · intro a
    exact Or.inr (push_range f hf a).1
  · intro a
    exact (push_range f hf a).2

noncomputable def softUpperNat : ℝ :=
  nHHi (push (fun w : Fin 2 × Cell => (w.2.1, w.1)) witnessQ) +
  nHHi (push (fun w : Fin 2 × Cell => (w.2.2, w.1)) witnessQ) -
  nHLo (push (fun w : Fin 2 × Cell => (w.2.1, w.2.2, w.1)) witnessQ) -
  nHLo (push (fun w : Fin 2 × Cell => w.1) witnessQ) +
  nHHi (push (fun w : Fin 2 × Cell => (w.1, w.2.2)) witnessQ) +
  nHHi (push (fun w : Fin 2 × Cell => (w.2.1, w.2.2)) witnessQ) -
  nHLo (push (fun w : Fin 2 × Cell => (w.1, w.2.1, w.2.2)) witnessQ) -
  nHLo (push (fun w : Fin 2 × Cell => w.2.2) witnessQ) +
  nHHi (push (fun w : Fin 2 × Cell => (w.1, w.2.1)) witnessQ) +
  nHHi (push (fun w : Fin 2 × Cell => (w.2.2, w.2.1)) witnessQ) -
  nHLo (push (fun w : Fin 2 × Cell => (w.1, w.2.2, w.2.1)) witnessQ) -
  nHLo (push (fun w : Fin 2 × Cell => w.2.1) witnessQ)

theorem soft_score_upper : Real.log 2 * softWitness.score ≤ softUpperNat := by
  rw [log_two_mul_score_eq_scoreNat, softWitness_joint]
  have hXL := pushed_nH_bounds (fun w : Fin 2 × Cell => (w.2.1, w.1))
    (by rintro ⟨x, v⟩; exact ⟨(v, (x, 0)), rfl⟩)
  have hYL := pushed_nH_bounds (fun w : Fin 2 × Cell => (w.2.2, w.1))
    (by rintro ⟨y, v⟩; exact ⟨(v, (0, y)), rfl⟩)
  have hXYL := pushed_nH_bounds (fun w : Fin 2 × Cell => (w.2.1, w.2.2, w.1))
    (by rintro ⟨x, y, v⟩; exact ⟨(v, (x, y)), rfl⟩)
  have hL := pushed_nH_bounds (fun w : Fin 2 × Cell => w.1)
    (by intro v; exact ⟨(v, (0, 0)), rfl⟩)
  have hLY := pushed_nH_bounds (fun w : Fin 2 × Cell => (w.1, w.2.2))
    (by rintro ⟨v, y⟩; exact ⟨(v, (0, y)), rfl⟩)
  have hXY := pushed_nH_bounds (fun w : Fin 2 × Cell => (w.2.1, w.2.2))
    (by rintro ⟨x, y⟩; exact ⟨(0, (x, y)), rfl⟩)
  have hLXY := pushed_nH_bounds (fun w : Fin 2 × Cell => (w.1, w.2.1, w.2.2))
    (by rintro ⟨v, x, y⟩; exact ⟨(v, (x, y)), rfl⟩)
  have hY := pushed_nH_bounds (fun w : Fin 2 × Cell => w.2.2)
    (by intro y; exact ⟨(0, (0, y)), rfl⟩)
  have hLX := pushed_nH_bounds (fun w : Fin 2 × Cell => (w.1, w.2.1))
    (by rintro ⟨v, x⟩; exact ⟨(v, (x, 0)), rfl⟩)
  have hYX := pushed_nH_bounds (fun w : Fin 2 × Cell => (w.2.2, w.2.1))
    (by rintro ⟨y, x⟩; exact ⟨(0, (x, y)), rfl⟩)
  have hLYX := pushed_nH_bounds (fun w : Fin 2 × Cell => (w.1, w.2.2, w.2.1))
    (by rintro ⟨v, y, x⟩; exact ⟨(v, (x, y)), rfl⟩)
  have hX := pushed_nH_bounds (fun w : Fin 2 × Cell => w.2.1)
    (by intro x; exact ⟨(0, (x, 0)), rfl⟩)
  unfold scoreNat softUpperNat
  gcongr
  all_goals first
    | exact hXL.2 | exact hYL.2 | exact hXYL.1 | exact hL.1
    | exact hLY.2 | exact hXY.2 | exact hLXY.1 | exact hY.1
    | exact hLX.2 | exact hYX.2 | exact hLYX.1 | exact hX.1

end StochToDet1948
