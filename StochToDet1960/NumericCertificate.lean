import StochToDet1960.Numerics
import StochToDet1960.LPSound

namespace StochToDet1960

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open Finset
open scoped BigOperators
open stoch_to_det
open StochToDet1948

def qRat (w : Fin 2 × Cell) : ℚ := qNum w.1 w.2.1 w.2.2 / probDen

def pushRat {Ω γ : Type*} [Fintype Ω] [Fintype γ] [DecidableEq γ]
    (f : Ω → γ) (q : Ω → ℚ) (a : γ) : ℚ := ∑ w with f w = a, q w

def nHLoRat {α : Type*} [Fintype α] (q : α → ℚ) : ℚ :=
  ∑ a, negMulLogLoRat (q a)

def nHHiRat {α : Type*} [Fintype α] (q : α → ℚ) : ℚ :=
  ∑ a, negMulLogHiRat (q a)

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

noncomputable def hardLowerNat : ℝ :=
  (∑ w : Cell, priceRat w) * logLoNear 2 - nHHi witnessP -
    nHHi (mX witnessP) - nHHi (mY witnessP)

@[simp] theorem cast_negMulLogHiRat (x : ℚ) :
    ((negMulLogHiRat x : ℚ) : ℝ) = negMulLogAutoHi (x : ℝ) := by
  by_cases hx : x = 0
  · simp [hx, negMulLogHiRat, negMulLogAutoHi]
  · have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx
    simp [negMulLogHiRat, negMulLogAutoHi, negMulLogHi, hx, hxR,
      cast_bucketRat, cast_logLoNearRat, cast_logHiNearRat]

@[simp] theorem cast_pRat (w : Cell) : ((pRat w : ℚ) : ℝ) = witnessP w := by
  simp [pRat, witnessP, probDen]

@[simp] theorem cast_qRat (w : Fin 2 × Cell) : ((qRat w : ℚ) : ℝ) = witnessQ w := by
  simp [qRat, witnessQ, probDen]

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
  simp only [cast_nHLoRat, cast_nHHiRat, cast_push_qRat]

theorem cast_hardLowerRat : ((hardLowerRat : ℚ) : ℝ) = hardLowerNat := by
  unfold hardLowerRat hardLowerNat
  push_cast
  simp only [cast_logLoNearRat, cast_nHHiRat, cast_pRat, cast_push_pRat]
  rfl

theorem numerical_gap_rat : (196 / 100 : ℚ) * softUpperRat < hardLowerRat := by
  native_decide

theorem numerical_gap_1960073_rat :
    (1960073 / 1000000 : ℚ) * softUpperRat < hardLowerRat := by
  native_decide

theorem numerical_gap_1960073002187_rat :
    (1960073002187 / 1000000000000 : ℚ) * softUpperRat < hardLowerRat := by
  native_decide

theorem numerical_gap : (196 / 100 : ℝ) * softUpperNat < hardLowerNat := by
  rw [← cast_softUpperRat, ← cast_hardLowerRat]
  have h : ((((196 / 100 : ℚ) * softUpperRat : ℚ)) : ℝ) <
      (hardLowerRat : ℝ) := by
    exact_mod_cast numerical_gap_rat
  norm_num only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] at h
  convert h using 1 <;> norm_num

theorem numerical_gap_1960073 :
    (1960073 / 1000000 : ℝ) * softUpperNat < hardLowerNat := by
  rw [← cast_softUpperRat, ← cast_hardLowerRat]
  have h : ((((1960073 / 1000000 : ℚ) * softUpperRat : ℚ)) : ℝ) <
      (hardLowerRat : ℝ) := by
    exact_mod_cast numerical_gap_1960073_rat
  norm_num only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] at h
  convert h using 1 <;> norm_num

theorem numerical_gap_1960073002187 :
    (1960073002187 / 1000000000000 : ℝ) * softUpperNat < hardLowerNat := by
  rw [← cast_softUpperRat, ← cast_hardLowerRat]
  have h :
      ((((1960073002187 / 1000000000000 : ℚ) * softUpperRat : ℚ)) : ℝ) <
        (hardLowerRat : ℝ) := by
    exact_mod_cast numerical_gap_1960073002187_rat
  norm_num only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] at h
  convert h using 1 <;> norm_num

theorem hardLowerNat_pos : 0 < hardLowerNat := by
  rw [← cast_hardLowerRat]
  exact_mod_cast (by native_decide : (0 : ℚ) < hardLowerRat)

end StochToDet1960
