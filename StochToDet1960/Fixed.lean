import StochToDet1960.Data
import StochToDet1948.Certificate
import Mathlib.Data.Rat.Floor

namespace StochToDet1960

open Finset
open scoped BigOperators Matrix
open StochToDet1948

def probDen : ℕ := 281474976710656
def fpScale : ℕ := 1125899906842624
def priceDen : ℕ := 1099511627776

def priceNum : Fin 12 → Fin 12 → ℕ := ![
  ![1568321519538, 303300189479, 176332631798, 193983538817, 75627495036, 90629449793, 62934946794, 73955071686, 77463514485, 94653429674, 63454501917, 55056014595],
  ![303300189479, 67398960481, 51031481801, 49257673681, 30060049866, 30757257161, 29438588340, 29762837778, 47594145295, 48712828803, 56457115618, 63454501917],
  ![176332631798, 51031481801, 44397430086, 44334757109, 25829088458, 26999966312, 25658208973, 26020690707, 41491744127, 42194161446, 48712828803, 94653429674],
  ![193983538817, 49257673681, 44334757109, 43768376620, 26155804881, 26581997164, 25561591435, 25632917007, 41535221463, 41491744127, 47594145295, 77463514485],
  ![75627495036, 30060049866, 25829088458, 26155804881, 15565475714, 15425457011, 15011818167, 15526801645, 25632917007, 26020690707, 29762837778, 73955071686],
  ![90629449793, 30757257161, 26999966312, 26581997164, 15425457011, 15827733735, 15419675287, 15011818167, 25561591435, 25658208973, 29438588340, 62934946794],
  ![62934946794, 29438588340, 25658208973, 25561591435, 15011818167, 15419675287, 15827733735, 15425457011, 26581997164, 26999966312, 30757257161, 90629449793],
  ![73955071686, 29762837778, 26020690707, 25632917007, 15526801645, 15011818167, 15425457011, 15565475714, 26155804881, 25829088458, 30060049866, 75627495036],
  ![77463514485, 47594145295, 41491744127, 41535221463, 25632917007, 25561591435, 26581997164, 26155804881, 43768376620, 44334757109, 49257673681, 193983538817],
  ![94653429674, 48712828803, 42194161446, 41491744127, 26020690707, 25658208973, 26999966312, 25829088458, 44334757109, 44397430086, 51031481801, 176332631798],
  ![63454501917, 56457115618, 48712828803, 47594145295, 29762837778, 29438588340, 30757257161, 30060049866, 49257673681, 51031481801, 67398960481, 303300189479],
  ![55056014595, 63454501917, 94653429674, 77463514485, 73955071686, 62934946794, 90629449793, 75627495036, 193983538817, 176332631798, 303300189479, 1568321519538]
]

def pRat (w : Cell) : ℚ := pNum w.1 w.2 / probDen
def priceRat (w : Cell) : ℚ := priceNum w.1 w.2 / priceDen

def floorNat (q : ℚ) : ℕ := Int.toNat ⌊q⌋
def ceilNat (q : ℚ) : ℕ := Int.toNat ⌈q⌉

def entropyLoN (n : ℕ) : ℕ :=
  floorNat (negMulLogLoRat (n / probDen) * fpScale)

def priceHiN (i j : Fin 12) : ℕ :=
  ceilNat (priceRat (i, j) * logHiNearRat 2 * fpScale)

def log2LoN : ℕ := floorNat (logLoNearRat 2 * fpScale)

def ln4MassLoN (n : ℕ) : ℕ := 2 * (n * log2LoN / probDen)

def logLowerRat (x : ℚ) : ℚ :=
  logLoNearRat (2 ^ bucketRat x * x) - bucketRat x * logHiNearRat 2

def tangentSlopeN (lo hi : Nat) : Int :=
  ⌊(logLowerRat ((lo + hi : ℚ) / (2 * probDen)) + 1) * fpScale⌋

def tangentConstantN (lo hi : Nat) : Int :=
  -⌈((lo + hi : ℚ) / (2 * probDen)) * fpScale⌉

def rowNum (i : Fin 12) (s : ℕ) : ℕ :=
  ∑ j : Fin 12, if s.testBit j then pNum i j else 0

def rowPriceN (i : Fin 12) (s : ℕ) : ℕ :=
  ∑ j : Fin 12, if s.testBit j then priceHiN i j else 0

def get (a : Array ℕ) (i : ℕ) : ℕ := a[i]!

def rowPTableData : Array ℕ :=
  Array.ofFn fun q : Fin 49152 => rowNum ⟨q / 4096, by omega⟩ (q % 4096)

def rowHTableData : Array ℕ :=
  Array.ofFn fun q : Fin 49152 => entropyLoN (rowNum ⟨q / 4096, by omega⟩ (q % 4096))

def rowPriceTableData : Array ℕ :=
  Array.ofFn fun q : Fin 49152 => rowPriceN ⟨q / 4096, by omega⟩ (q % 4096)

noncomputable def witnessPrice (w : Cell) : ℝ :=
  (priceNum w.1 w.2 : ℝ) / priceDen * Real.log 2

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

theorem floorNat_le (q : ℚ) (hq : 0 ≤ q) : (floorNat q : ℚ) ≤ q := by
  change (⌊q⌋₊ : ℚ) ≤ q
  exact Nat.floor_le hq

theorem le_ceilNat (q : ℚ) : q ≤ (ceilNat q : ℚ) := by
  change q ≤ (⌈q⌉₊ : ℚ)
  exact Nat.le_ceil q

theorem entropyLoN_sound (n : ℕ) (hn0 : n = 0 ∨ 4294967296 ≤ n)
    (hn1 : n ≤ probDen) :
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
    have hcast : ((q : ℚ) : ℝ) =
        negMulLogAutoLo ((n : ℝ) / probDen) * fpScale := by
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

theorem priceHiN_sound (i j : Fin 12) :
    witnessPrice (i, j) ≤ (priceHiN i j : ℝ) / fpScale := by
  have hp : 0 ≤ (priceRat (i, j) : ℝ) := by
    rw [Rat.cast_nonneg]
    unfold priceRat
    positivity
  have hlog := (log_near_bounds (x := (2 : ℝ)) (by norm_num) (by norm_num)).2
  have hmul := mul_le_mul_of_nonneg_left hlog hp
  have hc := le_ceilNat (priceRat (i, j) * logHiNearRat 2 * fpScale)
  have hcR : (priceRat (i, j) : ℝ) * logHiNear 2 * fpScale ≤
      (priceHiN i j : ℝ) := by
    have hc' : (((priceRat (i, j) * logHiNearRat 2 * fpScale : ℚ)) : ℝ) ≤
        (ceilNat (priceRat (i, j) * logHiNearRat 2 * fpScale) : ℝ) := by
      exact_mod_cast hc
    simpa [priceHiN] using hc'
  unfold witnessPrice
  calc
    (priceNum i j : ℝ) / priceDen * Real.log 2 =
        (priceRat (i, j) : ℝ) * Real.log 2 := by simp [priceRat]
    _ ≤ (priceRat (i, j) : ℝ) * logHiNear 2 := hmul
    _ ≤ (priceHiN i j : ℝ) / fpScale := by
      apply (le_div_iff₀ (by norm_num [fpScale] : (0 : ℝ) < fpScale)).2
      simpa [mul_assoc] using hcR

theorem rowNum_range (i : Fin 12) (s : Fin 4096) :
    (rowNum i s = 0 ∨ 4294967296 ≤ rowNum i s) ∧ rowNum i s ≤ probDen := by
  native_decide +revert

theorem pNum_range (i j : Fin 12) :
    (pNum i j = 0 ∨ 4294967296 ≤ pNum i j) ∧ pNum i j ≤ probDen := by
  native_decide +revert

theorem pNum_min (i j : Fin 12) : 4294967296 ≤ pNum i j := by
  native_decide +revert

theorem price_densityN (i j : Fin 12) :
    priceHiN i j ≤ 2 * entropyLoN (pNum i j) + ln4MassLoN (pNum i j) := by
  native_decide +revert

end StochToDet1960
