import StochToDet1948.Numerics
import Std.Tactic

namespace StochToDet1948

open Finset
open scoped BigOperators
open stoch_to_det

def pRat (w : Cell) : ℚ := pNum w.1 w.2 / 68719476736
def priceRat (w : Cell) : ℚ := priceNum w.1 w.2 / 4503599627370496

def logSeriesRat (y : ℚ) : ℚ :=
  2 * ∑ i ∈ Finset.range 16, y ^ (2 * i + 1) / (2 * (i : ℚ) + 1)

def logLoNearRat (x : ℚ) : ℚ := logSeriesRat ((x - 1) / (x + 1))
def logHiNearRat (x : ℚ) : ℚ :=
  let y := (x - 1) / (x + 1)
  logSeriesRat y + 2 * (y ^ 33 / (1 - y ^ 2))

def bucketRat (x : ℚ) : ℕ :=
  if 1 / 2 ≤ x then 1 else if 1 / 4 ≤ x then 2 else
  if 1 / 8 ≤ x then 3 else if 1 / 16 ≤ x then 4 else
  if 1 / 32 ≤ x then 5 else if 1 / 64 ≤ x then 6 else
  if 1 / 128 ≤ x then 7 else if 1 / 256 ≤ x then 8 else
  if 1 / 512 ≤ x then 9 else if 1 / 1024 ≤ x then 10 else
  if 1 / 2048 ≤ x then 11 else if 1 / 4096 ≤ x then 12 else
  if 1 / 8192 ≤ x then 13 else if 1 / 16384 ≤ x then 14 else
  if 1 / 32768 ≤ x then 15 else 16

def negMulLogLoRat (x : ℚ) : ℚ :=
  if x = 0 then 0 else
    -x * (logHiNearRat ((2 : ℚ) ^ bucketRat x * x) - bucketRat x * logLoNearRat 2)

def negMulLogHiRat (x : ℚ) : ℚ :=
  if x = 0 then 0 else
    -x * (logLoNearRat ((2 : ℚ) ^ bucketRat x * x) - bucketRat x * logHiNearRat 2)

def rowMassRat (a : Cell → Bool) (i : Fin 5) : ℚ :=
  ∑ j, if a (i, j) then pRat (i, j) else 0

def colMassRat (a : Cell → Bool) (j : Fin 5) : ℚ :=
  ∑ i, if a (i, j) then pRat (i, j) else 0

def totalMassRat (a : Cell → Bool) : ℚ :=
  ∑ w, if a w then pRat w else 0

def cutLowerRat (a : Cell → Bool) : ℚ :=
  2 * ∑ i, negMulLogLoRat (rowMassRat a i) +
  2 * ∑ j, negMulLogLoRat (colMassRat a j) -
  negMulLogHiRat (totalMassRat a)

def priceMassRat (a : Cell → Bool) : ℚ :=
  (∑ w, if a w then priceRat w else 0) * logHiNearRat 2

end StochToDet1948
