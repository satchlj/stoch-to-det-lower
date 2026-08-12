import StochToDet1948.Fast

namespace StochToDet1948

theorem rowState_lt (m i : ℕ) : rowState m i < 32 :=
  lt_of_le_of_lt Nat.and_le_right (by decide)

theorem colState_lt (m j : ℕ) : colState m j < 32 := by
  cases h0 : m.testBit j <;> cases h1 : m.testBit (5+j) <;>
    cases h2 : m.testBit (10+j) <;> cases h3 : m.testBit (15+j) <;>
    cases h4 : m.testBit (20+j) <;> simp [colState, Nat.bit, h0, h1, h2, h3, h4]

private theorem get_ofFn {n : ℕ} (f : Fin n → ℕ) (q : ℕ) (hq : q < n) :
    get (Array.ofFn f) q = f ⟨q, hq⟩ := by
  unfold get
  rw [getElem!_pos _ _ (by simpa using hq), Array.getElem_ofFn]

private theorem div32 (i s : ℕ) (hs : s < 32) :
    (32 * i + s) / 32 = i := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs]
  omega

private theorem mod32 (i s : ℕ) (hs : s < 32) :
    (32 * i + s) % 32 = s := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

private theorem get_rowP (i s : ℕ) (hi : i < 5) (hs : s < 32) :
    get rowPTableData (32 * i + s) = rowNum ⟨i, hi⟩ s := by
  rw [rowPTableData, get_ofFn]
  · simp only [div32 i s hs, mod32 i s hs]
  · omega

private theorem get_rowH (i s : ℕ) (hi : i < 5) (hs : s < 32) :
    get rowHTableData (32 * i + s) = entropyLoN (rowNum ⟨i, hi⟩ s) := by
  rw [rowHTableData, get_ofFn]
  · simp only [div32 i s hs, mod32 i s hs]
  · omega

private theorem get_rowPrice (i s : ℕ) (hi : i < 5) (hs : s < 32) :
    get rowPriceTableData (32 * i + s) = rowPriceN ⟨i, hi⟩ s := by
  rw [rowPriceTableData, get_ofFn]
  · simp only [div32 i s hs, mod32 i s hs]
  · omega

private theorem get_colH (j s : ℕ) (hj : j < 5) (hs : s < 32) :
    get colHTableData (32 * j + s) = entropyLoN (colNum ⟨j, hj⟩ s) := by
  rw [colHTableData, get_ofFn]
  · simp only [div32 j s hs, mod32 j s hs]
  · omega

private theorem get_log (k : ℕ) (hk : k < 16384) :
    get logTableData k = negLogHiN k := by
  rw [logTableData, get_ofFn _ k hk]

theorem totalUpperNImpl_eq (x : ℕ) : totalUpperNImpl x = totalUpperN x := by
  unfold totalUpperNImpl totalUpperN
  split <;> simp_all only
  rw [get_log]
  simp

theorem checkMaskImpl_eq (m : ℕ) : checkMaskImpl m = checkMask m := by
  unfold checkMaskImpl checkMask
  split <;> simp_all only
  rw [get_rowPrice 0 _ (by decide) (rowState_lt m 0),
    get_rowPrice 1 _ (by decide) (rowState_lt m 1),
    get_rowPrice 2 _ (by decide) (rowState_lt m 2),
    get_rowPrice 3 _ (by decide) (rowState_lt m 3),
    get_rowPrice 4 _ (by decide) (rowState_lt m 4),
    get_rowP 0 _ (by decide) (rowState_lt m 0),
    get_rowP 1 _ (by decide) (rowState_lt m 1),
    get_rowP 2 _ (by decide) (rowState_lt m 2),
    get_rowP 3 _ (by decide) (rowState_lt m 3),
    get_rowP 4 _ (by decide) (rowState_lt m 4),
    get_rowH 0 _ (by decide) (rowState_lt m 0),
    get_rowH 1 _ (by decide) (rowState_lt m 1),
    get_rowH 2 _ (by decide) (rowState_lt m 2),
    get_rowH 3 _ (by decide) (rowState_lt m 3),
    get_rowH 4 _ (by decide) (rowState_lt m 4),
    get_colH 0 _ (by decide) (colState_lt m 0),
    get_colH 1 _ (by decide) (colState_lt m 1),
    get_colH 2 _ (by decide) (colState_lt m 2),
    get_colH 3 _ (by decide) (colState_lt m 3),
    get_colH 4 _ (by decide) (colState_lt m 4), totalUpperNImpl_eq]
  simp [Fin.sum_univ_succ, Nat.add_assoc]

end StochToDet1948
