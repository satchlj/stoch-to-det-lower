import StochToDet1948.Bound

namespace StochToDet1948

open Finset
open scoped BigOperators Matrix
open stoch_to_det

def pNum : Fin 5 → Fin 5 → ℕ := ![
  ![19665023912, 2575249244, 1528257211, 830654671, 281711446],
  ![2575249244, 1038378422, 1027262224, 917855303, 830654671],
  ![1528257211, 1027262224, 1067845169, 1027262225, 1528257211],
  ![830654671, 917855303, 1027262224, 1038378422, 2575249244],
  ![281711446, 830654671, 1528257211, 2575249244, 19665023912]]

def kNum : Fin 5 → Fin 5 → ℕ := ![
  ![1090104081260, 1043862865648, 1006051802671, 946319762125, 549755762493],
  ![1043862882393, 827125008491, 698607373928, 549755665383, 153191766230],
  ![1006051802671, 698607373928, 549755726768, 400904062487, 93459736052],
  ![946319787590, 549755667078, 400904062487, 272386404640, 55648690692],
  ![549755760798, 153191790882, 93459747167, 55648715897, 9407539452]]

def priceNum : Fin 5 → Fin 5 → ℕ := ![
  ![6374039601558702, 1764639017934421, 1286124639456662, 750630158814164, 302279427603981],
  ![1764639017934421, 843809756690415, 862548268809481, 824883232080930, 750630158814164],
  ![1286124639456662, 862548268809481, 882743302118158, 862548268809481, 1286124639456662],
  ![750630158814164, 824883232080930, 862548268809481, 843809756690415, 1764639017934421],
  ![302279427603981, 750630158814164, 1286124639456662, 1764639017934421, 6374039601558702]]

noncomputable def witnessP (w : Cell) : ℝ := pNum w.1 w.2 / 68719476736
noncomputable def witnessK (w : Cell) : ℝ := kNum w.1 w.2 / 1099511627776
noncomputable def witnessPrice (w : Cell) : ℝ :=
  priceNum w.1 w.2 / 4503599627370496 * Real.log 2

noncomputable def witnessQ (w : Fin 2 × Cell) : ℝ :=
  witnessP w.2 * if w.1 = 0 then 1 - witnessK w.2 else witnessK w.2

private theorem witnessP_nonneg (w : Cell) : 0 ≤ witnessP w := by
  rcases w with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [witnessP, pNum]

theorem witnessP_isPMF : IsPMF witnessP := by
  constructor
  · exact witnessP_nonneg
  · norm_num [mass, witnessP, pNum, Fintype.sum_prod_type, Fin.sum_univ_succ]

private theorem witnessK_mem (w : Cell) : witnessK w ∈ Set.Icc (0 : ℝ) 1 := by
  rcases w with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [witnessK, kNum]

theorem witnessQ_isPMF : IsPMF witnessQ := by
  constructor
  · rintro ⟨v, w⟩
    have hp := witnessP_nonneg w
    rcases witnessK_mem w with ⟨hk0, hk1⟩
    fin_cases v <;> simp [witnessQ] <;> nlinarith
  · norm_num [mass, witnessQ, witnessP, witnessK, pNum, kNum,
      Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem witnessQ_marginal (w : Cell) : ∑ v, witnessQ (v, w) = witnessP w := by
  simp [witnessQ, Fin.sum_univ_succ]
  ring

private theorem witnessQ_prior_pos (v : Fin 2) : 0 < jointPrior witnessQ v := by
  fin_cases v <;>
    norm_num [jointPrior, witnessQ, witnessP, witnessK, pNum, kNum,
      Fintype.sum_prod_type, Fin.sum_univ_succ]

noncomputable def softWitness : Latent witnessP :=
  latentOfJoint witnessP witnessQ witnessQ_isPMF witnessQ_prior_pos witnessQ_marginal

@[simp] theorem softWitness_joint : softWitness.joint = witnessQ :=
  latentOfJoint_joint witnessP witnessQ witnessQ_isPMF witnessQ_prior_pos witnessQ_marginal

end StochToDet1948
