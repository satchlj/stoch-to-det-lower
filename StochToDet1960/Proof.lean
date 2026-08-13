import StochToDet1960.ProofBase
import StochToDet1960.LPCoverage0_150

namespace StochToDet1960

open stoch_to_det

theorem witnessPrice_valid : DualValid witnessP witnessPrice :=
  witnessPrice_valid_of_large_cover (by
    intro n hlo hhi left right
    exact certificateRegions0_150_covers n
      (by simpa [probDen] using hlo) (by simpa [probDen] using hhi) left right)

theorem lower_bound_196 :
    (196 / 100 : ℝ) ≤ T witnessP / tau witnessP :=
  lower_bound_196_of_dual witnessPrice_valid

theorem exists_lower_bound_196 :
    ∃ p : Fin 12 × Fin 12 → ℝ, IsPMF p ∧
      (196 / 100 : ℝ) ≤ T p / tau p :=
  ⟨witnessP, witnessP_isPMF, lower_bound_196⟩

theorem lower_bound_1960073 :
    (1960073 / 1000000 : ℝ) ≤ T witnessP / tau witnessP :=
  lower_bound_1960073_of_dual witnessPrice_valid

theorem exists_lower_bound_1960073 :
    ∃ p : Fin 12 × Fin 12 → ℝ, IsPMF p ∧
      (1960073 / 1000000 : ℝ) ≤ T p / tau p :=
  ⟨witnessP, witnessP_isPMF, lower_bound_1960073⟩

theorem lower_bound_1960073002187 :
    (1960073002187 / 1000000000000 : ℝ) ≤ T witnessP / tau witnessP :=
  lower_bound_1960073002187_of_dual witnessPrice_valid

theorem exists_lower_bound_1960073002187 :
    ∃ p : Fin 12 × Fin 12 → ℝ, IsPMF p ∧
      (1960073002187 / 1000000000000 : ℝ) ≤ T p / tau p :=
  ⟨witnessP, witnessP_isPMF, lower_bound_1960073002187⟩

end StochToDet1960
