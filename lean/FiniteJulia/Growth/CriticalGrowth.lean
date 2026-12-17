import FiniteJulia.Welding.CriticalWelding
import FiniteJulia.Growth.WeldingObstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Unconditional obstruction on the critical disk for the finite Julia
polynomials. The bound holds for all sufficiently large degrees. -/

namespace FiniteJulia
open Metric Filter Set Topology

/-- Even a subsequence with subexponential growth on the critical
closed disk is impossible. -/
theorem julia_no_slow_critical {v : ℕ → ℕ} (hv : StrictMono v) :
    ¬ SlowOn v (juliaEval ∘ v) (closedBall 0 R) := by
  obtain ⟨_,_,_,h⟩ := critical_welding
  exact h.no_slow hv

/-- The actual maxima at radius R eventually exceed a fixed geometric
progression of ratio greater than one. -/
theorem julia_critical_exponential :
    ∃ s : ℝ, 1 < s ∧ ∀ᶠ n : ℕ in atTop, s ^ n < M n := by
  obtain ⟨_,_,_,h⟩ := critical_welding
  exact h.exponential_growth

/-- The proposed convergence on every compact subset of the open
critical disk fails for the original unaccelerated polynomials. -/
theorem julia_not_full_disk : ¬ JuliaLimit upperFixedPoint kneser := by
  obtain ⟨_,_,_,h⟩ := critical_welding
  exact h.not_juliaLimit

theorem julia_critical_superpolynomial (p : ℝ) :
    Tendsto (fun n : ℕ => M n / (n : ℝ) ^ p) atTop atTop := by
  obtain ⟨s,hs,hM⟩ := julia_critical_exponential
  have hb := (tendsto_exp_mul_div_rpow_atTop p (Real.log s) (Real.log_pos hs)).comp
    tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hb
  filter_upwards [hM] with n hn
  simp only [Function.comp_apply, mul_comm (Real.log s), Real.exp_nat_mul,
    Real.exp_log (zero_lt_one.trans hs)]
  exact div_le_div_of_nonneg_right hn.le (by positivity)

theorem julia_weighted_critical_exponential :
    ∃ s : ℝ, 1 < s ∧ ∀ᶠ n : ℕ in atTop, s ^ n <
      ∑ j ∈ Finset.range (n + 1), ‖(juliaPoly n).coeff j‖ * R ^ j := by
  obtain ⟨s,hs,hp⟩ := julia_critical_exponential
  refine ⟨s,hs,hp.mono fun n hn => hn.trans_le ?_⟩
  exact circleMax_le_weighted_coeff_sum (juliaPoly_system n).1 (norm_nonneg _)

theorem julia_no_quadratic_coeff_bound :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ n j : ℕ, ‖(juliaPoly n).coeff j‖ * R ^ j ≤
      C * ((j : ℝ) + 1) ^ 2 := by
  rintro ⟨C,hC,h⟩
  exact julia_not_full_disk (convergence_of_quadratic hC h).1

end FiniteJulia
