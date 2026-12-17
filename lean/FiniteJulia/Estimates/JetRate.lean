import FiniteJulia.Estimates.Main

open Complex Metric Polynomial Set
open scoped Real

namespace FiniteJulia

/-- The norm of each Taylor coefficient at zero is bounded by a uniform norm
bound of the function on the unit circle. -/
theorem norm_taylorCoeff_le_on_unitCircle {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hC : ∀ z ∈ sphere 0 1, ‖f z‖ ≤ C) (j : ℕ) :
    ‖iteratedDeriv j f 0 / (j.factorial : ℂ)‖ ≤ C := by
  have hc : HasFPowerSeriesAt f (cauchyPowerSeries f 0 1) 0 :=
    (hf.hasFPowerSeriesOnBall (R := 1) (by norm_num)).hasFPowerSeriesAt
  have hcoef :=
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff j)
      (hc.eq_formalMultilinearSeries hc.analyticAt.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hcoef
  rw [← hcoef]
  change ‖cauchyPowerSeries f 0 1 j (fun _ => 1)‖ ≤ C
  rw [cauchyPowerSeries_apply]
  have h : ∀ z ∈ sphere (0 : ℂ) 1, ‖((1 : ℂ) / (z - 0)) ^ j • (z - 0)⁻¹ • f z‖ ≤ C := by
    intro z hz
    simpa only [norm_smul, norm_pow, norm_div, norm_one, norm_inv, sub_zero,
      mem_sphere_zero_iff_norm.mp hz, div_one, one_pow, inv_one, one_mul] using hC z hz
  simpa only [one_mul] using
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const zero_le_one h

private theorem polynomial_iteratedDeriv_eval (p : Polynomial ℂ) (j : ℕ) :
    iteratedDeriv j p.eval = (derivative^[j] p).eval := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun _ => (derivative^[j] p).deriv

private theorem polynomial_taylorCoeff (p : Polynomial ℂ) (j : ℕ) :
    iteratedDeriv j p.eval 0 / (j.factorial : ℂ) = p.coeff j := by
  rw [polynomial_iteratedDeriv_eval]
  change (derivative^[j] p).eval 0 / (j.factorial : ℂ) = p.coeff j
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    Nat.zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  exact (div_eq_iff hj).mpr (mul_comm _ _)

/-- The compact error bound yields the same rate for each fixed coefficient. -/
theorem coeff_estimate (j : ℕ) : ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    ‖(juliaPoly n).coeff j - iteratedDeriv j P 0 / (j.factorial : ℂ)‖ ≤
      C * (n : ℝ) ^ (-ρ) * M n := by
  have hR : 1 < R := upperFixedPoint_spec.one_lt
  obtain ⟨C, hC⟩ := compact_estimate (isCompact_sphere (0 : ℂ) 1)
    (sphere_subset_closedBall.trans (closedBall_subset_ball hR))
  refine ⟨C, ?_⟩
  intro n hn
  let p := juliaPoly n
  have hP : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ P z := by
    intro z hz
    exact kneser_chart.toAbelChart.target_analytic ((mem_closedBall_zero_iff.mp hz).trans_lt hR)
  have hf : DifferentiableOn ℂ (fun z => p.eval z - P z) (closedBall 0 1) :=
    p.differentiable.differentiableOn.sub fun z hz => (hP z hz).differentiableAt.differentiableWithinAt
  have he : iteratedDeriv j (fun z => p.eval z - P z) 0 =
      iteratedDeriv j p.eval 0 - iteratedDeriv j P 0 :=
    iteratedDeriv_sub (p.differentiable.analyticAt (z := 0)).contDiffAt
      (hP _ (mem_closedBall_self zero_le_one)).contDiffAt
  have hb := norm_taylorCoeff_le_on_unitCircle hf (hC n hn) j
  rw [he, sub_div, polynomial_taylorCoeff] at hb
  exact hb

end FiniteJulia
