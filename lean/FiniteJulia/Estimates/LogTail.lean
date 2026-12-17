import FiniteJulia.Estimates.JetRate
import Mathlib.Algebra.Field.GeomSum

open Complex Filter Finset Metric Polynomial Set Topology
open scoped BigOperators Real

namespace FiniteJulia

noncomputable section

private theorem poly_taylorCoeff (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k p.eval 0 / (k.factorial : ℂ) = p.coeff k := by
  have h (j : ℕ) : iteratedDeriv j p.eval = (derivative^[j] p).eval := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
        exact funext fun _ => (derivative^[j] p).deriv
  rw [h]
  change (derivative^[k] p).eval 0 / (k.factorial : ℂ) = p.coeff k
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    Nat.zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr (mul_comm _ _)

set_option maxHeartbeats 1000000 in
private theorem coeff_le_sphere {p : ℂ[X]} {r B : ℝ} (hr : 0 < r)
    (hB : ∀ z ∈ sphere (0 : ℂ) r, ‖p.eval z‖ ≤ B) (k : ℕ) :
    ‖p.coeff k‖ ≤ B / r^k := by
  have hd : DifferentiableOn ℂ p.eval (closedBall 0 r) := p.differentiable.differentiableOn
  have hr' : 0 < (⟨r, hr.le⟩ : NNReal) := hr
  have hc : HasFPowerSeriesAt p.eval (cauchyPowerSeries p.eval 0 r) 0 :=
    (hd.hasFPowerSeriesOnBall hr').hasFPowerSeriesAt
  have hcoef := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff k)
    (hc.eq_formalMultilinearSeries hc.analyticAt.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars, poly_taylorCoeff] at hcoef
  rw [← hcoef]
  change ‖cauchyPowerSeries p.eval 0 r k (fun _ => 1)‖ ≤ _
  rw [cauchyPowerSeries_apply]
  have h : ∀ z ∈ sphere (0 : ℂ) r,
      ‖((1 : ℂ) / (z - 0)) ^ k • (z - 0)⁻¹ • p.eval z‖ ≤ B / r^k / r := by
    intro z hz
    simp only [norm_smul, norm_pow, norm_div, norm_one, norm_inv, sub_zero,
      mem_sphere_zero_iff_norm.mp hz, div_pow, one_pow]
    calc
      _ ≤ (1 / r^k) * (r⁻¹ * B) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hB z hz) (by positivity)) (by positivity)
      _ = _ := by ring
  have hh := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le h
  convert hh using 1
  field_simp

/-- If the chosen Cauchy radius bounds the geometric growth of a coefficient
head by the degree, convergence follows from the remaining weighted tail. -/
theorem convergence_of_geometric_head {K : ℕ → ℕ} {r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hK : ∀ᶠ n : ℕ in atTop, K n ≤ n + 1)
    (hgeom : ∀ᶠ n : ℕ in atTop, (R / r)^(K n) ≤ (n : ℝ))
    (htail : Tendsto (fun n : ℕ =>
      (∑ k ∈ Ico (K n) (n + 1), ‖(juliaPoly n).coeff k‖ * R^k) / (n : ℝ)^ρ)
      atTop (𝓝 0)) : JuliaLimit upperFixedPoint kneser := by
  let F (n : ℕ) := M n / (n : ℝ)^ρ
  let G (n : ℕ) := (∑ k ∈ Ico (K n) (n + 1), ‖(juliaPoly n).coeff k‖ * R^k) / (n : ℝ)^ρ
  let t := R / r
  have ht : 1 < t := (lt_div_iff₀ hr).mpr (by simpa using hrR)
  have hFn (n : ℕ) : 0 ≤ F n := div_nonneg (circleMax_nonneg _ _) (by positivity)
  have hs : sphere (0 : ℂ) r ⊆ ball 0 R :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hrR)
  obtain ⟨C,hC⟩ := compact_estimate (isCompact_sphere (0 : ℂ) r) hs
  obtain ⟨B,hB⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (fun z hz => (kneser_chart.toAbelChart.target_analytic
      (mem_ball_zero_iff.mp (hs hz))).continuousAt.continuousWithinAt)
  let D := max 0 (max B C)
  let A := D / (t - 1)
  have hD : 0 ≤ D := le_max_left _ _
  have hA : 0 ≤ A := div_nonneg hD (sub_nonneg.mpr ht.le)
  have hρ : 1 < ρ := upperFixedPoint_spec.rate_gt_one
  have hη : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - ρ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hρ)).comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop, A * (n : ℝ)^(1 - ρ) ≤ 1 / 2 := by
    have hh := hη.const_mul A
    rw [mul_zero] at hh
    exact (hh.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      (fun _ h => h.le)
  apply kneser_chart.julia_limit
  have htop : Tendsto (fun n : ℕ => 2 * (A * (n : ℝ)^(1 - ρ) + G n)) atTop (𝓝 0) := by
    simpa using ((hη.const_mul A).add (show Tendsto G atTop (𝓝 0) from htail)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall hFn) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hK, hgeom, hsmall] with n hn hkn hgn hsm
  have hnpos : 0 < n := hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hnorm (z : ℂ) (hz : z ∈ sphere 0 r) : ‖(juliaPoly n).eval z‖ ≤ D * (1 + F n) := by
    have h := hC n hnpos z hz
    have hF : (n : ℝ)^(-ρ) * M n = F n := by
      change _ = M n / (n : ℝ)^ρ
      rw [Real.rpow_neg hnR.le, div_eq_mul_inv, mul_comm]
    rw [mul_assoc C] at h
    rw [hF] at h
    calc
      _ ≤ ‖(juliaPoly n).eval z - P z‖ + ‖P z‖ := by
        simpa using norm_add_le ((juliaPoly n).eval z - P z) (P z)
      _ ≤ C * F n + B := add_le_add h (hB z hz)
      _ ≤ D * F n + D := add_le_add
        (mul_le_mul_of_nonneg_right ((le_max_right B C).trans (le_max_right 0 _)) (hFn n))
        ((le_max_left B C).trans (le_max_right 0 _))
      _ = _ := by ring
  change t^(K n) ≤ (n : ℝ) at hgn
  have hhead : (∑ k ∈ range (K n), ‖(juliaPoly n).coeff k‖ * R^k) ≤
      A * (1 + F n) * n := by
    calc
      _ ≤ ∑ k ∈ range (K n), (D * (1 + F n)) * t^k := by
        apply sum_le_sum
        intro k _
        have h := coeff_le_sphere hr hnorm k
        calc
          _ ≤ (D * (1 + F n) / r^k) * R^k :=
            mul_le_mul_of_nonneg_right h (by positivity)
          _ = _ := by dsimp [t]; rw [div_pow]; ring
      _ = D * (1 + F n) * ((t^(K n) - 1) / (t - 1)) := by
        rw [← mul_sum, geom_sum_eq ht.ne']
      _ ≤ D * (1 + F n) * ((n : ℝ) / (t - 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith))
          (mul_nonneg hD (by linarith [hFn n]))
      _ = _ := by dsimp [A]; ring
  have hM := circleMax_le_weighted_coeff_sum (juliaPoly_system n).1 (hr.le.trans hrR.le)
  rw [← sum_range_add_sum_Ico _ hkn] at hM
  have hF : F n ≤ A * (n : ℝ)^(1 - ρ) * (1 + F n) + G n := by
    have hh := div_le_div_of_nonneg_right (hM.trans (add_le_add_right hhead _))
      (Real.rpow_nonneg hnR.le ρ)
    rw [add_div] at hh
    change F n ≤ _ + G n at hh
    calc
      _ ≤ _ := hh
      _ = _ := by
        rw [Real.rpow_sub hnR, Real.rpow_one]
        ring
  have hcross := mul_le_mul_of_nonneg_right hsm (hFn n)
  change F n ≤ _
  nlinarith only [hF, hcross]

/-- Any logarithmic head can be absorbed into the compact estimate. -/
theorem convergence_of_log_tail {K : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hK : ∀ᶠ n : ℕ in atTop, K n ≤ n + 1)
    (hlog : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ c * Real.log n)
    (htail : Tendsto (fun n : ℕ =>
      (∑ k ∈ Ico (K n) (n + 1), ‖(juliaPoly n).coeff k‖ * R^k) / (n : ℝ)^ρ)
      atTop (𝓝 0)) : JuliaLimit upperFixedPoint kneser := by
  have hR : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  let r := R / Real.exp (1 / c)
  have hr : 0 < r := div_pos hR (Real.exp_pos _)
  have hrR : r < R := div_lt_self hR (Real.one_lt_exp_iff.mpr (by positivity))
  apply convergence_of_geometric_head hr hrR hK _ htail
  filter_upwards [hlog, eventually_ge_atTop (1 : ℕ)] with n hn hpos
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hpos
  have he : R / r = Real.exp (1 / c) := by dsimp [r]; field_simp
  rw [he, ← Real.exp_nat_mul, ← Real.exp_log hnR]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (c * Real.log n) * (1 / c) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by field_simp

end
end FiniteJulia
