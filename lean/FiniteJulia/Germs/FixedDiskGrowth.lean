import FiniteJulia.Germs.PowerWeights
import FiniteJulia.Coefficients.ExponentialEnvelope
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Filter Finset Metric Set Topology
open scoped BigOperators Real

namespace FiniteJulia

noncomputable section

/-- On a sufficiently small fixed disk, even the weighted sum of absolute
Julia coefficients is negligible at every exponent strictly above `1.97`. -/
theorem fixed_disk_weighted_little_o :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 1.97 < r →
      Tendsto (fun n : ℕ =>
        (∑ k ∈ range (n + 1), ‖(juliaPoly n).coeff k‖ * d^k) / (n : ℝ)^r)
        atTop (𝓝 0) := by
  obtain ⟨C, hC, hcoeff⟩ := julia_coeff_power_bound
  have hCpos := zero_lt_one.trans_le hC
  let d := 1 / (2 * C)
  have hd : 0 < d := by dsimp [d]; positivity
  have hCd : C * d = 1 / 2 := by dsimp [d]; field_simp
  refine ⟨d, hd, fun r hr => ?_⟩
  let W (n : ℕ) := 1 + (n : ℝ)^2 * defectAverage n
  have htop : Tendsto (fun n : ℕ => 2 * (W n / (n : ℝ)^r)) atTop (𝓝 0) := by
    simpa [W] using (defect_prefactor_little_o hr).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (.of_forall fun _ => div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hW : 0 ≤ W n :=
    add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (defectAverage_nonneg n))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ k ∈ range (n + 1), W n * (1 / 2 : ℝ)^k := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ (C^k * W n) * d^k :=
          mul_le_mul_of_nonneg_right (hcoeff n hn k) (pow_nonneg hd.le _)
        _ = _ := by rw [mul_right_comm, ← mul_pow, hCd, mul_comm]
    _ = W n * (∑ k ∈ range (n + 1), (1 / 2 : ℝ)^k) := by rw [mul_sum]
    _ ≤ 2 * W n := (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hW).trans_eq (mul_comm _ _)

/-- At the exponent of the compact estimate, the normalized evaluations
tend uniformly to zero on a fixed disk about the origin. -/
theorem fixed_disk_uniform_little_o :
    ∃ d : ℝ, 0 < d ∧ TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) => juliaEval n z / ((n : ℝ)^ρ : ℝ))
      (fun _ => 0) atTop (closedBall 0 d) := by
  obtain ⟨d, hd, hsum⟩ := fixed_disk_weighted_little_o
  refine ⟨d, hd, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [(hsum ρ rate_lower).eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  apply lt_of_le_of_lt _ hn
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [juliaEval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system _).1)]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun k _ => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) _) (norm_nonneg _)

/-- The local residual bound transports the normalized decay to a fixed disk
about `1`. -/
theorem fixed_disk_one_uniform_little_o :
    ∃ d : ℝ, 0 < d ∧ TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) => juliaEval n z / ((n : ℝ)^ρ : ℝ))
      (fun _ => 0) atTop (closedBall 1 d) := by
  obtain ⟨d, hd, hzero⟩ := fixed_disk_uniform_little_o
  obtain ⟨e, he, hres⟩ := unconditional_residual_disk
  have hlog : ContinuousAt Complex.log (1 : ℂ) :=
    continuousAt_clog Complex.one_mem_slitPlane
  have hpre : ∀ᶠ z : ℂ in 𝓝 1, Complex.log z ∈ ball (0 : ℂ) (min d e) :=
    hlog.eventually (by
      simpa only [Complex.log_one] using (ball_mem_nhds (0 : ℂ) (lt_min hd he)))
  have hne : ∀ᶠ z : ℂ in 𝓝 1, z ≠ 0 :=
    isOpen_ne.eventually_mem (by norm_num : (1 : ℂ) ≠ 0)
  have hnorm : ∀ᶠ z : ℂ in 𝓝 1, ‖z‖ < 2 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.mp (hpre.and (hne.and hnorm))
  refine ⟨δ, hδ, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    Metric.tendstoUniformlyOn_iff.mp hzero _ hε',
    Metric.tendstoUniformlyOn_iff.mp hres _ hε'] with n hn hz0 hzr z hz
  obtain ⟨hlogz, hzne, hnz⟩ := hball hz
  let w := Complex.log z
  have hw₀ : w ∈ closedBall (0 : ℂ) d :=
    mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hlogz).le.trans (min_le_left _ _))
  have hwᵣ : w ∈ closedBall (0 : ℂ) e :=
    mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hlogz).le.trans (min_le_right _ _))
  have hpow : 1 ≤ (n : ℝ)^ρ :=
    Real.one_le_rpow (by exact_mod_cast hn) (zero_lt_one.trans upperFixedPoint_spec.rate_gt_one).le
  have hE : juliaEval n z = z * (residual (juliaEval n) w + juliaEval n w) := by
    dsimp [w, residual]
    rw [Complex.exp_neg, Complex.exp_log hzne, sub_add_cancel, ← mul_assoc,
      mul_inv_cancel₀ hzne, one_mul]
  have h₀ := hz0 w hw₀
  have hᵣ := hzr w hwᵣ
  rw [dist_comm, dist_zero_right] at h₀ hᵣ ⊢
  have hᵣ' : ‖residual (juliaEval n) w / ((n : ℝ)^ρ : ℝ)‖ < ε / 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hpow)]
    exact (div_le_self (norm_nonneg _) hpow).trans_lt hᵣ
  rw [hE, mul_div_assoc, add_div, norm_mul]
  calc
    _ ≤ ‖z‖ * (‖residual (juliaEval n) w / ((n : ℝ)^ρ : ℝ)‖ +
        ‖juliaEval n w / ((n : ℝ)^ρ : ℝ)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ 2 * (‖residual (juliaEval n) w / ((n : ℝ)^ρ : ℝ)‖ +
        ‖juliaEval n w / ((n : ℝ)^ρ : ℝ)‖) :=
      mul_le_mul_of_nonneg_right hnz.le (by positivity)
    _ < ε := by linarith

end
end FiniteJulia
