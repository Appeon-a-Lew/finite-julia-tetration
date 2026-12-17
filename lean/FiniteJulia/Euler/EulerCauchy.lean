import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic

open Complex Metric Set MeasureTheory
open scoped Real Topology

namespace FiniteJulia

private theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    1 - w ≠ 0 := fun h => by
  have he := sub_eq_zero.mp h
  rw [← he, norm_one] at hw
  exact (lt_irrefl _ hw)

private theorem circle_avg_kernel {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun w : ℂ => 1 / ‖1 - w‖^2) 0 r = (1 - r^2)⁻¹ := by
  let φ (w : ℂ) := (1 + w) / (1 - w)
  have hφ (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) |r|) :
      DifferentiableAt ℂ φ w := by
    have hwr := mem_closedBall_zero_iff.mp hw
    rw [abs_of_pos hr] at hwr
    have hconst := (hasDerivAt_const w (1 : ℂ)).differentiableAt
    exact (hconst.add differentiableAt_id).div (hconst.sub differentiableAt_id)
      (one_sub_ne_zero_of_norm_lt_one (hwr.trans_lt hr1))
  have hφint : CircleIntegrable φ 0 r :=
    ContinuousOn.circleIntegrable' fun w hw =>
      (hφ w (sphere_subset_closedBall hw)).continuousAt.continuousWithinAt
  have havg : Real.circleAverage (fun w => (φ w).re) 0 r = 1 := by
    change Real.circleAverage (Complex.reCLM ∘ φ) 0 r = 1
    rw [Complex.reCLM.circleAverage_comp_comm hφint, circleAverage_of_differentiable_on hφ]
    simp [φ]
  have hd : 0 < 1 - r^2 := by nlinarith
  calc
    _ = Real.circleAverage (fun w => (1 - r^2)⁻¹ * (φ w).re) 0 r := by
      apply Real.circleAverage_congr_sphere
      intro w hw
      rw [abs_of_pos hr] at hw
      have hn := mem_sphere_zero_iff_norm.mp hw
      change 1 / ‖1 - w‖^2 = (1 - r^2)⁻¹ * (φ w).re
      have he : (φ w).re = (1 - r^2) / ‖1 - w‖^2 := by
        have hn' : w.re * w.re + w.im * w.im = r^2 := by
          simpa only [Complex.normSq_apply] using (Complex.normSq_eq_norm_sq w).trans
            (congrArg (fun t : ℝ => t^2) hn)
        dsimp [φ]
        rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
        congr 1
        simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im,
          Complex.one_im, zero_add, Complex.sub_im, zero_sub]
        nlinarith only [hn']
      rw [he, ← mul_div_assoc, inv_mul_cancel₀ hd.ne']
    _ = _ := by
      change Real.circleAverage (fun w => (1 - r^2)⁻¹ • (φ w).re) 0 r = _
      rw [Real.circleAverage_fun_smul, havg, smul_eq_mul, mul_one]

set_option maxHeartbeats 1000000 in
private theorem norm_taylor_le_circleAverage {f : ℂ → ℂ} {H : ℂ → ℝ} {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hH : ContinuousOn H (sphere 0 r)) (hmajor : ∀ w ∈ sphere 0 r, ‖f w‖ ≤ H w)
    (k : ℕ) :
    ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤
      Real.circleAverage H 0 r / r^k := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hd : DifferentiableOn ℂ f (closedBall 0 r) := (hf.mono hsub).differentiableOn
  have hr' : 0 < (⟨r, hr.le⟩ : NNReal) := hr
  have hc : HasFPowerSeriesAt f (cauchyPowerSeries f 0 r) 0 :=
    (hd.hasFPowerSeriesOnBall hr').hasFPowerSeriesAt
  have hcoef := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff k)
    (hc.eq_formalMultilinearSeries hc.analyticAt.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hcoef
  let Q (w : ℂ) := (w⁻¹)^k • f w
  have hQ : cauchyPowerSeries f 0 r k (fun _ => 1) = Real.circleAverage Q 0 r := by
    rw [cauchyPowerSeries_apply, Real.circleAverage_eq_circleIntegral hr.ne']
    apply congrArg (fun p : ℂ → ℂ => (2 * Real.pi * I : ℂ)⁻¹ • circleIntegral p 0 r)
    funext w
    simp only [Q, one_div, sub_zero, smul_eq_mul, inv_pow]
    ac_rfl
  rw [← hcoef]
  change ‖cauchyPowerSeries f 0 r k (fun _ => 1)‖ ≤ _
  rw [hQ]
  have hQc : ContinuousOn Q (sphere 0 r) := by
    apply ContinuousOn.smul _ (hf.continuousOn.mono (sphere_subset_closedBall.trans hsub))
    exact (continuous_id.continuousOn.inv₀ (fun w hw =>
      ne_of_mem_sphere hw hr.ne')).pow _
  have hbound (w : ℂ) (hw : w ∈ sphere 0 r) : ‖Q w‖ ≤ (r^k)⁻¹ * H w := by
    simp only [Q, norm_smul, norm_pow, norm_inv, mem_sphere_zero_iff_norm.mp hw, inv_pow]
    exact mul_le_mul_of_nonneg_left (hmajor w hw) (by positivity)
  have hmono : Real.circleAverage (fun w => ‖Q w‖) 0 r ≤
      Real.circleAverage (fun w => (r^k)⁻¹ * H w) 0 r := by
    simp only [Real.circleAverage_def, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (ContinuousOn.circleIntegrable hr.le hQc.norm)
      (ContinuousOn.circleIntegrable hr.le (continuousOn_const.mul hH))
    intro θ _
    exact hbound _ (circleMap_mem_sphere _ hr.le _)
  calc
    _ ≤ Real.circleAverage (fun w => ‖Q w‖) 0 r := by
      rw [Real.circleAverage_def, Real.circleAverage_def, norm_smul, smul_eq_mul,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le) (by positivity)
    _ ≤ _ := hmono
    _ = _ := by
      change Real.circleAverage (fun w => (r^k)⁻¹ • H w) 0 r = _
      rw [Real.circleAverage_fun_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 1000000 in
/-- A bounded holomorphic function with bounded weighted derivative gives uniformly
bounded Taylor coefficients after division by `1 - w`. -/
theorem euler_cauchy_bound {g : ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (h0 : ∀ w : ℂ, ‖w‖ < 1 → ‖g w‖ ≤ B)
    (h1 : ∀ w : ℂ, ‖w‖ < 1 → ‖(1 - w) * deriv g w‖ ≤ B) (m : ℕ) :
    ‖iteratedDeriv m (fun w : ℂ => g w / (1 - w)) 0 / (m.factorial : ℂ)‖ ≤ 32 * B := by
  let f (w : ℂ) := g w / (1 - w)
  change ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ ≤ 32 * B
  have hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := by
    intro w hw
    exact (hg w hw).div (analyticAt_const.sub analyticAt_id)
      (one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hw))
  cases m with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, f, sub_zero]
    exact (h0 0 (by simp)).trans (by linarith)
  | succ k =>
    let m := k + 1
    let r : ℝ := (m : ℝ) / ((m : ℝ) + 1)
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_pos k)
    have hm : 0 < (m : ℝ) := zero_lt_one.trans_le hm1
    have hr : 0 < r := div_pos hm (by positivity)
    have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hfd : AnalyticOnNhd ℂ (deriv f) (ball 0 1) :=
      fun w hw => (hf w hw).deriv
    let H (w : ℂ) := (2 * B) * (1 / ‖1 - w‖^2)
    have hH : ContinuousOn H (sphere (0 : ℂ) r) := by
      apply continuousOn_const.mul
      apply continuousOn_const.div (((continuous_const.sub continuous_id).norm.pow 2).continuousOn)
      intro w hw
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (one_sub_ne_zero_of_norm_lt_one
        ((mem_sphere_zero_iff_norm.mp hw).trans_lt hr1)))
    have hbound (w : ℂ) (hw : w ∈ sphere 0 r) : ‖deriv f w‖ ≤ H w := by
      have hwr : ‖w‖ < 1 := (mem_sphere_zero_iff_norm.mp hw).trans_lt hr1
      have hdg := (hg w (mem_ball_zero_iff.mpr hwr)).differentiableAt
      have hne := one_sub_ne_zero_of_norm_lt_one hwr
      have hd := (hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)
      have he : deriv f w = ((1 - w) * deriv g w + g w) / (1 - w)^2 := by
        change deriv (g / ((fun _ : ℂ => 1) - id)) w = _
        rw [deriv_div hdg hd.differentiableAt hne, hd.deriv]
        congr 1
        change deriv g w * (1 - w) - g w * (0 - 1) = _
        ring
      rw [he, norm_div, norm_pow]
      dsimp [H]
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        ((norm_add_le _ _).trans (by linarith [h1 w hwr, h0 w hwr])) (by positivity)
    have hc := norm_taylor_le_circleAverage hr hr1 hfd hH hbound k
    have hHavg : Real.circleAverage H 0 r = (2 * B) * (1 - r^2)⁻¹ := by
      change Real.circleAverage (fun w => (2 * B) • (1 / ‖(1 : ℂ) - w‖^2)) 0 r = _
      rw [Real.circleAverage_fun_smul, circle_avg_kernel hr hr1, smul_eq_mul]
    rw [hHavg] at hc
    have hinv : r⁻¹ = 1 + 1 / (m : ℝ) := by
      dsimp only [r]
      field_simp
    have hp : (r^k)⁻¹ ≤ 4 := by
      rw [← inv_pow, hinv]
      have hhalf : Real.exp (1 / 2) ≤ 2 := by
        have he := Real.exp_bound_div_one_sub_of_interval
          (x := 1 / 2) (by norm_num) (by norm_num)
        norm_num at he ⊢
        exact he
      calc
        _ ≤ Real.exp (1 / (m : ℝ))^k :=
          pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
        _ = Real.exp ((k : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
          rw [mul_one_div, div_le_one₀ hm]
          exact_mod_cast Nat.le_succ k)
        _ = Real.exp (1 / 2) * Real.exp (1 / 2) := by
          rw [← Real.exp_add]
          norm_num
        _ ≤ 2 * 2 := mul_le_mul hhalf hhalf (Real.exp_pos _).le (by norm_num)
        _ = _ := by norm_num
    have hinv2 : (1 - r^2)⁻¹ ≤ 2 * (m : ℝ) := by
      have hdiff : 1 - r = 1 / ((m : ℝ) + 1) := by
        dsimp only [r]
        field_simp
        ring
      have hdiff' : 1 - r ≤ 1 - r^2 := by
        nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1.le)]
      calc
        _ ≤ (1 - r)⁻¹ := inv_anti₀ (sub_pos.mpr hr1) hdiff'
        _ = (m : ℝ) + 1 := by rw [hdiff, one_div, inv_inv]
        _ ≤ _ := by linarith
    have hdco : ‖iteratedDeriv k (deriv f) 0 / (k.factorial : ℂ)‖ ≤ 16 * B * (m : ℝ) := by
      apply hc.trans
      rw [div_eq_mul_inv]
      calc
        _ ≤ (2 * B) * (2 * (m : ℝ)) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv2 (by positivity)) hp
            (by positivity) (by positivity)
        _ = _ := by ring
    have hfac : (((k + 1).factorial : ℕ) : ℂ) = (k.factorial : ℂ) * (m : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    rw [iteratedDeriv_succ', hfac, ← div_div, norm_div, Complex.norm_natCast, div_le_iff₀ hm]
    exact hdco.trans (by nlinarith [mul_nonneg hB hm.le])

end FiniteJulia
