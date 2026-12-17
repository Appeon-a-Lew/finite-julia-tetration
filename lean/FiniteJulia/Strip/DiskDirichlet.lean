import Mathlib.Analysis.Complex.MeanValue

open Filter Metric Real Set Topology
open scoped NNReal

namespace FiniteJulia

noncomputable section

private def schwarzKernel (p z w : ℂ) : ℂ :=
  ((w - p) + (z - p)) / (w - z)

private def poissonKernel (p z w : ℂ) : ℝ :=
  (schwarzKernel p z w).re

private theorem sphere_ne_ball {p z w : ℂ} {r : ℝ} (hz : z ∈ ball p r)
    (hw : w ∈ sphere p r) : w ≠ z := by
  intro he
  exact ((mem_sphere.mp hw).not_lt) (he ▸ mem_ball.mp hz)

private theorem schwarzKernel_continuousOn {p z : ℂ} {r : ℝ} (hz : z ∈ ball p r) :
    ContinuousOn (schwarzKernel p z) (sphere p r) := by
  exact ((continuousOn_id.sub continuousOn_const).add continuousOn_const).div
    (continuousOn_id.sub continuousOn_const) (fun w hw => sub_ne_zero.mpr (sphere_ne_ball hz hw))

private theorem poissonKernel_continuousOn {p z : ℂ} {r : ℝ} (hz : z ∈ ball p r) :
    ContinuousOn (poissonKernel p z) (sphere p r) :=
  Complex.continuous_re.comp_continuousOn (schwarzKernel_continuousOn hz)

private theorem poissonKernel_eq {p z w : ℂ} {r : ℝ} (hw : w ∈ sphere p r) :
    poissonKernel p z w = (r ^ 2 - ‖z - p‖ ^ 2) / ‖w - z‖ ^ 2 := by
  let a := w - p
  let b := z - p
  have hab : a - b = w - z := by dsimp [a, b]; ring
  have ha : ‖a‖ = r := by simpa only [a, dist_eq_norm] using mem_sphere.mp hw
  unfold poissonKernel schwarzKernel
  rw [← ha, ← hab]
  change ((a + b) / (a - b)).re = (‖a‖ ^ 2 - ‖b‖ ^ 2) / ‖a - b‖ ^ 2
  rw [Complex.div_re, ← add_div]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  congr 1
  ring

private theorem poissonKernel_nonneg {p z w : ℂ} {r : ℝ} (hz : z ∈ ball p r)
    (hw : w ∈ sphere p r) : 0 ≤ poissonKernel p z w := by
  rw [poissonKernel_eq hw]
  have hz' : ‖z - p‖ < r := by simpa only [dist_eq_norm] using mem_ball.mp hz
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hz'.le _)) (sq_nonneg _)

private def diskCauchy (p : ℂ) (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    circleIntegral (fun w => (w - z)⁻¹ • f w) p r

private def diskSchwarz (p : ℂ) (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  2 * diskCauchy p r f z - circleAverage f p r

private theorem diskSchwarz_analytic {p : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : ContinuousOn f (sphere p r)) :
    AnalyticOnNhd ℂ (diskSchwarz p r f) (ball p r) := by
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hR : 0 < R := hr
  have hC : AnalyticOnNhd ℂ (diskCauchy p r f) (ball p r) := by
    simpa only [diskCauchy, Metric.emetric_ball_nnreal] using
      (hasFPowerSeriesOn_cauchy_integral (R := R) (hf.circleIntegrable hr.le) hR).analyticOnNhd
  exact (analyticOnNhd_const.mul hC).sub analyticOnNhd_const

private theorem avg_schwarzKernel_mul {p z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∈ ball p r)
    {f : ℂ → ℂ} (hf : ContinuousOn f (sphere p r)) :
    circleAverage (fun w => schwarzKernel p z w * f w) p r = diskSchwarz p r f z := by
  let H (w : ℂ) := (w - p) / (w - z) * f w
  have hH : ContinuousOn H (sphere p r) :=
    ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
      (fun w hw => sub_ne_zero.mpr (sphere_ne_ball hz hw))).mul hf
  have hC : circleAverage H p r = diskCauchy p r f z := by
    rw [circleAverage_eq_circleIntegral hr.ne', diskCauchy]
    congr 1
    apply circleIntegral.integral_congr hr.le
    intro w hw
    have hw₀ : w - p ≠ 0 :=
      sub_ne_zero.mpr (ne_of_mem_sphere hw hr.ne')
    simp only [H, smul_eq_mul]
    rw [div_eq_mul_inv, ← mul_assoc ((w - p)⁻¹), ← mul_assoc, inv_mul_cancel₀ hw₀, one_mul]
  have hEq : EqOn (fun w => schwarzKernel p z w * f w)
      ((fun w => (2 : ℂ) • H w) - f) (sphere p |r|) := by
    intro w hw
    rw [abs_of_pos hr] at hw
    simp only [Pi.sub_apply, H, smul_eq_mul, schwarzKernel]
    field_simp [sub_ne_zero.mpr (sphere_ne_ball hz hw)]
    ring
  rw [circleAverage_congr_sphere hEq,
    circleAverage_sub ((continuousOn_const.smul hH).circleIntegrable hr.le)
      (hf.circleIntegrable hr.le), circleAverage_fun_smul, smul_eq_mul, hC, diskSchwarz]

private theorem diskSchwarz_re {p z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∈ ball p r)
    {f : ℂ → ℝ} (hf : ContinuousOn f (sphere p r)) :
    (diskSchwarz p r (fun w => (f w : ℂ)) z).re =
      circleAverage (fun w => f w * poissonKernel p z w) p r := by
  have hfc : ContinuousOn (fun w => (f w : ℂ)) (sphere p r) :=
    Complex.continuous_ofReal.comp_continuousOn hf
  rw [← avg_schwarzKernel_mul hr hz hfc]
  have he := Complex.reCLM.circleAverage_comp_comm
    (((schwarzKernel_continuousOn hz).mul hfc).circleIntegrable hr.le)
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, poissonKernel, mul_comm] using he.symm

private theorem poissonKernel_average {p z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∈ ball p r) :
    circleAverage (poissonKernel p z) p r = 1 := by
  have he := diskSchwarz_re hr hz (f := fun _ => 1) continuousOn_const
  have hC : diskCauchy p r (fun _ => (1 : ℂ)) z = 1 :=
    (differentiable_const (1 : ℂ)).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz
  simpa [diskSchwarz, hC, circleAverage_const, show (2 : ℝ) - 1 = 1 by norm_num] using he.symm

private theorem diskSchwarz_near_boundary {p x : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℝ} (hf : ContinuousOn f (sphere p r)) (hx : x ∈ sphere p r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ball p r, dist z x < δ →
      dist (diskSchwarz p r (fun w => (f w : ℂ)) z).re (f x) < ε := by
  obtain ⟨ρ, hρ, hfnear⟩ := Metric.continuousWithinAt_iff.mp (hf x hx)
    (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := (isCompact_sphere p r).exists_bound_of_continuousOn
    (hf.sub (continuousOn_const (c := f x)))
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  let E (z : ℂ) : ℝ := M * ((r ^ 2 - ‖z - p‖ ^ 2) / (ρ / 2) ^ 2)
  have hEc : ContinuousAt E x := by
    unfold E
    fun_prop
  have hEx : E x = 0 := by
    have hxr : ‖x - p‖ = r := by simpa only [dist_eq_norm] using mem_sphere.mp hx
    simp [E, hxr]
  have hEnear : ∀ᶠ z in 𝓝 x, E z < ε / 3 :=
    hEc.eventually_lt continuousAt_const (by rw [hEx]; positivity)
  obtain ⟨σ, hσ, hσE⟩ := Metric.eventually_nhds_iff.mp hEnear
  refine ⟨min (ρ / 2) σ, lt_min (half_pos hρ) hσ, ?_⟩
  intro z hz hzx
  have hzxρ : dist z x < ρ / 2 := hzx.trans_le (min_le_left _ _)
  have hEz : E z < ε / 3 := hσE (hzx.trans_le (min_le_right _ _))
  have hzr : ‖z - p‖ < r := by simpa only [dist_eq_norm] using mem_ball.mp hz
  have hnum : 0 ≤ r ^ 2 - ‖z - p‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hzr.le _)
  have hE₀ : 0 ≤ E z := mul_nonneg hM₀ (div_nonneg hnum (sq_nonneg _))
  have hP := poissonKernel_continuousOn hz
  have hmass (c : ℝ) : circleAverage (fun w => c * poissonKernel p z w) p r = c := by
    change circleAverage (fun w => c • poissonKernel p z w) p r = c
    rw [circleAverage_fun_smul, poissonKernel_average hr hz, smul_eq_mul, mul_one]
  let G (w : ℂ) := (f w - f x) * poissonKernel p z w
  have hGc : ContinuousOn G (sphere p r) := (hf.sub continuousOn_const).mul hP
  have hG : (diskSchwarz p r (fun w => (f w : ℂ)) z).re - f x = circleAverage G p r := by
    rw [diskSchwarz_re hr hz hf, ← hmass (f x), ← circleAverage_sub
      ((hf.mul hP).circleIntegrable hr.le) ((continuousOn_const.mul hP).circleIntegrable hr.le)]
    congr 1
    ext w
    exact (sub_mul _ _ _).symm
  have hpoint (w : ℂ) (hw : w ∈ sphere p r) :
      |G w| - (ε / 3) * poissonKernel p z w ≤ E z := by
    have hPw := poissonKernel_nonneg hz hw
    change |(f w - f x) * poissonKernel p z w| - _ ≤ _
    rw [abs_mul, abs_of_nonneg hPw]
    by_cases hwx : dist w x < ρ
    · have hfsmall : |f w - f x| < ε / 3 := by
        simpa only [Real.dist_eq] using hfnear hw hwx
      exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hfsmall.le hPw)).trans hE₀
    · have hdist : ρ / 2 ≤ ‖w - z‖ := by
        have htriangle := dist_triangle w z x
        rw [dist_eq_norm w z] at htriangle
        linarith [le_of_not_gt hwx]
      have hPle : poissonKernel p z w ≤ (r ^ 2 - ‖z - p‖ ^ 2) / (ρ / 2) ^ 2 := by
        rw [poissonKernel_eq hw]
        exact div_le_div_of_nonneg_left hnum (sq_pos_of_pos (half_pos hρ))
          (pow_le_pow_left₀ (half_pos hρ).le hdist 2)
      have hfM : |f w - f x| ≤ M := by simpa only [Real.norm_eq_abs] using hM w hw
      have hprod : |f w - f x| * poissonKernel p z w ≤ E z :=
        mul_le_mul hfM hPle hPw hM₀
      exact (sub_le_self _ (mul_nonneg (by positivity) hPw)).trans hprod
  have hAbs : CircleIntegrable (fun w => |G w|) p r :=
    (continuous_abs.comp_continuousOn hGc).circleIntegrable hr.le
  have hScaled : CircleIntegrable (fun w => (ε / 3) * poissonKernel p z w) p r :=
    (continuousOn_const.mul hP).circleIntegrable hr.le
  have havg := circleAverage_mono_on_of_le_circle
    (f := (fun w => |G w|) - fun w => (ε / 3) * poissonKernel p z w)
    (a := E z) (hAbs.sub hScaled) (fun w hw => hpoint w (by rwa [abs_of_pos hr] at hw))
  rw [circleAverage_sub hAbs hScaled, hmass] at havg
  rw [Real.dist_eq, hG]
  have habs : |circleAverage G p r| ≤ circleAverage (fun w => |G w|) p r :=
    abs_circleAverage_le_circleAverage_abs
  linarith

private theorem diskSchwarz_dirichlet {p : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ}
    (hf : ContinuousOn f (sphere p r)) :
    ∃ u : ℂ → ℝ, ContinuousOn u (closedBall p r) ∧ EqOn u f (sphere p r) ∧
      EqOn (fun z => (diskSchwarz p r (fun w => (f w : ℂ)) z).re) u (ball p r) := by
  classical
  let F := diskSchwarz p r (fun w => (f w : ℂ))
  have hF : AnalyticOnNhd ℂ F (ball p r) :=
    diskSchwarz_analytic hr (Complex.continuous_ofReal.comp_continuousOn hf)
  let u (z : ℂ) := if z ∈ ball p r then (F z).re else f z
  have huf : EqOn u f (sphere p r) := by
    intro z hz
    have hz' : z ∉ ball p r := by rw [mem_ball, mem_sphere.mp hz]; exact lt_irrefl _
    simp only [u, if_neg hz']
  have huF : EqOn (fun z => (F z).re) u (ball p r) := by
    intro z hz
    simp only [u, if_pos hz]
  refine ⟨u, ?_, huf, huF⟩
  intro x hx
  by_cases hxb : x ∈ ball p r
  · have hcont : ContinuousAt (fun z => (F z).re) x :=
      Complex.continuous_re.continuousAt.comp (hF x hxb).continuousAt
    have hxNear : ∀ᶠ z in 𝓝 x, z ∈ ball p r := isOpen_ball.mem_nhds hxb
    exact (hcont.congr (hxNear.mono fun _ hz => huF hz)).continuousWithinAt
  · have hxs : x ∈ sphere p r :=
      mem_sphere.mpr (le_antisymm (mem_closedBall.mp hx) (le_of_not_gt (mem_ball.not.mp hxb)))
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hinside⟩ := diskSchwarz_near_boundary hr hf hxs hε
    obtain ⟨ρ, hρ, hsphere⟩ := Metric.continuousWithinAt_iff.mp (hf x hxs) ε hε
    refine ⟨min δ ρ, lt_min hδ hρ, ?_⟩
    intro z hz hzx
    rw [huf hxs]
    by_cases hzb : z ∈ ball p r
    · rw [← huF hzb]
      exact hinside z hzb (hzx.trans_le (min_le_left _ _))
    · have hzs : z ∈ sphere p r :=
        mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz) (le_of_not_gt (mem_ball.not.mp hzb)))
      rw [huf hzs]
      exact hsphere hzs (hzx.trans_le (min_le_right _ _))

/-- Continuous real boundary values on a circle have a continuous extension to
its closed disk that is the real part of a holomorphic function in the interior. -/
theorem disk_dirichlet {p : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ}
    (hf : ContinuousOn f (sphere p r)) :
    ∃ (u : ℂ → ℝ) (F : ℂ → ℂ), ContinuousOn u (closedBall p r) ∧
      EqOn u f (sphere p r) ∧ AnalyticOnNhd ℂ F (ball p r) ∧
      EqOn (fun z => (F z).re) u (ball p r) := by
  obtain ⟨u, hc, huf, huF⟩ := diskSchwarz_dirichlet hr hf
  exact ⟨u, _, hc, huf, diskSchwarz_analytic hr (Complex.continuous_ofReal.comp_continuousOn hf), huF⟩

private theorem circleAverage_mono_sphere {p : ℂ} {t : ℝ} {f g : ℂ → ℝ} (ht : 0 < t)
    (hf : CircleIntegrable f p t) (hg : CircleIntegrable g p t)
    (hle : ∀ w ∈ sphere p t, f w ≤ g w) :
    circleAverage f p t ≤ circleAverage g p t := by
  have hbound (w : ℂ) (hw : w ∈ sphere p |t|) : (f - g) w ≤ 0 := by
    rw [abs_of_pos ht] at hw
    exact sub_nonpos.mpr (hle w hw)
  have hd := circleAverage_mono_on_of_le_circle (f := f - g) (hf.sub hg) hbound
  rw [circleAverage_sub hf hg] at hd
  exact sub_nonpos.mp hd

/-- Nonnegative continuous boundary data has a nonnegative Dirichlet
extension controlled on concentric smaller disks by its boundary average. -/
theorem disk_dirichlet_nonneg_bound {p : ℂ} {t : ℝ} (ht : 0 < t) {f : ℂ → ℝ}
    (hf : ContinuousOn f (sphere p t)) (hf₀ : ∀ w ∈ sphere p t, 0 ≤ f w) :
    ∃ (u : ℂ → ℝ) (F : ℂ → ℂ), ContinuousOn u (closedBall p t) ∧
      EqOn u f (sphere p t) ∧ AnalyticOnNhd ℂ F (ball p t) ∧
      EqOn (fun z => (F z).re) u (ball p t) ∧ (∀ z ∈ ball p t, 0 ≤ u z) ∧
      ∀ {r : ℝ}, r < t → ∀ z ∈ closedBall p r,
        u z ≤ ((t + r) / (t - r)) * circleAverage f p t := by
  obtain ⟨u, hc, huf, huF⟩ := diskSchwarz_dirichlet ht hf
  have he (z : ℂ) (hz : z ∈ ball p t) :
      u z = circleAverage (fun w => f w * poissonKernel p z w) p t :=
    (huF hz).symm.trans (diskSchwarz_re ht hz hf)
  have hi (z : ℂ) (hz : z ∈ ball p t) :
      CircleIntegrable (fun w => f w * poissonKernel p z w) p t :=
    (hf.mul (poissonKernel_continuousOn hz)).circleIntegrable ht.le
  refine ⟨u, _, hc, huf, diskSchwarz_analytic ht (Complex.continuous_ofReal.comp_continuousOn hf),
    huF, ?_, ?_⟩
  · intro z hz
    rw [he z hz, ← circleAverage_const (0 : ℝ) p t]
    exact circleAverage_mono_sphere ht (continuousOn_const.circleIntegrable ht.le) (hi z hz)
      (fun w hw => mul_nonneg (hf₀ w hw) (poissonKernel_nonneg hz hw))
  · intro r hrt z hz
    have hz' : z ∈ ball p t := closedBall_subset_ball hrt hz
    let C := (t + r) / (t - r)
    let d := ‖z - p‖
    have hdr : d ≤ r := by simpa only [d, dist_eq_norm] using mem_closedBall.mp hz
    have hd₀ : 0 ≤ d := norm_nonneg _
    have htd : 0 < t - d := sub_pos.mpr (hdr.trans_lt hrt)
    have hC (w : ℂ) (hw : w ∈ sphere p t) : poissonKernel p z w ≤ C := by
      have hgap : t - d ≤ ‖w - z‖ := by
        have hh := dist_triangle w z p
        rw [mem_sphere.mp hw, dist_eq_norm w z, dist_eq_norm z p] at hh
        linarith only [hh, show d = ‖z - p‖ from rfl]
      rw [poissonKernel_eq hw]
      change (t ^ 2 - d ^ 2) / ‖w - z‖ ^ 2 ≤ C
      calc
        _ ≤ (t ^ 2 - d ^ 2) / (t - d) ^ 2 :=
          div_le_div_of_nonneg_left
            (sub_nonneg.mpr (pow_le_pow_left₀ hd₀ (hdr.trans hrt.le) 2)) (sq_pos_of_pos htd)
            (pow_le_pow_left₀ htd.le hgap 2)
        _ = (t + d) / (t - d) := by field_simp [htd.ne']; ring
        _ ≤ (t + r) / (t - d) :=
          div_le_div_of_nonneg_right (add_le_add_left hdr _) htd.le
        _ ≤ C :=
          div_le_div_of_nonneg_left (by linarith) (sub_pos.mpr hrt) (sub_le_sub_left hdr _)

    calc
      u z = circleAverage (fun w => f w * poissonKernel p z w) p t := he z hz'
      _ ≤ circleAverage (fun w => C * f w) p t :=
        circleAverage_mono_sphere ht (hi z hz') ((continuousOn_const.mul hf).circleIntegrable ht.le)
          (fun w hw => by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hC w hw) (hf₀ w hw))
      _ = _ := by
        change circleAverage (fun w => C • f w) p t = C • circleAverage f p t
        exact circleAverage_fun_smul

end

end FiniteJulia
