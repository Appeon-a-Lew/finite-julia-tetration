import FiniteJulia.Estimates.StripDescent
import FiniteJulia.Estimates.EndBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Complex Filter Metric Set
open scoped Topology

namespace FiniteJulia
noncomputable section

/-- The logarithm of the linearizing coordinate on the disk side of the upper tip. -/
def tipLog (L : ℂ) (χ : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.log ((z - L) / (-L)) + Complex.log (-L) + Complex.log (dslope χ L z)

private theorem tip_ne_zero {L : ℂ} (hL : UpperFixed L) : L ≠ 0 := by
  intro h
  simpa [h] using hL.pos

private theorem disk_tip_ratio_re_pos {L z : ℂ} (hL : UpperFixed L) (hz : z ∈ disk L) :
    0 < ((z - L) / (-L)).re := by
  have h : (z - L) / (-L) = 1 - z / L := by
    field_simp [tip_ne_zero hL]
    ring
  have hzN : ‖z‖ < ‖L‖ := hz
  have hrat : ‖z / L‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (tip_ne_zero hL))]
    exact hzN
  rw [h, Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt hrat)

private theorem disk_ne_tip {L z : ℂ} (hz : z ∈ disk L) : z ≠ L := by
  rintro rfl
  change ‖z‖ < ‖z‖ at hz
  exact (lt_irrefl _) hz

private theorem tendsto_dslope_one {L : ℂ} {χ : ℂ → ℂ} (hχ : AnalyticAt ℂ χ L)
    (hd : deriv χ L = 1) : Tendsto (dslope χ L) (𝓝 L) (𝓝 1) := by
  simpa only [dslope_same, hd] using (analyticAt_dslope hχ L).continuousAt.tendsto

private theorem eventually_dslope_re_pos {L : ℂ} {χ : ℂ → ℂ} (hχ : AnalyticAt ℂ χ L)
    (hd : deriv χ L = 1) : ∀ᶠ z in 𝓝 L, 0 < (dslope χ L z).re := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (tendsto_dslope_one hχ hd).eventually (ho.eventually_mem (by simp))

theorem tipLog_analytic {L : ℂ} {χ : ℂ → ℂ} (hL : UpperFixed L)
    (hχ : AnalyticAt ℂ χ L) (hd : deriv χ L = 1) :
    ∀ᶠ z in 𝓝[disk L] L, AnalyticAt ℂ (tipLog L χ) z := by
  filter_upwards [eventually_mem_nhdsWithin,
    (analyticAt_dslope hχ L).eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (eventually_dslope_re_pos hχ hd).filter_mono nhdsWithin_le_nhds] with z hz hs hsre
  have hr := Complex.mem_slitPlane_iff.mpr (Or.inl (disk_tip_ratio_re_pos hL hz))
  have hsr := Complex.mem_slitPlane_iff.mpr (Or.inl hsre)
  have ha₀ : AnalyticAt ℂ (fun w => w - L) z := by fun_prop
  have ha : AnalyticAt ℂ (fun w => (w - L) / (-L)) z :=
    ha₀.fun_div analyticAt_const (neg_ne_zero.mpr (tip_ne_zero hL))
  exact ((ha.clog hr).add analyticAt_const).add (hs.clog hsr)

theorem tipLog_exp {L : ℂ} {χ : ℂ → ℂ} (hL : UpperFixed L) (hχ : AnalyticAt ℂ χ L)
    (hχ₀ : χ L = 0) (hd : deriv χ L = 1) :
    ∀ᶠ z in 𝓝[disk L] L, Complex.exp (tipLog L χ z) = χ z := by
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_dslope_re_pos hχ hd).filter_mono nhdsWithin_le_nhds] with z hz hs
  have hu := slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl (disk_tip_ratio_re_pos hL hz)))
  have hv := slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl hs))
  have hLne := neg_ne_zero.mpr (tip_ne_zero hL)
  rw [tipLog, Complex.exp_add, Complex.exp_add, Complex.exp_log hu, Complex.exp_log hLne,
    div_mul_cancel₀ _ hLne, Complex.exp_log hv]
  simpa only [smul_eq_mul, hχ₀, sub_zero] using sub_smul_dslope χ L z

private theorem log_neg_tip_im {L : ℂ} (hL : UpperFixed L) :
    (Complex.log (-L)).im = L.im - Real.pi := by
  have h := Complex.log_exp (x := L) (by linarith [hL.pos, Real.pi_pos])
    (by linarith [hL.lt, Real.pi_pos])
  rw [hL.fixed] at h
  have harg : L.arg = L.im := (Complex.log_im L).symm.trans (congrArg Complex.im h)
  rw [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hL.pos, harg]

private theorem tipLog_im_bounds {L : ℂ} {χ : ℂ → ℂ} (hL : UpperFixed L)
    (hχ : AnalyticAt ℂ χ L) (hd : deriv χ L = 1) :
    ∀ᶠ z in 𝓝[disk L] L, -2 * Real.pi < (tipLog L χ z).im ∧
      (tipLog L χ z).im < Real.pi := by
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_dslope_re_pos hχ hd).filter_mono nhdsWithin_le_nhds] with z hz hs
  have hr := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (disk_tip_ratio_re_pos hL hz)))
  have hsr := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs))
  simp only [tipLog, Complex.add_im, log_neg_tip_im hL, Complex.log_im]
  exact ⟨by linarith [hr.1, hsr.1, hL.pos], by linarith [hr.2, hsr.2, hL.lt, Real.pi_pos]⟩

theorem tipLog_eq_of_lift {L : ℂ} {χ : ℂ → ℂ} (hL : UpperFixed L)
    (hχ : AnalyticAt ℂ χ L) (hχ₀ : χ L = 0) (hd : deriv χ L = 1) :
    ∀ᶠ z in 𝓝[disk L] L, ∀ u : ℂ, -Real.pi < u.im → u.im < 0 →
      χ z = Complex.exp u → tipLog L χ z = u := by
  filter_upwards [tipLog_im_bounds hL hχ hd, tipLog_exp hL hχ hχ₀ hd] with z hz hze
  intro u hu₁ hu₂ hu
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hze.trans hu)
  have hki : (tipLog L χ z).im = u.im + (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.add_im, Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
  have hkl : (-1 : ℝ) < (k : ℝ) := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2 * Real.pi)
    linarith [hz.1]
  have hku : (k : ℝ) < 1 := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2 * Real.pi)
    linarith [hz.2]
  have hkl' : (-1 : ℤ) < k := by exact_mod_cast hkl
  have hku' : k < (1 : ℤ) := by exact_mod_cast hku
  have hk₀ : k = 0 := by omega
  simpa [hk₀] using hk

theorem stripFrequency_re_eq_beta {L : ℂ} : (stripFrequency L).re = beta L := by
  simp [stripFrequency, beta, Complex.div_re, Complex.mul_re, Complex.mul_im,
    Complex.normSq_eq_norm_sq]

theorem tipLog_stripExp_bound {L : ℂ} {χ : ℂ → ℂ} (hL : UpperFixed L)
    (hχ : AnalyticAt ℂ χ L) (hd : deriv χ L = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[disk L] L,
      ‖stripExp L (tipLog L χ z)‖ ≤ C * ‖z - L‖ ^ beta L := by
  let c := (stripFrequency L).im
  let C := Real.exp (beta L * Real.log 2 + |c| * (2 * Real.pi))
  refine ⟨C, Real.exp_pos _, ?_⟩
  have hds := (tendsto_dslope_one hχ hd).norm.eventually
    (gt_mem_nhds (show ‖(1 : ℂ)‖ < 2 by norm_num))
  filter_upwards [eventually_mem_nhdsWithin, hds.filter_mono nhdsWithin_le_nhds,
    (eventually_dslope_re_pos hχ hd).filter_mono nhdsWithin_le_nhds, tipLog_im_bounds hL hχ hd]
    with z hz hzds hzre hzim
  have hz₀ := sub_ne_zero.mpr (disk_ne_tip hz)
  have hdz := norm_pos_iff.mpr hz₀
  have hds₀ := norm_pos_iff.mpr (slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl hzre)))
  have hRe : (tipLog L χ z).re = Real.log ‖z - L‖ + Real.log ‖dslope χ L z‖ := by
    rw [tipLog]
    simp only [Complex.add_re, Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hz₀)
      (norm_ne_zero_iff.mpr (neg_ne_zero.mpr (tip_ne_zero hL))), sub_add_cancel]
  have hb : 0 ≤ beta L := by linarith [hL.beta_gt_two]
  have himAbs : |(tipLog L χ z).im| ≤ 2 * Real.pi :=
    abs_le.mpr ⟨by linarith [hzim.1], by linarith [hzim.2, Real.pi_pos]⟩
  have hIm : -c * (tipLog L χ z).im ≤ |c| * (2 * Real.pi) := by
    calc
      -c * (tipLog L χ z).im ≤ |c| * |(tipLog L χ z).im| := by
        rw [← abs_mul, neg_mul]
        exact neg_le_abs _
      _ ≤ _ := mul_le_mul_of_nonneg_left himAbs (abs_nonneg _)
  have hE : Real.exp (beta L * Real.log ‖dslope χ L z‖ - c * (tipLog L χ z).im) ≤ C := by
    apply Real.exp_le_exp.mpr
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hds₀ hzds.le) hb
    linarith
  calc
    ‖stripExp L (tipLog L χ z)‖ = ‖z - L‖ ^ beta L *
        Real.exp (beta L * Real.log ‖dslope χ L z‖ - c * (tipLog L χ z).im) := by
      rw [stripExp, Complex.norm_exp, Complex.mul_re, stripFrequency_re_eq_beta, hRe, mul_add,
        add_sub_assoc, Real.exp_add, Real.rpow_def_of_pos hdz, mul_comm (beta L) (Real.log ‖z - L‖)]
    _ ≤ C * ‖z - L‖ ^ beta L :=
      (mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq (mul_comm _ _)

theorem tipLog_stripExp_tendsto {L : ℂ} {χ : ℂ → ℂ} (hL : UpperFixed L)
    (hχ : AnalyticAt ℂ χ L) (hd : deriv χ L = 1) :
    Tendsto (fun z => stripExp L (tipLog L χ z)) (𝓝[disk L] L) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := tipLog_stripExp_bound hL hχ hd
  apply squeeze_zero_norm' hC
  have hb : 0 < beta L := by linarith [hL.beta_gt_two]
  have hc : Continuous (fun z : ℂ => C * ‖z - L‖ ^ beta L) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
      (fun _ => Or.inr hb.le))
  simpa only [sub_self, norm_zero, Real.zero_rpow hb.ne', mul_zero] using
    (hc.tendsto L).mono_left (nhdsWithin_le_nhds (s := disk L))

theorem tipLog_deriv_bound {L : ℂ} {χ : ℂ → ℂ} (hL : UpperFixed L)
    (hχ : AnalyticAt ℂ χ L) (hd : deriv χ L = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[disk L] L,
      ‖deriv (tipLog L χ) z‖ * ‖z - L‖ ≤ C := by
  let K : ℂ → ℂ := fun z => Complex.log (dslope χ L z)
  have hK : AnalyticAt ℂ K L := (analyticAt_dslope hχ L).clog (by simpa only [dslope_same, hd] using
    Complex.one_mem_slitPlane)
  let C := ‖deriv K L‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1 + C, by positivity, ?_⟩
  have hc := hK.deriv.continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one ‖deriv K L‖))
  filter_upwards [eventually_mem_nhdsWithin, hc.filter_mono nhdsWithin_le_nhds,
    hK.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds L zero_lt_one)] with z hz hzK hKz hball
  have hz₀ := sub_ne_zero.mpr (disk_ne_tip hz)
  have hdz := norm_pos_iff.mpr hz₀
  have hdist : ‖z - L‖ ≤ 1 := le_of_lt (by simpa only [mem_ball, dist_eq_norm] using hball)
  have hA : HasDerivAt (fun w : ℂ => (w - L) / (-L)) ((-L)⁻¹) z := by
    simpa only [one_div] using ((hasDerivAt_id z).sub_const L).div_const (-L)
  have hB : HasDerivAt (fun w : ℂ => Complex.log ((w - L) / (-L))) (z - L)⁻¹ z := by
    have hh := hA.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (disk_tip_ratio_re_pos hL hz)))
    convert hh using 1
    field_simp [tip_ne_zero hL, hz₀]
  have heq : deriv (tipLog L χ) z = (z - L)⁻¹ + deriv K z :=
    ((hB.add_const (Complex.log (-L))).add hKz.differentiableAt.hasDerivAt).deriv
  have hKbound : ‖deriv K z‖ < C := hzK
  calc
    ‖deriv (tipLog L χ) z‖ * ‖z - L‖ ≤ (‖(z - L)⁻¹‖ + ‖deriv K z‖) * ‖z - L‖ := by
      rw [heq]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
    _ = 1 + ‖deriv K z‖ * ‖z - L‖ := by
      rw [add_mul, norm_inv, inv_mul_cancel₀ hdz.ne']
    _ ≤ 1 + C := by
      exact add_le_add_left ((mul_le_mul hKbound.le hdist (norm_nonneg _) hC.le).trans_eq (mul_one _)) 1

end
end FiniteJulia
