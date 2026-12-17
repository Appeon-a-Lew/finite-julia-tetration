import FiniteJulia.Selection.WeldSets
import FiniteJulia.Selection.WeldingUpperGeometry
import FiniteJulia.Estimates.Regular

/-! The logarithm of the displacement from the fixed point, in base-strip
coordinates, and its change under a principal logarithm step. -/

namespace FiniteJulia

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

noncomputable section

def baseDisplacementLog (L u : ℂ) : ℂ :=
  log (L - conj L) + (u + ((L.im : ℂ) - Real.pi) * I) - log (1 - stripBaseExp L u)

def logSlope (L z : ℂ) : ℂ := log (dslope log L z)

theorem UpperFixed.slope_log_im_neg_of_closed {L z : ℂ} (hL : UpperFixed L)
    (hz : 0 ≤ z.im) (hs : z ∈ slitPlane) : (dslope log L z).im < 0 := by
  rcases hz.eq_or_lt with hzi | hzi
  · have hzRe : 0 < z.re := (mem_slitPlane_iff.mp hs).resolve_right (by simp [← hzi])
    have hne : z ≠ L := by
      intro he
      rw [he] at hzi
      exact hL.pos.ne' hzi.symm
    let p (t : ℂ) := L + t * (z - L)
    let G (t : ℂ) := log (p t) / (z - L)
    let g (t : ℝ) := (G t).im
    have hpr (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < (p (t : ℂ)).re := by
      have hform : (p (t : ℂ)).re = (1 - t) * L.re + t * z.re := by
        simp [p, mul_re]; ring
      rw [hform]
      rcases ht.1.eq_or_lt with ht₀ | ht₀
      · simpa only [← ht₀, sub_zero, one_mul, zero_mul, add_zero] using hL.re_pos
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr ht.2) hL.re_pos.le) (mul_pos ht₀ hzRe)
    have hpi (t : ℝ) (ht : t < 1) : 0 < (p (t : ℂ)).im := by
      have hform : (p (t : ℂ)).im = (1 - t) * L.im := by
        simp [p, mul_im, ← hzi]; ring
      rw [hform]
      exact mul_pos (sub_pos.mpr ht) hL.pos
    have hD (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt g ((p (t : ℂ))⁻¹).im t := by
      have hP : HasDerivAt p (z - L) (t : ℂ) := by
        simpa only [one_mul] using ((hasDerivAt_id (t : ℂ)).mul_const (z - L)).const_add L
      have hh := ((Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl (hpr t ht)))).comp
        (t : ℂ) hP).div_const (z - L)
      have hG : HasDerivAt G (p (t : ℂ))⁻¹ (t : ℂ) := by
        simpa only [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)] using hh
      exact imCLM.hasFDerivAt.comp_hasDerivAt t hG.comp_ofReal
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope g (fun t => ((p (t : ℂ))⁻¹).im)
      zero_lt_one (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht => hD t (Ioo_subset_Icc_self ht))
    have hd : ((p (t : ℂ))⁻¹).im < 0 := by
      rw [inv_im]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (hpi t ht.2))
        (normSq_pos.mpr (slitPlane_ne_zero (mem_slitPlane_iff.mpr
          (Or.inl (hpr t (Ioo_subset_Icc_self ht))))))
    rw [he, sub_zero, div_one] at hd
    have hp₁ : p 1 = z := by dsimp [p]; ring
    have hp₀ : p 0 = L := by simp [p]
    rw [dslope_of_ne _ hne, slope_def_module, smul_eq_mul, ← div_eq_inv_mul, sub_div, sub_im]
    simpa only [g, G, ofReal_one, ofReal_zero, hp₁, hp₀] using hd
  · exact hL.log_slope_im_neg hzi

theorem UpperFixed.log_slope_re_pos_of_re_pos {L z : ℂ} (hL : UpperFixed L)
    (hz : 0 < z.re) : 0 < (dslope log L z).re := by
  have hInv {w : ℂ} (hw : 0 < w.re) : 0 < w⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hw (normSq_pos.mpr (slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inl hw))))
  rcases eq_or_ne z L with rfl | hne
  · rw [dslope_same, (Complex.hasDerivAt_log
      (mem_slitPlane_iff.mpr (Or.inl hL.re_pos))).deriv]
    exact hInv hL.re_pos
  let p (t : ℂ) := L + t * (z - L)
  let G (t : ℂ) := log (p t) / (z - L)
  let g (t : ℝ) := (G t).re
  have hP (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < (p (t : ℂ)).re := by
    have hform : (p (t : ℂ)).re = (1 - t) * L.re + t * z.re := by
      simp [p, mul_re]; ring
    rw [hform]
    rcases ht.1.eq_or_lt with ht₀ | ht₀
    · simpa only [← ht₀, sub_zero, one_mul, zero_mul, add_zero] using hL.re_pos
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) hL.re_pos.le) (mul_pos ht₀ hz)
  have hD (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt g ((p (t : ℂ))⁻¹).re t := by
    have hp : HasDerivAt p (z - L) (t : ℂ) := by
      simpa only [one_mul] using ((hasDerivAt_id (t : ℂ)).mul_const (z - L)).const_add L
    have hh := ((Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl (hP t ht)))).comp
      (t : ℂ) hp).div_const (z - L)
    have hG : HasDerivAt G (p (t : ℂ))⁻¹ (t : ℂ) := by
      simpa only [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)] using hh
    exact reCLM.hasFDerivAt.comp_hasDerivAt t hG.comp_ofReal
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope g (fun t => ((p (t : ℂ))⁻¹).re)
    zero_lt_one (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => hD t (Ioo_subset_Icc_self ht))
  have hd := hInv (hP t (Ioo_subset_Icc_self ht))
  rw [he, sub_zero, div_one] at hd
  have hp₁ : p 1 = z := by dsimp [p]; ring
  have hp₀ : p 0 = L := by simp [p]
  rw [dslope_of_ne _ hne, slope_def_module, smul_eq_mul, ← div_eq_inv_mul, sub_div, sub_re]
  simpa only [g, G, ofReal_one, ofReal_zero, hp₁, hp₀] using hd

theorem UpperFixed.logSlope_im_gt_neg_half {L z : ℂ} (hL : UpperFixed L)
    (hz : 0 < z.re) : -Real.pi / 2 < (logSlope L z).im := by
  rw [logSlope, log_im]
  simpa only [neg_div] using (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (hL.log_slope_re_pos_of_re_pos hz)))).1

theorem UpperFixed.logSlope_im {L z : ℂ} (hL : UpperFixed L)
    (hz : 0 ≤ z.im) (hs : z ∈ slitPlane) : (logSlope L z).im ∈ Ioo (-Real.pi) 0 := by
  refine ⟨neg_pi_lt_log_im _, ?_⟩
  rw [logSlope, log_im]
  exact lt_of_not_ge fun he => (hL.slope_log_im_neg_of_closed hz hs).not_ge (arg_nonneg_iff.mp he)

theorem UpperFixed.logSlope_analyticAt {L z : ℂ} (hL : UpperFixed L)
    (hz : 0 ≤ z.im) (hs : z ∈ slitPlane) : AnalyticAt ℂ (logSlope L) z :=
  (analyticAt_dslope (analyticAt_clog hs) L).clog
    (mem_slitPlane_iff.mpr (Or.inr (hL.slope_log_im_neg_of_closed hz hs).ne))

theorem UpperFixed.exp_logSlope_mul_sub {L z : ℂ} (hL : UpperFixed L)
    (hz : 0 ≤ z.im) (hs : z ∈ slitPlane) :
    exp (logSlope L z) * (z - L) = log z - L := by
  rw [logSlope, exp_log (slitPlane_ne_zero
    (mem_slitPlane_iff.mpr (Or.inr (hL.slope_log_im_neg_of_closed hz hs).ne))), mul_comm,
    ← smul_eq_mul, sub_smul_dslope, hL.log_fixed]

theorem one_sub_baseExp_re_pos {L u : ℂ} (hx : u.re ≤ 0)
    (hne : stripBaseExp L u ≠ 1) : 0 < (1 - stripBaseExp L u).re := by
  let t := stripBaseExp L u
  have hnorm : ‖t‖ ≤ 1 := by
    rw [show t = stripBaseExp L u from rfl, stripBaseExp_norm]
    exact Real.exp_le_one_iff.mpr hx
  have hr : t.re < 1 := by
    by_contra! h
    have hre := h.antisymm ((re_le_norm t).trans hnorm)
    have hi : t.im = 0 := by
      have hsq := Complex.sq_norm_sub_sq_re t
      have hn := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rw [← hre] at hsq
      nlinarith only [hsq, hn]
    exact hne (Complex.ext hre.symm hi)
  exact sub_pos.mpr hr

theorem baseDisplacementLog_analyticAt {L u : ℂ} (hx : u.re ≤ 0)
    (hne : stripBaseExp L u ≠ 1) : AnalyticAt ℂ (baseDisplacementLog L) u := by
  have ha : AnalyticAt ℂ (stripBaseExp L) u := analyticAt_cexp.comp
    (analyticAt_id.fun_add analyticAt_const)
  exact (analyticAt_const.fun_add (analyticAt_id.fun_add analyticAt_const)).fun_sub
    ((analyticAt_const.fun_sub ha).clog (mem_slitPlane_iff.mpr
      (Or.inl (one_sub_baseExp_re_pos hx hne))))

theorem UpperFixed.exp_baseDisplacementLog {L u : ℂ} (hL : UpperFixed L)
    (hne : stripBaseExp L u ≠ 1) : exp (baseDisplacementLog L u) = stripBase L u - L := by
  have hD : L - conj L ≠ 0 := by
    apply norm_pos_iff.mp
    rw [sub_conj_fixed_norm, abs_of_pos hL.pos]
    exact mul_pos zero_lt_two hL.pos
  rw [baseDisplacementLog, exp_sub, exp_add, exp_log hD, exp_log (sub_ne_zero.mpr hne.symm),
    stripBase_sub_fixed hne, stripBaseExp]

theorem baseDisplacementLog_im_difference {L u v : ℂ} (hu : u.re ≤ 0) (hv : v.re ≤ 0)
    (hnu : stripBaseExp L u ≠ 1) (hnv : stripBaseExp L v ≠ 1) :
    v.im - u.im - Real.pi < (baseDisplacementLog L v - baseDisplacementLog L u).im ∧
      (baseDisplacementLog L v - baseDisplacementLog L u).im < v.im - u.im + Real.pi := by
  have hUa := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_baseExp_re_pos hu hnu)))
  have hVa := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_baseExp_re_pos hv hnv)))
  simp only [baseDisplacementLog, sub_im, add_im, mul_I_im, sub_re, ofReal_re, log_im]
  exact ⟨by linarith only [hUa.1, hVa.2], by linarith only [hUa.2, hVa.1]⟩

theorem eq_of_exp_eq_of_im_sub_bounds {x y : ℂ} (h : exp x = exp y)
    (h₁ : -2 * Real.pi < x.im - y.im) (h₂ : x.im - y.im < 2 * Real.pi) : x = y := by
  rcases le_total x.im y.im with hxy | hyx
  · apply exp_injOn_im_Ico x.im (mem_Ico.mpr ⟨le_rfl, by linarith only [Real.pi_pos]⟩)
      (mem_Ico.mpr ⟨hxy, by linarith only [h₁]⟩) h
  · apply exp_injOn_im_Ico y.im (mem_Ico.mpr ⟨hyx, by linarith only [h₂]⟩)
      (mem_Ico.mpr ⟨le_rfl, by linarith only [Real.pi_pos]⟩) h

theorem eq_add_turn_of_exp_eq_of_im_sub_bounds {x y : ℂ} (h : exp x = exp y)
    (h₁ : 0 < x.im - y.im) (h₂ : x.im - y.im < 4 * Real.pi) : x = y + fullTurn := by
  apply eq_of_exp_eq_of_im_sub_bounds
  · rwa [exp_add, fullTurn, exp_two_pi_mul_I, mul_one]
  · rw [add_im, fullTurn_im]
    linarith only [h₁]
  · rw [add_im, fullTurn_im]
    linarith only [h₂]

theorem UpperFixed.baseDisplacementLog_step {L u v : ℂ} (hL : UpperFixed L)
    (hu : u.re < 0) (hv : v.re < 0) (hy : u.im ≤ v.im) (hy' : v.im - u.im ≤ Real.pi)
    (hp : 0 < (stripBase L u).im) (hp' : (stripBase L u).im < Real.pi)
    (he : stripBase L v = exp (stripBase L u)) :
    baseDisplacementLog L u = baseDisplacementLog L v + logSlope L (stripBase L v) := by
  have hnu := stripBaseExp_ne_one_of_re_neg (L := L) hu
  have hnv := stripBaseExp_ne_one_of_re_neg (L := L) hv
  have hvi := stripBase_is_upper hL hv
  have hsv : stripBase L v ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hvi.ne')
  have hs := hL.exp_logSlope_mul_sub hvi.le hsv
  rw [he, log_exp (by linarith only [hp, Real.pi_pos]) hp'.le] at hs
  have hex : exp (baseDisplacementLog L u) = exp (baseDisplacementLog L v + logSlope L (stripBase L v)) := by
    rw [exp_add, hL.exp_baseDisplacementLog hnu, hL.exp_baseDisplacementLog hnv,
      mul_comm, he, hs]
  have hdiff := baseDisplacementLog_im_difference hu.le hv.le hnu hnv
  rw [sub_im] at hdiff
  have hlam := hL.logSlope_im hvi.le hsv
  apply eq_of_exp_eq_of_im_sub_bounds hex
  · rw [add_im]
    linarith only [hdiff.2, hy', hlam.2]
  · rw [add_im]
    linarith only [hdiff.1, hy, hlam.1]

end
end FiniteJulia
