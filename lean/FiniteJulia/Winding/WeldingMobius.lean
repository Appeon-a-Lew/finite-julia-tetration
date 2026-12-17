import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Field.Lemmas

/-! The rotated Möbius coordinate and its local logarithms at the welding seam. -/

open Bornology Complex Filter Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

/-- The unit-circle point sent to zero by the welding coordinate. -/
noncomputable def weldingUnit (δ : ℝ) : ℂ := exp ((δ : ℂ) * I)

/-- The rotated Möbius coordinate on the upper half-plane. -/
noncomputable def weldingMobius (δ : ℝ) (w : ℂ) : ℂ :=
  (conj (weldingUnit δ) * w - 1) / (w - conj (weldingUnit δ))

/-- The same coordinate in the chart at infinity, with its value filled in at zero. -/
noncomputable def weldingMobiusAtInfinity (δ : ℝ) (w : ℂ) : ℂ :=
  (conj (weldingUnit δ) - w) / (1 - conj (weldingUnit δ) * w)

theorem weldingUnit_im (δ : ℝ) : (weldingUnit δ).im = Real.sin δ := by
  rw [weldingUnit, exp_im, mul_I_re, ofReal_im, neg_zero, Real.exp_zero, one_mul,
    mul_I_im, ofReal_re]

theorem weldingUnit_norm (δ : ℝ) : ‖weldingUnit δ‖ = 1 := by
  rw [weldingUnit, norm_exp, mul_I_re, ofReal_im, neg_zero, Real.exp_zero]

theorem weldingUnit_conj (δ : ℝ) : conj (weldingUnit δ) = exp (-(δ : ℂ) * I) := by
  rw [weldingUnit, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, neg_mul]

private theorem weldingUnit_conj_mul (δ : ℝ) : conj (weldingUnit δ) * weldingUnit δ = 1 := by
  rw [mul_comm, mul_conj', weldingUnit_norm, ofReal_one, one_pow]

private theorem weldingUnit_conj_im_neg {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    (conj (weldingUnit δ)).im < 0 := by
  rw [conj_im, weldingUnit_im]
  exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hδ hπ)

private theorem welding_den_ne {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ}
    (hw : 0 ≤ w.im) : w - conj (weldingUnit δ) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  rw [h] at hw
  exact (weldingUnit_conj_im_neg hδ hπ).not_ge hw

private theorem welding_deriv_num_ne {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    1 - conj (weldingUnit δ)^2 ≠ 0 := by
  intro hz
  have hsq : conj (weldingUnit δ)^2 = 1 := (sub_eq_zero.mp hz).symm
  have he := (sq_eq_one_iff.mp hsq)
  rcases he with he | he
  · have hi := weldingUnit_conj_im_neg hδ hπ
    rw [he, one_im] at hi
    exact (lt_irrefl _ hi)
  · have hi := weldingUnit_conj_im_neg hδ hπ
    rw [he, neg_im, one_im, neg_zero] at hi
    exact (lt_irrefl _ hi)

theorem weldingMobius_analyticAt {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ}
    (hw : 0 ≤ w.im) : AnalyticAt ℂ (weldingMobius δ) w :=
  ((analyticAt_const.fun_mul analyticAt_id).fun_sub analyticAt_const).div
    (analyticAt_id.fun_sub analyticAt_const) (welding_den_ne hδ hπ hw)

theorem weldingMobius_deriv {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ}
    (hw : 0 ≤ w.im) :
    deriv (weldingMobius δ) w =
      (1 - conj (weldingUnit δ)^2) / (w - conj (weldingUnit δ))^2 := by
  let c := conj (weldingUnit δ)
  have ha : HasDerivAt (fun z : ℂ => c * z - 1) c w := by
    simpa only [mul_one] using ((hasDerivAt_id w).const_mul c).sub_const 1
  have hb : HasDerivAt (fun z : ℂ => z - c) 1 w := (hasDerivAt_id w).sub_const c
  have h := (ha.div hb (welding_den_ne hδ hπ hw)).deriv
  change deriv (weldingMobius δ) w = _ at h
  rw [h]
  congr 1
  change c * (w - c) - (c * w - 1) * 1 = 1 - c^2
  ring

theorem weldingMobius_deriv_ne_zero {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ}
    (hw : 0 ≤ w.im) : deriv (weldingMobius δ) w ≠ 0 := by
  rw [weldingMobius_deriv hδ hπ hw]
  exact div_ne_zero (welding_deriv_num_ne hδ hπ) (pow_ne_zero _ (welding_den_ne hδ hπ hw))

@[simp] theorem weldingMobius_at_unit (δ : ℝ) : weldingMobius δ (weldingUnit δ) = 0 := by
  rw [weldingMobius, weldingUnit_conj_mul, sub_self, zero_div]

@[simp] theorem weldingMobius_at_zero (δ : ℝ) : weldingMobius δ 0 = weldingUnit δ := by
  have hu : conj (weldingUnit δ) ≠ 0 := norm_ne_zero_iff.mp
    (by rw [norm_conj, weldingUnit_norm]; exact one_ne_zero)
  rw [weldingMobius, mul_zero, zero_sub, zero_sub, neg_div_neg_eq]
  exact (div_eq_iff hu).mpr (by rw [mul_comm, weldingUnit_conj_mul])

theorem weldingMobius_at_one {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    weldingMobius δ 1 = -1 := by
  have hd : 1 - conj (weldingUnit δ) ≠ 0 := welding_den_ne hδ hπ (by simp)
  rw [weldingMobius, mul_one, div_eq_iff hd]
  ring

theorem weldingMobius_at_neg_one {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    weldingMobius δ (-1) = 1 := by
  have hd : -1 - conj (weldingUnit δ) ≠ 0 := welding_den_ne hδ hπ (by simp)
  rw [weldingMobius, div_eq_iff hd]
  ring

theorem weldingMobius_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ}
    (hw : 0 ≤ w.im) : weldingMobius δ w = 0 ↔ w = weldingUnit δ := by
  rw [weldingMobius, div_eq_zero_iff, or_iff_left (welding_den_ne hδ hπ hw), sub_eq_zero]
  have hc : conj (weldingUnit δ) ≠ 0 := norm_ne_zero_iff.mp
    (by rw [norm_conj, weldingUnit_norm]; exact one_ne_zero)
  rw [← weldingUnit_conj_mul δ]
  exact mul_right_inj' hc

theorem weldingMobius_norm (δ : ℝ) (w : ℂ) :
    ‖weldingMobius δ w‖ = ‖w - weldingUnit δ‖ / ‖w - conj (weldingUnit δ)‖ := by
  have he : conj (weldingUnit δ) * w - 1 =
      conj (weldingUnit δ) * (w - weldingUnit δ) := by rw [mul_sub, weldingUnit_conj_mul]
  rw [weldingMobius, he, norm_div, norm_mul, norm_conj, weldingUnit_norm, one_mul]

private theorem welding_norm_sq_sub (δ : ℝ) (w : ℂ) :
    ‖w - conj (weldingUnit δ)‖^2 - ‖w - weldingUnit δ‖^2 = 4 * w.im * Real.sin δ := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, conj_re, conj_im, weldingUnit_im]
  ring

theorem weldingMobius_norm_lt_one {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ}
    (hw : 0 < w.im) : ‖weldingMobius δ w‖ < 1 := by
  rw [weldingMobius_norm, div_lt_one (norm_pos_iff.mpr (welding_den_ne hδ hπ hw.le))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  apply sub_pos.mp
  rw [welding_norm_sq_sub]
  exact mul_pos (mul_pos (by norm_num) hw) (Real.sin_pos_of_pos_of_lt_pi hδ hπ)

theorem weldingMobius_norm_eq_one {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ}
    (hw : w.im = 0) : ‖weldingMobius δ w‖ = 1 := by
  have hb := welding_norm_sq_sub δ w
  rw [hw, mul_zero, zero_mul, sub_eq_zero] at hb
  rw [weldingMobius_norm, div_eq_one_iff_eq (norm_ne_zero_iff.mpr
    (welding_den_ne hδ hπ hw.ge))]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hb.symm

theorem weldingMobius_im (δ : ℝ) (w : ℂ) :
    (weldingMobius δ w).im =
      Real.sin δ * (1 - ‖w‖^2) / normSq (w - conj (weldingUnit δ)) := by
  let c := conj (weldingUnit δ)
  have hcc : c.re*c.re + c.im*c.im = 1 := by
    change normSq c = 1
    rw [normSq_eq_norm_sq, show c = conj (weldingUnit δ) from rfl, norm_conj, weldingUnit_norm, one_pow]
  have hn : w.re*w.re + w.im*w.im = ‖w‖^2 := normSq_eq_norm_sq _
  have hci : c.im = -Real.sin δ := by simp only [c, conj_im, weldingUnit_im]
  rw [weldingMobius, div_im, ← sub_div]
  congr 1
  change (c * w - 1).im * (w - c).re - (c * w - 1).re * (w - c).im =
    Real.sin δ * (1 - ‖w‖^2)
  simp only [sub_re, sub_im, mul_re, mul_im, one_im, one_re, sub_zero]
  rw [← neg_neg (Real.sin δ), ← hci]
  linear_combination -w.im * hcc + c.im * hn

theorem weldingMobius_inv (δ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    weldingMobius δ w⁻¹ = weldingMobiusAtInfinity δ w := by
  let c := conj (weldingUnit δ)
  change (c * w⁻¹ - 1) / (w⁻¹ - c) = (c - w) / (1 - c * w)
  have hnum : c * w⁻¹ - 1 = (c - w) * w⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hw]
  have hden : w⁻¹ - c = (1 - c * w) * w⁻¹ := by
    rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hw, mul_one]
  rw [hnum, hden, mul_div_mul_right _ _ (inv_ne_zero hw)]

@[simp] theorem weldingMobiusAtInfinity_zero (δ : ℝ) :
    weldingMobiusAtInfinity δ 0 = conj (weldingUnit δ) := by simp [weldingMobiusAtInfinity]

theorem weldingMobiusAtInfinity_analyticAt (δ : ℝ) :
    AnalyticAt ℂ (weldingMobiusAtInfinity δ) 0 :=
  (analyticAt_const.fun_sub analyticAt_id).div
    (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)) (by simp)

theorem weldingMobius_tendsto_infinity (δ : ℝ) :
    Tendsto (weldingMobius δ) (cocompact ℂ) (𝓝 (conj (weldingUnit δ))) := by
  rw [← Metric.cobounded_eq_cocompact]
  have hlim := ((weldingMobiusAtInfinity_analyticAt δ).continuousAt.tendsto).comp
    (tendsto_inv₀_cobounded (α := ℂ))
  rw [weldingMobiusAtInfinity_zero] at hlim
  apply hlim.congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
    with w hw
  have hne : w ≠ 0 := norm_pos_iff.mp hw
  simpa only [Function.comp_apply, inv_inv] using (weldingMobius_inv δ (inv_ne_zero hne)).symm

theorem weldingMobiusAtInfinity_deriv_ne_zero {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    deriv (weldingMobiusAtInfinity δ) 0 ≠ 0 := by
  let c := conj (weldingUnit δ)
  have ha : HasDerivAt (fun z : ℂ => c - z) (-1) 0 := by
    simpa only [zero_sub] using (hasDerivAt_const (0 : ℂ) c).sub (hasDerivAt_id 0)
  have hb : HasDerivAt (fun z : ℂ => 1 - c * z) (-c) 0 := by
    simpa only [mul_one, zero_sub] using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
      ((hasDerivAt_id 0).const_mul c)
  have hd := (ha.div hb (by simp)).deriv
  change deriv (weldingMobiusAtInfinity δ) 0 = _ at hd
  rw [hd]
  simp only [sub_zero, mul_zero, one_pow, div_one, neg_mul, one_mul]
  convert neg_ne_zero.mpr (welding_deriv_num_ne hδ hπ) using 1
  dsimp only [c]
  ring

private theorem weldingMobius_im_nonneg {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : 0 ≤ (weldingMobius δ w).im := by
  rw [weldingMobius_im]
  exact div_nonneg (mul_nonneg (Real.sin_pos_of_pos_of_lt_pi hδ hπ).le
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hw))) (normSq_nonneg _)

private theorem weldingMobius_im_nonpos {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ}
    (hw : 1 ≤ ‖w‖) : (weldingMobius δ w).im ≤ 0 := by
  rw [weldingMobius_im]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.sin_pos_of_pos_of_lt_pi hδ hπ).le
      (sub_nonpos.mpr (one_le_pow₀ hw))) (normSq_nonneg _)

private theorem arg_nonpos_of_im_nonpos_of_slit {z : ℂ} (hs : z ∈ slitPlane) (hi : z.im ≤ 0) :
    z.arg ≤ 0 := by
  rcases hi.lt_or_eq with hi | hi
  · exact (arg_neg_iff.mpr hi).le
  · have hre : 0 ≤ z.re := ((mem_slitPlane_iff.mp hs).resolve_right (not_not.mpr hi)).le
    exact (arg_eq_zero_iff.mpr ⟨hre, hi⟩).le

/-- The local logarithm normalized on the upper side of the image of the unit
circle. It takes the value (+π i) over the negative unit value. -/
noncomputable def weldingLogUpper (δ : ℝ) (p w : ℂ) : ℂ := by
  classical
  exact if weldingMobius δ p ∈ slitPlane then log (weldingMobius δ w)
    else log (-weldingMobius δ w) + (Real.pi : ℂ) * I

/-- The local logarithm normalized on the lower side of the image of the unit
circle. It takes the value (-π i) over the negative unit value. -/
noncomputable def weldingLogLower (δ : ℝ) (p w : ℂ) : ℂ := by
  classical
  exact if weldingMobius δ p ∈ slitPlane then log (weldingMobius δ w)
    else log (-weldingMobius δ w) - (Real.pi : ℂ) * I

private theorem weldingLogs_of_slit {δ : ℝ} {p : ℂ} (hp : weldingMobius δ p ∈ slitPlane) :
    weldingLogUpper δ p = (fun w => log (weldingMobius δ w)) ∧
      weldingLogLower δ p = (fun w => log (weldingMobius δ w)) :=
  ⟨funext fun _ => if_pos hp, funext fun _ => if_pos hp⟩

private theorem weldingLogs_of_not_slit {δ : ℝ} {p : ℂ} (hp : weldingMobius δ p ∉ slitPlane) :
    weldingLogUpper δ p = (fun w => log (-weldingMobius δ w) + (Real.pi : ℂ) * I) ∧
      weldingLogLower δ p = (fun w => log (-weldingMobius δ w) - (Real.pi : ℂ) * I) :=
  ⟨funext fun _ => if_neg hp, funext fun _ => if_neg hp⟩

/-- At each point of the closed upper half-plane where the welding coordinate
is nonzero, its local logarithms have the angle bounds on their respective
sides of the unit circle. -/
theorem weldingMobius_logs {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {p : ℂ}
    (hp : 0 ≤ p.im) (hp₀ : p ≠ weldingUnit δ) :
    AnalyticAt ℂ (weldingLogUpper δ p) p ∧ AnalyticAt ℂ (weldingLogLower δ p) p ∧
      ∀ᶠ w in 𝓝 p,
        exp (weldingLogUpper δ p w) = weldingMobius δ w ∧
        exp (weldingLogLower δ p w) = weldingMobius δ w ∧
        (‖w‖ ≤ 1 → 0 ≤ (weldingLogUpper δ p w).im ∧ (weldingLogUpper δ p w).im ≤ Real.pi) ∧
        (1 ≤ ‖w‖ → -Real.pi ≤ (weldingLogLower δ p w).im ∧ (weldingLogLower δ p w).im ≤ 0) := by
  let J := weldingMobius δ
  have ha : AnalyticAt ℂ J p := weldingMobius_analyticAt hδ hπ hp
  have hne : J p ≠ 0 := (weldingMobius_eq_zero_iff hδ hπ hp).not.mpr hp₀
  by_cases hslit : J p ∈ slitPlane
  · obtain ⟨hU, hL⟩ := weldingLogs_of_slit (δ := δ) (p := p) hslit
    rw [hU, hL]
    have hl : AnalyticAt ℂ (fun w => log (J w)) p := (analyticAt_clog hslit).comp' ha
    refine ⟨hl, hl, ?_⟩
    filter_upwards [ha.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hslit)] with w hw
    have hex := exp_log (slitPlane_ne_zero hw)
    refine ⟨hex, hex, ?_, ?_⟩
    · intro hnorm
      rw [log_im]
      exact ⟨arg_nonneg_iff.mpr (weldingMobius_im_nonneg hδ hπ hnorm), arg_le_pi _⟩
    · intro hnorm
      rw [log_im]
      exact ⟨(neg_pi_lt_arg _).le, arg_nonpos_of_im_nonpos_of_slit hw
        (weldingMobius_im_nonpos hδ hπ hnorm)⟩
  · obtain ⟨hU, hL⟩ := weldingLogs_of_not_slit (δ := δ) (p := p) hslit
    rw [hU, hL]
    have hnp := not_or.mp (fun hh => hslit (mem_slitPlane_iff.mpr hh))
    have him : (J p).im = 0 := not_ne_iff.mp hnp.2
    have hre : (J p).re < 0 :=
      lt_of_le_of_ne (le_of_not_gt hnp.1) (fun hh => hne (Complex.ext
        (by simpa only [zero_re] using hh) (by simpa only [zero_im] using him)))
    have hslitNeg : -J p ∈ slitPlane := mem_slitPlane_iff.mpr
      (Or.inl (by rw [neg_re]; exact neg_pos.mpr hre))
    have hl : AnalyticAt ℂ (fun w => log (-J w)) p :=
      (analyticAt_clog hslitNeg).comp' (f := fun w : ℂ => -J w) ha.neg
    refine ⟨hl.fun_add analyticAt_const, hl.fun_sub analyticAt_const, ?_⟩
    have hre' : 0 < (-J p).re := by rw [neg_re]; exact neg_pos.mpr hre
    have hnearre : ∀ᶠ w in 𝓝 p, 0 < (-J w).re :=
      (continuous_re.continuousAt.comp ha.neg.continuousAt).eventually (lt_mem_nhds hre')
    filter_upwards [hnearre] with w hw
    have hsw : -J w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hw)
    have hex := exp_log (slitPlane_ne_zero hsw)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [exp_add, hex, exp_pi_mul_I, mul_neg_one, neg_neg]
    · rw [exp_sub, hex, exp_pi_mul_I, div_neg_eq_neg_div, div_one, neg_neg]
    · intro hnorm
      rw [add_im, log_im, mul_I_im, ofReal_re]
      have hwu : (-J w).im ≤ 0 := by
        rw [neg_im]
        exact neg_nonpos.mpr (weldingMobius_im_nonneg hδ hπ hnorm)
      exact ⟨by linarith [neg_pi_lt_arg (-J w)],
        by linarith [arg_nonpos_of_im_nonpos_of_slit hsw hwu]⟩
    · intro hnorm
      rw [sub_im, log_im, mul_I_im, ofReal_re]
      have hwl : 0 ≤ (-J w).im := by
        rw [neg_im]
        exact neg_nonneg.mpr (weldingMobius_im_nonpos hδ hπ hnorm)
      exact ⟨by linarith [arg_nonneg_iff.mpr hwl], by linarith [arg_le_pi (-J w)]⟩

private theorem welding_corners_slit {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    weldingMobius δ (-1) ∈ slitPlane ∧ weldingMobius δ 1 ∉ slitPlane := by
  rw [weldingMobius_at_neg_one hδ hπ, weldingMobius_at_one hδ hπ]
  refine ⟨mem_slitPlane_iff.mpr (Or.inl (by rw [one_re]; norm_num)), ?_⟩
  rw [mem_slitPlane_iff, neg_re, one_re, neg_im, one_im, neg_zero]
  norm_num

/-- The two corner logarithms coincide at the positive value and differ by
one full turn at the negative value. -/
theorem weldingLogs_corner_compatible {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    weldingLogUpper δ (-1) = weldingLogLower δ (-1) ∧
      (∀ w : ℂ, weldingLogUpper δ 1 w = weldingLogLower δ 1 w + 2 * Real.pi * I) := by
  obtain ⟨h₁, h₂⟩ := welding_corners_slit hδ hπ
  obtain ⟨hU, hL⟩ := weldingLogs_of_slit h₁
  obtain ⟨hU', hL'⟩ := weldingLogs_of_not_slit h₂
  refine ⟨hU.trans hL.symm, fun w => ?_⟩
  rw [hU', hL']
  ring

theorem weldingLogs_corner_values {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    weldingLogUpper δ (-1) (-1) = 0 ∧ weldingLogLower δ (-1) (-1) = 0 ∧
      weldingLogUpper δ 1 1 = (Real.pi : ℂ) * I ∧
      weldingLogLower δ 1 1 = -((Real.pi : ℂ) * I) := by
  obtain ⟨h₁, h₂⟩ := welding_corners_slit hδ hπ
  obtain ⟨hU, hL⟩ := weldingLogs_of_slit h₁
  obtain ⟨hU', hL'⟩ := weldingLogs_of_not_slit h₂
  rw [hU, hL, hU', hL']
  simp only [weldingMobius_at_neg_one hδ hπ, weldingMobius_at_one hδ hπ, neg_neg, log_one,
    zero_add, zero_sub, and_self]

end FiniteJulia
