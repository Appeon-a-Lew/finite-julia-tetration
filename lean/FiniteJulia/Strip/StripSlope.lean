import FiniteJulia.Strip.StripMap
import FiniteJulia.Strip.TailLevels
import FiniteJulia.Constants.RadiusBound

open Complex Filter Set Topology

namespace FiniteJulia

private theorem stripPeriod_im (L : ℂ) : (stripPeriod L).im = stripWidth L := by
  simp [stripPeriod, Complex.mul_im]

private theorem stripPeriod_re (L : ℂ) : (stripPeriod L).re = -L.re := by
  simp [stripPeriod, Complex.mul_re]

private theorem stripPeriod_ne_zero {L : ℂ} (hL : UpperFixed L) : stripPeriod L ≠ 0 := by
  intro he
  have hi := stripPeriod_im L
  rw [he, Complex.zero_im] at hi
  exact hL.stripWidth_pos.ne' hi.symm

private theorem stripGamma_re (L : ℂ) :
    (stripGamma L).re = 2 * Real.pi * stripWidth L / normSq (stripPeriod L) := by
  have hre : (2 * (Real.pi : ℂ) * I).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
  have him : (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi := by simp [Complex.mul_re, Complex.mul_im]
  rw [stripGamma, Complex.div_re, stripPeriod_im, hre, him, zero_mul, zero_div, zero_add]

private theorem stripGamma_im (L : ℂ) :
    (stripGamma L).im = -(2 * Real.pi * L.re) / normSq (stripPeriod L) := by
  have hre : (2 * (Real.pi : ℂ) * I).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
  have him : (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi := by simp [Complex.mul_re, Complex.mul_im]
  rw [stripGamma, Complex.div_im, stripPeriod_re, hre, him, zero_mul, zero_div, sub_zero, mul_neg]

theorem UpperFixed.stripGamma_im_neg {L : ℂ} (hL : UpperFixed L) : (stripGamma L).im < 0 := by
  rw [stripGamma_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos Real.two_pi_pos hL.re_pos))
    (normSq_pos.mpr (stripPeriod_ne_zero hL))

theorem UpperFixed.stripGamma_re_gt_one {L : ℂ} (hL : UpperFixed L) : 1 < (stripGamma L).re := by
  rw [stripGamma_re, lt_div_iff₀ (normSq_pos.mpr (stripPeriod_ne_zero hL)), one_mul]
  have hR := pow_lt_pow_left₀ hL.radius_lt_eleven_eighths (norm_nonneg _) (by decide : 2 ≠ 0)
  have hb : 1 < L.im := by linarith [hL.im_bounds.1]
  have hbπ : 2 * Real.pi < 2 * Real.pi * L.im := by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hb)]
  have hp : 3 < Real.pi := Real.pi_gt_three
  rw [Complex.sq_norm, Complex.normSq_apply] at hR
  rw [Complex.normSq_apply, stripPeriod_re, stripPeriod_im, stripWidth]
  nlinarith only [hR, hbπ, hp]

namespace StripMap

variable {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
include h

/-- The normalized seam jump determines the limiting derivative at the left end. -/
theorem slope (hL : UpperFixed L) :
    Tendsto (deriv F) (stripEnd L) (𝓝 (stripGamma L)) := by
  obtain ⟨a, _, ha⟩ := h.limit
  let U (x : ℝ) := atHeight x (stripWidth L)
  let V (x : ℝ) := seamC L.im (x : ℂ)
  let D := ‖stripPeriod L‖ + 1
  have hD : 0 < D := by unfold D; positivity
  have hU : Tendsto U atBot (stripEnd L) := stripEnd_horizontal hL.stripWidth_pos.le le_rfl
  have hV : Tendsto V atBot (stripEnd L) := hL.stripEnd_seam
  have hgap : Tendsto (fun x => U x - V x) atBot (𝓝 (stripPeriod L)) := by
    have ht := continuous_ofReal.continuousAt.tendsto.comp hL.seamT_sub_tendsto
    have he := (tendsto_const_nhds (x := (stripWidth L : ℂ) * I)).sub ht
    apply (show Tendsto (fun x : ℝ => (stripWidth L : ℂ) * I -
        (↑(seamT L.im x - x) : ℂ)) atBot (𝓝 (stripPeriod L)) from he).congr'
    exact Eventually.of_forall fun x => by
      simp only [U, V, atHeight, hL.seamC_ofReal, Complex.ofReal_sub]
      ring
  have hgap_bd : ∀ᶠ x in atBot, ‖U x - V x‖ < D :=
    (continuous_norm.continuousAt.tendsto.comp hgap).eventually
      (gt_mem_nhds (lt_add_one _))
  let G (z : ℂ) := F z - a * z
  let JUMP : ℂ := 2 * (Real.pi : ℂ) * I
  have herr : Tendsto (fun x => JUMP - a * (U x - V x)) atBot (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hclose : ∀ᶠ z in stripEnd L, ‖deriv F z - a‖ < ε / D := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp ha (ε / D) (div_pos hε hD)
    obtain ⟨c, hc⟩ := eventually_stripEnd.mp hclose
    let T := closedStrip L ∩ {z : ℂ | z.re < c}
    have hT : Convex ℝ T := (closedStrip_convex L).inter (convex_halfSpace_re_lt c)
    have hTnear : ∀ᶠ z in stripEnd L, z ∈ T :=
      eventually_stripEnd.mpr ⟨min c 0, fun z hz hy₀ hy₁ =>
        ⟨⟨(hz.trans_le (min_le_right _ _)).le, hy₀, hy₁⟩, hz.trans_le (min_le_left _ _)⟩⟩
    have hGd (z : ℂ) (hz : z ∈ T) : HasDerivWithinAt G (deriv F z - a) T z := by
      have hh := ((h.hol z hz.1).differentiableAt.hasDerivAt).sub ((hasDerivAt_id z).const_mul a)
      simpa only [G, mul_one, id_eq] using hh.hasDerivWithinAt
    filter_upwards [hU.eventually hTnear, hV.eventually hTnear, hgap_bd,
      eventually_le_atBot (0 : ℝ)] with x hxU hxV hxg hx₀
    have hh := hT.norm_image_sub_le_of_norm_hasDerivWithin_le hGd
      (fun z hz => (hc z hz.2 hz.1.2.1 hz.1.2.2).le) hxV hxU
    have heq : F (U x) = F (V x) + JUMP := (h.seam x hx₀).self_of_nhds
    have hEq : G (U x) - G (V x) = JUMP - a * (U x - V x) := by
      rw [show G (U x) = F (U x) - a * U x from rfl,
        show G (V x) = F (V x) - a * V x from rfl, heq]
      ring
    rw [hEq] at hh
    rw [dist_zero_right]
    exact hh.trans_lt ((mul_lt_mul_of_pos_left hxg (div_pos hε hD)).trans_eq
      (div_mul_cancel₀ _ hD.ne'))
  have hlim : Tendsto (fun x => JUMP - a * (U x - V x)) atBot
      (𝓝 (JUMP - a * stripPeriod L)) := tendsto_const_nhds.sub (hgap.const_mul a)
  have heq : JUMP = a * stripPeriod L := sub_eq_zero.mp (tendsto_nhds_unique hlim herr)
  have hea : a = stripGamma L := (eq_div_iff (stripPeriod_ne_zero hL)).mpr heq.symm
  rwa [hea] at ha

private theorem horizontal_height_derivative {x y : ℝ} (hx : x ≤ 0)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ stripWidth L) :
    HasDerivAt (fun t : ℝ => (F (atHeight t y)).im) (deriv F (atHeight x y)).im x := by
  have hz : atHeight x y ∈ closedStrip L := by
    simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im] using And.intro hx ⟨hy₀, hy₁⟩
  have hF := (h.hol _ hz).differentiableAt.hasDerivAt
  have hshift := (hasDerivAt_id (x : ℂ)).add_const ((y : ℂ) * I)
  have hh := (hF.comp (x : ℂ) hshift).comp_ofReal
  simpa only [atHeight, Function.comp_apply, id_eq, mul_one, Complex.imCLM_apply] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hh

/-- The imaginary part tends uniformly to positive infinity at the left end. -/
theorem height_tendsto (hL : UpperFixed L) :
    Tendsto (fun z => (F z).im) (stripEnd L) atTop := by
  let m := - (stripGamma L).im / 2
  have hm : 0 < m := half_pos (neg_pos.mpr hL.stripGamma_im_neg)
  have hgi : (stripGamma L).im < -m := by unfold m; linarith [hL.stripGamma_im_neg]
  have hnear : ∀ᶠ z in stripEnd L, (deriv F z).im < -m :=
    (continuous_im.continuousAt.tendsto.comp (h.slope hL)).eventually (gt_mem_nhds hgi)
  obtain ⟨d, hd⟩ := eventually_stripEnd.mp hnear
  let c := min d 0 - 1
  have hc : c < 0 := (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
  have hcd : c < d := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  have hcont : ContinuousOn (fun y => (F (atHeight c y)).im) (Icc 0 (stripWidth L)) := by
    intro y hy
    have hz : atHeight c y ∈ closedStrip L := by
      simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im] using And.intro hc.le hy
    have harg : Continuous (atHeight c) := continuous_const.add (continuous_ofReal.mul continuous_const)
    have hlocal : ContinuousAt (fun t => (F (atHeight c t)).im) y :=
      continuous_im.continuousAt.comp ((h.hol _ hz).continuousAt.comp harg.continuousAt)
    exact hlocal.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  apply tendsto_atTop.mpr
  intro t
  refine eventually_stripEnd.mpr ⟨min c (c - (t + B) / m), fun z hz hy₀ hy₁ => ?_⟩
  have hzc : z.re < c := hz.trans_le (min_le_left _ _)
  obtain ⟨q, hq, hqEq⟩ := exists_hasDerivAt_eq_slope
    (fun x : ℝ => (F (atHeight x z.im)).im) (fun x => (deriv F (atHeight x z.im)).im)
    hzc (fun x hx =>
      (h.horizontal_height_derivative (hx.2.trans hc.le) hy₀ hy₁).continuousAt.continuousWithinAt)
    (fun x hx => h.horizontal_height_derivative (hx.2.le.trans hc.le) hy₀ hy₁)
  have hqn := hd (atHeight q z.im) (by simpa only [atHeight_re] using hq.2.trans hcd)
    (by simpa only [atHeight_im] using hy₀) (by simpa only [atHeight_im] using hy₁)
  rw [hqEq, atHeight_re_im] at hqn
  have hgap := (div_lt_iff₀ (sub_pos.mpr hzc)).mp hqn
  have hlin : t + B < (c - z.re) * m :=
    (div_lt_iff₀ hm).mp (lt_sub_comm.mp (hz.trans_le (min_le_right _ _)))
  have hlow : -B ≤ (F (atHeight c z.im)).im :=
    (abs_le.mp (by simpa only [Real.norm_eq_abs] using hB z.im ⟨hy₀, hy₁⟩)).1
  linarith only [hgap, hlin, hlow]

end StripMap
end FiniteJulia
