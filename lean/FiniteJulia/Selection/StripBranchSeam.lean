import FiniteJulia.Selection.StripBranch

/-! The displacement logarithm preserves the strip seam identification. -/

namespace FiniteJulia

open Complex Filter Set Topology
open scoped ComplexConjugate

noncomputable section

theorem log_fixed_difference_im {L : ℂ} (hL : UpperFixed L) :
    (log (L - conj L)).im = Real.pi / 2 := by
  rw [log_im, arg_eq_pi_div_two_iff]
  simp only [sub_re, sub_im, conj_re, conj_im, sub_self, sub_neg_eq_add]
  exact ⟨trivial, add_pos hL.pos hL.pos⟩

private theorem top_exp_coordinate {L : ℂ} (x : ℝ) :
    stripBaseExp L (atHeight x (stripWidth L)) = -((Real.exp x : ℝ) : ℂ) := by
  unfold stripBaseExp
  rw [show atHeight x (stripWidth L) + ((L.im : ℂ) - Real.pi) * I =
    (x : ℂ) + Real.pi * I by simp only [atHeight, stripWidth]; push_cast; ring,
    exp_add, exp_pi_mul_I, ← ofReal_exp, mul_neg_one]

private theorem top_log_angle {L : ℂ} (hL : UpperFixed L) (x : ℝ) :
    (baseDisplacementLog L (atHeight x (stripWidth L))).im = 3 * Real.pi / 2 := by
  have hp : 0 ≤ 1 + Real.exp x := by positivity
  have he : (1 : ℂ) - stripBaseExp L (atHeight x (stripWidth L)) =
      ((1 + Real.exp x : ℝ) : ℂ) := by rw [top_exp_coordinate, sub_neg_eq_add, ofReal_add, ofReal_one]
  simp only [baseDisplacementLog, sub_im, add_im, log_fixed_difference_im hL, atHeight_im,
    mul_I_im, sub_re, ofReal_re, he, log_im, arg_ofReal_of_nonneg hp]
  unfold stripWidth
  ring

private theorem bottom_log_angle {L : ℂ} (hL : UpperFixed L) {x : ℝ} (hx : x ≤ 0) :
    (baseDisplacementLog L (x : ℂ)).im ∈ Ioo (-Real.pi) 0 := by
  let ζ := stripBaseExp L (x : ℂ)
  have hζi : ζ.im < 0 := by
    have h : (L.im - Real.pi) ∈ Ioo (-Real.pi) 0 := by
      exact ⟨by linarith only [hL.pos], by linarith only [hL.lt, Real.pi_pos]⟩
    have hS := Real.sin_neg_of_neg_of_neg_pi_lt h.2 h.1
    unfold ζ stripBaseExp
    rw [exp_im, show ((x : ℂ) + ((L.im : ℂ) - Real.pi) * I).im =
      L.im - Real.pi by simp]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hS
  have hne : ζ ≠ 1 := by intro h; rw [h, one_im] at hζi; exact lt_irrefl _ hζi
  have hRe : 0 < (1 - ζ).re := one_sub_baseExp_re_pos (by simpa only [ofReal_re] using hx) hne
  have ha := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hRe))
  have ha₀ : 0 ≤ (1 - ζ).arg := arg_nonneg_iff.mpr (by
    rw [sub_im, one_im, zero_sub]; exact neg_nonneg.mpr hζi.le)
  change -Real.pi < (baseDisplacementLog L (x : ℂ)).im ∧ _ < 0
  simp only [baseDisplacementLog, sub_im, add_im, log_fixed_difference_im hL,
    ofReal_im, zero_add, mul_I_im, sub_re, ofReal_re, log_im]
  change -Real.pi < Real.pi / 2 + (L.im - Real.pi) - (1 - ζ).arg ∧ _
  exact ⟨by linarith only [ha.2, hL.pos], by linarith only [hL.lt, ha₀]⟩

private theorem top_base_height {L : ℂ} (hL : UpperFixed L) {x : ℝ} (hx : x ≤ 0) :
    (stripBase L (atHeight x (stripWidth L))).im ∈ Icc 0 L.im := by
  rw [stripBase_top_real, Complex.div_ofReal_im, add_im, Complex.mul_im, ofReal_im, ofReal_re,
    conj_im, mul_zero, zero_add]
  have hEx := Real.exp_le_one_iff.mpr hx
  have hEp := Real.exp_pos x
  have hden : 0 < 1 + Real.exp x := by positivity
  rw [mem_Icc, le_div_iff₀ hden, div_le_iff₀ hden]
  constructor
  · nlinarith only [mul_nonneg hL.pos.le (sub_nonneg.mpr hEx)]
  · nlinarith only [mul_nonneg hL.pos.le hEp.le]

theorem UpperFixed.baseLog_seam {L : ℂ} (hL : UpperFixed L) {x : ℝ} (hx : x ≤ 0) :
    ∀ᶠ z in 𝓝 (x : ℂ), baseDisplacementLog L (z + (stripWidth L : ℂ) * I) - fullTurn =
      baseDisplacementLog L (seamC L.im z) + logSlope L (stripBase L (seamC L.im z)) := by
  let U (z : ℂ) := z + (stripWidth L : ℂ) * I
  let V := seamC L.im
  let A (z : ℂ) := baseDisplacementLog L (U z) - fullTurn
  let B (z : ℂ) := baseDisplacementLog L (V z) + logSlope L (stripBase L (V z))
  have hU : U (x : ℂ) = atHeight x (stripWidth L) := rfl
  have hV : V (x : ℂ) = (seamT L.im x : ℂ) := hL.seamC_ofReal x
  have hvx : seamT L.im x ≤ 0 := by
    have hh := (seamT_strictMono hL.pos (by linarith only [hL.lt, Real.pi_pos])).monotone hx
    rwa [seamT_zero] at hh
  have hξU : stripBaseExp L (U (x : ℂ)) ≠ 1 := by
    rw [hU, top_exp_coordinate]
    intro he
    have hi := congrArg Complex.re he
    simp only [neg_re, ofReal_re, one_re] at hi
    linarith only [hi, Real.exp_pos x]
  have hξV : stripBaseExp L (V (x : ℂ)) ≠ 1 := by
    have hne : stripBaseExp L (V (x : ℂ)) ≠ 1 := by
      have ht : V (x : ℂ) ∈ closedStrip L := by
        simp only [hV, closedStrip, mem_setOf_eq, ofReal_re, ofReal_im, le_refl, true_and]
        exact ⟨hvx, hL.stripWidth_pos.le⟩
      rw [ne_eq, hL.stripBaseExp_eq_one_iff ht]
      intro he
      have hi := congrArg Complex.im he
      simp only [hV, ofReal_im, atHeight_im] at hi
      linarith only [hi, hL.lt, Real.pi_pos]
    exact hne
  have hseam : ∀ᶠ z in 𝓝 (x : ℂ), exp (stripBase L (U z)) = stripBase L (V z) := by
    simpa only [turnValue, Function.iterate_zero_apply, Function.iterate_one, U, V] using
      hL.turnValue_seam hx 1
  have hUanal : AnalyticAt ℂ U (x : ℂ) := analyticAt_id.fun_add analyticAt_const
  have hVanal : AnalyticAt ℂ V (x : ℂ) := hL.seamC_analyticAt x
  have hAu : AnalyticAt ℂ A (x : ℂ) :=
    ((baseDisplacementLog_analyticAt (by simpa only [hU, atHeight_re] using hx) hξU).comp hUanal).fun_sub
      analyticAt_const
  have hZV := (stripBase_analyticAt hξV).comp hVanal
  have hZU := (stripBase_analyticAt hξU).comp hUanal
  have hUim : (stripBase L (U (x : ℂ))).im ∈ Icc 0 L.im := by
    rw [hU]; exact top_base_height hL hx
  have hVim : 0 ≤ (stripBase L (V (x : ℂ))).im := by
    rw [← hseam.self_of_nhds, exp_im]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi hUim.1 (hUim.2.trans (by linarith [hL.lt, Real.pi_pos])))
  have hVsl : stripBase L (V (x : ℂ)) ∈ slitPlane := by
    rw [← hseam.self_of_nhds]
    apply mem_slitPlane_iff.mpr (Or.inl _)
    rw [exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
      ⟨by linarith only [hUim.1, Real.pi_pos], hUim.2.trans_lt hL.lt⟩)
  have hBv : AnalyticAt ℂ B (x : ℂ) :=
    ((baseDisplacementLog_analyticAt (by simpa only [hV, ofReal_re] using hvx) hξV).comp hVanal).fun_add
      ((hL.logSlope_analyticAt hVim hVsl).comp (f := stripBase L ∘ V) hZV)
  have hslog : ∀ᶠ z in 𝓝 (x : ℂ), log (stripBase L (V z)) = stripBase L (U z) := by
    have he : (stripBase L (U (x : ℂ))).im ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith only [hUim.1, Real.pi_pos], by linarith only [hUim.2, hL.lt, Real.pi_pos]⟩
    filter_upwards [hseam, (continuous_im.continuousAt.comp hZU.continuousAt).eventually_mem
      (isOpen_Ioo.mem_nhds he)] with z hz hzi
    change (stripBase L (U z)).im ∈ Ioo (-Real.pi) Real.pi at hzi
    rw [← hz, log_exp hzi.1 hzi.2.le]
  have hS : ∀ᶠ z in 𝓝 (x : ℂ), exp (logSlope L (stripBase L (V z))) *
      (stripBase L (V z) - L) = log (stripBase L (V z)) - L := by
    have hc : dslope log L (stripBase L (V (x : ℂ))) ∈ slitPlane :=
      mem_slitPlane_iff.mpr (Or.inr (hL.slope_log_im_neg_of_closed hVim hVsl).ne)
    have ha : AnalyticAt ℂ (fun z => dslope log L (stripBase L (V z))) (x : ℂ) :=
      (analyticAt_dslope (analyticAt_clog hVsl) L).comp (f := stripBase L ∘ V) hZV
    filter_upwards [ha.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hc)] with z hz
    rw [logSlope, exp_log (slitPlane_ne_zero hz), mul_comm, ← smul_eq_mul, sub_smul_dslope, hL.log_fixed]
  have hEQ : ∀ᶠ z in 𝓝 (x : ℂ), exp (A z) = exp (B z) := by
    have hUE : AnalyticAt ℂ (stripBaseExp L ∘ U) (x : ℂ) :=
      (analyticAt_cexp.comp (analyticAt_id.fun_add analyticAt_const)).comp hUanal
    have hVE : AnalyticAt ℂ (stripBaseExp L ∘ V) (x : ℂ) :=
      (analyticAt_cexp.comp (analyticAt_id.fun_add analyticAt_const)).comp hVanal
    filter_upwards [hS, hslog, hUE.continuousAt.eventually_ne hξU, hVE.continuousAt.eventually_ne hξV]
      with z hz hlg hnU hnV
    change exp (baseDisplacementLog L (U z) - fullTurn) =
      exp (baseDisplacementLog L (V z) + logSlope L (stripBase L (V z)))
    rw [exp_sub, fullTurn, exp_two_pi_mul_I, div_one, exp_add, hL.exp_baseDisplacementLog hnU,
      hL.exp_baseDisplacementLog hnV, mul_comm, hz, hlg]
  have hAt : A (x : ℂ) = B (x : ℂ) := by
    have hAi : (A (x : ℂ)).im = -(Real.pi / 2) := by
      simp only [A, sub_im, hU, top_log_angle hL x, fullTurn_im]
      ring
    have hBi := bottom_log_angle hL hvx
    have hSl := hL.logSlope_im hVim hVsl
    apply eq_of_exp_eq_of_im_sub_bounds hEQ.self_of_nhds <;>
      simp only [hAi, B, add_im, hV] at * <;> linarith only [hBi.1, hBi.2, hSl.1, hSl.2, Real.pi_pos]
  have hclose : ∀ᶠ z in 𝓝 (x : ℂ), (A z - B z).im ∈ Ioo (-2 * Real.pi) (2 * Real.pi) := by
    have h₀ : (A (x : ℂ) - B (x : ℂ)).im ∈ Ioo (-2 * Real.pi) (2 * Real.pi) := by
      simp only [hAt, sub_self, zero_im, mem_Ioo]
      exact ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
    exact (continuous_im.continuousAt.comp (hAu.continuousAt.sub hBv.continuousAt)).eventually_mem
      (isOpen_Ioo.mem_nhds h₀)
  filter_upwards [hEQ, hclose] with z he hz
  exact eq_of_exp_eq_of_im_sub_bounds he (by simpa only [sub_im] using hz.1)
    (by simpa only [sub_im] using hz.2)

theorem UpperFixed.turnLog_seam {L : ℂ} (hL : UpperFixed L) {x : ℝ} (hx : x ≤ 0)
    (n : ℕ) :
    ∀ᶠ z in 𝓝 (x : ℂ), turnLog L (n + 1) (z + (stripWidth L : ℂ) * I) =
      turnLog L n (seamC L.im z) := by
  cases n with
  | zero => simpa [turnLog, advanceLog] using hL.baseLog_seam hx
  | succ n =>
    have hes : ∀ᶠ z in 𝓝 (x : ℂ), exp (stripBase L (z + (stripWidth L : ℂ) * I)) =
        stripBase L (seamC L.im z) := by
      simpa only [turnValue, Function.iterate_zero_apply, Function.iterate_one] using hL.turnValue_seam hx 1
    filter_upwards [hL.baseLog_seam hx, hes] with z he hs
    simp only [turnLog, advanceLog, hs, Nat.cast_succ] at *
    linear_combination he

end
end FiniteJulia
