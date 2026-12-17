import FiniteJulia.Strip.PerronComparison
import FiniteJulia.Strip.SeamNeighborhood
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Complex Filter Set Topology

namespace FiniteJulia

noncomputable section

/-- Join the top and bottom strip expressions in a single seam chart. -/
def joinAcross (L : ℂ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z.im ≤ 0 then u (z + (stripWidth L : ℂ) * I)
  else u (seamC L.im z) + seamAngle L z

/-- A harmonic minorant that is constant on the two horizontal strip edges. -/
def stripMinorant (L z : ℂ) : ℝ :=
  -(1 / 4 : ℝ) + (1 / 4 : ℝ) * Real.exp (Real.pi / stripWidth L * z.re) *
    Real.sin (Real.pi / stripWidth L * z.im)

private def verticalLine (x t : ℝ) : ℂ :=
  (x : ℂ) + (t : ℂ) * I

private theorem verticalLine_at_zero (x : ℝ) : verticalLine x 0 = (x : ℂ) := by
  simp [verticalLine]

private theorem verticalLine_im (x t : ℝ) : (verticalLine x t).im = t := by
  simp [verticalLine, Complex.mul_im]

private theorem hasDerivAt_along_vertical {F : ℂ → ℂ} {a : ℂ} {x : ℝ}
    (hf : HasDerivAt F a (x : ℂ)) :
    HasDerivAt (fun t => F (verticalLine x t)) (a * I) 0 := by
  let g := fun z : ℂ => (x : ℂ) + z * I
  have hg : HasDerivAt g I (0 : ℂ) := by
    simpa only [g, one_mul] using ((hasDerivAt_id (0 : ℂ)).mul_const I).const_add (x : ℂ)
  have he : g 0 = (x : ℂ) := by simp [g]
  have hcomp := (he.symm ▸ hf).comp (0 : ℂ) hg
  rw [← Complex.ofReal_zero] at hcomp
  exact hcomp.comp_ofReal

private theorem lowerAt_of_vertical_jump {u : ℂ → ℝ} {x a b : ℝ} {f g : ℝ → ℝ}
    (hleft : ∀ t ≤ 0, u (verticalLine x t) = f t)
    (hright : ∀ t ≥ 0, u (verticalLine x t) = g t)
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) (hab : a < b) :
    LowerAt u (x : ℂ) := by
  intro v hv hm
  obtain ⟨V, hV, he⟩ := hv
  have hvline : Tendsto (verticalLine x) (𝓝 0) (𝓝 (x : ℂ)) := by
    simpa only [verticalLine_at_zero] using
      (hasDerivAt_along_vertical (hasDerivAt_id (x : ℂ))).continuousAt.tendsto
  have hdV := hasDerivAt_along_vertical hV.differentiableAt.hasDerivAt
  let c := (deriv V (x : ℂ) * I).re
  have heLine : (fun t => (V (verticalLine x t)).re) =ᶠ[𝓝 0]
      (fun t => v (verticalLine x t)) := hvline.eventually he
  have hdc : HasDerivAt (fun t => v (verticalLine x t)) c 0 :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdV).congr_of_eventuallyEq heLine.symm
  let W (t : ℝ) := u (verticalLine x t) - v (verticalLine x t)
  have hmW : IsLocalMax W 0 := by
    have hm' : ∀ᶠ z in 𝓝 (x : ℂ), u z - v z ≤ u (x : ℂ) - v (x : ℂ) := hm
    change ∀ᶠ t in 𝓝 (0 : ℝ), W t ≤ W 0
    simpa only [W, verticalLine_at_zero] using hvline.eventually hm'
  have hdl : HasDerivWithinAt W (a - c) (Iic (0 : ℝ)) 0 :=
    (hf.sub hdc).hasDerivWithinAt.congr_of_mem
      (fun t ht => by simp only [W, Pi.sub_apply, hleft t ht]) (by simp)
  have hdr : HasDerivWithinAt W (b - c) (Ici (0 : ℝ)) 0 :=
    (hg.sub hdc).hasDerivWithinAt.congr_of_mem
      (fun t ht => by simp only [W, Pi.sub_apply, hright t ht]) (by simp)
  have hneg : (-1 : ℝ) ∈ posTangentConeAt (Iic (0 : ℝ)) (0 : ℝ) :=
    mem_posTangentConeAt_of_segment_subset
      ((convex_Iic (0 : ℝ)).segment_subset (by simp) (by norm_num))
  have hpos : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) (0 : ℝ) :=
    mem_posTangentConeAt_of_segment_subset
      ((convex_Ici (0 : ℝ)).segment_subset (by simp) (by norm_num))
  have hl := (hmW.on _).hasFDerivWithinAt_nonpos hdl.hasFDerivWithinAt hneg
  have hr := (hmW.on _).hasFDerivWithinAt_nonpos hdr.hasFDerivWithinAt hpos
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul,
    neg_one_mul, one_mul] at hl hr
  linarith

private theorem seamLogDeriv_ofReal {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    log (deriv (seamC L.im) (x : ℂ)) =
      (Real.log (deriv (seamT L.im) x) : ℂ) := by
  have hb : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  rw [h.seamC_deriv_ofReal, Complex.ofReal_log (seamT_deriv_pos h.pos hb x).le]

private theorem analyticAt_seamLogDeriv {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    AnalyticAt ℂ (fun z => log (deriv (seamC L.im) z)) (x : ℂ) := by
  have hb : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  have ht : deriv (seamC L.im) (x : ℂ) ∈ slitPlane := by
    rw [h.seamC_deriv_ofReal]
    exact mem_slitPlane_iff.mpr (Or.inl (seamT_deriv_pos h.pos hb x))
  exact (analyticAt_clog ht).comp' (h.seamC_analyticAt x).deriv

private theorem seamAngle_hasDerivAt_vertical {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    HasDerivAt (fun t => seamAngle L (verticalLine x t))
      (deriv (fun t => Real.log (deriv (seamT L.im) t)) x) 0 := by
  let F (z : ℂ) := log (deriv (seamC L.im) z)
  have hd : HasDerivAt F (deriv F (x : ℂ)) (x : ℂ) :=
    (analyticAt_seamLogDeriv h x).differentiableAt.hasDerivAt
  have hdre : HasDerivAt (fun t => Real.log (deriv (seamT L.im) t)) (deriv F (x : ℂ)).re x := by
    simpa only [Function.comp_apply, Complex.reCLM_apply, F, seamLogDeriv_ofReal h,
      Complex.ofReal_re] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal
  rw [hdre.deriv]
  simpa only [seamAngle, F, Function.comp_apply, Complex.imCLM_apply, Complex.mul_im,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_along_vertical hd)

theorem realPartAt_stripMinorant (L z : ℂ) : RealPartAt (stripMinorant L) z := by
  let frequency := Real.pi / stripWidth L
  let a : ℂ := ((1 / 4 : ℝ) : ℂ)
  let A (w : ℂ) := -a - a * I * exp ((frequency : ℂ) * w)
  have he : AnalyticAt ℂ (fun w : ℂ => exp ((frequency : ℂ) * w)) z :=
    analyticAt_cexp.comp' (analyticAt_const.fun_mul analyticAt_id)
  refine ⟨A, analyticAt_const.sub (analyticAt_const.fun_mul he), Eventually.of_forall ?_⟩
  intro w
  simp [A, a, frequency, stripMinorant, Complex.mul_re, Complex.mul_im, Complex.exp_im]
  ring

theorem stripMinorant_ofReal (L : ℂ) (x : ℝ) : stripMinorant L (x : ℂ) = -(1 / 4 : ℝ) := by
  simp [stripMinorant]

theorem stripMinorant_top {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    stripMinorant L ((x : ℂ) + (stripWidth L : ℂ) * I) = -(1 / 4 : ℝ) := by
  simp only [stripMinorant, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    I_im, I_re, mul_one, mul_zero, add_zero, zero_add]
  rw [div_mul_cancel₀ _ h.stripWidth_pos.ne', Real.sin_pi, mul_zero, add_zero]

theorem stripMinorant_nonpos {L z : ℂ} (h : UpperFixed L) (hz : z.re ≤ 0) :
    stripMinorant L z ≤ 0 := by
  let frequency := Real.pi / stripWidth L
  have hfrequency : 0 ≤ frequency := div_nonneg Real.pi_pos.le h.stripWidth_pos.le
  have he : Real.exp (frequency * z.re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hfrequency hz)
  have hsin := Real.sin_le_one (frequency * z.im)
  change -(1 / 4 : ℝ) + (1 / 4 : ℝ) * Real.exp (frequency * z.re) * Real.sin (frequency * z.im) ≤ 0
  have hprod := mul_le_mul_of_nonneg_left hsin
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (Real.exp_nonneg (frequency * z.re)))
  linarith

theorem stripMinorant_lower {L z : ℂ} (h : UpperFixed L) (hz₀ : 0 ≤ z.im)
    (hz₁ : z.im ≤ stripWidth L) : -(1 / 4 : ℝ) ≤ stripMinorant L z := by
  let frequency := Real.pi / stripWidth L
  have hfrequency : 0 ≤ frequency := div_nonneg Real.pi_pos.le h.stripWidth_pos.le
  have hπ : frequency * z.im ≤ Real.pi :=
    (mul_le_mul_of_nonneg_left hz₁ hfrequency).trans_eq (div_mul_cancel₀ _ h.stripWidth_pos.ne')
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hfrequency hz₀) hπ
  unfold stripMinorant
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hsin)

private theorem stripMinorant_hasDerivAt {L : ℂ} {w : ℝ → ℂ} {a : ℝ}
    (hw : HasDerivAt w ((a : ℂ) * I) 0) :
    HasDerivAt (fun t => stripMinorant L (w t))
      ((1 / 4 : ℝ) * (Real.pi / stripWidth L) *
        Real.exp (Real.pi / stripWidth L * (w 0).re) *
        Real.cos (Real.pi / stripWidth L * (w 0).im) * a) 0 := by
  let frequency := Real.pi / stripWidth L
  have hre : HasDerivAt (fun t => (w t).re) 0 0 := by
    simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, I_re, I_im, mul_zero, zero_mul, zero_sub, neg_zero] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hw
  have him : HasDerivAt (fun t => (w t).im) a 0 := by
    simpa only [Function.comp_apply, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hw
  have hE := (Real.hasDerivAt_exp _).comp 0 (hre.const_mul frequency)
  have hS := (Real.hasDerivAt_sin _).comp 0 (him.const_mul frequency)
  convert ((hE.mul hS).const_mul (1 / 4 : ℝ)).const_add (-(1 / 4 : ℝ)) using 1
  · ext t
    simp only [frequency, stripMinorant, Pi.mul_apply, Function.comp_apply]
    ring
  · simp only [frequency, mul_zero, zero_mul, zero_add, Function.comp_apply]
    ring

private theorem joinAcross_vertical_left (L : ℂ) (u : ℂ → ℝ) (x t : ℝ) (ht : t ≤ 0) :
    joinAcross L u (verticalLine x t) = u (verticalLine x t + (stripWidth L : ℂ) * I) := by
  simp only [joinAcross, verticalLine_im, if_pos ht]

private theorem joinAcross_vertical_right (L : ℂ) (u : ℂ → ℝ) {x : ℝ}
    (he : u ((x : ℂ) + (stripWidth L : ℂ) * I) = u (seamC L.im (x : ℂ)) + seamAngle L (x : ℂ))
    (t : ℝ) (ht : 0 ≤ t) :
    joinAcross L u (verticalLine x t) = u (seamC L.im (verticalLine x t)) +
      seamAngle L (verticalLine x t) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    rw [joinAcross_vertical_left L u x 0 le_rfl, verticalLine_at_zero, he]
  · simp only [joinAcross, verticalLine_im, if_neg (not_le.mpr h)]

private theorem stripMinorant_match {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    stripMinorant L ((x : ℂ) + (stripWidth L : ℂ) * I) =
      stripMinorant L (seamC L.im (x : ℂ)) + seamAngle L (x : ℂ) := by
  rw [stripMinorant_top h, h.seamC_ofReal, stripMinorant_ofReal, h.seamAngle_ofReal, add_zero]

/-- The strict derivative jump makes the joined minorant a lower comparison
function at the seam. -/
theorem lowerAt_joinAcross_stripMinorant {L : ℂ} (h : UpperFixed L) (x : ℝ)
    (hs : -(1 / 4 : ℝ) * (Real.pi / stripWidth L) *
        (Real.exp (Real.pi / stripWidth L * x) +
          deriv (seamT L.im) x * Real.exp (Real.pi / stripWidth L * seamT L.im x)) <
      deriv (fun t => Real.log (deriv (seamT L.im) t)) x) :
    LowerAt (joinAcross L (stripMinorant L)) (x : ℂ) := by
  have hdl : HasDerivAt (fun t => verticalLine x t + (stripWidth L : ℂ) * I)
      (((1 : ℝ) : ℂ) * I) 0 :=
    (hasDerivAt_along_vertical (hasDerivAt_id (x : ℂ))).add_const _
  have hl := stripMinorant_hasDerivAt (L := L) hdl
  simp only [verticalLine_at_zero, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im, mul_zero,
    mul_one, add_zero, sub_zero, zero_add] at hl
  rw [div_mul_cancel₀ _ h.stripWidth_pos.ne', Real.cos_pi, mul_neg_one] at hl
  have hdc := hasDerivAt_along_vertical (h.seamC_analyticAt x).differentiableAt.hasDerivAt
  rw [h.seamC_deriv_ofReal] at hdc
  have hc := stripMinorant_hasDerivAt (L := L) hdc
  simp only [verticalLine_at_zero, h.seamC_ofReal, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, Real.cos_zero, mul_one] at hc
  exact lowerAt_of_vertical_jump
    (joinAcross_vertical_left L _ x) (joinAcross_vertical_right L _ (stripMinorant_match h x))
    hl (hc.add (seamAngle_hasDerivAt_vertical h x)) (by linarith)

/-- The negative joined zero function has a strict upward derivative jump
when the logarithmic derivative of the real seam map decreases. -/
theorem lowerAt_neg_joinAcross_zero {L : ℂ} (h : UpperFixed L) (x : ℝ)
    (hs : deriv (fun t => Real.log (deriv (seamT L.im) t)) x < 0) :
    LowerAt (-(joinAcross L (fun _ => 0))) (x : ℂ) := by
  have hmatch : (0 : ℝ) = 0 + seamAngle L (x : ℂ) := by rw [h.seamAngle_ofReal, add_zero]
  refine lowerAt_of_vertical_jump (f := fun _ => 0) (g := fun t => -seamAngle L (verticalLine x t))
    ?_ ?_ (hasDerivAt_const _ _) (seamAngle_hasDerivAt_vertical h x).neg (neg_pos.mpr hs)
  · intro t ht
    simp only [Pi.neg_apply, joinAcross_vertical_left L (fun _ => 0) x t ht, neg_zero]
  · intro t ht
    simp only [Pi.neg_apply, joinAcross_vertical_right L (fun _ => 0) hmatch t ht, zero_add]

private theorem continuousAt_joinAcross_of_match {L : ℂ} (h : UpperFixed L) {u : ℂ → ℝ}
    (x : ℝ) (hl : ContinuousAt u ((x : ℂ) + (stripWidth L : ℂ) * I))
    (hr : ContinuousAt u (seamC L.im (x : ℂ)))
    (he : u ((x : ℂ) + (stripWidth L : ℂ) * I) = u (seamC L.im (x : ℂ)) + seamAngle L (x : ℂ)) :
    ContinuousAt (joinAcross L u) (x : ℂ) := by
  have hshift : ContinuousAt (fun z : ℂ => z + (stripWidth L : ℂ) * I) (x : ℂ) :=
    continuousAt_id.add continuousAt_const
  have hleft : ContinuousAt (fun z : ℂ => u (z + (stripWidth L : ℂ) * I)) (x : ℂ) :=
    hl.comp (f := fun z : ℂ => z + (stripWidth L : ℂ) * I) hshift
  have ha : ContinuousAt (seamAngle L) (x : ℂ) :=
    Complex.continuous_im.continuousAt.comp (analyticAt_seamLogDeriv h x).continuousAt
  have hright : ContinuousAt (fun z => u (seamC L.im z) + seamAngle L z) (x : ℂ) :=
    (hr.comp (h.seamC_analyticAt x).continuousAt).add ha
  have hh : joinAcross L u (x : ℂ) = u ((x : ℂ) + (stripWidth L : ℂ) * I) := by
    simp only [joinAcross, Complex.ofReal_im, le_refl, if_true]
  change Tendsto (joinAcross L u) (𝓝 (x : ℂ)) (𝓝 (joinAcross L u (x : ℂ)))
  rw [hh]
  exact Filter.Tendsto.if (hleft.tendsto.mono_left inf_le_left)
    (he.symm ▸ hright.tendsto.mono_left inf_le_left)

theorem continuousAt_joinAcross_stripMinorant {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    ContinuousAt (joinAcross L (stripMinorant L)) (x : ℂ) :=
  continuousAt_joinAcross_of_match h x (realPartAt_stripMinorant L _).continuousAt
    (realPartAt_stripMinorant L _).continuousAt (stripMinorant_match h x)

theorem continuousAt_joinAcross_zero {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    ContinuousAt (joinAcross L (fun _ => 0)) (x : ℂ) :=
  continuousAt_joinAcross_of_match h x continuousAt_const continuousAt_const
    (by rw [h.seamAngle_ofReal, add_zero])

theorem continuousAt_neg_joinAcross_zero {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    ContinuousAt (-(joinAcross L (fun _ => 0))) (x : ℂ) :=
  (continuousAt_joinAcross_zero h x).neg

end

end FiniteJulia
