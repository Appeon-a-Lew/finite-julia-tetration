import FiniteJulia.Strip.SeamReal
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Holomorphic transition across the straight exponential seam. -/

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

private noncomputable def seamLeftAngle (b : ℝ) (z : ℂ) : ℂ :=
  b * exp z / (1 + exp z)

private noncomputable def seamRightAngle (b : ℝ) (z : ℂ) : ℂ :=
  b / (1 + exp z)

private noncomputable def seamRatio (b : ℝ) (z : ℂ) : ℂ :=
  sin (seamLeftAngle b z) / sin (seamRightAngle b z)

/-- The holomorphic germ of the straight-seam parameter at a real point. -/
noncomputable def seamC (b : ℝ) (z : ℂ) : ℂ :=
  log (sin (b * exp z / (1 + exp z)) / sin (b / (1 + exp z)))

/-- The exponential strip coordinate followed by the Möbius map with tips
`L` and `conj L`. -/
noncomputable def stripPoint (L z : ℂ) : ℂ :=
  (L - conj L * exp z) / (1 - exp z)

private theorem seamLeftAngle_ofReal (b x : ℝ) :
    seamLeftAngle b x = (↑(b * Real.exp x / (1 + Real.exp x)) : ℂ) := by
  simp only [seamLeftAngle, ofReal_div, ofReal_mul, ofReal_add, ofReal_one, ofReal_exp]

private theorem seamRightAngle_ofReal (b x : ℝ) :
    seamRightAngle b x = (↑(b / (1 + Real.exp x)) : ℂ) := by
  simp only [seamRightAngle, ofReal_div, ofReal_add, ofReal_one, ofReal_exp]

private theorem seam_sin_pos {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    0 < Real.sin (L.im * Real.exp x / (1 + Real.exp x)) ∧
      0 < Real.sin (L.im / (1 + Real.exp x)) := by
  have he := Real.exp_pos x
  have hd : 0 < 1 + Real.exp x := by positivity
  have hb : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  have hu : L.im * Real.exp x / (1 + Real.exp x) < L.im := by
    apply (div_lt_iff₀ hd).mpr
    nlinarith [h.pos]
  have hv : L.im / (1 + Real.exp x) < L.im := by
    exact div_lt_self h.pos (by linarith)
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos h.pos he) hd) (hu.trans hb),
    Real.sin_pos_of_pos_of_lt_pi (div_pos h.pos hd) (hv.trans hb)⟩

private theorem seam_den_ne_ofReal (x : ℝ) : (1 : ℂ) + exp (x : ℂ) ≠ 0 := by
  rw [← ofReal_exp, ← ofReal_one, ← ofReal_add, ofReal_ne_zero]
  positivity

private theorem seam_sin_right_ne_ofReal {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    sin (seamRightAngle L.im x) ≠ 0 := by
  rw [seamRightAngle_ofReal, ← ofReal_sin, ofReal_ne_zero]
  exact (seam_sin_pos h x).2.ne'

private theorem seamRatio_ofReal (b x : ℝ) :
    seamRatio b x =
      (↑(Real.sin (b * Real.exp x / (1 + Real.exp x)) /
        Real.sin (b / (1 + Real.exp x))) : ℂ) := by
  rw [seamRatio, seamLeftAngle_ofReal, seamRightAngle_ofReal, ← ofReal_sin, ← ofReal_sin, ← ofReal_div]

private theorem seamRatio_slit_ofReal {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    seamRatio L.im x ∈ slitPlane := by
  rw [seamRatio_ofReal]
  apply mem_slitPlane_iff.mpr
  exact Or.inl (div_pos (seam_sin_pos h x).1 (seam_sin_pos h x).2)

private theorem seamLeftAngle_analyticAt {b : ℝ} {z : ℂ} (h : 1 + exp z ≠ 0) :
    AnalyticAt ℂ (seamLeftAngle b) z :=
  (analyticAt_const.fun_mul analyticAt_cexp).div (analyticAt_const.fun_add analyticAt_cexp) h

private theorem seamRightAngle_analyticAt {b : ℝ} {z : ℂ} (h : 1 + exp z ≠ 0) :
    AnalyticAt ℂ (seamRightAngle b) z :=
  analyticAt_const.div (analyticAt_const.fun_add analyticAt_cexp) h

private theorem seamRatio_analyticAt {b : ℝ} {z : ℂ} (h : 1 + exp z ≠ 0)
    (hs : sin (seamRightAngle b z) ≠ 0) : AnalyticAt ℂ (seamRatio b) z :=
  (analyticAt_sin.comp' (seamLeftAngle_analyticAt h)).div
    (analyticAt_sin.comp' (seamRightAngle_analyticAt h)) hs

theorem UpperFixed.seamC_analyticAt {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    AnalyticAt ℂ (seamC L.im) (x : ℂ) :=
  (analyticAt_clog (seamRatio_slit_ofReal h x)).comp'
    (seamRatio_analyticAt (seam_den_ne_ofReal x) (seam_sin_right_ne_ofReal h x))

theorem UpperFixed.seamC_ofReal {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    seamC L.im (x : ℂ) = (seamT L.im x : ℂ) := by
  change log (seamRatio L.im x) = _
  rw [seamRatio_ofReal, ← ofReal_log (div_pos (seam_sin_pos h x).1 (seam_sin_pos h x).2).le]
  rfl

theorem UpperFixed.seamC_deriv_ofReal {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    deriv (seamC L.im) (x : ℂ) = Complex.ofReal (deriv (seamT L.im) x) := by
  have hd := (h.seamC_analyticAt x).differentiableAt.hasDerivAt.comp_ofReal
  have hreal : HasDerivAt (seamT L.im) ((deriv (seamC L.im) (x : ℂ)).re) x := by
    simpa only [Function.comp_apply, reCLM_apply, h.seamC_ofReal, ofReal_re] using
      reCLM.hasFDerivAt.comp_hasDerivAt x hd
  have hc := hreal.ofReal_comp
  rw [hreal.deriv]
  exact hd.deriv.symm.trans (by simpa only [h.seamC_ofReal] using hc.deriv)

private theorem seam_conditions {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    ∀ᶠ z in 𝓝 (x : ℂ), 1 + exp z ≠ 0 ∧ sin (seamRightAngle L.im z) ≠ 0 ∧
      seamRatio L.im z ∈ slitPlane := by
  have hd : ContinuousAt (fun z : ℂ => 1 + exp z) (x : ℂ) :=
    continuousAt_const.add continuous_exp.continuousAt
  have hs := (seamRightAngle_analyticAt (b := L.im) (seam_den_ne_ofReal x)).continuousAt
  have ha := seamRatio_analyticAt (seam_den_ne_ofReal x) (seam_sin_right_ne_ofReal h x)
  exact (hd.eventually_mem (isOpen_ne.mem_nhds (seam_den_ne_ofReal x))).and
    (((continuous_sin.continuousAt.comp hs).eventually_mem
      (isOpen_ne.mem_nhds (seam_sin_right_ne_ofReal h x))).and
      (ha.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds (seamRatio_slit_ofReal h x))))

private theorem seamRatio_conj (b : ℝ) (z : ℂ) :
    seamRatio b (conj z) = conj (seamRatio b z) := by
  unfold seamRatio seamLeftAngle seamRightAngle
  rw [map_div₀, ← sin_conj, ← sin_conj]
  simp only [map_div₀, map_mul, map_add, map_one, conj_ofReal, exp_conj]

theorem UpperFixed.seamC_conj {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    ∀ᶠ z in 𝓝 (x : ℂ), seamC L.im (conj z) = conj (seamC L.im z) := by
  filter_upwards [seam_conditions h x] with z hz
  change log (seamRatio L.im (conj z)) = conj (log (seamRatio L.im z))
  rw [seamRatio_conj, log_conj _ (slitPlane_arg_ne_pi hz.2.2)]

private theorem seamRatio_neg {b : ℝ} {z : ℂ} (hd : 1 + exp z ≠ 0) :
    seamRatio b (-z) = (seamRatio b z)⁻¹ := by
  have hE := exp_ne_zero z
  have hd' : 1 + (exp z)⁻¹ = (1 + exp z) * (exp z)⁻¹ := by
    rw [add_mul, one_mul, mul_inv_cancel₀ hE, add_comm]
  have hu : seamLeftAngle b (-z) = seamRightAngle b z := by
    rw [seamLeftAngle, seamRightAngle, exp_neg, hd', mul_div_mul_right _ _ (inv_ne_zero hE)]
  have hv : seamRightAngle b (-z) = seamLeftAngle b z := by
    rw [seamRightAngle, seamLeftAngle, exp_neg, hd']
    field_simp [hE, hd]
  rw [seamRatio, hu, hv, seamRatio, inv_div]

theorem UpperFixed.seamC_neg_conj {L : ℂ} (h : UpperFixed L) :
    ∀ᶠ z in 𝓝 (0 : ℂ), seamC L.im (-conj z) = -conj (seamC L.im z) := by
  have h0 : ∀ᶠ z : ℂ in 𝓝 0, 1 + exp z ≠ 0 ∧ seamRatio L.im z ∈ slitPlane := by
    simpa only [ofReal_zero] using (seam_conditions h 0).mono fun _ hz => ⟨hz.1, hz.2.2⟩
  have hc : ∀ᶠ z : ℂ in 𝓝 0, 1 + exp (conj z) ≠ 0 ∧ seamRatio L.im (conj z) ∈ slitPlane := by
    have ht : Tendsto (fun z : ℂ => conj z) (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa only [map_zero] using (continuous_conj.continuousAt (x := (0 : ℂ))).tendsto
    exact ht.eventually h0
  have he : ∀ᶠ z : ℂ in 𝓝 0, seamC L.im (conj z) = conj (seamC L.im z) := by
    simpa only [ofReal_zero] using h.seamC_conj 0
  filter_upwards [hc, he] with z hz hez
  rw [← hez]
  change log (seamRatio L.im (-conj z)) = -log (seamRatio L.im (conj z))
  rw [seamRatio_neg hz.1, log_inv _ (slitPlane_arg_ne_pi hz.2)]

private theorem exp_double_i_sub_one (w : ℂ) :
    exp (2 * w * I) - 1 = exp (w * I) * (2 * I * sin w) := by
  have he : exp (w * I) - exp (-w * I) = 2 * I * sin w := by
    rw [← cos_add_sin_I, ← cos_sub_sin_I]
    ring
  rw [← he, mul_sub, ← exp_add, ← exp_add]
  congr 1
  · congr 1
    ring
  · rw [show w * I + -w * I = 0 by ring, exp_zero]

private theorem exp_stripPoint_seam_aux {L : ℂ} (h : UpperFixed L) {z : ℂ}
    (hd : 1 + exp z ≠ 0) (hs : sin (seamRightAngle L.im z) ≠ 0)
    (hr : seamRatio L.im z ∈ slitPlane) :
    exp (stripPoint L (z + (Real.pi : ℂ) * I)) =
      stripPoint L (seamC L.im z + ((L.im : ℂ) - Real.pi) * I) := by
  let b : ℂ := L.im
  let u := seamLeftAngle L.im z
  let v := seamRightAngle L.im z
  have huv : u + v = b := by
    dsimp only [u, v, b, seamLeftAngle, seamRightAngle]
    field_simp [hd]
    ring
  have hdiff : L - conj L = 2 * b * I := by
    apply Complex.ext <;> simp [b, Complex.mul_re, Complex.mul_im]
    ring
  have hconj : conj L = L - 2 * b * I := by linear_combination -hdiff
  have hL : L = conj L + 2 * b * I := by linear_combination hdiff
  let p := stripPoint L (z + (Real.pi : ℂ) * I)
  let q := exp p
  have hp : p = (L + conj L * exp z) / (1 + exp z) := by
    simp only [p, stripPoint, exp_add, exp_pi_mul_I, mul_neg, mul_one, sub_neg_eq_add]
  have hpL : p = L - 2 * u * I := by
    rw [hp, hconj]
    dsimp only [u, b, seamLeftAngle]
    field_simp [hd]
    ring
  have hpconj : p = conj L + 2 * v * I := by
    have hleft : L + conj L * exp z = (conj L + 2 * b * I) + conj L * exp z := by
      linear_combination hL
    rw [hp, hleft]
    dsimp only [v, b, seamRightAngle]
    field_simp [hd]
    ring
  have hfixedConj : exp (conj L) = conj L := by rw [exp_conj, h.fixed]
  have hqL : q - L = L * (exp (-2 * u * I) - 1) := by
    have he : L - 2 * u * I = L + -2 * u * I := by ring
    rw [show q = exp p from rfl, hpL, he, exp_add, h.fixed]
    ring
  have hqconj : q - conj L = conj L * (exp (2 * v * I) - 1) := by
    rw [show q = exp p from rfl, hpconj, exp_add, hfixedConj]
    ring
  have huExp : exp (-2 * u * I) - 1 = exp (-u * I) * (-(2 * I * sin u)) := by
    rw [show -2 * u * I = 2 * (-u) * I by ring, exp_double_i_sub_one, sin_neg]
    ring
  have hLphase : L * exp (-u * I) = conj L * exp (v * I) * exp (b * I) := by
    calc
      _ = exp (L + -u * I) := by rw [exp_add, h.fixed]
      _ = exp (conj L + v * I + b * I) := by
        congr 1
        linear_combination hdiff - I * huv
      _ = _ := by rw [exp_add, exp_add, hfixedConj]
  let w := exp (seamC L.im z + (b - Real.pi) * I)
  have hphase : exp ((b - Real.pi) * I) = -exp (b * I) := by
    rw [sub_mul, exp_sub, exp_pi_mul_I]
    ring
  have hw : w = (sin u / sin v) * (-exp (b * I)) := by
    change exp (log (seamRatio L.im z) + (b - Real.pi) * I) = _
    rw [exp_add, exp_log (slitPlane_ne_zero hr), hphase]
    rfl
  -- The ratio of the two tip differences determines the Möbius coordinate.
  have hcross : q - L = w * (q - conj L) := by
    rw [hqL, hqconj, hw, huExp, exp_double_i_sub_one, ← mul_assoc L, hLphase]
    have hs' : sin v ≠ 0 := hs
    field_simp [hs']
  have hw₀ : 1 - w ≠ 0 := by
    intro he
    have hw₁ : w = 1 := (sub_eq_zero.mp he).symm
    rw [hw₁, one_mul] at hcross
    have hl : L = conj L := by linear_combination -hcross
    have hi := congrArg Complex.im hl
    rw [conj_im] at hi
    linarith [h.pos]
  change q = (L - conj L * w) / (1 - w)
  apply (eq_div_iff hw₀).mpr
  linear_combination hcross

/-- Exponentiating a point on the straight seam sends it to the opposite
strip edge, with transition function `seamC`. -/
theorem UpperFixed.stripPoint_exp_seam {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    ∀ᶠ z in 𝓝 (x : ℂ), exp (stripPoint L (z + (Real.pi : ℂ) * I)) =
      stripPoint L (seamC L.im z + ((L.im : ℂ) - Real.pi) * I) :=
  (seam_conditions h x).mono fun _ hz => exp_stripPoint_seam_aux h hz.1 hz.2.1 hz.2.2

end FiniteJulia
