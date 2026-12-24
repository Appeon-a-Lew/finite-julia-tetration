import FiniteJulia.Tip.TipLines
import FiniteJulia.Tip.TipForm
import FiniteJulia.Tip.FlatProfile
import FiniteJulia.Tip.TwistedStrip
import FiniteJulia.Tip.TipTwist
import FiniteJulia.Selection.UpperTip
import FiniteJulia.Interval

/-! # Rotated Tip Coercivity and Arbitrary-Weight Uniform Edge Bounds

We generalize the Fourier coercivity argument at the upper fixed point `L` from
the fixed unrotated weight exponent `1/2` to an arbitrary weight exponent `γ₀ > 0`.

1. **Rotated Fourier Symbol Positivity** (`rotated_tip_symbol_positive`):
   Multiplying the shifted symbol `M_g(k, ε)` by the algebraic phase factor
   `u(ε) = i · conj((1 - L⁻¹) · ((τ - 2ε) + i σ))` makes the symmetrized symbol
   `S(g, ε, k) = e^B Re(u(ε) M_g(k, ε))` globally strongly convex in `k ∈ ℝ`
   (`S'' ≥ 40`) for every `g ∈ (0, 1/200]` and `ε ∈ [0, 1]`, with strictly
   negative quadratic discriminant at `k = 0`. Hence `Re(u(ε) M_g(k, ε)) > 0`
   for all `k ∈ ℝ`.

2. **Arbitrary-Exponent Flat Profile Rigidity** (`flatProfile_zero_of_gamma`):
   For *every* `γ₀ > 0`, any entire `tipPeriod`-periodic profile bounded on
   `z.re ≤ 0` with `O(exp(-γ₀ z.re))` decay on the bands and reflected jump
   vanishes identically.

3. **Arbitrary-Exponent Twisted Strip Descent** (`twisted_strip_vanish_gamma`,
   `difference_period_twist_gamma`, `full_turn_twist_gamma`):
   For every `γ₀ ∈ (0, 1/2]`, both coarse-scale twisted periods at the tip
   remain non-degenerate.

4. **Upgraded Uniform Edge Bounds & Sub-Polynomial Tip Growth**:
   For every integer `m ≥ 2` and every real `γ₀ > 0`,
   `‖edgePoly δ w‖^γ₀ · ‖p_n(X w)‖ ≤ B_γ₀` uniformly in `n` and `‖w‖ ≤ 1`,
   and consequently `‖p_n(L)‖ ≤ C_ε · n^ε` for every `ε > 0`.
-/

namespace FiniteJulia
open Filter Set MeasureTheory Complex Metric
open scoped Topology FourierTransform ComplexConjugate Real
noncomputable section

/-! ## Section 1: Parameter Enclosures and Rotated Fourier Symbol Positivity -/

private def mu0 : ℂ := upperFixedPoint⁻¹

private theorem exp_neg_L : exp (-upperFixedPoint) = mu0 := by
  rw [exp_neg, upperFixedPoint_spec.fixed, mu0]

private theorem mu0_bounds :
    (0.1683 < mu0.re ∧ mu0.re < 0.16845) ∧
    (-0.7078 < mu0.im ∧ mu0.im < -0.7077) ∧
    (0.7274 < ‖mu0‖ ∧ ‖mu0‖ < 0.7276) ∧
    (1.192 < ‖(1 : ℂ) - mu0‖ ^ 2 ∧ ‖(1 : ℂ) - mu0‖ < 1.093) := by
  have hL := upperFixedPoint_spec.precise_bounds
  let L := upperFixedPoint
  have hN1 : 1.889406 < Complex.normSq L := by
    rw [Complex.normSq_apply]
    nlinarith [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2]
  have hN2 : Complex.normSq L < 1.889408 := by
    rw [Complex.normSq_apply]
    nlinarith [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2]
  have hNp : 0 < Complex.normSq L := by linarith
  have hre : mu0.re = L.re / Complex.normSq L := by
    simp [mu0, L, Complex.inv_re]
  have him : mu0.im = -L.im / Complex.normSq L := by
    simp [mu0, L, Complex.inv_im]
  have hre1 : 0.1683 < mu0.re := by
    rw [hre, lt_div_iff₀ hNp]; nlinarith [hL.1, hN2]
  have hre2 : mu0.re < 0.16845 := by
    rw [hre, div_lt_iff₀ hNp]; nlinarith [hL.2.1, hN1]
  have him1 : -0.7078 < mu0.im := by
    rw [him, lt_div_iff₀ hNp]; nlinarith [hL.2.2.2, hN1]
  have him2 : mu0.im < -0.7077 := by
    rw [him, div_lt_iff₀ hNp]; nlinarith [hL.2.2.1, hN2]
  have hnsq : ‖mu0‖ ^ 2 = (Complex.normSq L)⁻¹ := by
    rw [mu0, norm_inv, inv_pow, Complex.sq_norm]
  have hmn1 : 0.7274 < ‖mu0‖ := by
    by_contra h
    push_neg at h
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [hnsq, inv_le_comm₀ hNp (by norm_num)] at hsq
    norm_num at hsq
    linarith
  have hmn2 : ‖mu0‖ < 0.7276 := by
    by_contra h
    push_neg at h
    have hsq := pow_le_pow_left₀ (by norm_num) h 2
    rw [hnsq, le_inv_comm₀ (by norm_num) hNp] at hsq
    norm_num at hsq
    linarith
  have h1sq : ‖(1 : ℂ) - mu0‖ ^ 2 = (1 - mu0.re) ^ 2 + mu0.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have h1lo : 1.192 < ‖(1 : ℂ) - mu0‖ ^ 2 := by
    rw [h1sq]; nlinarith
  have h1hi : ‖(1 : ℂ) - mu0‖ < 1.093 := by
    by_contra h
    push_neg at h
    have hsq := pow_le_pow_left₀ (by norm_num) h 2
    rw [h1sq] at hsq
    nlinarith
  exact ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩, ⟨hmn1, hmn2⟩, ⟨h1lo, h1hi⟩⟩

/-- Complex phase weight `u(ε) = i · conj((1 - L⁻¹)((τ - 2ε) + i σ))` chosen
so that the rotated `g = 0` symbol has vanishing first derivative at `k = 0`. -/
def rotationWeight (ε : ℝ) : ℂ :=
  I * conj ((1 - mu0) * (((tipPeriod.im - 2 * ε : ℝ) : ℂ) + (tipPeriod.re : ℂ) * I))

/-- Shifted boundary multiplier `μ(g) = exp(2πi g - L)`. -/
def shiftMult (g : ℝ) : ℂ := exp ((g : ℂ) * fullTurn - upperFixedPoint)

theorem shiftMult_eq (g : ℝ) :
    shiftMult g = exp (((2 * Real.pi * g : ℝ) : ℂ) * I) * mu0 := by
  rw [shiftMult, exp_sub, exp_neg_L.symm, exp_neg, div_eq_mul_inv]
  congr 1
  simp [fullTurn]
  ring_nf

theorem norm_shiftMult (g : ℝ) : ‖shiftMult g‖ = ‖mu0‖ := by
  rw [shiftMult_eq, norm_mul, norm_exp_ofReal_mul_I, one_mul]

/-- The generalized Fourier symbol `M_g(k, ε)` at real strip shift `g`. -/
def rotatedSymbol (g ε k : ℝ) : ℂ :=
  let D := g * tipPeriod.re + k * (tipPeriod.im - 2 * Real.pi)
  let θ := g * tipPeriod.im - k * tipPeriod.re
  let B := g * tipPeriod.re + k * (tipPeriod.im - Real.pi - ε)
  (1 - shiftMult g * exp (-(D : ℂ) - (θ : ℂ) * I)) +
    (Real.exp (-2 * B) : ℂ) * (shiftMult g - exp ((D : ℂ) + (θ : ℂ) * I))

private theorem rotationWeight_re_im (ε : ℝ) :
    let a := (1 - mu0).re
    let b := (1 - mu0).im
    let t := tipPeriod.im - 2 * ε
    (rotationWeight ε).re = a * tipPeriod.re + b * t ∧
    (rotationWeight ε).im = a * t - b * tipPeriod.re := by
  dsimp only [rotationWeight]
  simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem rotationWeight_bounds {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    let t := tipPeriod.im - 2 * ε
    0.75 * t ≤ (rotationWeight ε).re ∧
    0.67 * t ≤ (rotationWeight ε * mu0).re ∧
    ‖rotationWeight ε‖ ≤ 1.10 * t ∧
    ‖rotationWeight ε‖ ≤ 9 := by
  have hm := mu0_bounds
  have hK := tipPeriod_bounds
  intro t
  have ht1 : 5.94 ≤ t := by dsimp [t]; linarith [hK.2.1, hε.2]
  have ht2 : t ≤ 7.96 := by dsimp [t]; linarith [hK.2.2, hε.1]
  have ha1 : 0.83155 < (1 - mu0).re := by simp; linarith [hm.1.2]
  have ha2 : (1 - mu0).re < 0.8317 := by simp; linarith [hm.1.1]
  have hb1 : 0.7077 < (1 - mu0).im := by simp; linarith [hm.2.1.2]
  have hb2 : (1 - mu0).im < 0.7078 := by simp; linarith [hm.2.1.1]
  obtain ⟨hure, huim⟩ := rotationWeight_re_im ε
  change (rotationWeight ε).re = (1 - mu0).re * tipPeriod.re + (1 - mu0).im * t at hure
  change (rotationWeight ε).im = (1 - mu0).re * t - (1 - mu0).im * tipPeriod.re at huim
  have hre : 0.75 * t ≤ (rotationWeight ε).re := by
    rw [hure]; nlinarith only [ha1, hb1, ht1, ht2, hK.1.1]
  have huim_lo : 0.83155 * t - 0.7078 * 0.513 ≤ (rotationWeight ε).im := by
    rw [huim]; nlinarith only [ha1, hb2, ht1, hK.1.1, hK.1.2]
  have hure_lo : 0.83155 * 0.51 + 0.7077 * t ≤ (rotationWeight ε).re := by
    rw [hure]; nlinarith only [ha1, hb1, ht1, hK.1.1]
  have hum : 0.67 * t ≤ (rotationWeight ε * mu0).re := by
    rw [Complex.mul_re]
    nlinarith only [hure_lo, huim_lo, hm.1.1, hm.2.1.2, ht1]
  have hnorm_w : ‖((t : ℂ) + (tipPeriod.re : ℂ) * I)‖ ≤ t + 0.03 := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im,
      zero_add]
    nlinarith only [ht1, hK.1.1, hK.1.2]
  have hunorm : ‖rotationWeight ε‖ ≤ 1.10 * t := by
    have heq : ‖rotationWeight ε‖ = ‖(1 : ℂ) - mu0‖ * ‖((t : ℂ) + (tipPeriod.re : ℂ) * I)‖ := by
      rw [rotationWeight, norm_mul, norm_I, one_mul, norm_conj, norm_mul]
    rw [heq]
    have hmul := mul_le_mul hm.2.2.2.2.le hnorm_w (norm_nonneg _) (by norm_num)
    nlinarith only [hmul, ht1]
  exact ⟨hre, hum, hunorm, by linarith⟩

private theorem norm_exp_mul_sub_one_le (a : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (a * (t : ℂ)) - 1‖ ≤ ‖a‖ * t * Real.exp (‖a‖ * t) := by
  have hd : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun x : ℝ => exp (a * (x : ℂ))) (a * exp (a * (s : ℂ))) (Icc 0 t) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => a * (x : ℂ)) a s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul a
    simpa [mul_comm] using (h1.cexp).hasDerivWithinAt
  have hb : ∀ s ∈ Icc (0 : ℝ) t, ‖a * exp (a * (s : ℂ))‖ ≤ ‖a‖ * Real.exp (‖a‖ * t) := by
    intro s hs
    rw [norm_mul, Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg a)
    apply Real.exp_le_exp.mpr
    have hre : (a * (s : ℂ)).re = a.re * s := by simp
    rw [hre]
    calc
      a.re * s ≤ ‖a‖ * s := mul_le_mul_of_nonneg_right (Complex.re_le_norm a) hs.1
      _ ≤ ‖a‖ * t := mul_le_mul_of_nonneg_left hs.2 (norm_nonneg a)
  have hmv := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [Real.norm_of_nonneg ht, mul_assoc, mul_comm, mul_left_comm] using hmv

private theorem norm_exp_I_mul_sub_one_le (x : ℝ) (hx : 0 ≤ x) :
    ‖exp ((x : ℂ) * I) - 1‖ ≤ x := by
  have hd : ∀ s ∈ Icc (0 : ℝ) x,
      HasDerivWithinAt (fun t : ℝ => exp ((t : ℂ) * I)) (I * exp ((s : ℂ) * I)) (Icc 0 x) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I
    simpa [mul_comm] using (h1.cexp).hasDerivWithinAt
  have hb : ∀ s ∈ Icc (0 : ℝ) x, ‖I * exp ((s : ℂ) * I)‖ ≤ 1 := by
    intro s _
    rw [norm_mul, norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hmv := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)
  simpa [Real.norm_of_nonneg hx] using hmv

private theorem cosh_mono_exp {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (k : ℝ) :
    Real.exp (q * k) + Real.exp (-q * k) ≤ Real.exp (p * k) + Real.exp (-p * k) := by
  have h_nonneg (x : ℝ) (hx : 0 ≤ x) :
      Real.exp (q * x) + Real.exp (-q * x) ≤ Real.exp (p * x) + Real.exp (-p * x) := by
    have h1 : 0 ≤ Real.exp (p * x) - Real.exp (q * x) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hqp hx))
    have h2 : 0 ≤ 1 - Real.exp (-(p + q) * x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have hprod := mul_nonneg h1 h2
    have he1 : Real.exp (p * x) * Real.exp (-(p + q) * x) = Real.exp (-q * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (q * x) * Real.exp (-(p + q) * x) = Real.exp (-p * x) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show (Real.exp (p * x) - Real.exp (q * x)) * (1 - Real.exp (-(p + q) * x)) =
      (Real.exp (p * x) + Real.exp (-p * x)) - (Real.exp (q * x) + Real.exp (-q * x)) by
      linear_combination -he1 + he2]
  rcases le_total 0 k with hk | hk
  · exact h_nonneg k hk
  · have := h_nonneg (-k) (neg_nonneg.mpr hk)
    simpa [mul_neg, neg_mul, add_comm] using this

private theorem two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

private theorem quadratic_lower_of_second_deriv {f f' : ℝ → ℝ} {m : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, ∃ d, HasDerivAt f' d x ∧ m ≤ d) (x : ℝ) :
    f 0 + f' 0 * x + (m / 2) * x ^ 2 ≤ f x := by
  let g (t : ℝ) := f t - (f 0 + f' 0 * t + (m / 2) * t ^ 2)
  let g' (t : ℝ) := f' t - (f' 0 + m * t)
  have hg : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => f 0 + f' 0 * s + (m / 2) * s ^ 2) (f' 0 + m * t) t := by
      have ha : HasDerivAt (fun s : ℝ => f 0 + f' 0 * s) (f' 0) t := by
        simpa using (hasDerivAt_id t).const_mul (f' 0) |>.const_add (f 0)
      have hb : HasDerivAt (fun s : ℝ => (m / 2) * s ^ 2) (m * t) t := by
        have := ((hasDerivAt_pow 2 t).const_mul (m / 2))
        convert this using 1; ring
      exact ha.add hb
    exact (hf t).sub h1
  have hg' : ∀ t, 0 ≤ deriv g' t := by
    intro t
    obtain ⟨d, hd, hmd⟩ := hf' t
    have hsub : HasDerivAt g' (d - m) t := by
      have hlin : HasDerivAt (fun s => f' 0 + m * s) m t := by
        simpa using (hasDerivAt_id t).const_mul m |>.const_add (f' 0)
      exact hd.sub hlin
    rw [hsub.deriv]
    linarith
  have hg'_diff : Differentiable ℝ g' := by
    intro t
    obtain ⟨d, hd, _⟩ := hf' t
    have hlin : HasDerivAt (fun s => f' 0 + m * s) m t := by
      simpa using (hasDerivAt_id t).const_mul m |>.const_add (f' 0)
    exact (hd.sub hlin).differentiableAt
  have hmono : Monotone g' := monotone_of_deriv_nonneg hg'_diff hg'
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']
  suffices hge : 0 ≤ g x by dsimp [g] at hge; linarith
  rcases le_total 0 x with hx | hx
  · rw [← hg0]
    exact monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hg t).deriv, ← hg'0]; exact hmono (interior_subset ht).1)
      (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  · rw [← hg0]
    exact antitoneOn_of_deriv_nonpos (convex_Icc x 0)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hg t).deriv, ← hg'0]; exact hmono (interior_subset ht).2)
      (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx

/-- Symmetrized rotated symbol `e^B · Re(u(ε) · M_g(k, ε))`. -/
private def symmSymbol (g ε k : ℝ) : ℝ :=
  let u := rotationWeight ε
  let μ := shiftMult g
  let p := tipPeriod.im - Real.pi - ε
  let q := Real.pi - ε
  let σ := tipPeriod.re
  let τ := tipPeriod.im
  (u * (exp ((g * σ + p * k : ℝ) : ℂ) +
        μ * exp ((-(g * σ + p * k) : ℝ) : ℂ) -
        μ * exp (((q * k : ℝ) : ℂ) - ((g * τ - k * σ : ℝ) : ℂ) * I) -
        exp (((-q * k : ℝ) : ℂ) + ((g * τ - k * σ : ℝ) : ℂ) * I))).re

private theorem symmSymbol_eq (g ε k : ℝ) :
    symmSymbol g ε k =
      Real.exp (g * tipPeriod.re + k * (tipPeriod.im - Real.pi - ε)) *
        (rotationWeight ε * rotatedSymbol g ε k).re := by
  let B := g * tipPeriod.re + k * (tipPeriod.im - Real.pi - ε)
  let D := g * tipPeriod.re + k * (tipPeriod.im - 2 * Real.pi)
  let θ := g * tipPeriod.im - k * tipPeriod.re
  have hscale : (Real.exp B : ℂ) * (rotationWeight ε * rotatedSymbol g ε k) =
      rotationWeight ε * ((Real.exp B : ℂ) * rotatedSymbol g ε k) := by ring
  have hre : Real.exp B * (rotationWeight ε * rotatedSymbol g ε k).re =
      ((Real.exp B : ℂ) * (rotationWeight ε * rotatedSymbol g ε k)).re := by
    symm
    rw [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [hre, hscale]
  dsimp only [rotatedSymbol]
  rw [ofReal_exp, ofReal_exp, mul_add]
  have hterm1 : exp (B : ℂ) * (1 - shiftMult g * exp (-(D : ℂ) - (θ : ℂ) * I)) =
      exp ((g * tipPeriod.re + (tipPeriod.im - Real.pi - ε) * k : ℝ) : ℂ) -
      shiftMult g * exp ((((Real.pi - ε) * k : ℝ) : ℂ) - ((g * tipPeriod.im - k * tipPeriod.re : ℝ) : ℂ) * I) := by
    rw [mul_sub, mul_one, mul_left_comm, ← exp_add]
    congr 1
    · congr 1; dsimp only [B]; push_cast; ring
    · congr 2; dsimp only [B, D, θ]; push_cast; ring
  have hterm2 : exp (B : ℂ) * (exp ((-2 * B : ℝ) : ℂ) * (shiftMult g - exp ((D : ℂ) + (θ : ℂ) * I))) =
      shiftMult g * exp ((-(g * tipPeriod.re + (tipPeriod.im - Real.pi - ε) * k) : ℝ) : ℂ) -
      exp (((-(Real.pi - ε) * k : ℝ) : ℂ) + ((g * tipPeriod.im - k * tipPeriod.re : ℝ) : ℂ) * I) := by
    rw [← mul_assoc, ← exp_add, show (B : ℂ) + ((-2 * B : ℝ) : ℂ) = ((-B : ℝ) : ℂ) by push_cast; ring,
      mul_sub, ← exp_add, mul_comm (exp ((-B : ℝ) : ℂ)) (shiftMult g)]
    congr 1
    · congr 2; dsimp only [B]; push_cast; ring
    · congr 1; dsimp only [B, D, θ]; push_cast; ring
  change symmSymbol g ε k = (rotationWeight ε *
    (exp (B : ℂ) * (1 - shiftMult g * exp (-(D : ℂ) - (θ : ℂ) * I)) +
     exp (B : ℂ) * (exp ((-2 * B : ℝ) : ℂ) * (shiftMult g - exp ((D : ℂ) + (θ : ℂ) * I))))).re
  rw [hterm1, hterm2]
  dsimp only [symmSymbol]
  congr 2
  ring

private def symmDeriv (g ε k : ℝ) : ℝ :=
  let u := rotationWeight ε
  let μ := shiftMult g
  let p := tipPeriod.im - Real.pi - ε
  let q := Real.pi - ε
  let σ := tipPeriod.re
  let τ := tipPeriod.im
  let z : ℂ := (q : ℂ) + (σ : ℂ) * I
  (u * ((p : ℂ) * exp ((g * σ + p * k : ℝ) : ℂ) -
        (p : ℂ) * μ * exp ((-(g * σ + p * k) : ℝ) : ℂ) -
        z * μ * exp (((q * k : ℝ) : ℂ) - ((g * τ - k * σ : ℝ) : ℂ) * I) +
        z * exp (((-q * k : ℝ) : ℂ) + ((g * τ - k * σ : ℝ) : ℂ) * I))).re

private def symmDeriv2 (g ε k : ℝ) : ℝ :=
  let u := rotationWeight ε
  let μ := shiftMult g
  let p := tipPeriod.im - Real.pi - ε
  let q := Real.pi - ε
  let σ := tipPeriod.re
  let τ := tipPeriod.im
  let z : ℂ := (q : ℂ) + (σ : ℂ) * I
  (u * (((p : ℂ) ^ 2) * exp ((g * σ + p * k : ℝ) : ℂ) +
        ((p : ℂ) ^ 2) * μ * exp ((-(g * σ + p * k) : ℝ) : ℂ) -
        z ^ 2 * μ * exp (((q * k : ℝ) : ℂ) - ((g * τ - k * σ : ℝ) : ℂ) * I) -
        z ^ 2 * exp (((-q * k : ℝ) : ℂ) + ((g * τ - k * σ : ℝ) : ℂ) * I))).re

private theorem hasDerivAt_cexp_affine (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (a + b * (t : ℂ))) (b * exp (a + b * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun t : ℝ => a + b * (t : ℂ)) b x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul b |>.const_add a
  simpa [mul_comm] using h1.cexp

private theorem symmSymbol_hasDerivAt (g ε k : ℝ) :
    HasDerivAt (symmSymbol g ε) (symmDeriv g ε k) k := by
  let u := rotationWeight ε
  let μ := shiftMult g
  let p := tipPeriod.im - Real.pi - ε
  let q := Real.pi - ε
  let σ := tipPeriod.re
  let τ := tipPeriod.im
  let z : ℂ := (q : ℂ) + (σ : ℂ) * I
  have heq : symmSymbol g ε = fun (t : ℝ) =>
      (u * (exp ((g * σ : ℂ) + (p : ℂ) * (t : ℂ)) +
            μ * exp ((-(g * σ : ℂ)) + (-(p : ℂ)) * (t : ℂ)) -
            μ * exp ((-(g * τ : ℂ) * I) + z * (t : ℂ)) -
            exp (((g * τ : ℂ) * I) + (-z) * (t : ℂ)))).re := by
    funext t
    dsimp only [symmSymbol, u, μ, p, q, σ, τ, z]
    congr 2; congr 1; congr 1
    · congr 1
      · congr 1; push_cast; ring
      · congr 2; push_cast; ring
    · congr 2; push_cast; ring
    · congr 1; push_cast; ring
  rw [heq]
  have h1 := hasDerivAt_cexp_affine (g * σ : ℂ) (p : ℂ) k
  have h2 := (hasDerivAt_cexp_affine (-(g * σ : ℂ)) (-(p : ℂ)) k).const_mul μ
  have h3 := (hasDerivAt_cexp_affine (-(g * τ : ℂ) * I) z k).const_mul μ
  have h4 := hasDerivAt_cexp_affine ((g * τ : ℂ) * I) (-z) k
  have hcomb := (((h1.add h2).sub h3).sub h4).const_mul u
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt k hcomb
  convert hre using 1
  dsimp only [symmDeriv, u, μ, p, q, σ, τ, z, Complex.reCLM_apply]
  congr 1
  have e1 : (g * σ : ℂ) + (p : ℂ) * (k : ℂ) = ((g * σ + p * k : ℝ) : ℂ) := by push_cast; ring
  have e2 : -(g * σ : ℂ) + -(p : ℂ) * (k : ℂ) = ((-(g * σ + p * k) : ℝ) : ℂ) := by push_cast; ring
  have e3 : -(g * τ : ℂ) * I + ((q : ℂ) + (σ : ℂ) * I) * (k : ℂ) =
      ((q * k : ℝ) : ℂ) - ((g * τ - k * σ : ℝ) : ℂ) * I := by push_cast; ring
  have e4 : (g * τ : ℂ) * I + -((q : ℂ) + (σ : ℂ) * I) * (k : ℂ) =
      ((-q * k : ℝ) : ℂ) + ((g * τ - k * σ : ℝ) : ℂ) * I := by push_cast; ring
  rw [e1, e2, e3, e4]
  ring

private theorem symmDeriv_hasDerivAt (g ε k : ℝ) :
    HasDerivAt (symmDeriv g ε) (symmDeriv2 g ε k) k := by
  let u := rotationWeight ε
  let μ := shiftMult g
  let p := tipPeriod.im - Real.pi - ε
  let q := Real.pi - ε
  let σ := tipPeriod.re
  let τ := tipPeriod.im
  let z : ℂ := (q : ℂ) + (σ : ℂ) * I
  have heq : symmDeriv g ε = fun (t : ℝ) =>
      (u * ((p : ℂ) * exp ((g * σ : ℂ) + (p : ℂ) * (t : ℂ)) -
            (p : ℂ) * μ * exp ((-(g * σ : ℂ)) + (-(p : ℂ)) * (t : ℂ)) -
            z * μ * exp ((-(g * τ : ℂ) * I) + z * (t : ℂ)) +
            z * exp (((g * τ : ℂ) * I) + (-z) * (t : ℂ)))).re := by
    funext t
    dsimp only [symmDeriv, u, μ, p, q, σ, τ, z]
    congr 2; congr 1
    · congr 1
      · congr 1
        · congr 2; push_cast; ring
        · congr 2; push_cast; ring
      · congr 2; push_cast; ring
    · congr 2; push_cast; ring
  rw [heq]
  have h1 := (hasDerivAt_cexp_affine (g * σ : ℂ) (p : ℂ) k).const_mul (p : ℂ)
  have h2 := (hasDerivAt_cexp_affine (-(g * σ : ℂ)) (-(p : ℂ)) k).const_mul ((p : ℂ) * μ)
  have h3 := (hasDerivAt_cexp_affine (-(g * τ : ℂ) * I) z k).const_mul (z * μ)
  have h4 := (hasDerivAt_cexp_affine ((g * τ : ℂ) * I) (-z) k).const_mul z
  have hcomb := (((h1.sub h2).sub h3).add h4).const_mul u
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt k hcomb
  convert hre using 1
  dsimp only [symmDeriv2, u, μ, p, q, σ, τ, z, Complex.reCLM_apply]
  congr 1
  have e1 : (g * σ : ℂ) + (p : ℂ) * (k : ℂ) = ((g * σ + p * k : ℝ) : ℂ) := by push_cast; ring
  have e2 : -(g * σ : ℂ) + -(p : ℂ) * (k : ℂ) = ((-(g * σ + p * k) : ℝ) : ℂ) := by push_cast; ring
  have e3 : -(g * τ : ℂ) * I + ((q : ℂ) + (σ : ℂ) * I) * (k : ℂ) =
      ((q * k : ℝ) : ℂ) - ((g * τ - k * σ : ℝ) : ℂ) * I := by push_cast; ring
  have e4 : (g * τ : ℂ) * I + -((q : ℂ) + (σ : ℂ) * I) * (k : ℂ) =
      ((-q * k : ℝ) : ℂ) + ((g * τ - k * σ : ℝ) : ℂ) * I := by push_cast; ring
  rw [e1, e2, e3, e4]
  ring

set_option maxHeartbeats 800000 in
private theorem symmDeriv2_ge_forty {g ε : ℝ} (hg : g ∈ Icc (0 : ℝ) (1 / 200))
    (hε : ε ∈ Icc (0 : ℝ) 1) (k : ℝ) : 40 ≤ symmDeriv2 g ε k := by
  have hK := tipPeriod_bounds
  have hm := mu0_bounds
  have hu := rotationWeight_bounds hε
  let u := rotationWeight ε
  let μ := shiftMult g
  let p := tipPeriod.im - Real.pi - ε
  let q := Real.pi - ε
  let σ := tipPeriod.re
  let t := tipPeriod.im - 2 * ε
  let z : ℂ := (q : ℂ) + (σ : ℂ) * I
  have hp_lo : 3.798 ≤ p := by dsimp [p]; linarith [hK.2.1, Real.pi_lt_d6, hε.2]
  have hq_lo : 2.14 ≤ q := by dsimp [q]; linarith [Real.pi_gt_d6, hε.2]
  have hq_hi : q ≤ 3.15 := by dsimp [q]; linarith [Real.pi_lt_d6, hε.1]
  have hpq : q + 1.656 ≤ p := by dsimp [p, q]; linarith [hK.2.1, Real.pi_lt_d6]
  have ht_lo : 5.94 ≤ t := by dsimp [t]; linarith [hK.2.1, hε.2]
  have hre_uμ : 0.64 * t ≤ (u * μ).re := by
    have hdiff : u * μ - u * mu0 = u * mu0 * (exp (((2 * Real.pi * g : ℝ) : ℂ) * I) - 1) := by
      rw [show μ = exp (((2 * Real.pi * g : ℝ) : ℂ) * I) * mu0 from shiftMult_eq g]
      ring
    have hnd : ‖u * μ - u * mu0‖ ≤ ‖u‖ * ‖mu0‖ * (2 * Real.pi * g) := by
      rw [hdiff, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_exp_I_mul_sub_one_le _ (mul_nonneg (by positivity) hg.1)) (by positivity)
    have h1 := Complex.abs_re_le_norm (u * μ - u * mu0)
    rw [sub_re] at h1
    have h2 : (u * mu0).re - (u * μ).re ≤ ‖u‖ * ‖mu0‖ * (2 * Real.pi * g) := by
      have := (neg_le_abs ((u * μ).re - (u * mu0).re)).trans (h1.trans hnd)
      linarith
    have h3 : 2 * Real.pi * g ≤ 0.0315 := by nlinarith only [Real.pi_lt_d6, Real.pi_pos, hg.1, hg.2]
    have ht0 : 0 ≤ 1.10 * t := by linarith [ht_lo]
    have h4 : ‖u‖ * ‖mu0‖ * (2 * Real.pi * g) ≤ (1.10 * t) * 0.7276 * 0.0315 := by
      have hm1 : ‖u‖ * ‖mu0‖ ≤ (1.10 * t) * 0.7276 :=
        mul_le_mul hu.2.2.1 hm.2.2.1.2.le (norm_nonneg _) ht0
      exact mul_le_mul hm1 h3 (mul_nonneg (by positivity) hg.1) (by linarith [ht0])
    nlinarith only [hu.2.1, h2, h4, ht_lo]
  have hexp_pos : 1 ≤ Real.exp (g * σ) :=
    Real.one_le_exp (mul_nonneg hg.1 (by linarith [hK.1.1]))
  have hexp_neg : 0.997 ≤ Real.exp (-(g * σ)) := by
    have := Real.add_one_le_exp (-(g * σ))
    nlinarith [hK.1.2, hg.2]
  have hzsq : ‖z ^ 2‖ ≤ q ^ 2 + 0.27 := by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [z, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im,
      zero_add]
    nlinarith [hK.1.1, hK.1.2]
  have hB2 : ‖u * (z ^ 2)‖ ≤ 1.10 * t * (q ^ 2 + 0.27) := by
    rw [norm_mul]
    exact mul_le_mul hu.2.2.1 hzsq (norm_nonneg _) (by positivity)
  have hB1 : ‖u * (z ^ 2 * μ)‖ ≤ 1.10 * t * (q ^ 2 + 0.27) := by
    rw [norm_mul, norm_mul, norm_shiftMult]
    have hmul : ‖z ^ 2‖ * ‖mu0‖ ≤ ‖z ^ 2‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (by linarith [hm.2.2.1.2])
    exact (mul_le_mul_of_nonneg_left hmul (norm_nonneg _)).trans (by
      rw [← norm_mul]; exact hB2)
  have hre_term (w : ℂ) (x y : ℝ) :
      -(‖w‖ * Real.exp x) ≤ -(w * exp ((x : ℂ) + (y : ℂ) * I)).re := by
    have h1 := Complex.re_le_norm (w * exp ((x : ℂ) + (y : ℂ) * I))
    rw [norm_mul, Complex.norm_exp] at h1
    simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] at h1
    linarith
  have hsplit : symmDeriv2 g ε k =
      p ^ 2 * u.re * Real.exp (g * σ) * Real.exp (p * k) +
      p ^ 2 * (u * μ).re * Real.exp (-(g * σ)) * Real.exp (-p * k) -
      (u * (z ^ 2 * μ) * exp (((q * k : ℝ) : ℂ) + ((-(g * tipPeriod.im - k * σ) : ℝ) : ℂ) * I)).re -
      (u * z ^ 2 * exp (((-q * k : ℝ) : ℂ) + ((g * tipPeriod.im - k * σ : ℝ) : ℂ) * I)).re := by
    have he1 : exp ((g * σ + p * k : ℝ) : ℂ) =
        ((Real.exp (g * σ) * Real.exp (p * k) : ℝ) : ℂ) := by
      rw [← ofReal_exp, Real.exp_add]
    have he2 : exp ((-(g * σ + p * k) : ℝ) : ℂ) =
        ((Real.exp (-(g * σ)) * Real.exp (-p * k) : ℝ) : ℂ) := by
      rw [← ofReal_exp, show -(g * σ + p * k) = -(g * σ) + -p * k by ring, Real.exp_add]
    have hT1 : (u * ((p : ℂ) ^ 2 * exp ((g * σ + p * k : ℝ) : ℂ))).re =
        p ^ 2 * u.re * Real.exp (g * σ) * Real.exp (p * k) := by
      rw [he1, ← ofReal_pow, ← ofReal_mul, Complex.mul_re, ofReal_re, ofReal_im, mul_zero,
        sub_zero]
      ring
    have hT2 : (u * ((p : ℂ) ^ 2 * μ * exp ((-(g * σ + p * k) : ℝ) : ℂ))).re =
        p ^ 2 * (u * μ).re * Real.exp (-(g * σ)) * Real.exp (-p * k) := by
      rw [he2, show u * ((p : ℂ) ^ 2 * μ * ((Real.exp (-(g * σ)) * Real.exp (-p * k) : ℝ) : ℂ)) =
        (u * μ) * (((p ^ 2 * (Real.exp (-(g * σ)) * Real.exp (-p * k)) : ℝ) : ℂ)) by
        push_cast; ring]
      rw [Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      ring
    have hT3' : u * (z ^ 2 * μ * exp (((q * k : ℝ) : ℂ) - ((g * tipPeriod.im - k * σ : ℝ) : ℂ) * I)) =
        u * (z ^ 2 * μ) * exp (((q * k : ℝ) : ℂ) + ((-(g * tipPeriod.im - k * σ) : ℝ) : ℂ) * I) := by
      rw [← mul_assoc]; congr 2; push_cast; ring
    have hT4' : u * (z ^ 2 * exp (((-q * k : ℝ) : ℂ) + ((g * tipPeriod.im - k * σ : ℝ) : ℂ) * I)) =
        u * z ^ 2 * exp (((-q * k : ℝ) : ℂ) + ((g * tipPeriod.im - k * σ : ℝ) : ℂ) * I) := by
      rw [← mul_assoc]
    dsimp only [symmDeriv2]
    change (u * ((p : ℂ) ^ 2 * exp ((g * σ + p * k : ℝ) : ℂ) +
        (p : ℂ) ^ 2 * μ * exp ((-(g * σ + p * k) : ℝ) : ℂ) -
        z ^ 2 * μ * exp (((q * k : ℝ) : ℂ) - ((g * tipPeriod.im - k * σ : ℝ) : ℂ) * I) -
        z ^ 2 * exp (((-q * k : ℝ) : ℂ) + ((g * tipPeriod.im - k * σ : ℝ) : ℂ) * I))).re = _
    rw [mul_sub, mul_sub, mul_add, sub_re, sub_re, add_re, hT1, hT2, hT3', hT4']
  have hT3 := hre_term (u * (z ^ 2 * μ)) (q * k) (-(g * tipPeriod.im - k * σ))
  have hT4 := hre_term (u * z ^ 2) (-q * k) (g * tipPeriod.im - k * σ)
  have hA1 : 0.638 * p ^ 2 * t ≤ p ^ 2 * u.re * Real.exp (g * σ) := by
    have h1 : 0.75 * t ≤ u.re * Real.exp (g * σ) :=
      hu.1.trans (le_mul_of_one_le_right (by linarith [hu.1, ht_lo]) hexp_pos)
    nlinarith only [h1, ht_lo, sq_nonneg p]
  have hA2 : 0.638 * p ^ 2 * t ≤ p ^ 2 * (u * μ).re * Real.exp (-(g * σ)) := by
    have h1 : 0.638 * t ≤ (u * μ).re * Real.exp (-(g * σ)) := by
      nlinarith only [hre_uμ, hexp_neg, ht_lo]
    nlinarith only [h1, sq_nonneg p]
  have hquad : 20 ≤ 0.638 * p ^ 2 * t - 1.10 * t * (q ^ 2 + 0.27) := by
    have hfac : 3.5 ≤ 0.638 * p ^ 2 - 1.10 * (q ^ 2 + 0.27) := by
      have hqbox : 0 ≤ (q - 2.14) * (3.15 - q) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [hpq, hq_lo, hq_hi, hqbox]
    nlinarith only [hfac, ht_lo]
  have hcosh := cosh_mono_exp (by linarith : 0 ≤ q) (by linarith : q ≤ p) k
  have htwo := two_le_exp_add_exp_neg (p * k)
  rw [← neg_mul] at htwo
  rw [hsplit]
  have hlow1 : 0.638 * p ^ 2 * t * (Real.exp (p * k) + Real.exp (-p * k)) ≤
      p ^ 2 * u.re * Real.exp (g * σ) * Real.exp (p * k) +
      p ^ 2 * (u * μ).re * Real.exp (-(g * σ)) * Real.exp (-p * k) := by
    nlinarith only [hA1, hA2, Real.exp_pos (p * k), Real.exp_pos (-p * k)]
  have hlow2 : ‖u * (z ^ 2 * μ)‖ * Real.exp (q * k) + ‖u * z ^ 2‖ * Real.exp (-q * k) ≤
      1.10 * t * (q ^ 2 + 0.27) * (Real.exp (p * k) + Real.exp (-p * k)) := by
    have h1 : ‖u * (z ^ 2 * μ)‖ * Real.exp (q * k) + ‖u * z ^ 2‖ * Real.exp (-q * k) ≤
        1.10 * t * (q ^ 2 + 0.27) * (Real.exp (q * k) + Real.exp (-q * k)) := by
      have hB1' := mul_le_mul_of_nonneg_right hB1 (Real.exp_pos (q * k)).le
      have hB2' := mul_le_mul_of_nonneg_right hB2 (Real.exp_pos (-q * k)).le
      linarith only [hB1', hB2']
    have hcoef : 0 ≤ 1.10 * t * (q ^ 2 + 0.27) :=
      mul_nonneg (by linarith only [ht_lo]) (by nlinarith only [sq_nonneg q])
    exact h1.trans (mul_le_mul_of_nonneg_left hcosh hcoef)
  have hstep : 20 * (Real.exp (p * k) + Real.exp (-p * k)) ≤
      (0.638 * p ^ 2 * t - 1.10 * t * (q ^ 2 + 0.27)) * (Real.exp (p * k) + Real.exp (-p * k)) :=
    mul_le_mul_of_nonneg_right hquad (by linarith only [Real.exp_pos (p * k), Real.exp_pos (-p * k)])
  have h40 : 40 ≤ 20 * (Real.exp (p * k) + Real.exp (-p * k)) := by linarith only [htwo]
  have hsub_le : (0.638 * p ^ 2 * t - 1.10 * t * (q ^ 2 + 0.27)) * (Real.exp (p * k) + Real.exp (-p * k)) ≤
      (p ^ 2 * u.re * Real.exp (g * σ) * Real.exp (p * k) +
       p ^ 2 * (u * μ).re * Real.exp (-(g * σ)) * Real.exp (-p * k)) -
      (‖u * (z ^ 2 * μ)‖ * Real.exp (q * k) + ‖u * z ^ 2‖ * Real.exp (-q * k)) := by
    have hrw : (0.638 * p ^ 2 * t - 1.10 * t * (q ^ 2 + 0.27)) * (Real.exp (p * k) + Real.exp (-p * k)) =
        0.638 * p ^ 2 * t * (Real.exp (p * k) + Real.exp (-p * k)) -
        1.10 * t * (q ^ 2 + 0.27) * (Real.exp (p * k) + Real.exp (-p * k)) := sub_mul _ _ _
    rw [hrw]
    exact sub_le_sub hlow1 hlow2
  exact h40.trans (hstep.trans (hsub_le.trans (by linarith only [hT3, hT4])))

private theorem symmSymbol_zero_zero (ε : ℝ) : symmSymbol 0 ε 0 = 0 := by
  simp [symmSymbol, shiftMult_eq]

private theorem symmDeriv_zero_zero (ε : ℝ) : symmDeriv 0 ε 0 = 0 := by
  dsimp only [symmDeriv]
  simp only [zero_mul, mul_zero, add_zero, neg_zero, ofReal_zero, exp_zero, mul_one, one_mul,
    sub_zero, shiftMult_eq]
  have h1 : ((tipPeriod.im - Real.pi - ε : ℝ) : ℂ) - ((tipPeriod.im - Real.pi - ε : ℝ) : ℂ) * mu0 -
      (((Real.pi - ε : ℝ) : ℂ) + (tipPeriod.re : ℂ) * I) * mu0 +
      (((Real.pi - ε : ℝ) : ℂ) + (tipPeriod.re : ℂ) * I) =
      (1 - mu0) * (((tipPeriod.im - 2 * ε : ℝ) : ℂ) + (tipPeriod.re : ℂ) * I) := by
    push_cast; ring
  rw [h1, rotationWeight]
  let w := (1 - mu0) * (((tipPeriod.im - 2 * ε : ℝ) : ℂ) + (tipPeriod.re : ℂ) * I)
  change (I * conj w * w).re = 0
  rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem symmSymbol_at_zero_lower {g ε : ℝ} (hg : g ∈ Icc (0 : ℝ) (1 / 200))
    (hε : ε ∈ Icc (0 : ℝ) 1) : 50 * g ≤ symmSymbol g ε 0 := by
  have hK := tipPeriod_bounds
  have hm := mu0_bounds
  have hu := rotationWeight_bounds hε
  let u := rotationWeight ε
  let σ := tipPeriod.re
  let τ := tipPeriod.im
  let a1 : ℂ := (σ : ℂ)
  let a2 : ℂ := (-(σ : ℂ)) + (2 * Real.pi : ℂ) * I
  let a3 : ℂ := ((2 * Real.pi - τ : ℝ) : ℂ) * I
  let a4 : ℂ := (τ : ℂ) * I
  have heq : (fun s : ℝ => symmSymbol s ε 0) = fun (s : ℝ) =>
      (u * (exp (a1 * (s : ℂ)) + mu0 * exp (a2 * (s : ℂ)) -
            mu0 * exp (a3 * (s : ℂ)) - exp (a4 * (s : ℂ)))).re := by
    funext s
    dsimp only [symmSymbol, u, σ, τ, a1, a2, a3, a4]
    rw [shiftMult_eq]
    simp only [mul_zero, add_zero, zero_mul, sub_zero, zero_sub, ofReal_zero]
    congr 2; congr 1
    · congr 1
      · congr 1
        · congr 1; push_cast; ring
        · rw [show exp (((2 * Real.pi * s : ℝ) : ℂ) * I) * mu0 * exp ((-(s * tipPeriod.re) : ℝ) : ℂ) =
            mu0 * (exp (((2 * Real.pi * s : ℝ) : ℂ) * I) * exp ((-(s * tipPeriod.re) : ℝ) : ℂ)) by ring,
            ← exp_add]
          congr 2; push_cast; ring
      · rw [show exp (((2 * Real.pi * s : ℝ) : ℂ) * I) * mu0 * exp (-(((s * tipPeriod.im : ℝ) : ℂ) * I)) =
          mu0 * (exp (((2 * Real.pi * s : ℝ) : ℂ) * I) * exp (-(((s * tipPeriod.im : ℝ) : ℂ) * I))) by ring,
          ← exp_add]
        congr 2; push_cast; ring
    · congr 1; push_cast; ring
  let dF (s : ℝ) : ℝ :=
    (u * (a1 * exp (a1 * (s : ℂ)) + mu0 * (a2 * exp (a2 * (s : ℂ))) -
          mu0 * (a3 * exp (a3 * (s : ℂ))) - a4 * exp (a4 * (s : ℂ)))).re
  have hd : ∀ s, HasDerivAt (fun x => symmSymbol x ε 0) (dF s) s := by
    intro s
    rw [heq]
    have h1 : HasDerivAt (fun x : ℝ => exp (a1 * (x : ℂ))) (a1 * exp (a1 * (s : ℂ))) s := by
      simpa using hasDerivAt_cexp_affine 0 a1 s
    have h2 : HasDerivAt (fun x : ℝ => mu0 * exp (a2 * (x : ℂ))) (mu0 * (a2 * exp (a2 * (s : ℂ)))) s :=
      (by simpa using hasDerivAt_cexp_affine 0 a2 s : HasDerivAt _ _ s).const_mul mu0
    have h3 : HasDerivAt (fun x : ℝ => mu0 * exp (a3 * (x : ℂ))) (mu0 * (a3 * exp (a3 * (s : ℂ)))) s :=
      (by simpa using hasDerivAt_cexp_affine 0 a3 s : HasDerivAt _ _ s).const_mul mu0
    have h4 : HasDerivAt (fun x : ℝ => exp (a4 * (x : ℂ))) (a4 * exp (a4 * (s : ℂ))) s := by
      simpa using hasDerivAt_cexp_affine 0 a4 s
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((((h1.add h2).sub h3).sub h4).const_mul u)
  have hd0 : dF 0 = ‖(1 : ℂ) - mu0‖ ^ 2 * (σ ^ 2 + τ * (τ - 2 * ε)) := by
    dsimp only [dF]
    simp only [ofReal_zero, mul_zero, exp_zero, mul_one]
    have halg : a1 + mu0 * a2 - mu0 * a3 - a4 = (1 - mu0) * ((σ : ℂ) - (τ : ℂ) * I) := by
      dsimp only [a1, a2, a3, a4]; push_cast; ring
    rw [halg, show u = I * conj ((1 - mu0) * (((τ - 2 * ε : ℝ) : ℂ) + (σ : ℂ) * I)) from rfl]
    rw [map_mul, show I * (conj (1 - mu0) * conj (((τ - 2 * ε : ℝ) : ℂ) + (σ : ℂ) * I)) *
        ((1 - mu0) * ((σ : ℂ) - (τ : ℂ) * I)) =
        (conj (1 - mu0) * (1 - mu0)) *
          (I * conj (((τ - 2 * ε : ℝ) : ℂ) + (σ : ℂ) * I) * ((σ : ℂ) - (τ : ℂ) * I)) by ring]
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero]
    congr 1
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hd0_lo : 56 ≤ dF 0 := by
    rw [hd0]
    have h2 : 47.1 ≤ σ ^ 2 + τ * (τ - 2 * ε) := by
      nlinarith [hK.1.1, hK.2.1, hε.2]
    nlinarith [hm.2.2.2.1]
  have hd_lo : ∀ s ∈ Icc (0 : ℝ) g, 50 ≤ dF s := by
    intro s hs
    have hs_hi : s ≤ 1 / 200 := hs.2.trans hg.2
    have ha1_n : ‖a1‖ ≤ 0.52 := by
      rw [show a1 = (σ : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg (by linarith [hK.1.1])]
      linarith [hK.1.2]
    have ha2_n : ‖a2‖ ≤ 6.31 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [a2, add_re, neg_re, ofReal_re, mul_im, ofReal_im, zero_mul, add_zero,
        neg_zero, add_im, neg_im, mul_re, sub_zero, re_ofNat, im_ofNat, I_re, I_im,
        mul_one]
      nlinarith only [hK.1.1, hK.1.2, Real.pi_lt_d6, Real.pi_gt_d6]
    have ha3_n : ‖a3‖ ≤ 1.68 := by
      rw [show a3 = ((2 * Real.pi - τ : ℝ) : ℂ) * I from rfl, norm_mul, norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hK.2.1, Real.pi_lt_d6])]
      linarith [hK.2.2, Real.pi_gt_d6]
    have ha4_n : ‖a4‖ ≤ 7.96 := by
      rw [show a4 = (τ : ℂ) * I from rfl, norm_mul, norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hK.2.1])]
      exact hK.2.2
    have hexp_b {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 8) : Real.exp (x * s) ≤ 1.05 := by
      have hxs : x * s ≤ 0.04 := by nlinarith only [hx0, hx, hs.1, hs_hi]
      have h1 := Real.exp_le_exp.mpr hxs
      have h2 : Real.exp (0.04 : ℝ) ≤ 1.05 := by
        have := Real.exp_bound (x := 0.04) (n := 2) (by norm_num) (by norm_num)
        rw [abs_le] at this
        norm_num [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      exact h1.trans h2
    have hterm (a : ℂ) (ha : ‖a‖ ≤ 8) : ‖a * (exp (a * (s : ℂ)) - 1)‖ ≤ ‖a‖ ^ 2 * s * 1.05 := by
      rw [norm_mul]
      calc
        ‖a‖ * ‖exp (a * (s : ℂ)) - 1‖ ≤ ‖a‖ * (‖a‖ * s * Real.exp (‖a‖ * s)) :=
          mul_le_mul_of_nonneg_left (norm_exp_mul_sub_one_le a hs.1) (norm_nonneg _)
        _ = ‖a‖ ^ 2 * s * Real.exp (‖a‖ * s) := by ring
        _ ≤ ‖a‖ ^ 2 * s * 1.05 :=
          mul_le_mul_of_nonneg_left (hexp_b (norm_nonneg _) ha) (mul_nonneg (sq_nonneg _) hs.1)
    have hdiff : dF s - dF 0 =
        (u * (a1 * (exp (a1 * (s : ℂ)) - 1) + mu0 * (a2 * (exp (a2 * (s : ℂ)) - 1)) -
              mu0 * (a3 * (exp (a3 * (s : ℂ)) - 1)) - a4 * (exp (a4 * (s : ℂ)) - 1))).re := by
      dsimp only [dF]
      rw [← sub_re, ← mul_sub]
      simp only [ofReal_zero, mul_zero, exp_zero, mul_one]
      congr 2; ring
    have hnd : |dF s - dF 0| ≤ 9 * (100 * s * 1.05) := by
      rw [hdiff]
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul]
      apply mul_le_mul hu.2.2.2 _ (norm_nonneg _) (by norm_num)
      have ht1 := hterm a1 (by linarith)
      have ht2 := hterm a2 (by linarith)
      have ht3 := hterm a3 (by linarith)
      have ht4 := hterm a4 (by linarith)
      have htri : ‖a1 * (exp (a1 * (s : ℂ)) - 1) + mu0 * (a2 * (exp (a2 * (s : ℂ)) - 1)) -
            mu0 * (a3 * (exp (a3 * (s : ℂ)) - 1)) - a4 * (exp (a4 * (s : ℂ)) - 1)‖ ≤
          ‖a1 * (exp (a1 * (s : ℂ)) - 1)‖ + ‖mu0‖ * ‖a2 * (exp (a2 * (s : ℂ)) - 1)‖ +
          ‖mu0‖ * ‖a3 * (exp (a3 * (s : ℂ)) - 1)‖ + ‖a4 * (exp (a4 * (s : ℂ)) - 1)‖ := by
        calc
          _ ≤ ‖a1 * (exp (a1 * (s : ℂ)) - 1) + mu0 * (a2 * (exp (a2 * (s : ℂ)) - 1)) -
                mu0 * (a3 * (exp (a3 * (s : ℂ)) - 1))‖ + ‖a4 * (exp (a4 * (s : ℂ)) - 1)‖ :=
            norm_sub_le _ _
          _ ≤ (‖a1 * (exp (a1 * (s : ℂ)) - 1) + mu0 * (a2 * (exp (a2 * (s : ℂ)) - 1))‖ +
                ‖mu0 * (a3 * (exp (a3 * (s : ℂ)) - 1))‖) + ‖a4 * (exp (a4 * (s : ℂ)) - 1)‖ :=
            add_le_add_right (norm_sub_le _ _) _
          _ ≤ ((‖a1 * (exp (a1 * (s : ℂ)) - 1)‖ + ‖mu0 * (a2 * (exp (a2 * (s : ℂ)) - 1))‖) +
                ‖mu0 * (a3 * (exp (a3 * (s : ℂ)) - 1))‖) + ‖a4 * (exp (a4 * (s : ℂ)) - 1)‖ :=
            add_le_add_right (add_le_add_right (norm_add_le _ _) _) _
          _ = _ := by rw [norm_mul mu0, norm_mul mu0]
      apply htri.trans
      have hsq1 : ‖a1‖ ^ 2 ≤ 0.52 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha1_n 2
      have hsq2 : ‖a2‖ ^ 2 ≤ 6.31 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha2_n 2
      have hsq3 : ‖a3‖ ^ 2 ≤ 1.68 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha3_n 2
      have hsq4 : ‖a4‖ ^ 2 ≤ 7.96 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha4_n 2
      have hm2 : ‖mu0‖ ≤ 0.7276 := hm.2.2.1.2.le
      have h2m : ‖mu0‖ * ‖a2 * (exp (a2 * (s : ℂ)) - 1)‖ ≤ 0.7276 * (6.31 ^ 2 * s * 1.05) :=
        mul_le_mul hm2 (ht2.trans (by nlinarith only [hsq2, hs.1])) (norm_nonneg _) (by norm_num)
      have h3m : ‖mu0‖ * ‖a3 * (exp (a3 * (s : ℂ)) - 1)‖ ≤ 0.7276 * (1.68 ^ 2 * s * 1.05) :=
        mul_le_mul hm2 (ht3.trans (by nlinarith only [hsq3, hs.1])) (norm_nonneg _) (by norm_num)
      nlinarith only [ht1, h2m, h3m, ht4, hsq1, hsq4, hs.1]
    have hlow := (abs_le.mp hnd).1
    nlinarith only [hlow, hd0_lo, hs_hi]
  let F (s : ℝ) := symmSymbol s ε 0 - 50 * s
  have hFmono : MonotoneOn F (Icc 0 g) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 g)
    · exact fun s _ => ((hd s).sub (by simpa using (hasDerivAt_id s).const_mul (50 : ℝ))).continuousAt.continuousWithinAt
    · exact fun s _ => ((hd s).sub (by simpa using (hasDerivAt_id s).const_mul (50 : ℝ))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsub : HasDerivAt F (dF s - 50) s :=
        (hd s).sub (by simpa using (hasDerivAt_id s).const_mul (50 : ℝ))
      rw [hsub.deriv]
      linarith [hd_lo s (interior_subset hs)]
  have h0g := hFmono (left_mem_Icc.mpr hg.1) (right_mem_Icc.mpr hg.1) hg.1
  dsimp only [F] at h0g
  rw [symmSymbol_zero_zero] at h0g
  linarith

set_option maxHeartbeats 800000 in
private theorem symmDeriv_at_zero_bound {g ε : ℝ} (hg : g ∈ Icc (0 : ℝ) (1 / 200))
    (hε : ε ∈ Icc (0 : ℝ) 1) : |symmDeriv g ε 0| ≤ 500 * g := by
  have hK := tipPeriod_bounds
  have hm := mu0_bounds
  have hu := rotationWeight_bounds hε
  let u := rotationWeight ε
  let p := tipPeriod.im - Real.pi - ε
  let q := Real.pi - ε
  let σ := tipPeriod.re
  let τ := tipPeriod.im
  let z : ℂ := (q : ℂ) + (σ : ℂ) * I
  let a1 : ℂ := (σ : ℂ)
  let a2 : ℂ := (-(σ : ℂ)) + (2 * Real.pi : ℂ) * I
  let a3 : ℂ := ((2 * Real.pi - τ : ℝ) : ℂ) * I
  let a4 : ℂ := (τ : ℂ) * I
  have heq : (fun s : ℝ => symmDeriv s ε 0) = fun (s : ℝ) =>
      (u * ((p : ℂ) * exp (a1 * (s : ℂ)) - (p : ℂ) * mu0 * exp (a2 * (s : ℂ)) -
            z * mu0 * exp (a3 * (s : ℂ)) + z * exp (a4 * (s : ℂ)))).re := by
    funext s
    dsimp only [symmDeriv, u, p, q, σ, τ, z, a1, a2, a3, a4]
    rw [shiftMult_eq]
    simp only [mul_zero, add_zero, zero_mul, sub_zero, zero_sub, ofReal_zero]
    congr 2; congr 1
    · congr 1
      · congr 1
        · congr 2; push_cast; ring
        · rw [show ((tipPeriod.im - Real.pi - ε : ℝ) : ℂ) *
              (exp (((2 * Real.pi * s : ℝ) : ℂ) * I) * mu0) * exp ((-(s * tipPeriod.re) : ℝ) : ℂ) =
            ((tipPeriod.im - Real.pi - ε : ℝ) : ℂ) * mu0 *
              (exp (((2 * Real.pi * s : ℝ) : ℂ) * I) * exp ((-(s * tipPeriod.re) : ℝ) : ℂ)) by ring,
            ← exp_add]
          congr 2; push_cast; ring
      · rw [show (((Real.pi - ε : ℝ) : ℂ) + (tipPeriod.re : ℂ) * I) *
            (exp (((2 * Real.pi * s : ℝ) : ℂ) * I) * mu0) * exp (-(((s * tipPeriod.im : ℝ) : ℂ) * I)) =
          (((Real.pi - ε : ℝ) : ℂ) + (tipPeriod.re : ℂ) * I) * mu0 *
            (exp (((2 * Real.pi * s : ℝ) : ℂ) * I) * exp (-(((s * tipPeriod.im : ℝ) : ℂ) * I))) by ring,
          ← exp_add]
        congr 2; push_cast; ring
    · congr 2; push_cast; ring
  let dG (s : ℝ) : ℝ :=
    (u * ((p : ℂ) * (a1 * exp (a1 * (s : ℂ))) - (p : ℂ) * mu0 * (a2 * exp (a2 * (s : ℂ))) -
          z * mu0 * (a3 * exp (a3 * (s : ℂ))) + z * (a4 * exp (a4 * (s : ℂ))))).re
  have hd : ∀ s ∈ Icc (0 : ℝ) g,
      HasDerivWithinAt (fun x => symmDeriv x ε 0) (dG s) (Icc 0 g) s := by
    intro s _
    rw [heq]
    have h1 := (by simpa using hasDerivAt_cexp_affine 0 a1 s : HasDerivAt _ _ s).const_mul (p : ℂ)
    have h2 := (by simpa using hasDerivAt_cexp_affine 0 a2 s : HasDerivAt _ _ s).const_mul ((p : ℂ) * mu0)
    have h3 := (by simpa using hasDerivAt_cexp_affine 0 a3 s : HasDerivAt _ _ s).const_mul (z * mu0)
    have h4 := (by simpa using hasDerivAt_cexp_affine 0 a4 s : HasDerivAt _ _ s).const_mul z
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((((h1.sub h2).sub h3).add h4).const_mul u)).hasDerivWithinAt
  have hb : ∀ s ∈ Icc (0 : ℝ) g, ‖dG s‖ ≤ 500 := by
    intro s hs
    have hs_hi : s ≤ 1 / 200 := hs.2.trans hg.2
    have hp_n : ‖(p : ℂ)‖ ≤ 4.82 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [p]; linarith [hK.2.1, Real.pi_lt_d6, hε.2])]
      dsimp [p]; linarith [hK.2.2, Real.pi_gt_d6, hε.1]
    have hz_n : ‖z‖ ≤ 3.2 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [z, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im,
        zero_add]
      have hq1 : 2.14 ≤ q := by dsimp [q]; linarith [Real.pi_gt_d6, hε.2]
      have hq2 : q ≤ 3.15 := by dsimp [q]; linarith [Real.pi_lt_d6, hε.1]
      nlinarith [hK.1.1, hK.1.2]
    have ha1_n : ‖a1‖ ≤ 0.52 := by
      rw [show a1 = (σ : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg (by linarith [hK.1.1])]
      linarith [hK.1.2]
    have ha2_n : ‖a2‖ ≤ 6.31 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [a2, add_re, neg_re, ofReal_re, mul_im, ofReal_im, zero_mul, add_zero,
        neg_zero, add_im, neg_im, mul_re, sub_zero, re_ofNat, im_ofNat, I_re, I_im,
        mul_one]
      nlinarith only [hK.1.1, hK.1.2, Real.pi_lt_d6, Real.pi_gt_d6]
    have ha3_n : ‖a3‖ ≤ 1.68 := by
      rw [show a3 = ((2 * Real.pi - τ : ℝ) : ℂ) * I from rfl, norm_mul, norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hK.2.1, Real.pi_lt_d6])]
      linarith [hK.2.2, Real.pi_gt_d6]
    have ha4_n : ‖a4‖ ≤ 7.96 := by
      rw [show a4 = (τ : ℂ) * I from rfl, norm_mul, norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hK.2.1])]
      exact hK.2.2
    have he1 : ‖exp (a1 * (s : ℂ))‖ ≤ 1.01 := by
      rw [Complex.norm_exp]
      have hre : (a1 * (s : ℂ)).re = σ * s := by simp [a1]
      rw [hre]
      have h1 : σ * s ≤ 0.003 := by nlinarith [hK.1.2]
      apply (Real.exp_le_exp.mpr h1).trans
      have := Real.exp_bound (x := 0.003) (n := 2) (by norm_num) (by norm_num)
      rw [abs_le] at this
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have he2 : ‖exp (a2 * (s : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (a2 * (s : ℂ)).re = -(σ * s) := by simp [a2]
      rw [hre]; nlinarith [hK.1.1, hs.1]
    have he3 : ‖exp (a3 * (s : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (a3 * (s : ℂ)).re = 0 := by simp [a3]
      rw [hre, Real.exp_zero]
    have he4 : ‖exp (a4 * (s : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (a4 * (s : ℂ)).re = 0 := by simp [a4]
      rw [hre, Real.exp_zero]
    rw [Real.norm_eq_abs]
    dsimp only [dG]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul]
    apply (mul_le_mul hu.2.2.2 _ (norm_nonneg _) (by norm_num)).trans (by norm_num : (9 : ℝ) * 55 ≤ 500)
    have htri : ‖(p : ℂ) * (a1 * exp (a1 * (s : ℂ))) - (p : ℂ) * mu0 * (a2 * exp (a2 * (s : ℂ))) -
          z * mu0 * (a3 * exp (a3 * (s : ℂ))) + z * (a4 * exp (a4 * (s : ℂ)))‖ ≤
        ‖(p : ℂ)‖ * ‖a1‖ * ‖exp (a1 * (s : ℂ))‖ +
        ‖(p : ℂ)‖ * ‖mu0‖ * ‖a2‖ * ‖exp (a2 * (s : ℂ))‖ +
        ‖z‖ * ‖mu0‖ * ‖a3‖ * ‖exp (a3 * (s : ℂ))‖ +
        ‖z‖ * ‖a4‖ * ‖exp (a4 * (s : ℂ))‖ := by
      calc
        _ ≤ ‖(p : ℂ) * (a1 * exp (a1 * (s : ℂ))) - (p : ℂ) * mu0 * (a2 * exp (a2 * (s : ℂ))) -
              z * mu0 * (a3 * exp (a3 * (s : ℂ)))‖ + ‖z * (a4 * exp (a4 * (s : ℂ)))‖ :=
          norm_add_le _ _
        _ ≤ (‖(p : ℂ) * (a1 * exp (a1 * (s : ℂ))) - (p : ℂ) * mu0 * (a2 * exp (a2 * (s : ℂ)))‖ +
              ‖z * mu0 * (a3 * exp (a3 * (s : ℂ)))‖) + ‖z * (a4 * exp (a4 * (s : ℂ)))‖ :=
          add_le_add_right (norm_sub_le _ _) _
        _ ≤ ((‖(p : ℂ) * (a1 * exp (a1 * (s : ℂ)))‖ + ‖(p : ℂ) * mu0 * (a2 * exp (a2 * (s : ℂ)))‖) +
              ‖z * mu0 * (a3 * exp (a3 * (s : ℂ)))‖) + ‖z * (a4 * exp (a4 * (s : ℂ)))‖ :=
          add_le_add_right (add_le_add_right (norm_sub_le _ _) _) _
        _ = _ := by simp only [norm_mul]; ring
    apply htri.trans
    rw [he3, he4, mul_one, mul_one]
    have t1 : ‖(p : ℂ)‖ * ‖a1‖ * ‖exp (a1 * (s : ℂ))‖ ≤ 4.82 * 0.52 * 1.01 :=
      mul_le_mul (mul_le_mul hp_n ha1_n (norm_nonneg _) (by norm_num)) he1 (norm_nonneg _) (by norm_num)
    have hm2 : ‖mu0‖ ≤ 0.7276 := hm.2.2.1.2.le
    have t2 : ‖(p : ℂ)‖ * ‖mu0‖ * ‖a2‖ * ‖exp (a2 * (s : ℂ))‖ ≤ 4.82 * 0.7276 * 6.31 * 1 :=
      mul_le_mul (mul_le_mul (mul_le_mul hp_n hm2 (norm_nonneg _) (by norm_num)) ha2_n (norm_nonneg _) (by norm_num))
        he2 (norm_nonneg _) (by norm_num)
    have t3 : ‖z‖ * ‖mu0‖ * ‖a3‖ ≤ 3.2 * 0.7276 * 1.68 :=
      mul_le_mul (mul_le_mul hz_n hm2 (norm_nonneg _) (by norm_num)) ha3_n (norm_nonneg _) (by norm_num)
    have t4 : ‖z‖ * ‖a4‖ ≤ 3.2 * 7.96 :=
      mul_le_mul hz_n ha4_n (norm_nonneg _) (by norm_num)
    linarith only [t1, t2, t3, t4]
  have hmv := (convex_Icc (0 : ℝ) g).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (left_mem_Icc.mpr hg.1) (right_mem_Icc.mpr hg.1)
  rw [symmDeriv_zero_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg hg.1] at hmv
  exact hmv

/-- **Generalized Rotated Fourier Symbol Positivity**: for every real strip
shift `g ∈ (0, 1/200]`, every regularization `ε ∈ [0, 1]`, and every real
frequency `k ∈ ℝ`, the rotated symbol `u(ε) · M_g(k, ε)` has strictly positive
real part. -/
theorem rotated_tip_symbol_positive {g ε : ℝ} (hg : g ∈ Ioc (0 : ℝ) (1 / 200))
    (hε : ε ∈ Icc (0 : ℝ) 1) (k : ℝ) :
    0 < (rotationWeight ε * rotatedSymbol g ε k).re := by
  have hg' : g ∈ Icc (0 : ℝ) (1 / 200) := ⟨hg.1.le, hg.2⟩
  have hq := quadratic_lower_of_second_deriv (symmSymbol_hasDerivAt g ε)
    (fun x => ⟨symmDeriv2 g ε x, symmDeriv_hasDerivAt g ε x, symmDeriv2_ge_forty hg' hε x⟩) k
  have hS0 := symmSymbol_at_zero_lower hg' hε
  have hd0 := symmDeriv_at_zero_bound hg' hε
  have hsq : symmDeriv g ε 0 ^ 2 ≤ (500 * g) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd0 2
  have hpos : 0 < symmSymbol g ε k := by
    have hcomp : 0 ≤ 20 * (k + symmDeriv g ε 0 / 40) ^ 2 := by positivity
    have hdisc : 0 < 50 * g - (500 * g) ^ 2 / 80 := by nlinarith [hg.1, hg.2]
    nlinarith [hq, hS0, hsq, hcomp, hdisc]
  rw [symmSymbol_eq] at hpos
  exact pos_of_mul_pos_right hpos (Real.exp_pos _).le

/-! ## Section 2: Rotated Tip Profile Rigidity and Arbitrary-Exponent Flat Profile Vanishing -/

/-- Product of the twisted jump with the reflected value on the opposite band. -/
def twistedReflectedJump (g : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (F z - shiftMult g * F (z - fullTurn)) * conj (F (conj z))

/-- A tip profile with real exponential shift `g`, satisfying
`F (z + tipPeriod) = exp (g * tipPeriod) * F z`. -/
structure RotatedTipProfile (g : ℝ) (F : ℂ → ℂ) : Prop where
  hol : Differentiable ℂ F
  shift : ∀ z : ℂ, F (z + tipPeriod) = exp ((g : ℂ) * tipPeriod) * F z
  pos : bandDecay F 0 Real.pi
  neg : bandDecay F (-2 * Real.pi) (-Real.pi)
  jump : bandDecay (twistedReflectedJump g F) 0 Real.pi

namespace RotatedTipProfile
variable {g : ℝ} {F : ℂ → ℂ} (h : RotatedTipProfile g F)
include h

theorem reflected_hol : Differentiable ℂ (twistedReflectedJump g F) := by
  have h1 : Differentiable ℂ (fun z => conj (F (conj z))) := by
    intro z
    simpa only [conj_conj] using (h.hol (conj z)).hasDerivAt.conj_conj.differentiableAt
  exact (h.hol.sub ((h.hol.comp (differentiable_id.sub_const _)).const_mul _)).mul h1

theorem orthogonal :
    (∫ x, (lineAt F 0 x - shiftMult g * lineAt F (-2 * Real.pi) x) * conj (lineAt F 0 x)) +
    (∫ x, (shiftMult g * lineAt F (-Real.pi) x - lineAt F Real.pi x) *
      conj (lineAt F (-Real.pi) x)) = 0 := by
  have he := line_integrals_equal h.reflected_hol Real.pi_pos.le h.jump
  have h0 (x : ℝ) : lineAt (twistedReflectedJump g F) 0 x =
      (lineAt F 0 x - shiftMult g * lineAt F (-2 * Real.pi) x) * conj (lineAt F 0 x) := by
    simp [lineAt, twistedReflectedJump, fullTurn, sub_eq_add_neg]
  have h1 (x : ℝ) : lineAt (twistedReflectedJump g F) Real.pi x =
      -((shiftMult g * lineAt F (-Real.pi) x - lineAt F Real.pi x) *
        conj (lineAt F (-Real.pi) x)) := by
    simp only [lineAt, twistedReflectedJump, fullTurn, map_add, map_mul, conj_ofReal, conj_I,
      ofReal_neg]
    rw [show (x : ℂ) + Real.pi * I - 2 * Real.pi * I = x + -(Real.pi : ℂ) * I by ring,
      mul_neg, neg_mul]
    ring
  simp_rw [h0, h1, integral_neg] at he
  exact eq_neg_iff_add_eq_zero.mp he

theorem line_shift (y x : ℝ) :
    lineAt F y x = exp (-((g : ℂ) * tipPeriod)) *
      lineAt F (y + tipPeriod.im) (x + tipPeriod.re) := by
  rw [lineAt, lineAt, show ((↑(x + tipPeriod.re) : ℂ) + ↑(y + tipPeriod.im) * I) =
    (x + (y : ℂ) * I) + tipPeriod by push_cast; linear_combination re_add_im tipPeriod,
    h.shift, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

theorem gap : bandDecay F 0 (tipPeriod.im - Real.pi) := by
  have hτ := tipPeriod_bounds.2
  obtain ⟨A, a, hA, ha, h1⟩ := h.pos
  obtain ⟨B, b, hB, hb, h2⟩ := h.neg
  let d := min a b
  let C := Real.exp (g * tipPeriod.re) * B * Real.exp (b * |tipPeriod.re|)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨max A C, d, lt_max_of_lt_left hA, lt_min ha hb, fun y hy x => ?_⟩
  rcases le_total y Real.pi with hle | hge
  · refine (h1 y ⟨hy.1, hle⟩ x).trans
      (mul_le_mul (le_max_left _ _) ?_ (Real.exp_nonneg _) (by positivity))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (abs_nonneg _))
  have hy' : y - tipPeriod.im ∈ Icc (-2 * Real.pi) (-Real.pi) := by
    constructor <;> linarith [hτ.2, hy.2, Real.pi_gt_three]
  have he := h.line_shift (y - tipPeriod.im) (x - tipPeriod.re)
  rw [sub_add_cancel, sub_add_cancel, exp_neg] at he
  replace he := congrArg (fun z => exp ((g : ℂ) * tipPeriod) * z) he
  dsimp only at he
  rw [mul_inv_cancel_left₀ (exp_ne_zero _)] at he
  rw [← he, norm_mul, norm_exp]
  have hre : ((g : ℂ) * tipPeriod).re = g * tipPeriod.re := by simp
  rw [hre]
  refine (mul_le_mul_of_nonneg_left (h2 _ hy' _) (Real.exp_nonneg _)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ C) (Real.exp_nonneg _))
  unfold C
  rw [← mul_assoc, mul_assoc (Real.exp (g * tipPeriod.re) * B), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub x tipPeriod.re) hb.le
  have hd := mul_le_mul_of_nonneg_right (min_le_right a b) (abs_nonneg x)
  dsimp only [d]
  linarith

theorem frequency_shift {y : ℝ} (hy : y ∈ Icc (-2 * Real.pi) (-Real.pi)) (ξ : ℝ) :
    let k := 2 * Real.pi * ξ
    𝓕 (lineAt F y) ξ =
      exp (↑(-(g * tipPeriod.re + k * (tipPeriod.im + y))) -
           ↑(g * tipPeriod.im - k * tipPeriod.re) * I) * 𝓕 (lineAt F 0) ξ := by
  have hτ := tipPeriod_bounds.2
  intro k
  have hy0 : 0 ≤ y + tipPeriod.im := by linarith [hy.1, hτ.1, Real.pi_lt_d4]
  have hey : y + tipPeriod.im ≤ tipPeriod.im - Real.pi := by linarith [hy.2]
  have hline := funext (h.line_shift y)
  rw [hline]
  have hfac (fn : ℝ → ℂ) :
      𝓕 (fun x => exp (-((g : ℂ) * tipPeriod)) * fn x) ξ =
        exp (-((g : ℂ) * tipPeriod)) * 𝓕 fn ξ := by
    simp_rw [Real.fourierIntegral_real_eq_integral_exp_smul, smul_eq_mul,
      mul_left_comm _ (exp (-((g : ℂ) * tipPeriod))), integral_const_mul]
  rw [hfac (fun x => lineAt F (y + tipPeriod.im) (x + tipPeriod.re)), fourier_translate,
    line_fourier_shift h.hol hy0 (h.gap.mono le_rfl hey) ξ, sub_zero, ofReal_exp,
    ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
  congr 2
  dsimp only [k]
  push_cast
  have hK := re_add_im tipPeriod
  linear_combination (g : ℂ) * hK

omit h in
private theorem fourier_linear {f1 f2 : ℝ → ℂ} (c : ℂ) (hf1 : Integrable f1)
    (hf2 : Integrable f2) (ξ : ℝ) :
    𝓕 (fun x => f1 x - c * f2 x) ξ = 𝓕 f1 ξ - c * 𝓕 f2 ξ := by
  have hsub : 𝓕 (fun x => f1 x - c * f2 x) ξ = 𝓕 f1 ξ - 𝓕 (fun x => c * f2 x) ξ := by
    rw [Real.fourierIntegral_eq, Real.fourierIntegral_eq, Real.fourierIntegral_eq]
    simp_rw [smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hf1)
      ((Real.fourierIntegral_convergent_iff ξ).mpr (hf2.const_mul c))
  have hmul : 𝓕 (fun x => c * f2 x) ξ = c * 𝓕 f2 ξ := by
    simp_rw [Real.fourierIntegral_real_eq_integral_exp_smul, smul_eq_mul,
      mul_left_comm _ c, integral_const_mul]
  rw [hsub, hmul]

omit h in
private theorem fourier_linear' {f1 f2 : ℝ → ℂ} (c : ℂ) (hf1 : Integrable f1)
    (hf2 : Integrable f2) (ξ : ℝ) :
    𝓕 (fun x => c * f1 x - f2 x) ξ = c * 𝓕 f1 ξ - 𝓕 f2 ξ := by
  have hsub : 𝓕 (fun x => c * f1 x - f2 x) ξ = 𝓕 (fun x => c * f1 x) ξ - 𝓕 f2 ξ := by
    rw [Real.fourierIntegral_eq, Real.fourierIntegral_eq, Real.fourierIntegral_eq]
    simp_rw [smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr (hf1.const_mul c))
      ((Real.fourierIntegral_convergent_iff ξ).mpr hf2)
  have hmul : 𝓕 (fun x => c * f1 x) ξ = c * 𝓕 f1 ξ := by
    simp_rw [Real.fourierIntegral_real_eq_integral_exp_smul, smul_eq_mul,
      mul_left_comm _ c, integral_const_mul]
  rw [hsub, hmul]

theorem spectrum_eq (ε ξ : ℝ) :
    let k := 2 * Real.pi * ξ
    let f := fun x => lineAt F 0 x - shiftMult g * lineAt F (-2 * Real.pi) x
    let f' := fun x => shiftMult g * lineAt F (-Real.pi) x - lineAt F Real.pi x
    stripSpectrum f f' (lineAt F 0) (lineAt F (-Real.pi)) ε ξ =
      ((Real.exp (-k * ε) * ‖𝓕 (lineAt F 0) ξ‖ ^ 2 : ℝ) : ℂ) * rotatedSymbol g ε k := by
  intro k f f'
  have hle : -2 * Real.pi ≤ -Real.pi := by linarith [Real.pi_pos]
  have hi1 := h.pos.integrable h.hol.continuous (left_mem_Icc.mpr Real.pi_pos.le)
  have hi2 := h.pos.integrable h.hol.continuous (right_mem_Icc.mpr Real.pi_pos.le)
  have hi3 := h.neg.integrable h.hol.continuous (left_mem_Icc.mpr hle)
  have hi4 := h.neg.integrable h.hol.continuous (right_mem_Icc.mpr hle)
  have hplus := h.frequency_shift (left_mem_Icc.mpr hle) ξ
  have hminus := h.frequency_shift (right_mem_Icc.mpr hle) ξ
  dsimp only at hplus hminus
  let D := g * tipPeriod.re + k * (tipPeriod.im - 2 * Real.pi)
  let θ := g * tipPeriod.im - k * tipPeriod.re
  let B := g * tipPeriod.re + k * (tipPeriod.im - Real.pi - ε)
  have hplus' : 𝓕 (lineAt F (-2 * Real.pi)) ξ =
      exp (-(D : ℂ) - (θ : ℂ) * I) * 𝓕 (lineAt F 0) ξ := by
    rw [hplus]; congr 2; dsimp only [D, θ, k]; push_cast; ring
  have hπ : 𝓕 (lineAt F Real.pi) ξ = exp ((D : ℂ) + (θ : ℂ) * I) * 𝓕 (lineAt F (-Real.pi)) ξ := by
    rw [hminus, line_fourier_shift h.hol Real.pi_pos.le h.pos ξ, sub_zero, ofReal_exp,
      ← mul_assoc, ← exp_add]
    congr 2; dsimp only [D, θ, k]; push_cast; ring
  let U := 𝓕 (lineAt F 0) ξ
  let V := 𝓕 (lineAt F (-Real.pi)) ξ
  have hVnorm : ‖V‖ ^ 2 = Real.exp (-2 * (g * tipPeriod.re + k * (tipPeriod.im - Real.pi))) * ‖U‖ ^ 2 := by
    dsimp only [V, U]
    rw [hminus, norm_mul, mul_pow, norm_exp, sub_re, mul_I_re, ofReal_im, ofReal_re, neg_zero,
      sub_zero, sq, ← Real.exp_add]
    congr 2; dsimp only [k]; ring
  have he : Real.exp (k * ε) * Real.exp (-2 * (g * tipPeriod.re + k * (tipPeriod.im - Real.pi))) =
      Real.exp (-k * ε) * Real.exp (-2 * B) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [B]; ring
  have hpair (a u : ℂ) (t : ℝ) :
      (a * u) * conj ((Real.exp t : ℂ) * u) = a * ((Real.exp t * ‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, conj_ofReal, ofReal_mul, ofReal_pow, ← mul_conj']
    ring
  rw [stripSpectrum, fourier_linear _ hi1 hi3, fourier_linear' _ hi4 hi2, hplus', hπ]
  change (U - shiftMult g * (exp (-(D : ℂ) - (θ : ℂ) * I) * U)) * conj ((Real.exp (-k * ε) : ℂ) * U) +
      (shiftMult g * V - exp ((D : ℂ) + (θ : ℂ) * I) * V) * conj ((Real.exp (k * ε) : ℂ) * V) = _
  rw [show U - shiftMult g * (exp (-(D : ℂ) - (θ : ℂ) * I) * U) =
      (1 - shiftMult g * exp (-(D : ℂ) - (θ : ℂ) * I)) * U by ring,
    show shiftMult g * V - exp ((D : ℂ) + (θ : ℂ) * I) * V =
      (shiftMult g - exp ((D : ℂ) + (θ : ℂ) * I)) * V by ring,
    hpair, hpair, hVnorm, ← mul_assoc, he]
  change (1 - shiftMult g * exp (-(D : ℂ) - (θ : ℂ) * I)) * ((Real.exp (-k * ε) * ‖U‖ ^ 2 : ℝ) : ℂ) +
      (shiftMult g - exp ((D : ℂ) + (θ : ℂ) * I)) *
        ((Real.exp (-k * ε) * Real.exp (-2 * B) * ‖U‖ ^ 2 : ℝ) : ℂ) =
      ((Real.exp (-k * ε) * ‖U‖ ^ 2 : ℝ) : ℂ) *
        ((1 - shiftMult g * exp (-(D : ℂ) - (θ : ℂ) * I)) +
          (Real.exp (-2 * B) : ℂ) * (shiftMult g - exp ((D : ℂ) + (θ : ℂ) * I)))
  push_cast
  ring

theorem spectrum_zero (hg : g ∈ Ioc (0 : ℝ) (1 / 200)) (ξ : ℝ) : 𝓕 (lineAt F 0) ξ = 0 := by
  have hle : -2 * Real.pi ≤ -Real.pi := by linarith [Real.pi_pos]
  have hi1 := h.pos.integrable h.hol.continuous (left_mem_Icc.mpr Real.pi_pos.le)
  have hi2 := h.pos.integrable h.hol.continuous (right_mem_Icc.mpr Real.pi_pos.le)
  have hi3 := h.neg.integrable h.hol.continuous (left_mem_Icc.mpr hle)
  have hi4 := h.neg.integrable h.hol.continuous (right_mem_Icc.mpr hle)
  let f := fun x => lineAt F 0 x - shiftMult g * lineAt F (-2 * Real.pi) x
  let f' := fun x => shiftMult g * lineAt F (-Real.pi) x - lineAt F Real.pi x
  have hf : Integrable f := hi1.sub (hi3.const_mul _)
  have hf' : Integrable f' := (hi4.const_mul _).sub hi2
  let G (ε ξ : ℝ) : ℂ := rotationWeight ε * stripSpectrum f f' (lineAt F 0) (lineAt F (-Real.pi)) ε ξ
  have hG_re (ε ξ : ℝ) :
      (G ε ξ).re = Real.exp (-(2 * Real.pi * ξ) * ε) * ‖𝓕 (lineAt F 0) ξ‖ ^ 2 *
        (rotationWeight ε * rotatedSymbol g ε (2 * Real.pi * ξ)).re := by
    dsimp only [G]
    rw [h.spectrum_eq ε ξ, mul_left_comm, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hcont_w : Continuous rotationWeight := by unfold rotationWeight; fun_prop
  have hcont_s : Continuous (fun p : ℝ × ℝ =>
      stripSpectrum f f' (lineAt F 0) (lineAt F (-Real.pi)) p.1 p.2) := by
    have c1 := line_fourier_continuous hf
    have c2 := line_fourier_continuous hf'
    have c3 := line_fourier_continuous hi1
    have c4 := line_fourier_continuous hi4
    unfold stripSpectrum
    fun_prop
  have hcont : Continuous (fun p : ℝ × ℝ => (G p.1 p.2).re) :=
    continuous_re.comp ((hcont_w.comp continuous_fst).mul hcont_s)
  have hA : bandDecay F 0 (0 + 2) := h.pos.mono le_rfl (by linarith [Real.pi_gt_three])
  have hB : bandDecay F (-Real.pi - 2) (-Real.pi) := h.neg.mono (by linarith [Real.pi_gt_three]) le_rfl
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have hstep (ε : ℝ) (hε' : ε ∈ Ioc (0 : ℝ) 1) :
      Integrable (stripSpectrum f f' (lineAt F 0) (lineAt F (-Real.pi)) ε) ∧
      (∫ ξ, stripSpectrum f f' (lineAt F 0) (lineAt F (-Real.pi)) ε ξ) =
        (∫ x, f x * conj (lineAt F (0 + ε) x)) +
        (∫ x, f' x * conj (lineAt F (-Real.pi - ε) x)) := by
    have ha : (0 : ℝ) + ε ∈ Ioo 0 (0 + 2) := ⟨by linarith [hε'.1], by linarith [hε'.2]⟩
    have hb : -Real.pi - ε ∈ Ioo (-Real.pi - 2) (-Real.pi) :=
      ⟨by linarith [hε'.2], by linarith [hε'.1]⟩
    have haF := hA.integrable h.hol.continuous (Ioo_subset_Icc_self ha)
    have hbF := hB.integrable h.hol.continuous (Ioo_subset_Icc_self hb)
    have ha' := line_fourier_integrable h.hol ha hA
    have hb' := line_fourier_integrable h.hol hb hB
    have hs : stripSpectrum f f' (lineAt F 0) (lineAt F (-Real.pi)) ε = fun ξ =>
        𝓕 f ξ * conj (𝓕 (lineAt F (0 + ε)) ξ) +
        𝓕 f' ξ * conj (𝓕 (lineAt F (-Real.pi - ε)) ξ) := by
      funext ξ'
      have h1 := line_fourier_shift h.hol ha.1.le (hA.mono le_rfl ha.2.le) ξ'
      have h2 := line_fourier_shift h.hol hb.2.le (hB.mono hb.1.le le_rfl) ξ'
      rw [add_sub_cancel_left] at h1
      rw [sub_sub_cancel, neg_mul] at h2
      rw [stripSpectrum, h1, h2, ← mul_assoc (Real.exp _ : ℂ), ← ofReal_mul, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, ofReal_one, one_mul]
    have hu := integrable_fourier_pair hf haF ha'
    have hv := integrable_fourier_pair hf' hbF hb'
    rw [hs]
    refine ⟨hu.add hv, ?_⟩
    rw [integral_add hu hv, line_fourier_pair hf haF (lineAt_continuous h.hol.continuous _) ha',
      line_fourier_pair hf' hbF (lineAt_continuous h.hol.continuous _) hb']
  have h1 : Tendsto (fun ε => (0 : ℝ) + ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) _).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_add (0 : ℝ)
  have h2 : Tendsto (fun ε => -Real.pi - ε) (𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi)) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) _).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_sub (-Real.pi)
  have hlim_s : Tendsto (fun ε => ∫ ξ, stripSpectrum f f' (lineAt F 0) (lineAt F (-Real.pi)) ε ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ha := hA.pair_limit h.hol.continuous hf h1
      (hε.mono fun ε ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hb := hB.pair_limit h.hol.continuous hf' h2
      (hε.mono fun ε ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have hsum := ha.add hb
    rw [h.orthogonal] at hsum
    exact hsum.congr' (hε.mono fun ε ht => (hstep ε ht).2.symm)
  have hlim_G : Tendsto (fun ε => ∫ ξ, G ε ξ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hw0 : Tendsto rotationWeight (𝓝[>] (0 : ℝ)) (𝓝 (rotationWeight 0)) :=
      hcont_w.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmul := hw0.mul hlim_s
    rw [mul_zero] at hmul
    exact hmul.congr' (Eventually.of_forall fun ε => (integral_const_mul _ _).symm)
  have hnp : (G 0 ξ).re ≤ 0 := vanishing_spectral_integral hcont
    (hε.mono fun ε ht => (hstep ε ht).1.const_mul (rotationWeight ε))
    (hε.mono fun ε ht ξ' => by
      rw [hG_re]
      exact mul_nonneg (by positivity)
        (rotated_tip_symbol_positive hg ⟨ht.1.le, ht.2⟩ _).le)
    hlim_G ξ
  rw [hG_re] at hnp
  by_contra hn
  have hpos := norm_pos_iff.mpr hn
  exact (mul_pos (by positivity : (0 : ℝ) < Real.exp (-(2 * Real.pi * ξ) * 0) * ‖𝓕 (lineAt F 0) ξ‖ ^ 2)
    (rotated_tip_symbol_positive hg ⟨le_rfl, zero_le_one⟩ _)).not_ge hnp

/-- **Rotated Tip Profile Rigidity**: for any `g ∈ (0, 1/200]`, every
`RotatedTipProfile g F` vanishes identically. -/
theorem zero (hg : g ∈ Ioc (0 : ℝ) (1 / 200)) (z : ℂ) : F z = 0 := by
  have hi := h.pos.integrable h.hol.continuous (left_mem_Icc.mpr Real.pi_pos.le)
  have he : 𝓕 (lineAt F 0) = (fun _ => 0) := funext (h.spectrum_zero hg)
  have hf : Integrable (𝓕 (lineAt F 0)) := by rw [he]; exact integrable_zero _ _ _
  have hreal (x : ℝ) : F (x : ℂ) = 0 := by
    have hx := hi.fourier_inversion hf ((lineAt_continuous h.hol.continuous 0).continuousAt (x := x))
    rw [he, Real.fourierIntegralInv_eq] at hx
    simpa only [smul_zero, integral_zero, lineAt, ofReal_zero, zero_mul, add_zero] using hx.symm
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ofReal_ne_zero.mpr hx
  have ha : AnalyticOnNhd ℂ F univ := fun x _ => h.hol.analyticAt x
  exact ha.eqOn_of_preconnected_of_frequently_eq (g := fun _ => 0) analyticOnNhd_const
    isPreconnected_univ (mem_univ 0) (ht.frequently (Frequently.of_forall hreal)) (mem_univ z)

end RotatedTipProfile

private theorem bandDecay_of_two_bounds' {F : ℂ → ℂ} {a b A r s : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hs : 0 < s)
    (hl : ∀ z : ℂ, z.im ∈ Icc a b → z.re ≤ 0 → ‖F z‖ ≤ A * Real.exp (r * z.re))
    (hh : ∀ z : ℂ, z.im ∈ Icc a b → 0 ≤ z.re → ‖F z‖ ≤ A * Real.exp (-s * z.re)) :
    bandDecay F a b := by
  refine ⟨A, min r s, hA, lt_min hr hs, fun y hy x => ?_⟩
  let z := (x : ℂ) + (y : ℂ) * I
  have hzi : z.im ∈ Icc a b := by simpa [z]
  have hzr : z.re = x := by simp [z]
  change ‖F z‖ ≤ _
  rcases le_total x 0 with hx | hx
  · have hb := hl z hzi (by rwa [hzr])
    rw [hzr] at hb
    apply hb.trans
    rw [abs_of_nonpos hx]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonpos_right (min_le_left r s) hx])) hA.le
  · have hb := hh z hzi (by rwa [hzr])
    rw [hzr] at hb
    apply hb.trans
    rw [abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right r s)) hx)) hA.le

/-- **Arbitrary-Exponent Flat Profile Rigidity**: for *every* `γ₀ > 0`, a flat
periodic profile bounded on the left half-plane with `exp(-γ₀ Re z)` decay on
both boundary bands and the reflected jump vanishes identically. -/
theorem flatProfile_zero_of_gamma {γ₀ : ℝ} (hγ : 0 < γ₀) {Q : ℂ → ℂ} {C : ℝ} (hC : 0 < C)
    (hol : Differentiable ℂ Q)
    (per : ∀ z : ℂ, Q (z + tipPeriod) = Q z)
    (left : ∃ B : ℝ, ∀ z : ℂ, z.re ≤ 0 → z.im ∈ Icc (-2 * Real.pi) Real.pi → ‖Q z‖ ≤ B)
    (band : ∀ z : ℂ, z.im ∈ Icc 0 Real.pi →
      ‖Q z‖ ≤ C * Real.exp (-γ₀ * z.re) ∧ ‖Q (z - fullTurn)‖ ≤ C * Real.exp (-γ₀ * z.re))
    (jump : ∀ z : ℂ, z.im ∈ Icc 0 Real.pi →
      ‖Q z - upperFixedPoint⁻¹ * Q (z - fullTurn)‖ * ‖Q (conj z)‖ ≤
        (C * Real.exp (-γ₀ * z.re)) ^ 2) (z : ℂ) : Q z = 0 := by
  let g := min (γ₀ / 2) (1 / 200)
  have hg_pos : 0 < g := lt_min (half_pos hγ) (by norm_num)
  have hg_le : g ≤ 1 / 200 := min_le_right _ _
  have hs : 0 < γ₀ - g := by
    have : g ≤ γ₀ / 2 := min_le_left _ _
    linarith
  let F (w : ℂ) := exp ((g : ℂ) * w) * Q w
  obtain ⟨B, hB⟩ := left
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp) (by simp [Real.pi_pos.le]))
  let A := B + C
  have hA : 0 < A := by linarith
  have hF (w : ℂ) : ‖F w‖ = Real.exp (g * w.re) * ‖Q w‖ := by
    change ‖exp ((g : ℂ) * w) * Q w‖ = _
    rw [norm_mul, norm_exp]
    simp
  have hFl (w : ℂ) (hw : w.im ∈ Icc (-2 * Real.pi) Real.pi) (hwr : w.re ≤ 0) :
      ‖F w‖ ≤ A * Real.exp (g * w.re) := by
    rw [hF, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB w hwr hw).trans (by linarith)) (Real.exp_pos _).le
  have hFr (w : ℂ) (hQw : ‖Q w‖ ≤ C * Real.exp (-γ₀ * w.re)) :
      ‖F w‖ ≤ A * Real.exp (-(γ₀ - g) * w.re) := calc
    ‖F w‖ = Real.exp (g * w.re) * ‖Q w‖ := hF w
    _ ≤ Real.exp (g * w.re) * (C * Real.exp (-γ₀ * w.re)) :=
      mul_le_mul_of_nonneg_left hQw (Real.exp_pos _).le
    _ = C * Real.exp (-(γ₀ - g) * w.re) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ A * Real.exp (-(γ₀ - g) * w.re) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hpos : bandDecay F 0 Real.pi :=
    bandDecay_of_two_bounds' hA hg_pos hs
      (fun w hw hw0 => hFl w ⟨by linarith [hw.1, Real.pi_pos], hw.2⟩ hw0)
      (fun w hw _ => hFr w (band w hw).1)
  have hneg : bandDecay F (-2 * Real.pi) (-Real.pi) :=
    bandDecay_of_two_bounds' hA hg_pos hs
      (fun w hw hw0 => hFl w ⟨hw.1, by linarith [hw.2, Real.pi_pos]⟩ hw0)
      (fun w hw _ => by
        have hwi : (w + fullTurn).im ∈ Icc 0 Real.pi := by
          rw [add_im, fullTurn_im]
          exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have hb := (band (w + fullTurn) hwi).2
        rw [add_sub_cancel_right, add_re, fullTurn_re, add_zero] at hb
        exact hFr w hb)
  have hJ (w : ℂ) :
      ‖twistedReflectedJump g F w‖ = Real.exp (2 * g * w.re) *
        (‖Q w - upperFixedPoint⁻¹ * Q (w - fullTurn)‖ * ‖Q (conj w)‖) := by
    have he : F w - shiftMult g * F (w - fullTurn) =
        exp ((g : ℂ) * w) * (Q w - upperFixedPoint⁻¹ * Q (w - fullTurn)) := by
      simp only [F, shiftMult, mul_sub, exp_sub, upperFixedPoint_spec.fixed, div_eq_mul_inv]
      have h1 : exp ((g : ℂ) * fullTurn) * upperFixedPoint⁻¹ *
          (exp ((g : ℂ) * w) * (exp ((g : ℂ) * fullTurn))⁻¹ * Q (w - fullTurn)) =
          exp ((g : ℂ) * w) * (upperFixedPoint⁻¹ * Q (w - fullTurn)) := by
        rw [show exp ((g : ℂ) * fullTurn) * upperFixedPoint⁻¹ *
            (exp ((g : ℂ) * w) * (exp ((g : ℂ) * fullTurn))⁻¹ * Q (w - fullTurn)) =
            (exp ((g : ℂ) * fullTurn) * (exp ((g : ℂ) * fullTurn))⁻¹) *
              (exp ((g : ℂ) * w) * (upperFixedPoint⁻¹ * Q (w - fullTurn))) by ring,
          mul_inv_cancel₀ (exp_ne_zero _), one_mul]
      rw [h1]
    change ‖(F w - shiftMult g * F (w - fullTurn)) * conj (F (conj w))‖ = _
    rw [he, norm_mul, norm_mul, norm_conj]
    change ‖exp ((g : ℂ) * w)‖ * ‖Q w - upperFixedPoint⁻¹ * Q (w - fullTurn)‖ *
      ‖exp ((g : ℂ) * conj w) * Q (conj w)‖ = _
    rw [norm_exp, norm_mul, norm_exp]
    have hh : Real.exp (((g : ℂ) * w).re) * Real.exp (((g : ℂ) * conj w).re) =
        Real.exp (2 * g * w.re) := by
      rw [← Real.exp_add]
      simp only [mul_re, ofReal_re, ofReal_im, conj_re, conj_im, zero_mul, sub_zero]
      congr 1; ring
    rw [← hh]; ring
  let D := (1 + ‖upperFixedPoint⁻¹‖) * B ^ 2 + C ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hdecay : bandDecay (twistedReflectedJump g F) 0 Real.pi := by
    apply bandDecay_of_two_bounds' hD (by positivity : 0 < 2 * g)
      (by positivity : 0 < 2 * (γ₀ - g))
    · intro w hw hwr
      have hw1 : w.im ∈ Icc (-2 * Real.pi) Real.pi :=
        ⟨by linarith [hw.1, Real.pi_pos], hw.2⟩
      have hw2 : (w - fullTurn).im ∈ Icc (-2 * Real.pi) Real.pi := by
        rw [sub_im, fullTurn_im]
        exact ⟨by linarith [hw.1], by linarith [hw.2, Real.pi_pos]⟩
      have hw3 : (conj w).im ∈ Icc (-2 * Real.pi) Real.pi := by
        rw [conj_im]
        exact ⟨by linarith [hw.2, Real.pi_pos], by linarith [hw.1, Real.pi_pos]⟩
      have h1 := hB w hwr hw1
      have h2 := hB (w - fullTurn) (by simpa only [sub_re, fullTurn_re, sub_zero] using hwr) hw2
      have h3 := hB (conj w) (by simpa only [conj_re] using hwr) hw3
      have hdiff : ‖Q w - upperFixedPoint⁻¹ * Q (w - fullTurn)‖ ≤
          (1 + ‖upperFixedPoint⁻¹‖) * B := by
        apply (norm_sub_le _ _).trans
        rw [norm_mul, add_mul, one_mul]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      have hb := mul_le_mul hdiff h3 (norm_nonneg _) (by positivity)
      rw [hJ, mul_comm D]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply hb.trans
      dsimp only [D]
      rw [mul_assoc, ← pow_two]
      exact le_add_of_nonneg_right (sq_nonneg C)
    · intro w hw _
      rw [hJ]
      calc
        _ ≤ Real.exp (2 * g * w.re) * (C * Real.exp (-γ₀ * w.re)) ^ 2 :=
          mul_le_mul_of_nonneg_left (jump w hw) (Real.exp_pos _).le
        _ = C ^ 2 * Real.exp (-(2 * (γ₀ - g)) * w.re) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          push_cast
          rw [← mul_assoc, mul_comm (Real.exp (2 * g * w.re)), mul_assoc, ← Real.exp_add]
          congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity : 0 ≤ (1 + ‖upperFixedPoint⁻¹‖) * B ^ 2))
          (Real.exp_pos _).le
  have hp : RotatedTipProfile g F := by
    refine ⟨?_, ?_, hpos, hneg, hdecay⟩
    · have he : Differentiable ℂ (fun w => exp ((g : ℂ) * w)) := by fun_prop
      exact he.mul hol
    · intro w
      simp only [F, mul_add, exp_add, per]
      ring
  have he := hp.zero ⟨hg_pos, hg_le⟩ z
  exact (mul_eq_zero.mp he).resolve_left (exp_ne_zero _)

/-! ## Section 3: Arbitrary-Exponent Twisted Strip Descent -/

/-- Generalized strip twist exponent with real part `γ₀`. -/
def stripTwistGamma (γ₀ : ℝ) (D m : ℂ) : ℂ :=
  (γ₀ : ℂ) + ((((Real.log ‖m‖ + γ₀ * D.re) / D.im : ℝ) : ℂ) * I)

theorem stripTwistGamma_re (γ₀ : ℝ) (D m : ℂ) : (stripTwistGamma γ₀ D m).re = γ₀ := by
  simp [stripTwistGamma]

theorem stripTwistGamma_im (γ₀ : ℝ) (D m : ℂ) :
    (stripTwistGamma γ₀ D m).im = (Real.log ‖m‖ + γ₀ * D.re) / D.im := by
  simp [stripTwistGamma]

private theorem unit_twist_gamma {γ₀ : ℝ} {D m : ℂ} (hd : 0 < D.im) (hm : m ≠ 0) :
    ‖exp (stripTwistGamma γ₀ D m * D) * m‖ = 1 := by
  have hmid : (stripTwistGamma γ₀ D m * D).re = -Real.log ‖m‖ := by
    rw [mul_re, stripTwistGamma_re, stripTwistGamma_im]
    field_simp
    ring
  rw [norm_mul, norm_exp, hmid, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hm),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]

/-- Generalized twisted strip vanishing for any real decay rate `γ₀` when the
normalized twist multiplier is nontrivial. -/
theorem twisted_strip_vanish_gamma {γ₀ : ℝ} {U : ℂ → ℂ} {D m : ℂ} {a b C : ℝ}
    (hd : 0 < D.im) (hw : D.im < b - a) (hm : m ≠ 0)
    (hU : AnalyticOnNhd ℂ U (horizontalStrip a b))
    (hshift : ∀ z ∈ horizontalStrip a b, z + D ∈ horizontalStrip a b → U (z + D) = m * U z)
    (hbound : ∀ z ∈ horizontalStrip a b, ‖U z‖ ≤ C * Real.exp (-γ₀ * z.re))
    (hμ : exp (stripTwistGamma γ₀ D m * D) * m ≠ 1) :
    EqOn U 0 (horizontalStrip a b) := by
  -- Reduce to `twisted_strip_vanish` by multiplying `U` by `exp ((γ₀ - 1/2) * z)`.
  let s : ℂ := ((γ₀ - 1 / 2 : ℝ) : ℂ)
  let U' (z : ℂ) := exp (s * z) * U z
  let m' := exp (s * D) * m
  have hm' : m' ≠ 0 := mul_ne_zero (exp_ne_zero _) hm
  have hU' : AnalyticOnNhd ℂ U' (horizontalStrip a b) := fun z hz =>
    (by fun_prop : AnalyticAt ℂ (fun w => exp (s * w)) z).fun_mul (hU z hz)
  have hshift' : ∀ z ∈ horizontalStrip a b, z + D ∈ horizontalStrip a b →
      U' (z + D) = m' * U' z := by
    intro z hz hD
    simp only [U', m', mul_add, exp_add, hshift z hz hD]
    ring
  have hbound' : ∀ z ∈ horizontalStrip a b, ‖U' z‖ ≤ C * Real.exp (-z.re / 2) := by
    intro z hz
    change ‖exp (s * z) * U z‖ ≤ _
    rw [norm_mul, norm_exp]
    have hsre : (s * z).re = (γ₀ - 1 / 2) * z.re := by simp [s]
    rw [hsre]
    calc
      Real.exp ((γ₀ - 1 / 2) * z.re) * ‖U z‖ ≤
          Real.exp ((γ₀ - 1 / 2) * z.re) * (C * Real.exp (-γ₀ * z.re)) :=
        mul_le_mul_of_nonneg_left (hbound z hz) (Real.exp_pos _).le
      _ = C * Real.exp (-z.re / 2) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have htwist_eq : stripTwist D m' + s = stripTwistGamma γ₀ D m := by
    apply Complex.ext
    · rw [add_re, stripTwist_re, stripTwistGamma_re]
      simp [s]
    · rw [add_im, stripTwist_im, stripTwistGamma_im]
      have hlog : Real.log ‖m'‖ = (γ₀ - 1 / 2) * D.re + Real.log ‖m‖ := by
        rw [show m' = exp (s * D) * m from rfl, norm_mul, norm_exp,
          Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hm), Real.log_exp]
        simp [s]
      rw [hlog]
      simp only [s, ofReal_im, add_zero]
      field_simp
      ring
  have hμ' : exp (stripTwist D m' * D) * m' ≠ 1 := by
    have heq : exp (stripTwist D m' * D) * m' = exp (stripTwistGamma γ₀ D m * D) * m := by
      dsimp only [m']
      rw [← mul_assoc, ← exp_add, ← add_mul, htwist_eq]
    rwa [heq]
  have hzero := twisted_strip_vanish hd hw hm' hU' hshift' hbound' hμ'
  intro z hz
  have h0 : U' z = 0 := hzero hz
  exact (mul_eq_zero.mp h0).resolve_left (exp_ne_zero _)

private theorem upperFixedPoint_log_norm : Real.log ‖upperFixedPoint‖ = upperFixedPoint.re := by
  nth_rw 1 [← upperFixedPoint_spec.fixed]
  rw [norm_exp, Real.log_exp]

/-- For every `γ₀ ∈ (0, 1/2]`, the difference period `tipPeriod - fullTurn` has
a nontrivial twist multiplier at decay rate `γ₀`. -/
theorem difference_period_twist_gamma {γ₀ : ℝ} (hγ : γ₀ ∈ Ioc (0 : ℝ) (1 / 2)) :
    let D := tipPeriod - fullTurn
    0 < D.im ∧ exp (stripTwistGamma γ₀ D upperFixedPoint * D) * upperFixedPoint ≠ 1 := by
  let D := tipPeriod - fullTurn
  have hK := tipPeriod_bounds
  have hL := upperFixedPoint_spec.precise_bounds
  have hc : 0 < D.re ∧ D.re < 0.6 := by
    dsimp only [D]
    rw [sub_re, fullTurn_re, sub_zero]
    constructor <;> linarith [hK.1.1, hK.1.2]
  have hd : 1 < D.im ∧ D.im < 2 := by
    dsimp only [D]
    rw [sub_im, fullTurn_im]
    constructor <;> linarith [hK.2.1, hK.2.2, Real.pi_gt_d20, Real.pi_lt_d20]
  have hd0 : 0 < D.im := zero_lt_one.trans hd.1
  let κ := stripTwistGamma γ₀ D upperFixedPoint
  have hκ1 : κ.re = γ₀ := stripTwistGamma_re _ _ _
  have hκ2 : 0 < κ.im ∧ κ.im < 1 := by
    dsimp only [κ]
    rw [stripTwistGamma_im, upperFixedPoint_log_norm]
    refine ⟨div_pos (by nlinarith [hc.1, hL.1, hγ.1]) hd0, (div_lt_one hd0).mpr ?_⟩
    nlinarith [hc.2, hd.1, hL.2.1, hγ.2]
  have hθ0 : 0 < (κ * D + upperFixedPoint).im := by
    rw [add_im, mul_im, hκ1]
    have hm := mul_pos hκ2.1 hc.1
    nlinarith [hL.2.2.1, hd0, hγ.1]
  have hθ1 : (κ * D + upperFixedPoint).im < Real.pi := by
    rw [add_im, mul_im, hκ1]
    have hm := mul_lt_mul_of_pos_right hκ2.2 hc.1
    nlinarith [hc.2, hd.2, hL.2.2.2, Real.pi_gt_three, hγ.2]
  refine ⟨hd0, ?_⟩
  change exp (κ * D) * upperFixedPoint ≠ 1
  rw [← upperFixedPoint_spec.fixed, ← exp_add]
  intro he
  have hi : 0 < (exp (κ * D + upperFixedPoint)).im := by
    rw [exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1)
  rw [he, one_im] at hi
  exact hi.false

/-- For every `γ₀ ∈ (0, 1/2]`, the full turn `2πi` with multiplier `-L⁻¹` has
a nontrivial twist multiplier at decay rate `γ₀`. -/
theorem full_turn_twist_gamma {γ₀ : ℝ} (hγ : γ₀ ∈ Ioc (0 : ℝ) (1 / 2)) :
    0 < fullTurn.im ∧
      exp (stripTwistGamma γ₀ fullTurn (-upperFixedPoint⁻¹) * fullTurn) *
        (-upperFixedPoint⁻¹) ≠ 1 := by
  let L := upperFixedPoint
  let m := -L⁻¹
  let κ := stripTwistGamma γ₀ fullTurn m
  have hn : Real.log ‖m‖ = -L.re := by
    dsimp only [m, L]
    rw [norm_neg, norm_inv, Real.log_inv, upperFixedPoint_log_norm]
  have hκ0 : κ.re = γ₀ := stripTwistGamma_re _ _ _
  have hκ1 : κ.im = -L.re / (2 * Real.pi) := by
    rw [show κ.im = _ from stripTwistGamma_im _ _ _, fullTurn_im, fullTurn_re, hn]
    ring
  have hprod : κ * fullTurn = (L.re : ℂ) + ((2 * Real.pi * γ₀ : ℝ) : ℂ) * I := by
    apply Complex.ext
    · rw [mul_re, fullTurn_re, fullTurn_im, mul_zero, zero_sub, hκ1,
        div_mul_cancel₀ _ Real.two_pi_pos.ne', neg_neg, add_re, ofReal_re, mul_I_re, ofReal_im,
        neg_zero, add_zero]
    · rw [mul_im, fullTurn_im, fullTurn_re, mul_zero, add_zero, hκ0, add_im, ofReal_im,
        mul_I_im, ofReal_re, zero_add]
      ring
  have hex : exp (κ * fullTurn) * m =
      exp (((Real.pi + 2 * Real.pi * γ₀ - L.im : ℝ) : ℂ) * I) := by
    have hL : (L.re : ℂ) - L = -((L.im : ℂ) * I) := by
      have := Complex.re_add_im L; linear_combination this
    rw [hprod, show m = exp ((Real.pi : ℂ) * I) * exp (-L) by
      rw [exp_pi_mul_I, exp_neg]; dsimp only [m, L]; rw [upperFixedPoint_spec.fixed]; ring,
      ← mul_assoc, ← exp_add, ← exp_add]
    congr 1
    have h1 : (L.re : ℂ) + ((2 * Real.pi * γ₀ : ℝ) : ℂ) * I + (Real.pi : ℂ) * I + -L =
        ((L.re : ℂ) - L) + (((Real.pi + 2 * Real.pi * γ₀ : ℝ) : ℂ) * I) := by push_cast; ring
    rw [h1, hL]
    push_cast; ring
  refine ⟨by simpa only [fullTurn_im] using Real.two_pi_pos, ?_⟩
  change exp (κ * fullTurn) * m ≠ 1
  rw [hex]
  intro he
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
  have him := congrArg Complex.im hk
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero, zero_mul,
    intCast_re, intCast_im, show (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi by simp] at him
  have hL := upperFixedPoint_spec.precise_bounds
  have hlo : 0 < Real.pi + 2 * Real.pi * γ₀ - L.im := by
    nlinarith [hL.2.2.2, Real.pi_gt_three, hγ.1]
  have hhi : Real.pi + 2 * Real.pi * γ₀ - L.im < 2 * Real.pi := by
    nlinarith [hL.2.2.1, Real.pi_gt_three, hγ.2]
  have hk0 : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.two_pi_pos, him]
  have hk1 : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos, him]
  have : (0 : ℤ) < k := by exact_mod_cast hk0
  have : k < (1 : ℤ) := by exact_mod_cast hk1
  omega

/-! ## Section 4: Arbitrary-Power Uniform Weighted Edge Bounds -/

private theorem add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc
    (a + b) ^ m ≤ (2 * max a b) ^ m := pow_le_pow_left₀ (by linarith) hmax m
    _ = 2 ^ m * (max a b) ^ m := mul_pow _ _ _
    _ ≤ 2 ^ m * (a ^ m + b ^ m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total a b with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg ha m]
      · rw [max_eq_left h]; linarith [pow_nonneg hb m]

private theorem edgePoly_reciprocal' (δ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    edgePoly δ w = w ^ 2 * edgePoly δ w⁻¹ := by
  let u := weldingUnit δ
  have hu : u * conj u = 1 := by
    rw [Complex.mul_conj', show ‖u‖ = 1 from weldingUnit_norm δ, Complex.ofReal_one, one_pow]
  have he (v : ℂ) : edgePoly δ v = v ^ 2 - (u + conj u) * v + 1 := by
    change (v - u) * (v - conj u) = _
    linear_combination hu
  have hw' := mul_inv_cancel₀ hw
  rw [he, he]
  calc
    _ = 1 - (u + conj u) * w + w ^ 2 := by ring
    _ = (w * w⁻¹) ^ 2 - (u + conj u) * w * (w * w⁻¹) + w ^ 2 := by rw [hw', one_pow, mul_one]
    _ = _ := by ring

theorem edge_residual_bound_pow {δ : ℝ} {X : ℂ → ℂ}
    (hX : DiffContOnCl ℂ X (ball 0 1)) (hX0 : X 0 = 0) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (B : ℝ),
      (∀ w : ℂ, ‖w‖ ≤ 1 →
        ‖edgePoly δ w‖ * ‖juliaEval n (X w) / (B : ℂ)‖ ^ m ≤ 1 ∧
        ‖edgePoly δ w‖ * ‖juliaEval n (exp (X w)) / (B : ℂ)‖ ^ m ≤ 1) →
      ∀ w : ℂ, ‖w‖ ≤ 1 → ‖edgePoly δ w‖ * ‖edgeResidual X n B w‖ ^ m ≤ C := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_exp.continuousOn.comp hX.continuousOn_ball.neg (mapsTo_univ _ _))
  let C := 2 ^ m * (A ^ m + 1)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (mem_closedBall_self zero_le_one))
  refine ⟨C, by dsimp [C]; positivity, fun n B hb w hw => ?_⟩
  let p (z : ℂ) := juliaEval n z / (B : ℂ)
  let G (z : ℂ) := edgePoly δ z * edgeResidual X n B z ^ m
  have he : Differentiable ℂ (edgePoly δ) := fun z => (analyticAt_edgePoly δ z).differentiableAt
  have hd := edgeResidual_diffCont hX hX0 n B
  have hG : DiffContOnCl ℂ G (ball 0 1) :=
    DiffContOnCl.mk_ball (he.differentiableOn.mul (hd.differentiableOn.pow _))
      (he.continuous.continuousOn.mul (hd.continuousOn_ball.pow _))
  have hGz : ‖G w‖ ≤ C := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG ?_ ?_
    · intro z hz
      have hzn := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz)
      have hz0 := norm_ne_zero_iff.mp (hzn.trans_ne one_ne_zero)
      obtain ⟨h1, h2⟩ := hb z hzn.le
      have hA' := hA z (mem_closedBall_zero_iff.mpr hzn.le)
      rw [show G z = edgePoly δ z * edgeResidual X n B z ^ m from rfl, norm_mul, norm_pow,
        edgeResidual_eq hz0, norm_div, norm_pow, hzn, one_pow, div_one]
      let Q := ‖edgePoly δ z‖
      let a := ‖exp (-X z)‖ * ‖p (exp (X z))‖
      let b := ‖p (X z)‖
      have hab : ‖residual p (X z)‖ ≤ a + b :=
        (norm_sub_le _ _).trans_eq (by rw [norm_mul])
      have ha : Q * a ^ m ≤ A ^ m := calc
        Q * a ^ m = ‖exp (-X z)‖ ^ m * (Q * ‖p (exp (X z))‖ ^ m) := by
          dsimp [a]; rw [mul_pow]; ring
        _ ≤ A ^ m * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA' m)
          h2 (by positivity) (pow_nonneg hA0 m)
        _ = A ^ m := mul_one _
      change Q * b ^ m ≤ 1 at h1
      calc
        Q * ‖residual p (X z)‖ ^ m ≤ Q * (a + b) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hab m) (norm_nonneg _)
        _ ≤ Q * (2 ^ m * (a ^ m + b ^ m)) :=
          mul_le_mul_of_nonneg_left (add_pow_le_two_pow_mul (by positivity) (by positivity) m)
            (norm_nonneg _)
        _ = 2 ^ m * (Q * a ^ m + Q * b ^ m) := by ring
        _ ≤ C := mul_le_mul_of_nonneg_left (add_le_add ha h1) (by positivity)
    · rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.mpr hw
  simpa only [G, norm_mul, norm_pow] using hGz

theorem edge_exterior_bound_pow {δ : ℝ} {Y : ℂ → ℂ} (hY : ExteriorChart Y)
    {n m : ℕ} {B : ℝ}
    (hb : ∀ w : ℂ, ‖w‖ = 1 → ‖edgePoly δ w‖ * ‖edgeExterior Y n B w‖ ^ m ≤ 1)
    {w : ℂ} (hw : 1 ≤ ‖w‖) : ‖edgePoly δ w‖ * ‖edgeExterior Y n B w‖ ^ m ≤ ‖w‖ ^ 2 := by
  obtain ⟨g, hg, he⟩ := hY
  let p := juliaPoly n
  let F (v : ℂ) := (∑ k ∈ Finset.range (n + 1), p.coeff k * v ^ (n - k) * g v ^ k) / (B : ℂ)
  have hF : DiffContOnCl ℂ F (ball 0 1) := by
    apply DiffContOnCl.mk_ball
    · apply DifferentiableOn.div_const
      apply DifferentiableOn.fun_sum
      intro k _
      exact ((differentiableOn_const _).mul (differentiableOn_id.pow _)).mul (hg.differentiableOn.pow _)
    · apply ContinuousOn.div_const
      apply continuousOn_finset_sum
      intro k _
      exact (continuousOn_const.mul (continuous_id.continuousOn.pow _)).mul (hg.continuousOn_ball.pow _)
  have hFeq {v : ℂ} (hv : v ≠ 0) (hvinv : 1 ≤ ‖v⁻¹‖) :
      F v = edgeExterior Y n B v⁻¹ := by
    change (∑ k ∈ Finset.range (n + 1), p.coeff k * v ^ (n - k) * g v ^ k) / (B : ℂ) =
      p.eval (Y v⁻¹) / ((B : ℂ) * v⁻¹ ^ n)
    rw [he _ hvinv, inv_inv, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1),
      inv_pow, div_mul_eq_div_div, div_inv_eq_mul, div_mul_eq_mul_div, mul_comm _ (v ^ n),
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hpow : v ^ n * v⁻¹ ^ k = v ^ (n - k) := by
      calc
        _ = (v ^ (n - k) * v ^ k) * v⁻¹ ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
        _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, mul_one]
    rw [mul_pow, ← hpow]
    ring
  let G (v : ℂ) := edgePoly δ v * F v ^ m
  have hE : Differentiable ℂ (edgePoly δ) := fun z => (analyticAt_edgePoly δ z).differentiableAt
  have hG : DiffContOnCl ℂ G (ball 0 1) :=
    DiffContOnCl.mk_ball (hE.differentiableOn.mul (hF.differentiableOn.pow _))
      (hE.continuous.continuousOn.mul (hF.continuousOn_ball.pow _))
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
  have hwi : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw
  have hGmax : ‖G w⁻¹‖ ≤ 1 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG
    · intro v hv
      have hvn := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hv)
      have hv0 := norm_ne_zero_iff.mp (hvn.trans_ne one_ne_zero)
      have hvi : ‖v⁻¹‖ = 1 := by rw [norm_inv, hvn, inv_one]
      have hEeq : ‖edgePoly δ v‖ = ‖edgePoly δ v⁻¹‖ := by
        rw [edgePoly_reciprocal' δ hv0, norm_mul, norm_pow, hvn, one_pow, one_mul]
      simpa only [G, norm_mul, norm_pow, hEeq, hFeq hv0 hvi.ge] using hb v⁻¹ hvi
    · rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.mpr hwi
  have hF' := hFeq (inv_ne_zero hw0) (by rwa [inv_inv])
  rw [inv_inv] at hF'
  calc
    ‖edgePoly δ w‖ * ‖edgeExterior Y n B w‖ ^ m = ‖w‖ ^ 2 * ‖G w⁻¹‖ := by
      rw [edgePoly_reciprocal' δ hw0, norm_mul, norm_pow, show G w⁻¹ = _ from rfl,
        norm_mul, norm_pow, hF', mul_assoc]
    _ ≤ ‖w‖ ^ 2 := by simpa using mul_le_mul_of_nonneg_left hGmax (sq_nonneg ‖w‖)

private theorem edge_weight_two_of_pow {δ : ℝ} {m : ℕ} (hm : 2 ≤ m) {w z : ℂ} {B : ℝ}
    (hw : ‖w‖ ≤ 1) (hb : ‖edgePoly δ w‖ * ‖z / (B : ℂ)‖ ^ m ≤ 1) :
    ‖edgePoly δ w‖ * ‖z / ((2 * B : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
  have hE : ‖edgePoly δ w‖ ≤ 4 := by
    rw [edgePoly, norm_mul]
    have h1 : ‖w - weldingUnit δ‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [weldingUnit_norm]; linarith)
    have h2 : ‖w - conj (weldingUnit δ)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_conj, weldingUnit_norm]; linarith)
    nlinarith [norm_nonneg (w - weldingUnit δ), norm_nonneg (w - conj (weldingUnit δ))]
  have hdiv : ‖z / ((2 * B : ℝ) : ℂ)‖ ^ 2 = (1 / 4 : ℝ) * ‖z / (B : ℂ)‖ ^ 2 := by
    rw [ofReal_mul, ← div_div, norm_div, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_pow, div_pow, norm_div]
    ring
  rw [hdiv]
  rcases le_or_gt ‖z / (B : ℂ)‖ 1 with hle | hgt
  · have hsq : ‖z / (B : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z / (B : ℂ))]
    nlinarith [norm_nonneg (edgePoly δ w)]
  · have hpow : ‖z / (B : ℂ)‖ ^ 2 ≤ ‖z / (B : ℂ)‖ ^ m := pow_le_pow_right₀ hgt.le hm
    have hmul : ‖edgePoly δ w‖ * ‖z / (B : ℂ)‖ ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans hb
    nlinarith [norm_nonneg (edgePoly δ w), sq_nonneg ‖z / (B : ℂ)‖]

private def tipEnvM (m : ℕ) (c : ℝ) (v : ℂ) : ℝ := c * Real.exp (-v.re / (m : ℝ))

private theorem continuous_tipEnvM (m : ℕ) (c : ℝ) : Continuous (tipEnvM m c) := by
  unfold tipEnvM; fun_prop

@[simp] private theorem tipEnvM_sub (m : ℕ) (c : ℝ) (v : ℂ) :
    tipEnvM m c (v - fullTurn) = tipEnvM m c v := by simp [tipEnvM]

@[simp] private theorem tipEnvM_add (m : ℕ) (c : ℝ) (v : ℂ) :
    tipEnvM m c (v + fullTurn) = tipEnvM m c v := by simp [tipEnvM]

@[simp] private theorem tipEnvM_conj (m : ℕ) (c : ℝ) (v : ℂ) :
    tipEnvM m c (conj v) = tipEnvM m c v := by simp [tipEnvM]

/-- Zoomed tip data equipped with an `m`-th power weighted normalization (`m ≥ 2`). -/
private structure TipZoomPow where
  t : TipZoom
  m : ℕ
  hm : 2 ≤ m
  B0 : ℕ → ℝ
  hB0 : ∀ i, 0 < B0 i
  hwm : ∀ i w, ‖w‖ ≤ 1 →
    ‖edgePoly t.δ w‖ * ‖juliaEval (t.n i) (t.X w) / (B0 i : ℂ)‖ ^ m ≤ 1 ∧
    ‖edgePoly t.δ w‖ * ‖juliaEval (t.n i) (exp (t.X w)) / (B0 i : ℂ)‖ ^ m ≤ 1

namespace TipZoomPow
variable (z : TipZoomPow)

def scale (i : ℕ) : ℂ := Real.exp (z.t.a i / (z.m : ℝ))
def p (i : ℕ) (w : ℂ) : ℂ := z.scale i * (juliaEval (z.t.n i) w / (z.B0 i : ℂ))
def P (i : ℕ) (v : ℂ) : ℂ := z.p i (z.t.U i v)
def Q (i : ℕ) (v : ℂ) : ℂ := z.p i (z.t.d.flat (z.t.q i v))
def C (i : ℕ) (v : ℂ) : ℂ := (z.P i v - z.t.A i v * z.P i (v - fullTurn)) / z.t.power i v
def H (i : ℕ) (v : ℂ) : ℂ := z.P i v / z.t.power i v
def profile : ℂ → ℂ := germLim z.t.l z.Q

theorem m_pos : (0 : ℝ) < (z.m : ℝ) := Nat.cast_pos.mpr (by have := z.hm; omega)
theorem m_ne : z.m ≠ 0 := by have := z.hm; omega

theorem norm_scale_pow (i : ℕ) : ‖z.scale i‖ ^ z.m = Real.exp (z.t.a i) := by
  rw [scale, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul,
    mul_div_cancel₀ _ z.m_pos.ne']

theorem Q_periodic (i : ℕ) : Function.Periodic (z.Q i) tipPeriod := by
  intro v; rw [Q, Q, TipZoom.q, TipZoom.q, ← add_assoc, z.t.d.flat_periodic]

theorem profile_periodic (v : ℂ) : z.profile (v + tipPeriod) = z.profile v := by
  simp only [profile, germLim, z.Q_periodic _ v]

theorem p_diff (i : ℕ) : Differentiable ℂ (z.p i) := by unfold p juliaEval; fun_prop

theorem near_P_diff (v : ℂ) : ∀ᶠ x in z.t.near v, DifferentiableAt ℂ (z.P x.1) x.2 :=
  (z.t.near_U_diff v).mono fun x hx => (z.p_diff x.1 _).comp _ hx

theorem near_Q_diff (v : ℂ) : ∀ᶠ x in z.t.near v, DifferentiableAt ℂ (z.Q x.1) x.2 := by
  have ht := (z.t.near_power_arg v).mul_const (z.t.d.g 0)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually z.t.d.hol.eventually_analyticAt] with x h
  have hq : DifferentiableAt ℂ (z.t.q x.1) x.2 := by unfold TipZoom.q; fun_prop
  exact (z.p_diff x.1 _).comp _ (h.differentiableAt.comp x.2
    (f := fun w => exp (tipLambda * z.t.q x.1 w) * z.t.d.g 0)
    ((hq.const_mul tipLambda).cexp.mul_const _))

theorem near_C_diff (v : ℂ) : ∀ᶠ x in z.t.near v, DifferentiableAt ℂ (z.C x.1) x.2 := by
  filter_upwards [z.near_P_diff v, z.t.near_U_diff v, (z.t.near_down v).eventually (z.near_P_diff _),
    z.t.near_power v] with x hp hu hq hw
  have hsub := hq.comp x.2 (differentiableAt_id.sub_const fullTurn)
  exact (hp.sub (hu.neg.cexp.mul hsub)).div hw.1 hw.2

theorem near_H_diff (v : ℂ) : ∀ᶠ x in z.t.near v, DifferentiableAt ℂ (z.H x.1) x.2 := by
  filter_upwards [z.near_P_diff v, z.t.near_power v] with x hp hw
  exact hp.div hw.1 hw.2

theorem hold_Q {v : ℂ} (h : GermBound z.t.l z.P v) : GermBound z.t.l z.Q v := by
  obtain ⟨C, hC⟩ := h.prod_bound
  have hb : Tendsto (fun x => z.t.d.back (z.t.s x.1 x.2)) (z.t.near v) (𝓝 0) := by
    simpa only [z.t.d.back_zero] using z.t.d.back_hol.continuousAt.tendsto.comp (z.t.near_s v)
  have ht : Tendsto (fun x => (x.1, x.2 + z.t.d.back (z.t.s x.1 x.2))) (z.t.near v) (z.t.near v) := by
    simpa only [add_zero] using (tendsto_fst.prodMk (tendsto_snd.add hb))
  apply GermBound.of_prod (z.near_Q_diff v) (C := C)
  filter_upwards [ht.eventually hC, (z.t.near_s v).eventually z.t.d.flat_raw] with x hx he
  change ‖z.P x.1 (x.2 + z.t.d.back (z.t.s x.1 x.2))‖ ≤ C at hx
  rw [Q, he (z.t.q _ _) rfl]
  simpa only [P, TipZoom.U, TipZoom.q, add_assoc] using hx

theorem hold_P {v : ℂ} (h : GermBound z.t.l z.Q v) : GermBound z.t.l z.P v := by
  obtain ⟨C, hC⟩ := h.prod_bound
  have hb : Tendsto (fun x => z.t.d.corr (z.t.s x.1 x.2)) (z.t.near v) (𝓝 0) := by
    simpa only [z.t.d.corr_zero] using z.t.d.corr_hol.continuousAt.tendsto.comp (z.t.near_s v)
  have ht : Tendsto (fun x => (x.1, x.2 + z.t.d.corr (z.t.s x.1 x.2))) (z.t.near v) (z.t.near v) := by
    simpa only [add_zero] using (tendsto_fst.prodMk (tendsto_snd.add hb))
  apply GermBound.of_prod (z.near_P_diff v) (C := C)
  filter_upwards [ht.eventually hC, (z.t.near_s v).eventually
    (z.t.d.unitHol.continuousAt.eventually_ne z.t.d.unit)] with x hx he
  change ‖z.Q x.1 (x.2 + z.t.d.corr (z.t.s x.1 x.2))‖ ≤ C at hx
  rw [P, TipZoom.U, z.t.d.raw_flat he]
  simpa only [Q, TipZoom.q, add_assoc] using hx

theorem lim_P {v : ℂ} (hv : GermBound z.t.l z.Q v) :
    Tendsto (fun i => z.P i v) z.t.filt (𝓝 (z.profile v)) := by
  have hs : Tendsto (fun i => z.t.s i v) z.t.filt (𝓝 0) := prod_lim (z.t.near_s v) tendsto_const_nhds
  have hc : Tendsto (fun i => z.t.d.corr (z.t.s i v)) z.t.filt (𝓝 0) := by
    simpa only [z.t.d.corr_zero] using z.t.d.corr_hol.continuousAt.tendsto.comp hs
  have hxc : Tendsto (fun i => v + z.t.d.corr (z.t.s i v)) z.t.filt (𝓝 v) := by
    simpa only [add_zero] using tendsto_const_nhds.add hc
  apply (hv.tendsto hxc).congr'
  filter_upwards [hs.eventually (z.t.d.unitHol.continuousAt.eventually_ne z.t.d.unit)] with i hi
  dsimp only [P, TipZoom.U, Q]
  rw [z.t.d.raw_flat hi]
  simp only [TipZoom.s, TipZoom.q, add_assoc]

theorem hold_period {v w : ℂ} (h : GermBound z.t.l z.Q v)
    (he : ∀ i, Function.Periodic (z.Q i) w) : GermBound z.t.l z.Q (v + w) := by
  obtain ⟨C, hC⟩ := h.prod_bound
  have ht : Tendsto (fun x => (x.1, x.2 - w)) (z.t.near (v + w)) (z.t.near v) := by
    have hv : Tendsto Prod.snd (z.t.near (v + w)) (𝓝 (v + w)) := tendsto_snd
    simpa only [add_sub_cancel_right] using (tendsto_fst.prodMk (hv.sub_const w))
  apply GermBound.of_prod (z.near_Q_diff _) (C := C)
  filter_upwards [ht.eventually hC] with x hx
  change ‖z.Q x.1 (x.2 - w)‖ ≤ C at hx
  rwa [(he x.1).sub_eq] at hx

structure Control (c : ℝ) : Prop where
  pos : 0 < c
  inner : ∀ v : ℂ, ∀ᶠ x in z.t.near v, x.2.im ∈ Icc 0 Real.pi →
    ‖z.P x.1 x.2‖ ≤ tipEnvM z.m c x.2 ∧
    ‖z.P x.1 (x.2 - fullTurn)‖ ≤ tipEnvM z.m c x.2 ∧
    ‖z.C x.1 x.2‖ ≤ tipEnvM z.m c x.2
  outer : ∀ v : ℂ, ∀ᶠ x in z.t.near v, x.2.im ∈ Icc (-Real.pi) 0 →
    ‖z.H x.1 x.2‖ ≤ tipEnvM z.m c x.2

private theorem zoom_weight {v : ℂ} {i : ℕ} {D : ℝ}
    (hD : 0 < D) (hw : TipWindow z.t.δ (z.t.s i v))
    {b : ℂ} (hb : ‖edgePoly z.t.δ (z.t.W i v)‖ * ‖b‖ ^ z.m ≤ D) :
    ‖z.scale i * b‖ ≤ tipEnvM z.m ((D / tipSep z.t.δ ^ 2) ^ (1 / (z.m : ℝ))) v := by
  have hs := tipSep_pos hw.pos hw.lt
  have he := (mul_le_mul_of_nonneg_right hw.sep_weight (pow_nonneg (norm_nonneg b) z.m)).trans hb
  rw [z.t.norm_s] at he
  unfold tipEnvM
  have hbase : 0 < D / tipSep z.t.δ ^ 2 := div_pos hD (sq_pos_of_pos hs)
  apply le_of_pow_le_pow_left₀ z.m_ne (by positivity)
  rw [norm_mul, mul_pow, z.norm_scale_pow, mul_pow,
    ← Real.rpow_natCast ((D / tipSep z.t.δ ^ 2) ^ (1 / (z.m : ℝ))),
    ← Real.rpow_mul hbase.le, one_div_mul_cancel z.m_pos.ne', Real.rpow_one,
    ← Real.exp_nat_mul, mul_div_cancel₀ _ z.m_pos.ne', Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _), le_div_iff₀ (sq_pos_of_pos hs)]
  convert he using 1
  ring

theorem C_residual {i : ℕ} {v : ℂ} (hw : z.t.W i v ≠ 0)
    (hx : z.t.X (z.t.W i v) = z.t.U i v) (he : z.t.U i (v - fullTurn) = exp (z.t.U i v)) :
    z.C i v = -(z.scale i * edgeResidual z.t.X (z.t.n i) (z.B0 i) (z.t.W i v)) := by
  rw [C, P, P, TipZoom.A, he, p, p, edgeResidual_eq hw, residual, hx, TipZoom.power]
  ring

theorem H_exterior {i : ℕ} {v : ℂ} (hy : z.t.Y (z.t.W i v) = z.t.U i v) :
    z.H i v = z.scale i * edgeExterior z.t.Y (z.t.n i) (z.B0 i) (z.t.W i v) := by
  rw [H, P, p, TipZoom.power, edgeExterior, hy, div_mul_eq_div_div, mul_div_assoc]

theorem outside_weight_pow (i : ℕ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖edgePoly z.t.δ w‖ * ‖edgeExterior z.t.Y (z.t.n i) (z.B0 i) w‖ ^ z.m ≤ ‖w‖ ^ 2 := by
  refine edge_exterior_bound_pow z.t.edge.charts.outside (fun v hv => ?_) hw
  by_cases hv1 : v = weldingUnit z.t.δ
  · simp [hv1, edgePoly]
  by_cases hv2 : v = conj (weldingUnit z.t.δ)
  · simp [hv2, edgePoly]
  have hnorm (u : ℂ) : ‖juliaEval (z.t.n i) u / ((z.B0 i : ℂ) * v ^ z.t.n i)‖ =
      ‖juliaEval (z.t.n i) u / (z.B0 i : ℂ)‖ := by
    rw [norm_div, norm_mul, norm_pow, hv, one_pow, mul_one, norm_div]
  rw [edgeExterior, hnorm]
  rcases (z.t.edge.contact v hv hv1 hv2).2 with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm.self_of_nhds hv.ge]; exact (z.hwm i v hv.le).1
  · rw [hm.self_of_nhds hv.ge]; exact (z.hwm i v hv.le).2

theorem control : ∃ c : ℝ, z.Control c := by
  obtain ⟨D, hD, hd⟩ := edge_residual_bound_pow (δ := z.t.δ)
    z.t.edge.charts.inside z.t.edge.charts.zero z.m
  let M := max 4 D
  have h4 : 4 ≤ M := le_max_left _ _
  have h1 : 1 ≤ M := by linarith
  have hM : 0 < M := by linarith
  have hs := tipSep_pos z.t.edge.charts.lift.pos z.t.edge.charts.lift.lt
  refine ⟨(M / tipSep z.t.δ ^ 2) ^ (1 / (z.m : ℝ)), ⟨by positivity, ?_, ?_⟩⟩
  · intro v
    filter_upwards [z.t.near_chart v] with x hx
    intro h
    obtain ⟨hw, hz, he⟩ := hx
    have hi := hw.inside (by rw [z.t.q_im]; exact h)
    have hx' : z.t.X (z.t.W x.1 x.2) = z.t.U x.1 x.2 :=
      (hw.x_chart z.t.edge.charts (by rw [z.t.q_im]; exact h)).trans
        (hz ⟨by linarith [h.1, Real.pi_pos], h.2⟩)
    have hh := z.hwm x.1 (z.t.W x.1 x.2) hi
    rw [hx'] at hh
    rw [z.C_residual hw.ne hx' he, norm_neg, P, P, he]
    exact ⟨z.zoom_weight hM hw (hh.1.trans h1), z.zoom_weight hM hw (hh.2.trans h1),
      z.zoom_weight hM hw ((hd (z.t.n x.1) (z.B0 x.1) (z.hwm x.1) _ hi).trans (le_max_right _ _))⟩
  · intro v
    filter_upwards [z.t.near_chart v] with x hx
    intro h
    obtain ⟨hw, hz, _⟩ := hx
    have hi := hw.outside (by rw [z.t.q_im]; exact h)
    have hy : z.t.Y (z.t.W x.1 x.2) = z.t.U x.1 x.2 :=
      (hw.y_chart z.t.edge.charts (by rw [z.t.q_im]; exact h)).trans
        (hz ⟨h.1, by linarith [h.2, Real.pi_pos]⟩)
    rw [z.H_exterior hy]
    apply z.zoom_weight hM hw
    exact (z.outside_weight_pow x.1 hi).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hw.bound 2).trans (by norm_num; exact h4))

theorem pair {i : ℕ} {v : ℂ} (hs : ‖z.t.s i v‖ < 1) :
    (z.P i v - z.t.A i v * z.P i (v - fullTurn)) * conj (z.P i (conj v)) =
      z.C i v * conj (z.H i (conj v)) := by
  have he : z.t.power i v * conj (z.t.power i (conj v)) = 1 := by
    rw [TipZoom.power, TipZoom.power, TipZoom.W, TipZoom.W, z.t.s_conj, map_pow, ← mul_pow,
      weldingMobius_reflect _ hs, one_pow]
  rw [C, H, map_div₀, div_mul_div_comm, he, div_one]

theorem Control.jump_bound {z : TipZoomPow} {c : ℝ} (h : z.Control c)
    {v : ℂ} (hv : v.im ∈ Icc 0 Real.pi) :
    ∀ᶠ i in z.t.filt,
      ‖z.P i v - z.t.A i v * z.P i (v - fullTurn)‖ * ‖z.P i (conj v)‖ ≤ (tipEnvM z.m c v) ^ 2 := by
  filter_upwards [prod_at_point (h.inner v), prod_at_point (h.outer (conj v)),
    prod_at_point (z.t.near_chart v)] with i hi ho hc
  have hvc : (conj v).im ∈ Icc (-Real.pi) 0 := by
    rw [conj_im]; exact ⟨neg_le_neg hv.2, neg_nonpos.mpr hv.1⟩
  have hh : ‖z.H i (conj v)‖ ≤ tipEnvM z.m c v := by rw [← tipEnvM_conj z.m c v]; exact ho hvc
  have hu : ‖z.C i v‖ ≤ tipEnvM z.m c v := (hi hv).2.2
  have he := congrArg norm (z.pair (i := i) (v := v) hc.1.small)
  rw [norm_mul, norm_conj, norm_mul, norm_conj] at he
  rw [he, sq]
  exact mul_le_mul hu hh (norm_nonneg _) ((norm_nonneg _).trans hu)

def physical (i : ℕ) (w : ℂ) : ℂ := z.p i (z.t.d.ψ (exp (tipLambda * z.t.a i) * z.t.d.g 0 * w))

theorem Q_eq_physical (i : ℕ) (v : ℂ) : z.Q i v = z.physical i (exp (tipLambda * v)) := by
  rw [Q, physical, TipForm.flat, TipZoom.q, mul_add, exp_add, mul_right_comm]

theorem physical_hol (r : ℝ) : ∀ᶠ i in z.t.filt, DiffContOnCl ℂ (z.physical i) (ball 0 r) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp z.t.d.hol.eventually_analyticAt
  have ha : Tendsto (fun i => exp (tipLambda * (z.t.a i : ℂ))) z.t.filt (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact Real.tendsto_exp_atBot.comp (z.t.left.const_mul_atBot (by linarith [tipLambda_re.1]))
  have ht := ((ha.mul_const (z.t.d.g 0)).norm.mul_const r)
  rw [zero_mul, norm_zero, zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  have h : DifferentiableOn ℂ (z.physical i) (closedBall 0 r) := by
    intro w hw
    let a := exp (tipLambda * z.t.a i) * z.t.d.g 0
    have ha' : a * w ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, norm_mul]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) (norm_nonneg _)).trans_lt hi
    have hh : AnalyticAt ℂ z.t.d.ψ (a * w) := hsub ha'
    have hc : DifferentiableAt ℂ (fun u : ℂ => a * u) w := by fun_prop
    exact ((z.p_diff i _).comp w (hh.differentiableAt.comp w hc)).differentiableWithinAt
  exact h.diffContOnCl_ball (Subset.refl _)

theorem profile_left (hg : ∀ v : ℂ, GermBound z.t.l z.Q v) :
    ∃ B : ℝ, ∀ v : ℂ, v.re ≤ 0 → v.im ∈ Icc (-2 * Real.pi) Real.pi → ‖z.profile v‖ ≤ B := by
  let r := Real.exp (|tipLambda.im| * (2 * Real.pi))
  have hr : 0 < r := Real.exp_pos _
  let logArc (y : ℝ) := ((Real.log r : ℂ) + (y : ℂ) * I) / tipLambda
  have hk : IsCompact (logArc '' Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.image (by unfold logArc; fun_prop)
  obtain ⟨B, hB⟩ := germBound_compact hk (fun v _ => hg v)
  have hphys : ∀ᶠ i in z.t.filt, ∀ w : ℂ, ‖w‖ ≤ r → ‖z.physical i w‖ ≤ B := by
    filter_upwards [z.physical_hol r, hB] with i ha hb w hw
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ha
    · intro u hu
      rw [frontier_ball _ hr.ne', mem_sphere_zero_iff_norm] at hu
      have hu0 : u ≠ 0 := norm_pos_iff.mp (hu.symm ▸ hr)
      have he : exp (tipLambda * logArc (arg u)) = u := by
        dsimp only [logArc]; rw [mul_div_cancel₀ _ tipLambda_ne, ← hu]; exact exp_log hu0
      have hn := hb _ (mem_image_of_mem logArc ⟨(neg_pi_lt_arg u).le, arg_le_pi u⟩)
      rwa [z.Q_eq_physical, he] at hn
    · rw [closure_ball _ hr.ne']; exact mem_closedBall_zero_iff.mpr hw
  refine ⟨B, fun v hv hy => ?_⟩
  apply le_of_tendsto (hg v).tendsto_const.norm
  filter_upwards [hphys] with i hi
  rw [z.Q_eq_physical]
  apply hi
  rw [norm_exp, Real.exp_le_exp, mul_re]
  have h1 : tipLambda.re * v.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [tipLambda_re.1]) hv
  have h2 : |v.im| ≤ 2 * Real.pi := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2, Real.pi_pos]⟩
  have h3 := neg_le_abs (tipLambda.im * v.im)
  rw [abs_mul] at h3
  linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg tipLambda.im)]

theorem normal_vanish (hg : ∀ v : ℂ, GermBound z.t.l z.Q v) (v : ℂ) :
    Tendsto (fun i => z.P i v) z.t.filt (𝓝 0) := by
  obtain ⟨c, h⟩ := z.control
  have hz : z.profile v = 0 := by
    apply flatProfile_zero_of_gamma (γ₀ := 1 / (z.m : ℝ)) (one_div_pos.mpr z.m_pos) h.pos
      (fun w => (hg w).analyticAt.differentiableAt) z.profile_periodic (z.profile_left hg) (z := v)
    · intro w hy
      have heq : Real.exp (-(1 / (z.m : ℝ)) * w.re) = Real.exp (-w.re / (z.m : ℝ)) := by
        congr 1; ring
      rw [heq]
      constructor
      · apply le_of_tendsto (z.lim_P (hg w)).norm
        exact (prod_at_point (h.inner w)).mono fun _ hi => (hi hy).1
      · apply le_of_tendsto (z.lim_P (hg (w - fullTurn))).norm
        exact (prod_at_point (h.inner w)).mono fun _ hi => (hi hy).2.1
    · intro w hy
      have heq : Real.exp (-(1 / (z.m : ℝ)) * w.re) = Real.exp (-w.re / (z.m : ℝ)) := by
        congr 1; ring
      rw [heq]
      have hj := (z.lim_P (hg w)).sub ((z.t.lim_A w).mul (z.lim_P (hg (w - fullTurn))))
      exact le_of_tendsto (hj.norm.mul (z.lim_P (hg (conj w))).norm) (h.jump_bound hy)
  rw [← hz]
  exact z.lim_P (hg v)

theorem H_mul {i : ℕ} {v : ℂ} (hw : z.t.power i v ≠ 0) : z.H i v * z.t.power i v = z.P i v :=
  div_mul_cancel₀ _ hw

theorem C_mul {i : ℕ} {v : ℂ} (hw : z.t.power i v ≠ 0) :
    z.C i v * z.t.power i v = z.P i v - z.t.A i v * z.P i (v - fullTurn) := div_mul_cancel₀ _ hw

theorem H_shift (i : ℕ) (v : ℂ) : z.C i v = z.H i v - z.t.A i v * z.H i (v - fullTurn) := by
  rw [C, H, H, z.t.power_sub, sub_div, mul_div_assoc]

theorem layer_vanish {M : ℝ} (hm : ∀ᶠ i in z.t.filt, z.t.size i ≤ M) (v : ℂ) :
    Tendsto (fun i => z.P i v) z.t.filt (𝓝 0) := by
  have hband : ∀ {w : ℂ}, w.im ∈ Ioo (-2 * Real.pi) Real.pi → GermBound z.t.l z.Q w := by
    intro w hw
    obtain ⟨c, h⟩ := z.control
    let f := fun u : ℂ => Real.exp (9 / (2 * Real.sin z.t.δ) * M * Real.exp u.re)
    apply z.hold_Q
    apply GermBound.of_majorant (z.near_P_diff w)
      (b := fun u => tipEnvM z.m c u * max 1 (f u))
      (Continuous.continuousAt (by unfold tipEnvM f; fun_prop))
    filter_upwards [z.t.near_band hw, h.inner w, h.outer w, (z.t.near_up w).eventually
      (h.inner (w + fullTurn)), z.t.power_bound hm w, z.t.near_power w] with x hy hi ho hj hb hp
    have he : 0 ≤ tipEnvM z.m c x.2 := mul_nonneg h.pos.le (Real.exp_pos _).le
    have hs := le_mul_of_one_le_right he (le_max_left (1 : ℝ) (f x.2))
    rcases le_total 0 x.2.im with hp' | hp'
    · exact (hi ⟨hp', hy.2.le⟩).1.trans hs
    rcases le_total (-Real.pi) x.2.im with hp'' | hp''
    · rw [← z.H_mul hp.2, norm_mul]
      exact mul_le_mul (ho ⟨hp'', hp'⟩) (hb.trans (le_max_right _ _)) (norm_nonneg _) he
    have hi' : (x.2 + fullTurn).im ∈ Icc 0 Real.pi := by
      rw [add_im, fullTurn_im]; constructor <;> linarith [hy.1]
    have hq : ‖z.P x.1 (x.2 + fullTurn - fullTurn)‖ ≤ tipEnvM z.m c (x.2 + fullTurn) := (hj hi').2.1
    rw [add_sub_cancel_right, tipEnvM_add] at hq
    exact hq.trans hs
  have hnorm : ∀ w : ℂ, GermBound z.t.l z.Q w := by
    intro w
    have ht : 0 < tipPeriod.im := by linarith [tipPeriod_width.1, Real.pi_pos]
    let a := (-Real.pi - tipPeriod.im) / 2
    obtain ⟨j, hj, _⟩ := existsUnique_add_zsmul_mem_Ico ht w.im a
    have hji : (w + j • tipPeriod).im ∈ Ioo (-2 * Real.pi) Real.pi := by
      rw [add_im, Complex.smul_im]
      have := tipPeriod_width.2
      have h1 := hj.1; have h2 := hj.2; dsimp only [a] at h1 h2
      constructor <;> linarith
    simpa using z.hold_period (hband hji) (fun i => ((z.Q_periodic i).zsmul j).neg)
  exact z.normal_vanish hnorm v

theorem H_germ {v : ℂ} (hv : v.im ∈ Ioo (-Real.pi) 0) : GermBound z.t.l z.H v := by
  obtain ⟨c, h⟩ := z.control
  apply GermBound.of_majorant (z.near_H_diff v) (continuous_tipEnvM z.m c).continuousAt
  filter_upwards [z.t.near_band hv, h.outer v] with x hp hh
  exact hh (Ioo_subset_Icc_self hp)

theorem C_germ {v : ℂ} (hv : v.im ∈ Ioo 0 Real.pi) : GermBound z.t.l z.C v := by
  obtain ⟨c, h⟩ := z.control
  apply GermBound.of_majorant (z.near_C_diff v) (continuous_tipEnvM z.m c).continuousAt
  filter_upwards [z.t.near_band hv, h.inner v] with x hp hh
  exact (hh (Ioo_subset_Icc_self hp)).2.2

theorem Q_upper {v : ℂ} (hv : v.im ∈ Ioo 0 Real.pi) : GermBound z.t.l z.Q v := by
  obtain ⟨c, h⟩ := z.control
  apply z.hold_Q
  apply GermBound.of_majorant (z.near_P_diff v) (continuous_tipEnvM z.m c).continuousAt
  filter_upwards [z.t.near_band hv, h.inner v] with x hp hh
  exact (hh (Ioo_subset_Icc_self hp)).1

theorem Q_lower {v : ℂ} (hv : v.im ∈ Ioo (-2 * Real.pi) (-Real.pi)) : GermBound z.t.l z.Q v := by
  obtain ⟨c, h⟩ := z.control
  have h' : (v + fullTurn).im ∈ Ioo 0 Real.pi := by
    rw [add_im, fullTurn_im]; constructor <;> linarith [hv.1, hv.2]
  apply z.hold_Q
  apply GermBound.of_majorant (z.near_P_diff v) (continuous_tipEnvM z.m c).continuousAt
  filter_upwards [(z.t.near_up v).eventually (z.t.near_band h'),
    (z.t.near_up v).eventually (h.inner _)] with x hp hh
  have hb : ‖z.P x.1 (x.2 + fullTurn - fullTurn)‖ ≤ tipEnvM z.m c (x.2 + fullTurn) :=
    (hh (Ioo_subset_Icc_self hp)).2.1
  rwa [add_sub_cancel_right, tipEnvM_add] at hb

theorem Q_cover {v : ℂ} (hv : v ∈ horizontalStrip 0 (tipPeriod.im - Real.pi)) :
    GermBound z.t.l z.Q v := by
  rcases lt_or_ge v.im Real.pi with h | h
  · exact z.Q_upper ⟨hv.1, h⟩
  have h' : (v - tipPeriod).im ∈ Ioo (-2 * Real.pi) (-Real.pi) := by
    rw [sub_im]; constructor <;> linarith [hv.2, tipPeriod_width.2]
  simpa only [sub_add_cancel] using z.hold_period (z.Q_lower h') z.Q_periodic

theorem gamma_mem : (1 / (z.m : ℝ)) ∈ Ioc (0 : ℝ) (1 / 2) := by
  refine ⟨one_div_pos.mpr z.m_pos, ?_⟩
  have h2 : (2 : ℝ) ≤ (z.m : ℝ) := by exact_mod_cast z.hm
  exact one_div_le_one_div_of_le (by norm_num) h2

theorem profile_zero (ht : Tendsto z.t.size z.t.filt atTop) :
    EqOn z.profile 0 (horizontalStrip 0 (tipPeriod.im - Real.pi)) := by
  obtain ⟨c, hc⟩ := z.control
  have htwist := difference_period_twist_gamma z.gamma_mem
  apply twisted_strip_vanish_gamma (γ₀ := 1 / (z.m : ℝ))
    (D := tipPeriod - fullTurn) (m := upperFixedPoint)
    (C := c * Real.exp (tipPeriod.re / (z.m : ℝ))) htwist.1 _ upperFixedPoint_spec.ne_zero'
    (fun _ hv => (z.Q_cover hv).analyticAt) _ _ htwist.2
  · rw [sub_im, fullTurn_im]; linarith [Real.pi_pos]
  · intro v hv hw
    have hhi := hw.2; rw [add_im, sub_im, fullTurn_im] at hhi
    have hv' : v.im ∈ Ioo 0 Real.pi := ⟨hv.1, by linarith⟩
    have h1 := (z.C_germ hv').tendsto_const.mul (z.t.power_zero ht hv')
    rw [mul_zero] at h1
    have hv'' : (v - fullTurn).im ∈ Ioo (-2 * Real.pi) (-Real.pi) := by
      rw [sub_im, fullTurn_im]; constructor <;> linarith [hv'.1, hv'.2]
    have h2 := (z.lim_P (z.Q_upper hv')).sub ((z.t.lim_A v).mul (z.lim_P (z.Q_lower hv'')))
    have he := tendsto_nhds_unique h2 (h1.congr' ((prod_at_point (z.t.near_power v)).mono
      fun _ hp => z.C_mul hp.2))
    change z.profile (v + (tipPeriod - fullTurn)) = upperFixedPoint * z.profile v
    rw [show v + (tipPeriod - fullTurn) = v - fullTurn + tipPeriod by ring, z.profile_periodic,
      sub_eq_zero.mp he, mul_inv_cancel_left₀ upperFixedPoint_spec.ne_zero']
  · intro v hv
    have hexp : Real.exp (-(1 / (z.m : ℝ)) * v.re) = Real.exp (-v.re / (z.m : ℝ)) := by
      congr 1; ring
    rw [hexp]
    change ‖z.profile v‖ ≤ _
    rcases lt_or_ge v.im Real.pi with h | h
    · have hh : ‖z.profile v‖ ≤ tipEnvM z.m c v := by
        apply le_of_tendsto (z.lim_P (z.Q_cover hv)).norm
        exact (prod_at_point (hc.inner v)).mono fun _ hi => (hi ⟨hv.1.le, h.le⟩).1
      apply hh.trans
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.pos.le
        (Real.one_le_exp_iff.mpr (div_nonneg (by linarith [tipPeriod_bounds.1.1]) z.m_pos.le)))
        (Real.exp_pos _).le
    have h' : (v - tipPeriod).im ∈ Ioo (-2 * Real.pi) (-Real.pi) := by
      rw [sub_im]; constructor <;> linarith [hv.2, tipPeriod_width.2]
    have h'' : (v - tipPeriod + fullTurn).im ∈ Icc 0 Real.pi := by
      rw [add_im, fullTurn_im]; constructor <;> linarith [h'.1, h'.2]
    have he : z.profile (v - tipPeriod) = z.profile v := by
      simpa only [sub_add_cancel] using (z.profile_periodic (v - tipPeriod)).symm
    rw [← he]
    apply le_of_tendsto (z.lim_P (z.Q_lower h')).norm
    filter_upwards [prod_at_point (hc.inner (v - tipPeriod + fullTurn))] with i hi
    have hh : ‖z.P i (v - tipPeriod + fullTurn - fullTurn)‖ ≤
        tipEnvM z.m c (v - tipPeriod + fullTurn) := (hi h'').2.1
    rw [add_sub_cancel_right, tipEnvM_add, tipEnvM, sub_re] at hh
    rw [mul_assoc, ← Real.exp_add,
      show tipPeriod.re / (z.m : ℝ) + -v.re / (z.m : ℝ) = -(v.re - tipPeriod.re) / (z.m : ℝ) by ring]
    exact hh

theorem upper_zero (ht : Tendsto z.t.size z.t.filt atTop)
    {v : ℂ} (hv : v ∈ horizontalStrip 0 (tipPeriod.im - Real.pi)) :
    Tendsto (fun i => z.P i v) z.t.filt (𝓝 0) := by
  have he : z.profile v = 0 := z.profile_zero ht hv
  rw [← he]; exact z.lim_P (z.Q_cover hv)

theorem companion_germ {v : ℂ} (hv : v.im ∈ Ioo (-1) 1) :
    GermBound z.t.l z.P (v - fullTurn) ∧ z.profile (v - fullTurn) = z.profile (v - fullTurn + tipPeriod) := by
  have hh : v - fullTurn + tipPeriod ∈ horizontalStrip 0 (tipPeriod.im - Real.pi) := by
    simp only [horizontalStrip, mem_setOf_eq, add_im, sub_im, fullTurn_im]
    constructor <;> linarith [hv.1, hv.2, tipPeriod_gap, Real.pi_gt_three]
  have hb := z.hold_period (z.Q_cover hh) (fun i => (z.Q_periodic i).neg)
  rw [← sub_eq_add_neg, add_sub_cancel_right] at hb
  exact ⟨z.hold_P hb, (z.profile_periodic _).symm⟩

theorem companion_zero (ht : Tendsto z.t.size z.t.filt atTop)
    {v : ℂ} (hv : v.im ∈ Ioo (-1) 1) :
    Tendsto (fun i => z.P i (v - fullTurn)) z.t.filt (𝓝 0) := by
  have hh : v - fullTurn + tipPeriod ∈ horizontalStrip 0 (tipPeriod.im - Real.pi) := by
    simp only [horizontalStrip, mem_setOf_eq, add_im, sub_im, fullTurn_im]
    constructor <;> linarith [hv.1, hv.2, tipPeriod_gap, Real.pi_gt_three]
  have hg := z.companion_germ hv
  have h := z.lim_P (z.hold_Q hg.1)
  rw [hg.2, z.profile_zero ht hh] at h
  exact h

private theorem A_bound (v : ℂ) : ∀ᶠ x in z.t.near v, ‖z.t.A x.1 x.2‖ ≤ 1 := by
  apply (z.t.near_A v).norm.eventually_le_const
  rw [norm_inv]; exact inv_lt_one_of_one_lt₀ upperFixedPoint_spec.one_lt

theorem C_wide {v : ℂ} (hy : v.im ∈ Ioo (-1) (Real.pi + 1)) : GermBound z.t.l z.C v := by
  obtain ⟨c, h⟩ := z.control
  rcases lt_or_ge 0 v.im with hp | hp
  · have hc : v ∈ horizontalStrip 0 (tipPeriod.im - Real.pi) := ⟨hp, by linarith [hy.2, tipPeriod_gap]⟩
    obtain ⟨B, hB⟩ := (z.hold_P (z.Q_cover hc)).prod_bound
    apply GermBound.of_majorant (z.near_C_diff v)
      (b := fun w => |B| + tipEnvM z.m c w) (continuous_const.add (continuous_tipEnvM z.m c)).continuousAt
    filter_upwards [z.t.near_band ⟨hp, hy.2⟩, z.A_bound v, hB, h.inner v,
      (z.t.near_down v).eventually (h.outer _), (z.t.near_down v).eventually (z.t.near_chart _)]
      with x hx ha hq hi ho hw
    rcases le_or_gt x.2.im Real.pi with he | he
    · exact (hi ⟨hx.1.le, he⟩).2.2.trans (le_add_of_nonneg_left (abs_nonneg _))
    have hx' : (x.2 - fullTurn).im ∈ Icc (-Real.pi) 0 := by
      rw [sub_im, fullTurn_im]; constructor <;> linarith [hx.2, Real.pi_gt_three]
    have hn : 1 ≤ ‖z.t.power x.1 x.2‖ := by
      rw [← z.t.power_sub, TipZoom.power, norm_pow]
      exact one_le_pow₀ (hw.1.outside (by rw [z.t.q_im]; exact hx'))
    rw [z.H_shift]
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · rw [H, norm_div]; exact (div_le_self (norm_nonneg _) hn).trans (hq.trans (le_abs_self _))
    · rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) ha).trans
      rw [← tipEnvM_sub z.m c x.2]; exact ho hx'
  · have hy' : v.im ∈ Ioo (-1) 1 := ⟨hy.1, by linarith⟩
    obtain ⟨B, hB⟩ := (z.companion_germ hy').1.prod_bound
    apply GermBound.of_majorant (z.near_C_diff v)
      (b := fun w => tipEnvM z.m c w + |B|) ((continuous_tipEnvM z.m c).add continuous_const).continuousAt
    have hb : v.im ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hy'.1, Real.pi_gt_three], by linarith [hy'.2, Real.pi_gt_three]⟩
    filter_upwards [z.t.near_band hb, z.A_bound v, (z.t.near_down v).eventually hB,
      h.inner v, h.outer v, z.t.near_chart v] with x hx ha hq hi ho hw
    rcases le_total 0 x.2.im with he | he
    · exact (hi ⟨he, hx.2.le⟩).2.2.trans (le_add_of_nonneg_right (abs_nonneg _))
    have hx' : (z.t.q x.1 x.2).im ∈ Icc (-Real.pi) 0 := by rw [z.t.q_im]; exact ⟨hx.1.le, he⟩
    have hn : 1 ≤ ‖z.t.power x.1 x.2‖ := by
      rw [TipZoom.power, norm_pow]; exact one_le_pow₀ (hw.1.outside hx')
    rw [z.H_shift]
    apply (norm_sub_le _ _).trans
    apply add_le_add (ho ⟨hx.1.le, he⟩)
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) ha).trans
    rw [H, z.t.power_sub, norm_div]
    exact (div_le_self (norm_nonneg _) hn).trans (hq.trans (le_abs_self _))

theorem wide_vanish (ht : Tendsto z.t.size z.t.filt atTop)
    {v : ℂ} (hv : v.im ∈ Icc 0 Real.pi) :
    Tendsto (fun i => z.P i v) z.t.filt (𝓝 0) ∧
    Tendsto (fun i => z.P i (v - fullTurn)) z.t.filt (𝓝 0) := by
  have hfirst {w : ℂ} (hy : w.im ∈ Ioo (-1) 0) : germLim z.t.l z.C w = germLim z.t.l z.H w := by
    have hv' : w.im ∈ Ioo (-Real.pi) 0 := ⟨by linarith [hy.1, Real.pi_gt_three], hy.2⟩
    have hz' : w.im ∈ Ioo (-1) 1 := ⟨hy.1, by linarith [hy.2]⟩
    have h1 := (z.companion_zero ht hz').mul (z.t.inv_power_zero ht hv')
    have h2 := (z.H_germ hv').tendsto_const.sub ((z.t.lim_A w).mul h1)
    rw [mul_zero, mul_zero, sub_zero] at h2
    apply tendsto_nhds_unique (z.C_wide ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩).tendsto_const
    exact h2.congr' (Eventually.of_forall fun i => by simp only [z.H_shift, H, z.t.power_sub, div_eq_mul_inv])
  have hsecond {w : ℂ} (hy : w.im ∈ Ioo Real.pi (Real.pi + 1)) :
      germLim z.t.l z.C w = -upperFixedPoint⁻¹ * germLim z.t.l z.H (w - fullTurn) := by
    have hv' : (w - fullTurn).im ∈ Ioo (-Real.pi) 0 := by
      rw [sub_im, fullTurn_im]; constructor <;> linarith [hy.1, hy.2, Real.pi_gt_three]
    have hz' : w ∈ horizontalStrip 0 (tipPeriod.im - Real.pi) :=
      ⟨Real.pi_pos.trans hy.1, by linarith [hy.2, tipPeriod_gap]⟩
    have h1 := (z.upper_zero ht hz').mul (z.t.inv_power_zero ht hv')
    have h2 := h1.sub ((z.t.lim_A w).mul (z.H_germ hv').tendsto_const)
    rw [mul_zero, zero_sub, ← neg_mul] at h2
    apply tendsto_nhds_unique (z.C_wide ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩).tendsto_const
    exact h2.congr' (Eventually.of_forall fun i => by simp only [z.H_shift, H, z.t.power_sub, div_eq_mul_inv])
  let sewn (w : ℂ) := if w.im < 0 then germLim z.t.l z.H w else germLim z.t.l z.C w
  have hsewn_top {w : ℂ} (hy : -1 < w.im) : sewn w = germLim z.t.l z.C w := by
    dsimp only [sewn]; split
    · next h => exact (hfirst ⟨hy, h⟩).symm
    · rfl
  have hsewn_ana : AnalyticOnNhd ℂ sewn (horizontalStrip (-Real.pi) (Real.pi + 1)) := by
    intro w hw
    rcases lt_or_ge w.im 0 with h | h
    · apply (z.H_germ ⟨hw.1, h⟩).analyticAt.congr
      filter_upwards [continuous_im.continuousAt.tendsto.eventually (gt_mem_nhds h)] with u hu
      exact (if_pos hu).symm
    have h' : -1 < w.im := by linarith
    apply (z.C_wide ⟨h', hw.2⟩).analyticAt.congr
    filter_upwards [continuous_im.continuousAt.tendsto.eventually (lt_mem_nhds h')] with u hu
    exact (hsewn_top hu).symm
  obtain ⟨c, hc⟩ := z.control
  have hnormH {w : ℂ} (hw : w.im ∈ Ioo (-Real.pi) 0) : ‖germLim z.t.l z.H w‖ ≤ tipEnvM z.m c w := by
    apply le_of_tendsto (z.H_germ hw).tendsto_const.norm
    exact (prod_at_point (hc.outer w)).mono fun _ hi => hi (Ioo_subset_Icc_self hw)
  have hsewn_zero : EqOn sewn 0 (horizontalStrip (-Real.pi) (Real.pi + 1)) := by
    have htw := full_turn_twist_gamma z.gamma_mem
    apply twisted_strip_vanish_gamma (γ₀ := 1 / (z.m : ℝ)) (C := c) htw.1
      (by rw [fullTurn_im]; linarith) (neg_ne_zero.mpr (inv_ne_zero upperFixedPoint_spec.ne_zero'))
      hsewn_ana _ _ htw.2
    · intro w hw hw'
      have hp := hw'.2; rw [add_im, fullTurn_im] at hp
      have hl : w.im < 0 := by linarith [Real.pi_gt_three]
      have hu : Real.pi < (w + fullTurn).im := by rw [add_im, fullTurn_im]; linarith [hw.1]
      rw [hsewn_top (by linarith [Real.pi_pos] : -1 < (w + fullTurn).im),
        hsecond ⟨hu, hw'.2⟩, add_sub_cancel_right]
      dsimp only [sewn]; rw [if_pos hl]
    · intro w hw
      have hexp : Real.exp (-(1 / (z.m : ℝ)) * w.re) = Real.exp (-w.re / (z.m : ℝ)) := by congr 1; ring
      rw [hexp]
      rcases lt_or_ge w.im 0 with hl | hl
      · dsimp only [sewn]; rw [if_pos hl]; exact hnormH ⟨hw.1, hl⟩
      dsimp only [sewn]; rw [if_neg hl.not_gt]
      rcases le_or_gt w.im Real.pi with hu | hu
      · apply le_of_tendsto (z.C_wide ⟨by linarith, hw.2⟩).tendsto_const.norm
        exact (prod_at_point (hc.inner w)).mono fun _ hi => (hi ⟨hl, hu⟩).2.2
      rw [hsecond ⟨hu, hw.2⟩, norm_mul, norm_neg, norm_inv]
      apply (mul_le_of_le_one_left (norm_nonneg _)
        (inv_lt_one_of_one_lt₀ upperFixedPoint_spec.one_lt).le).trans
      change _ ≤ tipEnvM z.m c w
      rw [← tipEnvM_sub z.m c w]
      apply hnormH
      rw [sub_im, fullTurn_im]; constructor <;> linarith [hw.2, Real.pi_gt_three]
  have hC0 : Tendsto (fun i => z.C i v) z.t.filt (𝓝 0) := by
    have hl : -1 < v.im := by linarith [hv.1]
    have hu : v.im < Real.pi + 1 := by linarith [hv.2]
    have hh := (z.C_wide ⟨hl, hu⟩).tendsto_const
    rw [← hsewn_top hl, hsewn_zero (show v ∈ horizontalStrip (-Real.pi) (Real.pi + 1) from
      ⟨by linarith [hv.1, Real.pi_pos], hu⟩)] at hh
    exact hh
  have hj : Tendsto (fun i => z.P i v - z.t.A i v * z.P i (v - fullTurn)) z.t.filt (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu := hC0.norm; rw [norm_zero] at hu
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
    filter_upwards [prod_at_point (z.t.near_chart v), prod_at_point (z.t.near_power v)] with i hi hw
    change ‖z.P i v - z.t.A i v * z.P i (v - fullTurn)‖ ≤ ‖z.C i v‖
    rw [← z.C_mul hw.2, norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [TipZoom.power, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hi.1.inside (by rw [z.t.q_im]; exact hv))
  rcases hv.1.eq_or_lt with he | hp
  · have hq := z.companion_zero ht (v := v) ⟨by linarith, by linarith⟩
    have hh := hj.add ((z.t.lim_A v).mul hq)
    simp only [sub_add_cancel, mul_zero, add_zero] at hh
    exact ⟨hh, hq⟩
  · have hq := z.upper_zero ht (v := v) ⟨hp, by linarith [hv.2, tipPeriod_gap]⟩
    have hh := (hq.sub hj).div (z.t.lim_A v) (inv_ne_zero upperFixedPoint_spec.ne_zero')
    rw [sub_zero, zero_div] at hh
    refine ⟨hq, hh.congr' (Eventually.of_forall fun i => ?_)⟩
    dsimp only [Pi.div_apply]
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ (show z.t.A i v ≠ 0 from exp_ne_zero _)]

theorem vanish {v : ℂ} (hv : v.im ∈ Icc 0 Real.pi) :
    Tendsto (fun i => z.P i v) z.t.filt (𝓝 0) ∧
    Tendsto (fun i => z.P i (v - fullTurn)) z.t.filt (𝓝 0) := by
  by_cases h : ∃ M : ℝ, ∀ᶠ i in z.t.filt, z.t.size i ≤ M
  · obtain ⟨M, hM⟩ := h
    exact ⟨z.layer_vanish hM _, z.layer_vanish hM _⟩
  · apply z.wide_vanish _ hv
    apply Filter.tendsto_atTop.mpr
    intro M
    exact (Ultrafilter.eventually_or.mp (Eventually.of_forall fun i =>
      le_total (z.t.size i) M)).resolve_left fun he => h ⟨M, he⟩

end TipZoomPow

private theorem real_axis_scale' {s : ℂ} (hs : s.im = 0) (hn : s ≠ 0) :
    exp ((Real.log ‖s‖ : ℂ) + 0) = s ∨ exp ((Real.log ‖s‖ : ℂ) + (Real.pi : ℂ) * I) = s := by
  have hs' : (s.re : ℂ) = s := Complex.ext (ofReal_re _) (by rw [ofReal_im, hs])
  rw [add_zero, exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log (norm_pos_iff.mpr hn)]
  have hn' : ‖s‖ = |s.re| := calc
    ‖s‖ = ‖(s.re : ℂ)‖ := by rw [hs']
    _ = |s.re| := by rw [norm_real, Real.norm_eq_abs]
  rcases le_total 0 s.re with h | h
  · exact Or.inl (by rw [hn', abs_of_nonneg h, hs'])
  · exact Or.inr (by rw [hn', abs_of_nonpos h, ofReal_neg, hs']; ring)

private theorem juliaEval_conj' (n : ℕ) (z : ℂ) : juliaEval n (conj z) = conj (juliaEval n z) := by
  rw [juliaEval, juliaEval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1), map_sum]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨q, hq⟩ := juliaPoly_rational n k
  simp only [hq, map_mul, map_pow, map_ratCast]

private theorem edgePoly_conj' (δ : ℝ) (z : ℂ) : edgePoly δ (conj z) = conj (edgePoly δ z) := by
  simp only [edgePoly, map_mul, map_sub, conj_conj]; exact mul_comm _ _

private theorem TipForm.upper_tip_vanishes_pow {δ : ℝ} {Z X Y : ℂ → ℂ} (d : TipForm Z)
    {m : ℕ} (hm : 2 ≤ m) {l : Ultrafilter ℕ} {n : ℕ → ℕ} {B0 : ℕ → ℝ}
    (hB0 : ∀ i, 0 < B0 i)
    (edge : EdgeNormalization l δ Z X Y n (fun i => 2 * B0 i))
    (hwm : ∀ i w, ‖w‖ ≤ 1 →
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (X w) / (B0 i : ℂ)‖ ^ m ≤ 1 ∧
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (exp (X w)) / (B0 i : ℂ)‖ ^ m ≤ 1)
    {w : ℕ → ℂ} (hnorm : ∀ᶠ i in (l : Filter ℕ), ‖w i‖ = 1)
    (hw : Tendsto w (l : Filter ℕ) (𝓝 (weldingUnit δ))) :
    Tendsto (fun i => ‖edgePoly δ (w i)‖ * ‖juliaEval (n i) (X (w i)) / (B0 i : ℂ)‖ ^ m)
      (l : Filter ℕ) (𝓝 0) ∧
    Tendsto (fun i => ‖edgePoly δ (w i)‖ * ‖juliaEval (n i) (exp (X (w i))) / (B0 i : ℂ)‖ ^ m)
      (l : Filter ℕ) (𝓝 0) := by
  have hp := edge.charts.lift.pos
  have hπ := edge.charts.lift.lt
  have hu : 0 < (weldingUnit δ).im := by rw [weldingUnit_im]; exact Real.sin_pos_of_pos_of_lt_pi hp hπ
  rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun i => eq_or_ne (w i) (weldingUnit δ))
    with he | hne
  · constructor <;> apply tendsto_const_nhds.congr' <;>
      filter_upwards [he] with i hi <;> simp [edgePoly, hi]
  let s := fun i => weldingMobius δ (w i)
  have hs : Tendsto s (l : Filter ℕ) (𝓝 0) := by
    have ht := (weldingMobius_analyticAt hp hπ hu.le).continuousAt.tendsto.comp hw
    rwa [(weldingMobius_eq_zero_iff hp hπ hu.le).mpr rfl] at ht
  have hne' : ∀ᶠ i in (l : Filter ℕ), s i ≠ 0 := by
    filter_upwards [hne, (continuous_im.continuousAt.tendsto.comp hw).eventually (lt_mem_nhds hu)]
      with i hi hh
    exact (weldingMobius_eq_zero_iff hp hπ (show 0 < (w i).im from hh).le).not.mpr hi
  let a := fun i => Real.log ‖s i‖
  have ha : Tendsto a (l : Filter ℕ) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hs, hne'⟩))
  let t : TipZoom := ⟨l, δ, Z, X, Y, n, fun i => 2 * B0 i, a, edge, d, ha⟩
  let zp : TipZoomPow := ⟨t, m, hm, B0, hB0, hwm⟩
  have hr : ∀ᶠ i in (l : Filter ℕ), ‖s i‖ = Real.exp (a i) :=
    hne'.mono fun _ hi => (Real.exp_log (norm_pos_iff.mpr hi)).symm
  have hcircle {v : ℂ} (hv : v.im ∈ Icc 0 Real.pi) (heq : ∀ᶠ i in t.filt, t.s i v = s i) :
      Tendsto (fun i => ‖edgePoly δ (w i)‖ * ‖juliaEval (n i) (X (w i)) / (B0 i : ℂ)‖ ^ m)
        t.filt (𝓝 0) ∧
      Tendsto (fun i => ‖edgePoly δ (w i)‖ * ‖juliaEval (n i) (exp (X (w i))) / (B0 i : ℂ)‖ ^ m)
        t.filt (𝓝 0) := by
    have hw' : ∀ᶠ i in t.filt, t.W i v = w i := by
      filter_upwards [heq, (continuous_im.continuousAt.tendsto.comp hw).eventually (lt_mem_nhds hu)]
        with i hi hw0
      change 0 < (w i).im at hw0
      rw [TipZoom.W, hi]
      apply weldingMobius_invol _ (weldingMobius_ne_conj hp hπ hw0.le)
      intro h; rw [h, conj_im] at hw0; linarith
    have ha' : ∀ᶠ i in t.filt,
        ‖edgePoly δ (w i)‖ = Real.exp (a i) * ‖w i - conj (weldingUnit δ)‖ ^ 2 := by
      filter_upwards [heq, hr, hw', prod_at_point (t.near_chart v)] with i hi hh hi' hc
      rw [← hh, ← hi, ← hi']; exact hc.1.weight
    have hx : ∀ᶠ i in t.filt, X (w i) = t.U i v ∧ exp (X (w i)) = t.U i (v - fullTurn) := by
      filter_upwards [hw', prod_at_point (t.near_chart v)] with i hi hc
      obtain ⟨hw0, hz, hs'⟩ := hc
      have ha'' : X (w i) = t.U i v := by
        rw [← hi]
        exact (hw0.x_chart edge.charts (by rw [t.q_im]; exact hv)).trans
          (hz ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩)
      exact ⟨ha'', by rw [ha'']; exact hs'.symm⟩
    have hnw {u : ℕ → ℂ} (hu' : Tendsto (fun i => zp.p i (u i)) t.filt (𝓝 0)) :
        Tendsto (fun i => ‖edgePoly δ (w i)‖ * ‖juliaEval (n i) (u i) / (B0 i : ℂ)‖ ^ m)
          t.filt (𝓝 0) := by
      have ht := ((hw.sub_const (conj (weldingUnit δ))).norm.pow 2).mul (hu'.norm.pow m)
      rw [norm_zero, zero_pow zp.m_ne, mul_zero] at ht
      apply ht.congr'
      filter_upwards [ha'] with i hi
      rw [hi, TipZoomPow.p, norm_mul, mul_pow, zp.norm_scale_pow]
      ring
    exact ⟨hnw ((zp.vanish hv).1.congr' (hx.mono fun i hi => congrArg (zp.p i) hi.1.symm)),
      hnw ((zp.vanish hv).2.congr' (hx.mono fun i hi => congrArg (zp.p i) hi.2.symm))⟩
  have hh : ∀ᶠ i in (l : Filter ℕ), t.s i 0 = s i ∨ t.s i (Real.pi * I) = s i := by
    filter_upwards [hnorm, hne'] with i hi hi'
    apply real_axis_scale' _ hi'
    simp [s, weldingMobius_im, hi]
  rcases Ultrafilter.eventually_or.mp hh with h | h
  · exact hcircle (v := 0) ⟨le_rfl, Real.pi_pos.le⟩ h
  · exact hcircle (v := Real.pi * I) (by simp [Real.pi_pos.le]) h

private theorem exists_weighted_peak_pow (δ : ℝ) {X : ℂ → ℂ}
    (hX : DiffContOnCl ℂ X (ball 0 1)) (m n : ℕ) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
      let M := max (‖edgePoly δ v‖ * ‖juliaEval n (X v)‖ ^ m)
        (‖edgePoly δ v‖ * ‖juliaEval n (exp (X v))‖ ^ m)
      ‖edgePoly δ w‖ * ‖juliaEval n (X w)‖ ^ m ≤ M ∧
      ‖edgePoly δ w‖ * ‖juliaEval n (exp (X w))‖ ^ m ≤ M := by
  let A (w : ℂ) := edgePoly δ w * juliaEval n (X w) ^ m
  let E (w : ℂ) := edgePoly δ w * juliaEval n (exp (X w)) ^ m
  have hE : DiffContOnCl ℂ (exp ∘ X) (ball 0 1) := differentiable_exp.comp_diffContOnCl hX
  have hP : Differentiable ℂ (juliaEval n) := (juliaPoly n).differentiable
  have hEd : Differentiable ℂ (edgePoly δ) := fun w => (analyticAt_edgePoly δ w).differentiableAt
  have ha := hP.comp_diffContOnCl hX
  have he := hP.comp_diffContOnCl hE
  have hA' : DiffContOnCl ℂ A (ball 0 1) :=
    DiffContOnCl.mk_ball (hEd.differentiableOn.mul (ha.differentiableOn.pow m))
      (hEd.continuous.continuousOn.mul (ha.continuousOn_ball.pow m))
  have hE' : DiffContOnCl ℂ E (ball 0 1) :=
    DiffContOnCl.mk_ball (hEd.differentiableOn.mul (he.differentiableOn.pow m))
      (hEd.continuous.continuousOn.mul (he.continuousOn_ball.pow m))
  let W (w : ℂ) := max ‖A w‖ ‖E w‖
  have hpair : ContinuousOn (fun w => (‖A w‖, ‖E w‖)) (closedBall (0 : ℂ) 1) :=
    hA'.continuousOn_ball.norm.prodMk hE'.continuousOn_ball.norm
  have hW : ContinuousOn W (sphere (0 : ℂ) 1) :=
    (continuous_max.comp_continuousOn hpair).mono sphere_subset_closedBall
  have hne : (sphere (0 : ℂ) 1).Nonempty := ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩
  obtain ⟨v, hv, hv'⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hne hW
  refine ⟨v, mem_sphere_zero_iff_norm.mp hv, fun w hw => ?_⟩
  have hcl : w ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr hw
  have h1 : ‖A w‖ ≤ W v :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hA' (fun z hz =>
      (le_max_left _ _).trans (hv' (frontier_ball_subset_sphere hz))) hcl
  have h2 : ‖E w‖ ≤ W v :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hE' (fun z hz =>
      (le_max_right _ _).trans (hv' (frontier_ball_subset_sphere hz))) hcl
  simpa only [A, E, W, norm_mul, norm_pow] using And.intro h1 h2

private theorem normalized_weight_pow (a : ℝ) (z : ℂ) {B : ℝ} (hB : 0 ≤ B) (m : ℕ) :
    a * ‖z / (B : ℂ)‖ ^ m = (a * ‖z‖ ^ m) / B ^ m := by
  rw [norm_div, Complex.norm_of_nonneg hB, div_pow, mul_div_assoc]

/-- **Upgraded Uniform Weighted Edge Bound (Arbitrary Integer Power `m ≥ 2`)**:
for every integer `m ≥ 2`, the `m`-th power weighted interior traces are
uniformly bounded across all degrees `n` on the closed unit disk. -/
theorem LiftedCharts.uniform_edge_bound_pow {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ B : ℝ, 0 < B ∧ ∀ n w, ‖w‖ ≤ 1 →
      ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ * ‖juliaEval n (X w) / (B : ℂ)‖ ^ m ≤ 1 ∧
      ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ *
        ‖juliaEval n (exp (X w)) / (B : ℂ)‖ ^ m ≤ 1 := by
  classical
  let δ := stripLiftAngle upperFixedPoint F
  let Z := stripLift upperFixedPoint F
  obtain ⟨d⟩ := h.tipForm
  have hR := hc.regular h
  have hcontact := hc.strict_match_circle h
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : m ≠ 0 := by omega
  choose v hv hmax using fun n => exists_weighted_peak_pow δ hc.inside m n
  let A (n : ℕ) (w : ℂ) := ‖edgePoly δ w‖ * ‖juliaEval n (X w)‖ ^ m
  let E (n : ℕ) (w : ℂ) := ‖edgePoly δ w‖ * ‖juliaEval n (exp (X w))‖ ^ m
  let M (n : ℕ) := max (A n (v n)) (E n (v n))
  have hM (n : ℕ) : 0 ≤ M n := (by dsimp [A]; positivity : 0 ≤ A n (v n)).trans (le_max_left _ _)
  by_cases hbd : ∃ C : ℝ, ∀ n, M n ≤ C
  · obtain ⟨C, hC⟩ := hbd
    let W := max C 1
    have hW : 0 < W := zero_lt_one.trans_le (le_max_right _ _)
    let B := W ^ (1 / (m : ℝ))
    have hB : 0 < B := Real.rpow_pos_of_pos hW _
    have hBpow : B ^ m = W := by
      dsimp only [B]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hW.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    refine ⟨B, hB, fun n w hw => ?_⟩
    have h1 : A n w ≤ W := ((hmax n w hw).1.trans (hC n)).trans (le_max_left _ _)
    have h2 : E n w ≤ W := ((hmax n w hw).2.trans (hC n)).trans (le_max_left _ _)
    rw [normalized_weight_pow _ _ hB.le m, normalized_weight_pow _ _ hB.le m, hBpow,
      div_le_one hW, div_le_one hW]
    exact ⟨h1, h2⟩
  push_neg at hbd
  let cutoff (i : ℕ) := (∑ k ∈ Finset.range (i + 1), M k) + ((i : ℝ) + 1) ^ m
  choose n hn using fun i => hbd (cutoff i)
  have hn' (i : ℕ) : i ≤ n i := by
    by_contra! hni
    have hs : M (n i) ≤ ∑ k ∈ Finset.range (i + 1), M k :=
      Finset.single_le_sum (fun k _ => hM k) (Finset.mem_range.mpr (by omega))
    have hcut : (∑ k ∈ Finset.range (i + 1), M k) ≤ cutoff i :=
      le_add_of_nonneg_right (by positivity)
    exact (hn i).not_ge (hs.trans hcut)
  let B0 (i : ℕ) := (M (n i)) ^ (1 / (m : ℝ))
  have hMpos (i : ℕ) : 0 < M (n i) := by
    have hc' : 0 < cutoff i := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun k _ => hM k) (by positivity)
    exact hc'.trans (hn i)
  have hB0pos (i : ℕ) : 0 < B0 i := Real.rpow_pos_of_pos (hMpos i) _
  have hB0pow (i : ℕ) : (B0 i) ^ m = M (n i) := by
    dsimp only [B0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hMpos i).le, one_div_mul_cancel hm_pos.ne',
      Real.rpow_one]
  have hB0i (i : ℕ) : (i : ℝ) ≤ B0 i := by
    apply le_of_pow_le_pow_left₀ hm_ne (hB0pos i).le
    rw [hB0pow]
    have hh : ((i : ℝ) + 1) ^ m ≤ cutoff i :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => hM k)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) m).trans
      (hh.trans (hn i).le)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hlt : Tendsto (fun i : ℕ => i) (l : Filter ℕ) atTop :=
    (tendsto_id (x := (atTop : Filter ℕ))).mono_left (Ultrafilter.of_le _)
  have hnl : Tendsto n (l : Filter ℕ) atTop := tendsto_atTop_mono hn' hlt
  have hB2l : Tendsto (fun i => 2 * B0 i) (l : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun i => by dsimp only [Function.comp_def]; linarith [hB0i i, hB0pos i])
      (tendsto_natCast_atTop_atTop.comp hlt)
  have hwm (i : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (X w) / (B0 i : ℂ)‖ ^ m ≤ 1 ∧
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (exp (X w)) / (B0 i : ℂ)‖ ^ m ≤ 1 := by
    rw [normalized_weight_pow _ _ (hB0pos i).le m, normalized_weight_pow _ _ (hB0pos i).le m,
      div_le_one (pow_pos (hB0pos i) m), div_le_one (pow_pos (hB0pos i) m), hB0pow]
    exact hmax (n i) w hw
  have hw2 (i : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (X w) / ((2 * B0 i : ℝ) : ℂ)‖ ^ 2 ≤ 1 ∧
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (exp (X w)) / ((2 * B0 i : ℝ) : ℂ)‖ ^ 2 ≤ 1 :=
    ⟨edge_weight_two_of_pow hm hw (hwm i w hw).1, edge_weight_two_of_pow hm hw (hwm i w hw).2⟩
  have hNorm := edge_normalization_of_weight hc hR hcontact hnl hB2l hw2
  let w (i : ℕ) := v (n i)
  have hwl : ∀ᶠ i in (l : Filter ℕ), ‖w i‖ = 1 := Eventually.of_forall fun i => hv (n i)
  have hmap : sphere (0 : ℂ) 1 ∈ l.map w :=
    Ultrafilter.mem_map.mpr (hwl.mono fun _ hi => mem_sphere_zero_iff_norm.mpr hi)
  obtain ⟨b, hb, hconv⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds' (l.map w) hmap
  have hconv' : Tendsto w (l : Filter ℕ) (𝓝 b) := hconv
  let A' (i : ℕ) := ‖edgePoly δ (w i)‖ * ‖juliaEval (n i) (X (w i)) / (B0 i : ℂ)‖ ^ m
  let E' (i : ℕ) := ‖edgePoly δ (w i)‖ * ‖juliaEval (n i) (exp (X (w i))) / (B0 i : ℂ)‖ ^ m
  have hpeak (i : ℕ) : max (A' i) (E' i) = 1 := by
    dsimp only [A', E']
    rw [normalized_weight_pow _ _ (hB0pos i).le m, normalized_weight_pow _ _ (hB0pos i).le m,
      max_div_div_right (pow_nonneg (hB0pos i).le m)]
    change M (n i) / (B0 i) ^ m = 1
    rw [← hB0pow, div_self (pow_pos (hB0pos i) m).ne']
  have hvan : Tendsto A' (l : Filter ℕ) (𝓝 0) ∧ Tendsto E' (l : Filter ℕ) (𝓝 0) := by
    by_cases hbu : b = weldingUnit δ
    · exact d.upper_tip_vanishes_pow hm hB0pos hNorm hwm hwl (hbu ▸ hconv')
    by_cases hbv : b = conj (weldingUnit δ)
    · let u (i : ℕ) := conj (w i)
      have hu' : Tendsto u (l : Filter ℕ) (𝓝 (weldingUnit δ)) := by
        have h1 := continuous_conj.continuousAt.tendsto.comp (hbv ▸ hconv')
        rwa [conj_conj] at h1
      have hu1 : ∀ᶠ i in (l : Filter ℕ), ‖u i‖ = 1 := hwl.mono fun _ hi => (norm_conj _).trans hi
      obtain ⟨hx, he⟩ := d.upper_tip_vanishes_pow hm hB0pos hNorm hwm hu1 hu'
      constructor
      · apply hx.congr'
        filter_upwards [hwl] with i hi
        dsimp only [A', u]
        rw [edgePoly_conj', norm_conj, hc.xs _ hi.le, juliaEval_conj', norm_div, norm_conj, ← norm_div]
      · apply he.congr'
        filter_upwards [hwl] with i hi
        dsimp only [E', u]
        rw [edgePoly_conj', norm_conj, hc.xs _ hi.le, exp_conj, juliaEval_conj', norm_div, norm_conj,
          ← norm_div]
    -- Regular boundary point `b ≠ u, conj u`: handled directly via `hNorm.regular_peak`!
    have hbn : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
    have hY2 := hNorm.regular_peak hbn hbu hbv hconv' hwl
    have hY0 : Tendsto (fun i => juliaEval (n i) (Y (w i)) / (B0 i : ℂ)) (l : Filter ℕ) (𝓝 0) := by
      have h2 := hY2.const_mul (2 : ℂ)
      rw [mul_zero] at h2
      apply h2.congr'
      exact Eventually.of_forall fun i => by
        dsimp only [Function.comp_def]
        rw [ofReal_mul]; push_cast; field_simp
    have hX : ContinuousAt X b := (hR.xin b hbn.le hbu hbv).1.continuousAt
    have hcore {T : ℂ → ℂ} (hT : ContinuousAt T b) (ht : T b ∈ liveCore X) :
        Tendsto (fun i => juliaEval (n i) (T (w i)) / (B0 i : ℂ)) (l : Filter ℕ) (𝓝 0) := by
      obtain ⟨hg, he⟩ := hNorm.vanishes (T b) ht
      have hf := hg.tendsto (hT.tendsto.comp hconv')
      have hv : germLim l (fun i v => juliaEval (n i) v / ((2 * B0 i : ℝ) : ℂ)) (T b) = 0 :=
        he.limUnder_eq
      rw [hv] at hf
      have h2 := hf.const_mul (2 : ℂ)
      rw [mul_zero] at h2
      apply h2.congr'
      exact Eventually.of_forall fun i => by
        dsimp only [Function.comp_def]
        rw [ofReal_mul]; push_cast; field_simp
    have hmatch {T : ℂ → ℂ} (hT : ∀ᶠ z in 𝓝 b, 1 ≤ ‖z‖ → Y z = T z) :
        Tendsto (fun i => juliaEval (n i) (T (w i)) / (B0 i : ℂ)) (l : Filter ℕ) (𝓝 0) := by
      apply hY0.congr'
      filter_upwards [hconv'.eventually hT, hwl] with i hi hi'
      exact congrArg (fun u => juliaEval (n i) u / (B0 i : ℂ)) (hi hi'.ge)
    have hweight {T : ℂ → ℂ}
        (hT : Tendsto (fun i => juliaEval (n i) (T (w i)) / (B0 i : ℂ)) (l : Filter ℕ) (𝓝 0)) :
        Tendsto (fun i => ‖edgePoly δ (w i)‖ * ‖juliaEval (n i) (T (w i)) / (B0 i : ℂ)‖ ^ m)
          (l : Filter ℕ) (𝓝 0) := by
      have ha : Tendsto (fun i => ‖edgePoly δ (w i)‖) (l : Filter ℕ) (𝓝 ‖edgePoly δ b‖) :=
        ((analyticAt_edgePoly δ b).continuousAt.tendsto.comp hconv').norm
      have hb' : Tendsto (fun i => ‖juliaEval (n i) (T (w i)) / (B0 i : ℂ)‖ ^ m)
          (l : Filter ℕ) (𝓝 0) := by
        simpa only [norm_zero, zero_pow hm_ne] using hT.norm.pow m
      simpa only [mul_zero] using ha.mul hb'
    rcases (hcontact b hbn hbu hbv).2 with ⟨hm', hc'⟩ | ⟨hm', hc'⟩
    · exact ⟨hweight (T := X) (hmatch (T := X) hm'),
        hweight (T := fun z => exp (X z)) (hcore (T := fun z => exp (X z)) hX.cexp hc')⟩
    · exact ⟨hweight (T := X) (hcore (T := X) hX hc'),
        hweight (T := fun z => exp (X z)) (hmatch (T := fun z => exp (X z)) hm')⟩
  have ht := hvan.1.max hvan.2
  rw [max_self] at ht
  exact (zero_ne_one (tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hpeak i).symm)))).elim

/-- **Upgraded Uniform Weighted Edge Bound (Arbitrary Real Exponent `γ₀ > 0`)**:
for every `γ₀ > 0`, `‖edgePoly δ w‖^γ₀ · ‖juliaEval n (X w)‖` and
`‖edgePoly δ w‖^γ₀ · ‖juliaEval n (exp (X w))‖` are uniformly bounded in `n` and `‖w‖ ≤ 1`. -/
theorem LiftedCharts.uniform_edge_bound_rpow {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    {γ₀ : ℝ} (hγ : 0 < γ₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ n w, ‖w‖ ≤ 1 →
      ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ ^ γ₀ * ‖juliaEval n (X w)‖ ≤ B ∧
      ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ ^ γ₀ * ‖juliaEval n (exp (X w))‖ ≤ B := by
  let m : ℕ := max 2 ⌈γ₀⁻¹⌉₊
  have hm : 2 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1m : 1 / (m : ℝ) ≤ γ₀ := by
    have hceil : γ₀⁻¹ ≤ (m : ℝ) := (Nat.le_ceil γ₀⁻¹).trans (by exact_mod_cast le_max_right 2 ⌈γ₀⁻¹⌉₊)
    rw [div_le_iff₀ hm_pos, ← inv_le_iff_one_le_mul₀' hγ]
    exact hceil
  obtain ⟨B, hB, hb⟩ := hc.uniform_edge_bound_pow h hm
  let C := (4 : ℝ) ^ (γ₀ - 1 / (m : ℝ)) * B
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hB
  refine ⟨C, hC, fun n w hw => ?_⟩
  have hE : ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ ≤ 4 := by
    rw [edgePoly, norm_mul]
    have h1 : ‖w - weldingUnit (stripLiftAngle upperFixedPoint F)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [weldingUnit_norm]; linarith)
    have h2 : ‖w - conj (weldingUnit (stripLiftAngle upperFixedPoint F))‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_conj, weldingUnit_norm]; linarith)
    nlinarith [norm_nonneg (w - weldingUnit (stripLiftAngle upperFixedPoint F)),
      norm_nonneg (w - conj (weldingUnit (stripLiftAngle upperFixedPoint F)))]
  have hstep {u : ℂ}
      (hu : ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ * ‖u / (B : ℂ)‖ ^ m ≤ 1) :
      ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ ^ γ₀ * ‖u‖ ≤ C := by
    by_cases h0 : ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ = 0
    · rw [h0, Real.zero_rpow hγ.ne', zero_mul]; exact hC.le
    have hpos : 0 < ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hpow : ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ ^ (1 / (m : ℝ)) * ‖u / (B : ℂ)‖ ≤ 1 := by
      apply le_of_pow_le_pow_left₀ (by omega : m ≠ 0) zero_le_one
      rw [mul_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
        one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      exact hu
    have hBmul : ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ ^ (1 / (m : ℝ)) * ‖u‖ ≤ B := by
      rw [norm_div, Complex.norm_of_nonneg hB.le, ← mul_div_assoc, div_le_one hB] at hpow
      exact hpow
    have hsplit : ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ ^ γ₀ =
        ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ ^ (γ₀ - 1 / (m : ℝ)) *
        ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ ^ (1 / (m : ℝ)) := by
      rw [← Real.rpow_add hpos, sub_add_cancel]
    rw [hsplit, mul_assoc]
    exact mul_le_mul (Real.rpow_le_rpow hpos.le hE (by linarith)) hBmul (by positivity)
      (Real.rpow_nonneg (by norm_num) _)
  exact ⟨hstep (hb n w hw).1, hstep (hb n w hw).2⟩

/-! ## Section 5: Sub-Polynomial Growth Bound at the Upper Fixed Point -/

/-- **Unconditional Sub-Polynomial Tip Bound**: for every `ε > 0`, there exists
`C > 0` such that `‖juliaEval n upperFixedPoint‖ ≤ C * n ^ ε` for all `n ≥ 1`. -/
theorem juliaEval_upperFixedPoint_growth {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ‖juliaEval n upperFixedPoint‖ ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨F, h⟩ := upperFixedPoint_spec.exists_stripMap
  obtain ⟨X, Y, hc⟩ := (h.welding_lift upperFixedPoint_spec).charts
  obtain ⟨d⟩ := h.tipForm
  let δ := stripLiftAngle upperFixedPoint F
  let m : ℕ := max 2 ⌈ε⁻¹⌉₊
  have hm : 2 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : m ≠ 0 := by omega
  have h1m : 1 / (m : ℝ) ≤ ε := by
    have hceil : ε⁻¹ ≤ (m : ℝ) := (Nat.le_ceil ε⁻¹).trans (by exact_mod_cast le_max_right 2 ⌈ε⁻¹⌉₊)
    rw [div_le_iff₀ hm_pos, ← inv_le_iff_one_le_mul₀' hε]
    exact hceil
  obtain ⟨B, hB, hb⟩ := hc.uniform_edge_bound_pow h hm
  have hcontact := hc.strict_match_circle h
  have hp := hc.lift.pos
  have hπ := hc.lift.lt
  have hsin := Real.sin_pos_of_pos_of_lt_pi hp hπ
  have hsep := tipSep_pos hp hπ
  -- Exterior m-th power bound
  have hout (n : ℕ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
      ‖edgePoly δ w‖ * ‖edgeExterior Y n B w‖ ^ m ≤ ‖w‖ ^ 2 := by
    refine edge_exterior_bound_pow hc.outside (fun v hv => ?_) hw
    by_cases hv1 : v = weldingUnit δ
    · simp [hv1, edgePoly]
    by_cases hv2 : v = conj (weldingUnit δ)
    · simp [hv2, edgePoly]
    have hnorm (u : ℂ) : ‖juliaEval n u / ((B : ℂ) * v ^ n)‖ = ‖juliaEval n u / (B : ℂ)‖ := by
      rw [norm_div, norm_mul, norm_pow, hv, one_pow, mul_one, norm_div]
    rw [edgeExterior, hnorm]
    rcases (hcontact v hv hv1 hv2).2 with ⟨hm', _⟩ | ⟨hm', _⟩
    · rw [hm'.self_of_nhds hv.ge]; exact (hb n v hv.le).1
    · rw [hm'.self_of_nhds hv.ge]; exact (hb n v hv.le).2
  -- Compact arc parameterizing `‖z‖ = 1` via `z = exp (tipLambda * v)`
  let logArc (y : ℝ) : ℂ := ((y : ℂ) * I) / tipLambda
  have hk_arc : IsCompact (logArc '' Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.image (by unfold logArc; fun_prop)
  obtain ⟨R0, hR0⟩ := hk_arc.exists_bound_of_continuousOn continuousOn_id
  -- For any `v` on the arc, shift by `j • tipPeriod` into `Ico a (a + tipPeriod.im)`
  let a0 := (-Real.pi - tipPeriod.im) / 2
  have ht_pos : 0 < tipPeriod.im := by linarith [tipPeriod_width.1, Real.pi_pos]
  have hgap_lo : -2 * Real.pi + 0.5 < a0 := by
    dsimp only [a0]; linarith [tipPeriod_bounds.2.2, Real.pi_gt_three]
  have hgap_hi : a0 + tipPeriod.im < Real.pi - 0.5 := by
    dsimp only [a0]; linarith [tipPeriod_bounds.2.2, Real.pi_gt_three]
  have hR0_nn : 0 ≤ R0 := (norm_nonneg _).trans
    (hR0 (logArc 0) ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, rfl⟩)
  -- Bound the shifted real part uniformly over `y ∈ [-π, π]`
  have hshift_re : ∃ R1 : ℝ, 0 ≤ R1 ∧ ∀ y ∈ Icc (-Real.pi) Real.pi,
      ∃ j : ℤ, (logArc y + j • tipPeriod).im ∈ Icc (-2 * Real.pi + 0.5) (Real.pi - 0.5) ∧
        |(logArc y + j • tipPeriod).re| ≤ R1 := by
    let Mj := (R0 + |a0| + tipPeriod.im) / tipPeriod.im + 1
    have hMj_nn : 0 ≤ Mj := by dsimp only [Mj]; positivity
    refine ⟨R0 + Mj * |tipPeriod.re|, by positivity, fun y hy => ?_⟩
    obtain ⟨j, hj, _⟩ := existsUnique_add_zsmul_mem_Ico ht_pos (logArc y).im a0
    refine ⟨j, ?_, ?_⟩
    · rw [add_im, Complex.smul_im]
      exact ⟨by linarith [hj.1, hgap_lo], by linarith [hj.2, hgap_hi]⟩
    · have hly : ‖logArc y‖ ≤ R0 := hR0 (logArc y) ⟨y, hy, rfl⟩
      have hj' : a0 ≤ (logArc y).im + (j : ℝ) * tipPeriod.im ∧
          (logArc y).im + (j : ℝ) * tipPeriod.im < a0 + tipPeriod.im := by
        simpa [zsmul_eq_mul] using hj
      have hjim : |(j : ℝ) * tipPeriod.im| ≤ R0 + |a0| + tipPeriod.im := by
        have h1 : |(logArc y).im| ≤ R0 := (Complex.abs_im_le_norm _).trans hly
        have h2 : |(logArc y).im + (j : ℝ) * tipPeriod.im| ≤ |a0| + tipPeriod.im := by
          rw [abs_le]; constructor <;> linarith [hj'.1, hj'.2, neg_abs_le a0, le_abs_self a0, ht_pos]
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith
      have hj_le : |(j : ℝ)| ≤ Mj := by
        rw [abs_mul, abs_of_pos ht_pos] at hjim
        have : |(j : ℝ)| ≤ (R0 + |a0| + tipPeriod.im) / tipPeriod.im :=
          (le_div_iff₀ ht_pos).mpr hjim
        linarith
      rw [add_re, Complex.smul_re, zsmul_eq_mul]
      calc
        |(logArc y).re + (j : ℝ) * tipPeriod.re| ≤ |(logArc y).re| + |(j : ℝ) * tipPeriod.re| :=
          abs_add_le _ _
        _ ≤ R0 + Mj * |tipPeriod.re| := by
          rw [abs_mul]
          exact add_le_add ((Complex.abs_re_le_norm _).trans hly)
            (mul_le_mul_of_nonneg_right hj_le (abs_nonneg _))
  obtain ⟨R1, hR1, hshift⟩ := hshift_re
  -- Choose `N0` large enough so that at `a_n = -log n`, all tip charts and `d.back` hold
  obtain ⟨rψ, hrψ, hψ_sub⟩ := Metric.mem_nhds_iff.mp d.hol.eventually_analyticAt
  obtain ⟨rK, hrK, hK_sub⟩ := Metric.mem_nhds_iff.mp d.koenigs
  obtain ⟨rW, hrW, hW_sub⟩ := Metric.mem_nhds_iff.mp (tipWindow_nhds hp hπ)
  obtain ⟨rF, hrF, hF_sub⟩ := Metric.mem_nhds_iff.mp d.flat_raw
  have hback0 : Tendsto d.back (𝓝 0) (𝓝 0) := by
    simpa only [d.back_zero] using d.back_hol.continuousAt.tendsto
  obtain ⟨rB, hrB, hB_sub⟩ := Metric.mem_nhds_iff.mp
    (hback0.eventually (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 0.25)))
  have hg_cont : ContinuousAt d.g 0 := d.unitHol.continuousAt
  obtain ⟨rG, hrG, hG_sub⟩ := Metric.mem_nhds_iff.mp
    (hg_cont.eventually (Metric.ball_mem_nhds (d.g 0) one_pos))
  -- Eventually for `n → ∞`, `a_n = -log n` satisfies all smallness conditions
  have hlog_bot : Tendsto (fun n : ℕ => -Real.log (n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmall_s : Tendsto (fun n : ℕ => Real.exp (-Real.log (n : ℝ) + (R1 + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hlog_bot.atBot_add tendsto_const_nhds)
  have hsmall_arg : Tendsto (fun n : ℕ =>
      Real.exp (tipLambda.re * (-Real.log (n : ℝ) + (R1 + 1)) + |tipLambda.im| * (2 * Real.pi)) *
        (‖d.g 0‖ + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ =>
        Real.exp (tipLambda.re * (-Real.log (n : ℝ) + (R1 + 1)) + |tipLambda.im| * (2 * Real.pi)))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (((hlog_bot.atBot_add (tendsto_const_nhds (x := R1 + 1))).const_mul_atBot
          (by linarith [tipLambda_re.1] : 0 < tipLambda.re)).atBot_add
          (tendsto_const_nhds (x := |tipLambda.im| * (2 * Real.pi))))
    simpa only [zero_mul] using h1.mul_const (‖d.g 0‖ + 1)
  have hsmall_phys : Tendsto (fun n : ℕ =>
      Real.exp (tipLambda.re * (-Real.log (n : ℝ))) * ‖d.g 0‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (tipLambda.re * (-Real.log (n : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (hlog_bot.const_mul_atBot (by linarith [tipLambda_re.1] : 0 < tipLambda.re))
    simpa only [zero_mul] using h1.mul_const ‖d.g 0‖
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      -Real.log (n : ℝ) + (R1 + 1) < min 0 d.A ∧
      Real.exp (-Real.log (n : ℝ) + (R1 + 1)) < min (min rW rF) (min rB rG) ∧
      Real.exp (tipLambda.re * (-Real.log (n : ℝ) + (R1 + 1)) + |tipLambda.im| * (2 * Real.pi)) *
        (‖d.g 0‖ + 1) < rK ∧
      Real.exp (tipLambda.re * (-Real.log (n : ℝ))) * ‖d.g 0‖ < rψ := by
    filter_upwards [eventually_ge_atTop 1,
      (hlog_bot.atBot_add tendsto_const_nhds).eventually (eventually_lt_atBot (min 0 d.A)),
      hsmall_s.eventually (gt_mem_nhds (lt_min (lt_min hrW hrF) (lt_min hrB hrG))),
      hsmall_arg.eventually (gt_mem_nhds hrK),
      hsmall_phys.eventually (gt_mem_nhds hrψ)] with n h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  -- Uniform constant for `n ≥ N0`
  let C_hi : ℝ :=
    B * ((4 / tipSep δ ^ 2) ^ (1 / (m : ℝ))) * Real.exp ((R1 + 1) / (m : ℝ)) *
      Real.exp (9 / (2 * Real.sin δ) * Real.exp (R1 + 1))
  have hChi_pos : 0 < C_hi := by dsimp only [C_hi]; positivity
  have hlarge (n : ℕ) (hn : N0 ≤ n) : ‖juliaEval n upperFixedPoint‖ ≤ C_hi * (n : ℝ) ^ (1 / (m : ℝ)) := by
    obtain ⟨hn1, hltA, hltS, hltK, hltψ⟩ := hN0 n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let an : ℝ := -Real.log (n : ℝ)
    have han_exp : Real.exp an = (n : ℝ)⁻¹ := by dsimp only [an]; rw [Real.exp_neg, Real.exp_log hn_pos]
    let phys (z : ℂ) : ℂ := juliaEval n (d.ψ (exp (tipLambda * (an : ℂ)) * d.g 0 * z))
    have hphys_hol : DiffContOnCl ℂ phys (ball 0 1) := by
      have hd' : DifferentiableOn ℂ phys (closedBall 0 1) := by
        intro z hz
        have harg : exp (tipLambda * (an : ℂ)) * d.g 0 * z ∈ ball (0 : ℂ) rψ := by
          rw [mem_ball_zero_iff, norm_mul, norm_mul, norm_exp]
          have hre : (tipLambda * (an : ℂ)).re = tipLambda.re * an := by simp
          rw [hre]
          exact (mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.mp hz)).trans_lt hltψ
        exact (((juliaPoly n).differentiable _).comp z
          ((hψ_sub harg).differentiableAt.comp z (by fun_prop))).differentiableWithinAt
      exact hd'.diffContOnCl_ball (Subset.refl _)
    have hphys0 : phys 0 = juliaEval n upperFixedPoint := by
      simp [phys, d.base]
    rw [← hphys0]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hphys_hol _
      (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_self zero_le_one)
    intro z hz
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ one_pos)
    have harg_mem : arg z ∈ Icc (-Real.pi) Real.pi := ⟨(neg_pi_lt_arg z).le, arg_le_pi z⟩
    obtain ⟨j, hj_im, hj_re⟩ := hshift (arg z) harg_mem
    let v' : ℂ := logArc (arg z) + j • tipPeriod
    have hphys_eq : phys z = juliaEval n (d.flat ((an : ℂ) + v')) := by
      have hper : d.flat ((an : ℂ) + v') = d.flat ((an : ℂ) + logArc (arg z)) := by
        dsimp only [v']
        rw [← add_assoc]
        exact (show Function.Periodic d.flat tipPeriod from d.flat_periodic).zsmul j
          ((an : ℂ) + logArc (arg z))
      rw [hper]
      dsimp only [phys, TipForm.flat]
      rw [mul_add, exp_add, mul_right_comm]
      congr 2
      dsimp only [logArc]
      rw [mul_div_cancel₀ _ tipLambda_ne]
      have : exp (↑(Real.log ‖z‖) + ↑(arg z) * I) = z := exp_log hz0
      rw [hz, Real.log_one, ofReal_zero, zero_add] at this
      rw [this]
    rw [hphys_eq]
    let s' : ℂ := exp ((an : ℂ) + v')
    have hs'_norm : ‖s'‖ < min (min rW rF) (min rB rG) := by
      rw [show s' = exp ((an : ℂ) + v') from rfl, norm_exp, add_re, ofReal_re]
      have hv_re : v'.re ≤ R1 := (le_abs_self _).trans hj_re
      exact (Real.exp_le_exp.mpr (by linarith)).trans_lt hltS
    have hflat_raw : d.flat ((an : ℂ) + v') = d.raw ((an : ℂ) + v' + d.back s') :=
      hF_sub (mem_ball_zero_iff.mpr (hs'_norm.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
        ((an : ℂ) + v') rfl
    rw [hflat_raw]
    let v'' : ℂ := v' + d.back s'
    have hback_small : ‖d.back s'‖ < 0.25 :=
      mem_ball_zero_iff.mp (hB_sub (mem_ball_zero_iff.mpr
        (hs'_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))))
    have hv''_re : |v''.re| ≤ R1 + 1 := by
      rw [show v''.re = v'.re + (d.back s').re by simp [v'']]
      have h1 := (Complex.abs_re_le_norm (d.back s')).trans hback_small.le
      have h2 := abs_add_le v'.re (d.back s').re
      linarith
    have hv''_im : v''.im ∈ Icc (-2 * Real.pi) Real.pi := by
      rw [show v''.im = v'.im + (d.back s').im by simp [v'']]
      have h1 := abs_le.mp ((Complex.abs_im_le_norm (d.back s')).trans hback_small.le)
      constructor <;> linarith [hj_im.1, hj_im.2, h1.1, h1.2]
    let q'' : ℂ := (an : ℂ) + v''
    have hq''_eq : (an : ℂ) + v' + d.back s' = q'' := by dsimp [q'', v'']; ring
    rw [hq''_eq]
    let s'' : ℂ := exp q''
    have hs''_norm : ‖s''‖ < min (min rW rF) (min rB rG) := by
      rw [show s'' = exp q'' from rfl, norm_exp, show q''.re = an + v''.re by simp [q'']]
      exact (Real.exp_le_exp.mpr (by linarith [(le_abs_self v''.re).trans hv''_re])).trans_lt hltS
    have hw'' : TipWindow δ s'' :=
      hW_sub (mem_ball_zero_iff.mpr (hs''_norm.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
    have hg'' : ‖d.g s''‖ ≤ ‖d.g 0‖ + 1 := by
      have hgb : d.g s'' ∈ ball (d.g 0) 1 :=
        hG_sub (mem_ball_zero_iff.mpr (hs''_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      rw [mem_ball, dist_eq_norm] at hgb
      linarith [norm_sub_norm_le (d.g s'') (d.g 0)]
    have hq''_re : q''.re < min 0 d.A := by
      rw [show q''.re = an + v''.re by simp [q'']]
      linarith [(le_abs_self v''.re).trans hv''_re]
    have hq''_im : q''.im = v''.im := by simp [q'']
    -- Base bound helper: from `‖edgePoly δ W‖ * ‖u / B‖^m ≤ 4` obtain `‖u‖ ≤ C_base * n^(1/m)`
    have hbase_bound {u : ℂ} (hu : ‖edgePoly δ (weldingMobius δ s'')‖ * ‖u / (B : ℂ)‖ ^ m ≤ 4) :
        ‖u‖ ≤ B * ((4 / tipSep δ ^ 2) ^ (1 / (m : ℝ))) * Real.exp ((R1 + 1) / (m : ℝ)) *
          (n : ℝ) ^ (1 / (m : ℝ)) := by
      have he := (mul_le_mul_of_nonneg_right hw''.sep_weight (pow_nonneg (norm_nonneg _) m)).trans hu
      have hs''_ge : (n : ℝ)⁻¹ * Real.exp (-(R1 + 1)) ≤ ‖s''‖ := by
        rw [show s'' = exp q'' from rfl, norm_exp, show q''.re = an + v''.re by simp [q''],
          Real.exp_add, han_exp]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hv''_re).1])) (by positivity)
      have he2 : (n : ℝ)⁻¹ * Real.exp (-(R1 + 1)) * tipSep δ ^ 2 * ‖u / (B : ℂ)‖ ^ m ≤ 4 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs''_ge (sq_nonneg _))
          (pow_nonneg (norm_nonneg _) m)).trans he
      have hpow_le : ‖u / (B : ℂ)‖ ^ m ≤
          (4 / tipSep δ ^ 2) * Real.exp (R1 + 1) * (n : ℝ) := by
        have hpos_den : 0 < (n : ℝ)⁻¹ * Real.exp (-(R1 + 1)) * tipSep δ ^ 2 := by positivity
        have hdiv := (le_div_iff₀' hpos_den).mpr he2
        convert hdiv using 1
        rw [Real.exp_neg]
        field_simp
      have hroot : ‖u / (B : ℂ)‖ ≤
          (4 / tipSep δ ^ 2) ^ (1 / (m : ℝ)) * Real.exp ((R1 + 1) / (m : ℝ)) * (n : ℝ) ^ (1 / (m : ℝ)) := by
        apply le_of_pow_le_pow_left₀ hm_ne (by positivity)
        rw [mul_pow, mul_pow,
          ← Real.rpow_natCast ((4 / tipSep δ ^ 2) ^ (1 / (m : ℝ))),
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hm_pos.ne', Real.rpow_one,
          ← Real.exp_nat_mul, mul_div_cancel₀ _ hm_pos.ne',
          ← Real.rpow_natCast ((n : ℝ) ^ (1 / (m : ℝ))),
          ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
        exact hpow_le
      rw [norm_div, Complex.norm_of_nonneg hB.le, div_le_iff₀ hB] at hroot
      linarith [show B * ((4 / tipSep δ ^ 2) ^ (1 / (m : ℝ)) * Real.exp ((R1 + 1) / (m : ℝ)) *
        (n : ℝ) ^ (1 / (m : ℝ))) =
        B * (4 / tipSep δ ^ 2) ^ (1 / (m : ℝ)) * Real.exp ((R1 + 1) / (m : ℝ)) * (n : ℝ) ^ (1 / (m : ℝ)) by ring]
    have hfactor_ge : 1 ≤ Real.exp (9 / (2 * Real.sin δ) * Real.exp (R1 + 1)) :=
      Real.one_le_exp (by positivity)
    -- Split into the three vertical sub-bands of `[-2π, π]`
    rcases le_total 0 v''.im with hv0 | hv0
    · -- Case 1: `v''.im ∈ [0, π]` (inside chart `X`)
      have hchart : stripLift upperFixedPoint F q'' = d.raw q'' :=
        d.chart q'' ⟨hq''_re.le.trans (min_le_left _ _), by rw [hq''_im]; exact ⟨by linarith [Real.pi_pos], hv''_im.2⟩⟩
          (hq''_re.trans_le (min_le_right _ _))
      have hx_eq : X (weldingMobius δ s'') = d.raw q'' :=
        (hw''.x_chart hc (by rw [hq''_im]; exact ⟨hv0, hv''_im.2⟩)).trans hchart
      have hle1 := (hb n (weldingMobius δ s'') (hw''.inside (by rw [hq''_im]; exact ⟨hv0, hv''_im.2⟩))).1
      rw [hx_eq] at hle1
      have h1 := hbase_bound (hle1.trans (by norm_num : (1 : ℝ) ≤ 4))
      calc
        ‖juliaEval n (d.raw q'')‖ ≤
            B * (4 / tipSep δ ^ 2) ^ (1 / (m : ℝ)) * Real.exp ((R1 + 1) / (m : ℝ)) *
              (n : ℝ) ^ (1 / (m : ℝ)) := h1
        _ ≤ C_hi * (n : ℝ) ^ (1 / (m : ℝ)) := by
          dsimp only [C_hi]
          rw [mul_right_comm _ (Real.exp (9 / (2 * Real.sin δ) * Real.exp (R1 + 1)))]
          exact le_mul_of_one_le_right (by positivity) hfactor_ge
    rcases le_total (-Real.pi) v''.im with hv1 | hv1
    · -- Case 2: `v''.im ∈ [-π, 0]` (outside chart `Y` via `edgeExterior`)
      have hchart : stripLift upperFixedPoint F q'' = d.raw q'' :=
        d.chart q'' ⟨hq''_re.le.trans (min_le_left _ _), by rw [hq''_im]; exact ⟨hv1, by linarith [Real.pi_pos]⟩⟩
          (hq''_re.trans_le (min_le_right _ _))
      have hy_eq : Y (weldingMobius δ s'') = d.raw q'' :=
        (hw''.y_chart hc (by rw [hq''_im]; exact ⟨hv1, hv0⟩)).trans hchart
      have hout' := hout n (hw''.outside (by rw [hq''_im]; exact ⟨hv1, hv0⟩))
      have h4 : ‖weldingMobius δ s''‖ ^ 2 ≤ 4 :=
        (pow_le_pow_left₀ (norm_nonneg _) hw''.bound 2).trans (by norm_num)
      have hle4 : ‖edgePoly δ (weldingMobius δ s'')‖ *
          ‖(juliaEval n (d.raw q'') / (weldingMobius δ s'' ^ n)) / (B : ℂ)‖ ^ m ≤ 4 := by
        have heq : (juliaEval n (d.raw q'') / (weldingMobius δ s'' ^ n)) / (B : ℂ) =
            edgeExterior Y n B (weldingMobius δ s'') := by
          rw [edgeExterior, hy_eq, div_div, mul_comm (B : ℂ)]
        rw [heq]; exact hout'.trans h4
      have h1 := hbase_bound hle4
      have hpow_bd : ‖weldingMobius δ s'' ^ n‖ ≤ Real.exp (9 / (2 * Real.sin δ) * Real.exp (R1 + 1)) := by
        rw [norm_pow]
        apply (pow_le_pow_left₀ (norm_nonneg _) hw''.large_factor n).trans
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have hs''_le : ‖s''‖ ≤ (n : ℝ)⁻¹ * Real.exp (R1 + 1) := by
          rw [show s'' = exp q'' from rfl, norm_exp, show q''.re = an + v''.re by simp [q''],
            Real.exp_add, han_exp]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [(le_abs_self v''.re).trans hv''_re])) (by positivity)
        calc
          (n : ℝ) * (9 / (2 * Real.sin δ) * ‖s''‖) ≤
              (n : ℝ) * (9 / (2 * Real.sin δ) * ((n : ℝ)⁻¹ * Real.exp (R1 + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs''_le (by positivity)) hn_pos.le
          _ = 9 / (2 * Real.sin δ) * Real.exp (R1 + 1) := by field_simp
      have hmul_eq : juliaEval n (d.raw q'') =
          (juliaEval n (d.raw q'') / (weldingMobius δ s'' ^ n)) * (weldingMobius δ s'' ^ n) :=
        (div_mul_cancel₀ _ (pow_ne_zero n hw''.ne)).symm
      rw [hmul_eq, norm_mul]
      calc
        ‖juliaEval n (d.raw q'') / (weldingMobius δ s'' ^ n)‖ * ‖weldingMobius δ s'' ^ n‖ ≤
            (B * (4 / tipSep δ ^ 2) ^ (1 / (m : ℝ)) * Real.exp ((R1 + 1) / (m : ℝ)) *
              (n : ℝ) ^ (1 / (m : ℝ))) * Real.exp (9 / (2 * Real.sin δ) * Real.exp (R1 + 1)) :=
          mul_le_mul h1 hpow_bd (norm_nonneg _) (by positivity)
        _ = C_hi * (n : ℝ) ^ (1 / (m : ℝ)) := by dsimp only [C_hi]; ring
    · -- Case 3: `v''.im ∈ [-2π, -π]` (shift up by `fullTurn`, use `exp (X W)`)
      let q_up := q'' + fullTurn
      have hqup_exp : exp q_up = s'' := by
        dsimp only [q_up, s'']; rw [exp_add, exp_fullTurn, mul_one]
      have hqup_im : q_up.im ∈ Icc 0 Real.pi := by
        dsimp only [q_up]; rw [add_im, fullTurn_im, hq''_im]
        exact ⟨by linarith [hv''_im.1], by linarith [hv1]⟩
      have hqup_re : q_up.re = q''.re := by simp [q_up]
      have hchart : stripLift upperFixedPoint F q_up = d.raw q_up :=
        d.chart q_up ⟨by rw [hqup_re]; exact hq''_re.le.trans (min_le_left _ _),
          ⟨by linarith [hqup_im.1, Real.pi_pos], hqup_im.2⟩⟩
          (by rw [hqup_re]; exact hq''_re.trans_le (min_le_right _ _))
      have harg_k : exp (tipLambda * q_up) * d.g (exp q_up) ∈ ball (0 : ℂ) rK := by
        rw [mem_ball_zero_iff, norm_mul, norm_exp, hqup_exp]
        have hre : (tipLambda * q_up).re ≤ tipLambda.re * (an + (R1 + 1)) + |tipLambda.im| * (2 * Real.pi) := by
          rw [mul_re, hqup_re, show q''.re = an + v''.re by simp [q'']]
          have h1 : tipLambda.re * (an + v''.re) ≤ tipLambda.re * (an + (R1 + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith [(le_abs_self v''.re).trans hv''_re])
              (by linarith [tipLambda_re.1])
          have h2 : -(tipLambda.im * q_up.im) ≤ |tipLambda.im| * (2 * Real.pi) := by
            have ha := neg_le_abs (tipLambda.im * q_up.im)
            rw [abs_mul] at ha
            have hqi : |q_up.im| ≤ 2 * Real.pi :=
              abs_le.mpr ⟨by linarith [hqup_im.1, Real.pi_pos], by linarith [hqup_im.2, Real.pi_pos]⟩
            exact ha.trans (mul_le_mul_of_nonneg_left hqi (abs_nonneg _))
          linarith
        exact (mul_le_mul (Real.exp_le_exp.mpr hre) hg'' (norm_nonneg _) (Real.exp_pos _).le).trans_lt hltK
      have hstep_raw : d.raw q'' = exp (d.raw q_up) := by
        have := d.raw_step (hK_sub harg_k)
        rwa [show q_up - fullTurn = q'' by dsimp [q_up]; ring] at this
      have hw_up : TipWindow δ (exp q_up) := by rwa [hqup_exp]
      have hx_eq : exp (X (weldingMobius δ s'')) = d.raw q'' := by
        rw [← hqup_exp, hw_up.x_chart hc hqup_im, hchart, hstep_raw]
      have hle1 := (hb n (weldingMobius δ s'') (by rw [← hqup_exp]; exact hw_up.inside hqup_im)).2
      rw [hx_eq] at hle1
      have h1 := hbase_bound (hle1.trans (by norm_num : (1 : ℝ) ≤ 4))
      calc
        ‖juliaEval n (d.raw q'')‖ ≤
            B * (4 / tipSep δ ^ 2) ^ (1 / (m : ℝ)) * Real.exp ((R1 + 1) / (m : ℝ)) *
              (n : ℝ) ^ (1 / (m : ℝ)) := h1
        _ ≤ C_hi * (n : ℝ) ^ (1 / (m : ℝ)) := by
          dsimp only [C_hi]
          rw [mul_right_comm _ (Real.exp (9 / (2 * Real.sin δ) * Real.exp (R1 + 1)))]
          exact le_mul_of_one_le_right (by positivity) hfactor_ge
  -- Combine `n ≥ N0` with the finitely many `1 ≤ n < N0`
  let C_fin := ∑ k ∈ Finset.range N0, ‖juliaEval k upperFixedPoint‖
  let C := max C_hi (C_fin + 1)
  have hC : 0 < C := lt_max_of_lt_left hChi_pos
  refine ⟨C, hC, fun n hn1 => ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hrpow_mono : (n : ℝ) ^ (1 / (m : ℝ)) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h1m
  by_cases hn : N0 ≤ n
  · calc
      ‖juliaEval n upperFixedPoint‖ ≤ C_hi * (n : ℝ) ^ (1 / (m : ℝ)) := hlarge n hn
      _ ≤ C * (n : ℝ) ^ (1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
      _ ≤ C * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left hrpow_mono hC.le
  · push_neg at hn
    have hle_fin : ‖juliaEval n upperFixedPoint‖ ≤ C_fin :=
      Finset.single_le_sum (f := fun k => ‖juliaEval k upperFixedPoint‖)
        (fun k _ => norm_nonneg _) (Finset.mem_range.mpr hn)
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn_ge1 hε.le
    calc
      ‖juliaEval n upperFixedPoint‖ ≤ C_fin := hle_fin
      _ ≤ C := (by linarith : C_fin ≤ C_fin + 1).trans (le_max_right _ _)
      _ = C * 1 := (mul_one _).symm
      _ ≤ C * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left h1_le_n hC.le

end
end FiniteJulia
