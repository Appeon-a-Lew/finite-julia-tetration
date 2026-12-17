import FiniteJulia.Strip.StripLinearization
import FiniteJulia.Strip.ClosedStrip
import FiniteJulia.Strip.StripSlices

open Complex Set
open scoped ComplexConjugate

namespace FiniteJulia

noncomputable section

/-- The exponential variable in the Möbius expression for the strip map. -/
def stripBaseExp (L u : ℂ) : ℂ :=
  exp (u + ((L.im : ℂ) - Real.pi) * I)

theorem stripBase_formula (L u : ℂ) :
    stripBase L u = (L - conj L * stripBaseExp L u) / (1 - stripBaseExp L u) := rfl

private theorem stripBase_shift_re (L u : ℂ) :
    (u + ((L.im : ℂ) - Real.pi) * I).re = u.re := by
  simp [Complex.mul_re]

private theorem stripBase_shift_im (L u : ℂ) :
    (u + ((L.im : ℂ) - Real.pi) * I).im = u.im + L.im - Real.pi := by
  simp [Complex.mul_im]
  ring

theorem stripBaseExp_norm (L u : ℂ) : ‖stripBaseExp L u‖ = Real.exp u.re := by
  rw [stripBaseExp, norm_exp, stripBase_shift_re]

private theorem stripBaseExp_hasDerivAt (L u : ℂ) :
    HasDerivAt (stripBaseExp L) (stripBaseExp L u) u := by
  simpa only [stripBaseExp, mul_one] using
    (Complex.hasDerivAt_exp (u + ((L.im : ℂ) - Real.pi) * I)).comp u
      ((hasDerivAt_id u).add_const (((L.im : ℂ) - Real.pi) * I))

private theorem stripBaseExp_analyticAt (L u : ℂ) : AnalyticAt ℂ (stripBaseExp L) u := by
  unfold stripBaseExp
  exact analyticAt_cexp.comp' (analyticAt_id.fun_add analyticAt_const)

theorem stripBaseExp_ne_one_of_re_neg {L u : ℂ} (hu : u.re < 0) :
    stripBaseExp L u ≠ 1 := by
  intro he
  have hn := stripBaseExp_norm L u
  rw [he, norm_one] at hn
  exact (Real.exp_lt_one_iff.mpr hu).ne hn.symm

private theorem stripBase_den_ne_zero {L u : ℂ} (hξ : stripBaseExp L u ≠ 1) :
    1 - stripBaseExp L u ≠ 0 := sub_ne_zero.mpr hξ.symm

theorem stripBase_analyticAt {L u : ℂ} (hξ : stripBaseExp L u ≠ 1) :
    AnalyticAt ℂ (stripBase L) u := by
  have hh := stripBaseExp_analyticAt L u
  simpa only [stripBase_formula] using
    (analyticAt_const.fun_sub (analyticAt_const.fun_mul hh)).div
      (analyticAt_const.fun_sub hh) (stripBase_den_ne_zero hξ)

theorem stripBase_hasDerivAt {L u : ℂ} (hξ : stripBaseExp L u ≠ 1) :
    HasDerivAt (stripBase L) ((L - conj L) * stripBaseExp L u / (1 - stripBaseExp L u)^2) u := by
  have hh := stripBaseExp_hasDerivAt L u
  convert ((hasDerivAt_const u L).sub (hh.const_mul (conj L))).div
    ((hasDerivAt_const u (1 : ℂ)).sub hh) (stripBase_den_ne_zero hξ) using 1
  simp only [Pi.sub_apply]
  ring

private theorem UpperFixed.sub_conj_ne_zero {L : ℂ} (h : UpperFixed L) : L - conj L ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at hi
  linarith [h.pos]

theorem UpperFixed.stripBase_deriv_ne {L u : ℂ} (h : UpperFixed L) (hξ : stripBaseExp L u ≠ 1) :
    deriv (stripBase L) u ≠ 0 := by
  rw [(stripBase_hasDerivAt hξ).deriv]
  exact div_ne_zero (mul_ne_zero h.sub_conj_ne_zero (exp_ne_zero _))
    (pow_ne_zero _ (stripBase_den_ne_zero hξ))

private theorem stripBase_im_formula (L u : ℂ) :
    (stripBase L u).im = L.im * (1 - ‖stripBaseExp L u‖^2) / normSq (1 - stripBaseExp L u) := by
  rw [stripBase_formula, Complex.div_im, ← sub_div, Complex.sq_norm]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

private theorem stripBase_re_formula {L u : ℂ} (hξ : stripBaseExp L u ≠ 1) :
    (stripBase L u).re =
      L.re - 2 * L.im * (stripBaseExp L u).im / normSq (1 - stripBaseExp L u) := by
  rw [stripBase_formula, Complex.div_re, ← add_div]
  field_simp [(normSq_pos.mpr (stripBase_den_ne_zero hξ)).ne']
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

theorem UpperFixed.stripBase_mem_upperPlane {L u : ℂ} (h : UpperFixed L) (hu : u.re < 0) :
    stripBase L u ∈ upperPlane := by
  have hξ : stripBaseExp L u ≠ 1 := stripBaseExp_ne_one_of_re_neg hu
  have hnorm : ‖stripBaseExp L u‖ < 1 := by
    rw [stripBaseExp_norm]
    exact Real.exp_lt_one_iff.mpr hu
  change 0 < (stripBase L u).im
  rw [stripBase_im_formula L u]
  refine div_pos (mul_pos h.pos (sub_pos.mpr ?_)) (normSq_pos.mpr (stripBase_den_ne_zero hξ))
  simpa only [one_pow] using pow_lt_pow_left₀ hnorm (norm_nonneg _) (by decide : 2 ≠ 0)

theorem UpperFixed.stripBase_im_eq_zero {L u : ℂ} (_h : UpperFixed L)
    (hu : u.re = 0) (_hξ : stripBaseExp L u ≠ 1) : (stripBase L u).im = 0 := by
  rw [stripBase_im_formula L u, stripBaseExp_norm, hu]
  simp

private theorem stripBase_shift_im_bounds {L u : ℂ} (h : UpperFixed L)
    (hy₀ : 0 ≤ u.im) (hy₁ : u.im ≤ stripWidth L) :
    -Real.pi < (u + ((L.im : ℂ) - Real.pi) * I).im ∧
      (u + ((L.im : ℂ) - Real.pi) * I).im ≤ Real.pi := by
  rw [stripBase_shift_im]
  dsimp only [stripWidth] at hy₁
  constructor <;> linarith [h.pos]

private theorem stripBaseExp_pole (L : ℂ) :
    stripBaseExp L (atHeight 0 (Real.pi - L.im)) = 1 := by
  have he : atHeight 0 (Real.pi - L.im) + ((L.im : ℂ) - Real.pi) * I = 0 := by
    apply Complex.ext
    · rw [stripBase_shift_re, atHeight_re, Complex.zero_re]
    · rw [stripBase_shift_im, atHeight_im, Complex.zero_im]
      ring
  rw [stripBaseExp, he, exp_zero]

theorem UpperFixed.stripBaseExp_eq_one_iff {L u : ℂ} (h : UpperFixed L) (hu : u ∈ closedStrip L) :
    stripBaseExp L u = 1 ↔ u = atHeight 0 (Real.pi - L.im) := by
  constructor
  · intro he
    have hb := stripBase_shift_im_bounds h hu.2.1 hu.2.2
    have hz := Complex.log_exp hb.1 hb.2
    rw [show exp (u + ((L.im : ℂ) - Real.pi) * I) = 1 from he, log_one] at hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    rw [Complex.zero_re, stripBase_shift_re] at hre
    rw [Complex.zero_im, stripBase_shift_im] at him
    apply Complex.ext
    · simpa using hre.symm
    · rw [atHeight_im]
      linarith
  · rintro rfl
    exact stripBaseExp_pole L

private theorem stripBase_inv_formula (L u : ℂ) :
    (stripBase L u)⁻¹ = (1 - stripBaseExp L u) / (L - conj L * stripBaseExp L u) := by
  rw [stripBase_formula, inv_div]

theorem UpperFixed.stripBase_inv_hasDerivAt_pole {L : ℂ} (h : UpperFixed L) :
    HasDerivAt (fun u => (stripBase L u)⁻¹) (-(L - conj L)⁻¹)
      (atHeight 0 (Real.pi - L.im)) := by
  let p := atHeight 0 (Real.pi - L.im)
  have hξ : stripBaseExp L p = 1 := stripBaseExp_pole L
  have hh := stripBaseExp_hasDerivAt L p
  have hden : L - conj L * stripBaseExp L p ≠ 0 := by
    simpa only [hξ, mul_one] using h.sub_conj_ne_zero
  convert ((hasDerivAt_const p (1 : ℂ)).sub hh).div
    ((hasDerivAt_const p L).sub (hh.const_mul (conj L))) hden using 1
  · ext w
    exact stripBase_inv_formula L w
  · simp only [Pi.sub_apply, hξ, mul_one, sub_self, zero_sub]
    field_simp [h.sub_conj_ne_zero]
    ring

theorem UpperFixed.stripBase_simple_pole {L : ℂ} (h : UpperFixed L) :
    let p := atHeight 0 (Real.pi - L.im)
    AnalyticAt ℂ (fun u => (stripBase L u)⁻¹) p ∧ (stripBase L p)⁻¹ = 0 ∧
      deriv (fun u => (stripBase L u)⁻¹) p ≠ 0 := by
  let p := atHeight 0 (Real.pi - L.im)
  have hξ : stripBaseExp L p = 1 := stripBaseExp_pole L
  have hh := stripBaseExp_analyticAt L p
  have hden : L - conj L * stripBaseExp L p ≠ 0 := by
    simpa only [hξ, mul_one] using h.sub_conj_ne_zero
  refine ⟨?_, by rw [stripBase_inv_formula, hξ, sub_self, zero_div], ?_⟩
  · simpa only [stripBase_inv_formula] using
      (analyticAt_const.fun_sub hh).div (analyticAt_const.fun_sub (analyticAt_const.fun_mul hh))
        hden
  · rw [h.stripBase_inv_hasDerivAt_pole.deriv]
    exact neg_ne_zero.mpr (inv_ne_zero h.sub_conj_ne_zero)

private theorem stripBaseExp_zero_point {L : ℂ} (h : UpperFixed L) :
    stripBaseExp L (atHeight 0 (Real.pi + L.im)) = L / conj L := by
  have he : atHeight 0 (Real.pi + L.im) + ((L.im : ℂ) - Real.pi) * I = L - conj L := by
    apply Complex.ext
    · simp only [stripBase_shift_re, atHeight_re, Complex.sub_re, Complex.conj_re, sub_self]
    · rw [stripBase_shift_im, atHeight_im, Complex.sub_im, Complex.conj_im]
      ring
  rw [stripBaseExp, he, exp_sub, exp_conj, h.fixed]

theorem UpperFixed.stripBase_zero {L : ℂ} (h : UpperFixed L) :
    stripBase L (atHeight 0 (Real.pi + L.im)) = 0 := by
  have hL : L ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h.one_lt)
  have hc : conj L ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hL
  rw [stripBase_formula, stripBaseExp_zero_point h, mul_div_cancel₀ _ hc, sub_self, zero_div]

theorem UpperFixed.stripBase_eq_zero_iff {L u : ℂ} (h : UpperFixed L)
    (hu : u ∈ closedStrip L) (hξ : stripBaseExp L u ≠ 1) :
    stripBase L u = 0 ↔ u = atHeight 0 (Real.pi + L.im) := by
  constructor
  · intro hz
    have hL : L ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h.one_lt)
    have hc : conj L ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hL
    rw [stripBase_formula, div_eq_zero_iff] at hz
    have he := (sub_eq_zero.mp (hz.resolve_right (stripBase_den_ne_zero hξ))).symm
    have hratio : stripBaseExp L u = L / conj L :=
      (eq_div_iff hc).mpr (by simpa only [mul_comm] using he)
    have hp := stripBase_shift_im_bounds h hu.2.1 hu.2.2
    have hother : -Real.pi < (L - conj L).im ∧ (L - conj L).im ≤ Real.pi := by
      rw [Complex.sub_im, Complex.conj_im]
      constructor <;> linarith [h.pos, h.lt, Real.pi_pos]
    have hE : exp (u + ((L.im : ℂ) - Real.pi) * I) = exp (L - conj L) :=
      hratio.trans (by rw [Complex.exp_sub, Complex.exp_conj, h.fixed])
    have hd := (Complex.log_exp hp.1 hp.2).symm.trans
      ((congrArg Complex.log hE).trans (Complex.log_exp hother.1 hother.2))
    have hre := congrArg Complex.re hd
    have him := congrArg Complex.im hd
    rw [stripBase_shift_re, Complex.sub_re, Complex.conj_re, sub_self] at hre
    rw [stripBase_shift_im, Complex.sub_im, Complex.conj_im] at him
    apply Complex.ext
    · simpa only [atHeight_re] using hre
    · rw [atHeight_im]
      linarith
  · rintro rfl
    exact h.stripBase_zero

theorem UpperFixed.stripBase_re_lt_iff {L u : ℂ} (h : UpperFixed L)
    (hy₀ : 0 ≤ u.im) (hy₁ : u.im ≤ stripWidth L) (hξ : stripBaseExp L u ≠ 1) :
    (stripBase L u).re < L.re ↔ Real.pi - L.im < u.im ∧ u.im < stripWidth L := by
  let θ := (u + ((L.im : ℂ) - Real.pi) * I).im
  have hθ := stripBase_shift_im_bounds h hy₀ hy₁
  rw [stripBase_re_formula hξ, sub_lt_self_iff,
    div_pos_iff_of_pos_right (normSq_pos.mpr (stripBase_den_ne_zero hξ)),
    mul_pos_iff_of_pos_left (mul_pos zero_lt_two h.pos)]
  rw [stripBaseExp, Complex.exp_im, mul_pos_iff_of_pos_left (Real.exp_pos _)]
  change 0 < Real.sin θ ↔ _
  have hθeq : θ = u.im + L.im - Real.pi := stripBase_shift_im L u
  have hθlo : -Real.pi < θ := hθ.1
  have hθhi : θ ≤ Real.pi := hθ.2
  constructor
  · intro hs
    have hp : 0 < θ := lt_of_not_ge fun he =>
      hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le he hθlo.le)
    have hlt : θ < Real.pi := hθhi.lt_of_ne fun he => by rw [he, Real.sin_pi] at hs; exact hs.false
    rw [stripWidth]
    constructor <;> linarith only [hθeq, hp, hlt]
  · intro hy
    have hw : u.im < 2 * Real.pi - L.im := hy.2
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith only [hy.1, hθeq])
      (by linarith only [hw, hθeq])

private theorem stripBase_norm_square_algebra {L u : ℂ} (hξ : stripBaseExp L u ≠ 1) :
    (‖stripBase L u‖ ^ 2 - ‖L‖ ^ 2) * normSq (1 - stripBaseExp L u) =
      4 * L.im * (L.im * (stripBaseExp L u).re - L.re * (stripBaseExp L u).im) := by
  rw [Complex.sq_norm, Complex.sq_norm, stripBase_formula, sub_mul, Complex.normSq_div,
    div_mul_cancel₀ _ (normSq_pos.mpr (stripBase_den_ne_zero hξ)).ne']
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

theorem UpperFixed.stripBase_norm_square_gap {L u : ℂ} (h : UpperFixed L)
    (hξ : stripBaseExp L u ≠ 1) :
    (‖stripBase L u‖ ^ 2 - ‖L‖ ^ 2) * normSq (1 - stripBaseExp L u) =
      4 * L.im * (‖L‖ * Real.exp u.re * Real.sin u.im) := by
  rw [stripBase_norm_square_algebra hξ]
  congr 1
  have hn : Real.exp L.re = ‖L‖ := (Complex.norm_exp L).symm.trans (congrArg norm h.fixed)
  have hre : L.re = ‖L‖ * Real.cos L.im := by
    rw [← hn, ← Complex.exp_re, h.fixed]
  have him : L.im = ‖L‖ * Real.sin L.im := by
    rw [← hn, ← Complex.exp_im, h.fixed]
  let θ := u.im + L.im - Real.pi
  have hξr : (stripBaseExp L u).re = Real.exp u.re * Real.cos θ := by
    rw [stripBaseExp, Complex.exp_re, stripBase_shift_re, stripBase_shift_im]
  have hξi : (stripBaseExp L u).im = Real.exp u.re * Real.sin θ := by
    rw [stripBaseExp, Complex.exp_im, stripBase_shift_re, stripBase_shift_im]
  calc
    _ = ‖L‖ * Real.exp u.re * (Real.sin L.im * Real.cos θ - Real.cos L.im * Real.sin θ) := by
      rw [hξr, hξi]
      nth_rw 1 [him, hre]
      ring
    _ = _ := by
      rw [← Real.sin_sub, show L.im - θ = Real.pi - u.im by dsimp [θ]; ring, Real.sin_pi_sub]

theorem UpperFixed.stripBase_norm_lt_iff {L u : ℂ} (h : UpperFixed L)
    (hy₀ : 0 ≤ u.im) (hy₁ : u.im ≤ stripWidth L) (hξ : stripBaseExp L u ≠ 1) :
    ‖stripBase L u‖ < ‖L‖ ↔ Real.pi < u.im := by
  have hden := normSq_pos.mpr (stripBase_den_ne_zero hξ)
  have hR := zero_lt_one.trans h.one_lt
  have hs : ‖stripBase L u‖ < ‖L‖ ↔ Real.sin u.im < 0 := by
    rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le (by decide : 2 ≠ 0), ← sub_neg]
    calc
      _ ↔ (‖stripBase L u‖ ^ 2 - ‖L‖ ^ 2) * normSq (1 - stripBaseExp L u) < 0 := by
        simpa only [zero_mul] using (mul_lt_mul_iff_of_pos_right hden :
          (‖stripBase L u‖ ^ 2 - ‖L‖ ^ 2) * normSq (1 - stripBaseExp L u) <
            (0 : ℝ) * normSq (1 - stripBaseExp L u) ↔ ‖stripBase L u‖ ^ 2 - ‖L‖ ^ 2 < 0).symm
      _ ↔ _ := by
        rw [h.stripBase_norm_square_gap hξ, ← mul_assoc]
        have hc : 0 < (4 * L.im) * (‖L‖ * Real.exp u.re) :=
          mul_pos (mul_pos (by norm_num) h.pos) (mul_pos hR (Real.exp_pos _))
        simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left hc :
          ((4 * L.im) * (‖L‖ * Real.exp u.re)) * Real.sin u.im <
            ((4 * L.im) * (‖L‖ * Real.exp u.re)) * 0 ↔ Real.sin u.im < 0)
  rw [hs]
  constructor
  · intro hs'
    exact lt_of_not_ge fun he => hs'.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi hy₀ he)
  · intro hy
    have hy' : u.im - Real.pi < Real.pi := by
      dsimp only [stripWidth] at hy₁
      linarith [h.pos]
    have hs' := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hy) hy'
    rw [Real.sin_sub_pi] at hs'
    exact neg_pos.mp hs'

end

end FiniteJulia
