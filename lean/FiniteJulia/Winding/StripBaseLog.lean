import FiniteJulia.Winding.StripBaseGeometry
import FiniteJulia.Constants.RadiusBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Complex Set
open scoped ComplexConjugate

namespace FiniteJulia

private theorem sq_log_sub_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log y ^ 2 - Real.log x ^ 2 ≤ (4 / 5 : ℝ) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => Real.log t ^ 2) (2 * Real.log t / t) t := by
    convert (Real.hasDerivAt_log ht.ne').pow 2 using 1
    ring
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun t => Real.log t ^ 2)
    (fun t => 2 * Real.log t / t) hxy
    (fun t ht => (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (hx.trans ht.1))
  have hc₀ := hx.trans hc.1
  have hlog := Real.log_le_sub_one_of_pos (div_pos hc₀ (Real.exp_pos 1))
  rw [Real.log_div hc₀.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  have hmul : 2 * Real.log c / c ≤ 2 / Real.exp 1 := by
    apply (div_le_iff₀ hc₀).mpr
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith only [hlog]
  have hE : 2 / Real.exp 1 ≤ (4 / 5 : ℝ) :=
    (div_le_iff₀ (Real.exp_pos 1)).mpr (by linarith [Real.quadratic_le_exp_of_nonneg zero_le_one])
  rw [← div_le_iff₀ (sub_pos.mpr hxy), ← he]
  exact hmul.trans hE

private theorem cos_sub_le_sq_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * (Real.cos x - Real.cos y) ≤ y ^ 2 - x ^ 2 := by
  let f (t : ℝ) := t ^ 2 + 2 * Real.cos t
  have hd (t : ℝ) : HasDerivAt f (2 * t - 2 * Real.sin t) t := by
    convert ((hasDerivAt_id t).pow 2).add ((Real.hasDerivAt_cos t).const_mul 2) using 1
    simp only [id_eq]
    ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => by linarith [Real.sin_le (interior_subset ht : 0 ≤ t)])
  have he : f x ≤ f y := hm hx (hx.trans hxy) hxy
  unfold f at he
  linarith

private theorem stripBase_re_sub {L u : ℂ} (hξ : stripBaseExp L u ≠ 1) :
    (stripBase L u).re - L.re =
      -(2 * L.im * (stripBaseExp L u).im) / normSq (1 - stripBaseExp L u) := by
  rw [stripBase_formula, Complex.div_re, ← add_div]
  field_simp [(normSq_pos.mpr (sub_ne_zero.mpr hξ.symm)).ne']
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

private theorem stripBaseExp_im_angle (L u : ℂ) :
    (stripBaseExp L u).im = -(Real.exp u.re * Real.sin (Real.pi - L.im - u.im)) := by
  have hre : (u + ((L.im : ℂ) - Real.pi) * I).re = u.re := by simp [Complex.mul_re]
  have him : (u + ((L.im : ℂ) - Real.pi) * I).im = -(Real.pi - L.im - u.im) := by
    simp [Complex.mul_im]
    ring
  rw [stripBaseExp, Complex.exp_im, hre, him, Real.sin_neg, mul_neg]

private theorem sin_strip_angle_lower {L : ℂ} (h : UpperFixed L) {y : ℝ}
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ (0.71 : ℝ)) : (5 / 6 : ℝ) < Real.sin (Real.pi - L.im - y) := by
  let t := L.im + y - Real.pi / 2
  obtain ⟨hb₀, hb₁⟩ := h.im_bounds
  have hsmall : |t| ≤ (0.55 : ℝ) := by
    unfold t
    exact abs_le.mpr ⟨by linarith [Real.pi_lt_d2], by linarith [Real.pi_gt_three]⟩
  have hs : t ^ 2 ≤ (0.55 : ℝ) ^ 2 :=
    (sq_le_sq).mpr (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.55)]; exact hsmall)
  calc
    _ < 1 - t ^ 2 / 2 := by linarith only [hs]
    _ ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
    _ = _ := by
      rw [show t = Real.pi / 2 - (Real.pi - L.im - y) by dsimp [t]; ring,
        Real.cos_pi_div_two_sub]

/-- For the low part of the closed strip, the principal logarithm of the
Möbius coordinate stays strictly inside the fixed-point disk. -/
theorem UpperFixed.stripBase_log_norm_lt {L u : ℂ} (h : UpperFixed L)
    (hx : u.re ≤ 0) (hy₀ : 0 ≤ u.im) (hy₁ : u.im ≤ (0.71 : ℝ)) :
    ‖Complex.log (stripBase L u)‖ < ‖L‖ := by
  let y := u.im
  let s := Real.sin (Real.pi - L.im - y)
  let z := stripBase L u
  let R := ‖L‖
  let a := L.re
  let b := L.im
  let r := ‖z‖
  let θ := z.arg
  let c := R * Real.sin y / s
  have hR : 0 < R := zero_lt_one.trans h.one_lt
  have hsin : (5 / 6 : ℝ) < s := sin_strip_angle_lower h hy₀ hy₁
  have hs : 0 < s := (by norm_num : (0 : ℝ) < 5 / 6).trans hsin
  have hξim : (stripBaseExp L u).im = -(Real.exp u.re * s) := stripBaseExp_im_angle L u
  have hξ : stripBaseExp L u ≠ 1 := by
    intro he
    rw [he, Complex.one_im] at hξim
    exact (neg_ne_zero.mpr (mul_pos (Real.exp_pos _) hs).ne') hξim.symm
  have hyπ : y < Real.pi := hy₁.trans_lt (by linarith [Real.pi_gt_three])
  have hsin₀ : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy₀ hyπ.le
  have hc : c ≤ (6 / 5 : ℝ) := by
    apply (div_le_iff₀ hs).mpr
    have hR' : R < 11 / 8 := h.radius_lt_eleven_eighths
    have hsy : Real.sin y ≤ (0.71 : ℝ) := (Real.sin_le hy₀).trans hy₁
    calc
      R * Real.sin y ≤ (11 / 8 : ℝ) * 0.71 :=
        mul_le_mul hR'.le hsy hsin₀ (by norm_num)
      _ ≤ (6 / 5 : ℝ) * s := by linarith [hsin]
  have hden := normSq_pos.mpr (sub_ne_zero.mpr hξ.symm)
  have hReal : z.re - a = 2 * b * Real.exp u.re * s / normSq (1 - stripBaseExp L u) := by
    rw [stripBase_re_sub hξ, hξim]
    ring
  have hzDiff : 0 < z.re - a := by
    rw [hReal]
    exact div_pos (mul_pos (mul_pos (mul_pos zero_lt_two h.pos) (Real.exp_pos _)) hs) hden
  have hCircle : r ^ 2 - R ^ 2 = 2 * c * (z.re - a) := by
    have hgap := h.stripBase_norm_square_gap hξ
    change (r ^ 2 - R ^ 2) * normSq (1 - stripBaseExp L u) =
      4 * b * (R * Real.exp u.re * Real.sin y) at hgap
    rw [hReal]
    unfold c
    field_simp [hs.ne', hden.ne']
    linear_combination hgap
  have hrR : R ≤ r := by
    by_contra! hr'
    have hyW : u.im ≤ stripWidth L := by
      unfold stripWidth
      linarith [h.lt, Real.pi_gt_three]
    exact hyπ.not_gt ((h.stripBase_norm_lt_iff hy₀ hyW hξ).mp hr')
  have hr : 0 < r := hR.trans_le hrR
  have hzIm : 0 ≤ z.im := by
    rcases hx.eq_or_lt with he | he
    · exact (h.stripBase_im_eq_zero he hξ).ge
    · exact (show 0 < z.im from h.stripBase_mem_upperPlane he).le
  have hθ₀ : 0 ≤ θ := arg_nonneg_iff.mpr hzIm
  have hθ₁ : θ ≤ Real.pi := arg_le_pi z
  have hcosz : r * Real.cos θ = z.re := norm_mul_cos_arg z
  have hcosL : R * Real.cos b = a := by
    have he : Real.exp L.re = ‖L‖ := (Complex.norm_exp L).symm.trans (congrArg norm h.fixed)
    change ‖L‖ * Real.cos L.im = L.re
    rw [← he, ← Complex.exp_re, h.fixed]
  have hcos : (5 / 6 : ℝ) * (r - R) ≤ 2 * (Real.cos θ - Real.cos b) := by
    have hB : r ^ 2 - R ^ 2 ≤ (12 / 5 : ℝ) * (r * Real.cos θ - R * Real.cos b) := by
      rw [hcosz, hcosL, hCircle]
      exact mul_le_mul_of_nonneg_right (by linarith [hc]) hzDiff.le
    have hbSq : (1.336 : ℝ) ^ 2 < b ^ 2 :=
      pow_lt_pow_left₀ h.im_bounds.1 (by norm_num) (by decide : 2 ≠ 0)
    have hRSq : R ^ 2 < (11 / 8 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h.radius_lt_eleven_eighths hR.le (by decide : 2 ≠ 0)
    have hR_eq : R ^ 2 = a ^ 2 + b ^ 2 := by
      rw [show R = ‖L‖ from rfl, Complex.sq_norm, Complex.normSq_apply]
      ring
    have ha : a < 1 / 2 := by
      by_contra! ha'
      have haSq : (1 / 2 : ℝ) ^ 2 ≤ a ^ 2 :=
        pow_le_pow_left₀ (by norm_num) ha' 2
      linarith only [haSq, hRSq, hR_eq, hbSq]
    have hplus : 0 ≤ (r - R) * (R ^ 2 - (12 / 5 : ℝ) * (R * Real.cos b)) := by
      rw [hcosL]
      exact mul_nonneg (sub_nonneg.mpr hrR) (by linarith only [ha, hbSq, hR_eq, sq_nonneg a])
    have hgap : 0 ≤ ((12 / 5 : ℝ) * (r * Real.cos θ - R * Real.cos b) -
        (r ^ 2 - R ^ 2)) * R := mul_nonneg (sub_nonneg.mpr hB) hR.le
    apply (mul_le_mul_iff_of_pos_right (mul_pos hr hR)).mp
    linarith only [hplus, hgap]
  have hstrict : 0 < Real.cos θ - Real.cos b := by
    rcases hrR.eq_or_lt with he | he
    · have hc' := hcosz
      rw [← he] at hc'
      have hmul : 0 < R * (Real.cos θ - Real.cos b) := by
        rw [mul_sub, hc', hcosL]
        exact hzDiff
      exact (mul_pos_iff_of_pos_left hR).mp hmul
    · have hp := mul_pos (by norm_num : (0 : ℝ) < 5 / 6) (sub_pos.mpr he)
      linarith only [hp, hcos]
  have hθlt : θ < b := by
    by_contra! he
    exact (sub_pos.mp hstrict).not_ge (Real.cos_le_cos_of_nonneg_of_le_pi h.pos.le hθ₁ he)
  have hangle := cos_sub_le_sq_sub hθ₀ hθlt.le
  have hlogR : Real.log R = a := by
    change Real.log ‖L‖ = L.re
    rw [← congrArg norm h.fixed, Complex.norm_exp, Real.log_exp]
  have hradial := sq_log_sub_le hR hrR
  rw [hlogR] at hradial
  have hgoal : Real.log r ^ 2 + θ ^ 2 < a ^ 2 + b ^ 2 := by
    rcases hrR.eq_or_lt with hrE | hrL
    · have hg := pow_lt_pow_left₀ hθlt hθ₀ (by decide : 2 ≠ 0)
      rw [← hrE, hlogR]
      linarith only [hg]
    · linarith only [hangle, hradial, hcos, sub_pos.mpr hrL]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.log_re, Complex.log_im]
  simpa only [r, z, θ, a, b, pow_two] using hgoal

end FiniteJulia
