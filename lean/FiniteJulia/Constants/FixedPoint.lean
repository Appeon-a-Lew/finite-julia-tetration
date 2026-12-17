import FiniteJulia.Estimates.Orbit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The exponential fixed point in the first quadrant

For a fixed point with imaginary part `b ∈ (0, π/2)`, the imaginary part equation
forces the norm to be `b / sin b`. The real part is then `b * cos b / sin b`.
The norm is strictly increasing in `b` and the real part is strictly decreasing,
so their relation `b / sin b = exp (b * cos b / sin b)` determines the fixed point.
-/

open Set

namespace FiniteJulia

noncomputable section

private def fixedPointReal (b : ℝ) : ℝ := b * Real.cos b / Real.sin b

private def fixedPointNorm (b : ℝ) : ℝ := b / Real.sin b

private def fixedPointEquation (b : ℝ) : ℝ :=
  fixedPointNorm b - Real.exp (fixedPointReal b)

private theorem sin_pos_on_fixedPointInterval {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) (Real.pi / 2)) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt (half_lt_self Real.pi_pos))

private theorem fixedPointReal_continuousOn :
    ContinuousOn fixedPointReal (Ioc 0 (Real.pi / 2)) :=
  (continuous_id.mul Real.continuous_cos).continuousOn.div Real.continuous_sin.continuousOn
    (fun _ hx => (sin_pos_on_fixedPointInterval hx).ne')

private theorem fixedPointNorm_continuousOn :
    ContinuousOn fixedPointNorm (Ioc 0 (Real.pi / 2)) :=
  continuous_id.continuousOn.div Real.continuous_sin.continuousOn
    (fun _ hx => (sin_pos_on_fixedPointInterval hx).ne')

private theorem fixedPointReal_strictAntiOn :
    StrictAntiOn fixedPointReal (Ioc 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc ..) fixedPointReal_continuousOn ?_
  intro x hx
  have hx' := interior_subset hx
  have hs := sin_pos_on_fixedPointInterval hx'
  have hd := (((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)).div
    (Real.hasDerivAt_sin x) hs.ne').deriv
  change deriv (id * Real.cos / Real.sin) x < 0
  rw [hd]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hs)
  simp only [Pi.mul_apply, id_eq, one_mul]
  have hprod := mul_le_mul_of_nonneg_left (Real.cos_le_one x) hs.le
  have hsum := congrArg (x * ·) (Real.sin_sq_add_cos_sq x)
  nlinarith [Real.sin_lt hx'.1]

private theorem fixedPointNorm_strictMonoOn :
    StrictMonoOn fixedPointNorm (Ioc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc ..) fixedPointNorm_continuousOn ?_
  intro x hx
  rw [interior_Ioc] at hx
  have hs := sin_pos_on_fixedPointInterval (show x ∈ Ioc 0 (Real.pi / 2) from ⟨hx.1, hx.2.le⟩)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have htan := Real.lt_tan hx.1 hx.2
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at htan
  have hd := ((hasDerivAt_id x).div (Real.hasDerivAt_sin x) hs.ne').deriv
  change 0 < deriv (id / Real.sin) x
  rw [hd]
  exact div_pos (by simpa only [id_eq, one_mul] using sub_pos.mpr htan) (sq_pos_of_pos hs)

private theorem fixedPointEquation_strictMonoOn :
    StrictMonoOn fixedPointEquation (Ioc 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  unfold fixedPointEquation
  exact sub_lt_sub (fixedPointNorm_strictMonoOn hx hy hxy)
    (Real.exp_lt_exp.mpr (fixedPointReal_strictAntiOn hx hy hxy))

private theorem sin_cubic_lower {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hmono : MonotoneOn (fun t : ℝ => Real.sin t - (t - t ^ 3 / 6)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · fun_prop
    · fun_prop
    · intro t _
      have hd := ((Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6))).deriv
      have hd' : deriv (fun t : ℝ => Real.sin t - (t - t ^ 3 / 6)) t = _ := hd
      rw [hd']
      norm_num
      linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp only [Real.sin_zero, zero_pow (by decide : 3 ≠ 0), zero_div, sub_zero] at h
  exact sub_nonneg.mp h

private theorem lower_im_mem : (6 / 5 : ℝ) ∈ Ioc 0 (Real.pi / 2) :=
  ⟨by norm_num, by linarith [Real.pi_gt_three]⟩

-- This rational endpoint also gives the lower bound on the imaginary part.
private theorem fixedPointEquation_lower : fixedPointEquation (6 / 5) < 0 := by
  have hs := sin_pos_on_fixedPointInterval lower_im_mem
  have hs' := sin_cubic_lower (x := 6 / 5) (by norm_num)
  have hc := Real.one_sub_sq_div_two_le_cos (x := 6 / 5)
  have hmul := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (fixedPointReal (6 / 5))) hs.le
  have hcancel : fixedPointReal (6 / 5) * Real.sin (6 / 5) = 6 / 5 * Real.cos (6 / 5) :=
    div_mul_cancel₀ _ hs.ne'
  rw [add_mul, one_mul, hcancel] at hmul
  unfold fixedPointEquation fixedPointNorm
  apply sub_neg.mpr ((div_lt_iff₀ hs).mpr _)
  linarith

private theorem fixedPointEquation_upper : 0 < fixedPointEquation (Real.pi / 2) := by
  simpa [fixedPointEquation, fixedPointReal, fixedPointNorm] using
    (show 0 < Real.pi / 2 - 1 by linarith [Real.pi_gt_three])

private theorem fixedPointReal_lower_lt_cos : fixedPointReal (6 / 5) < Real.cos 1 := by
  have hs := sin_pos_on_fixedPointInterval lower_im_mem
  have hs' := sin_cubic_lower (x := 6 / 5) (by norm_num)
  have hh := sin_cubic_lower (x := 3 / 5) (by norm_num)
  have hc₁ : (1 / 2 : ℝ) ≤ Real.cos 1 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := 1)
    norm_num at h ⊢
    exact h
  have hc₂ : Real.cos (6 / 5) ≤ 3 / 8 := by
    rw [show (6 / 5 : ℝ) = 2 * (3 / 5) by norm_num, Real.cos_two_mul']
    have hh' : (141 / 250 : ℝ) ≤ Real.sin (3 / 5) := by linarith
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 141 / 250) hh' 2
    linarith [Real.sin_sq_add_cos_sq (3 / 5)]
  refine lt_of_lt_of_le ?_ hc₁
  apply (div_lt_iff₀ hs).mpr
  linarith

private theorem fixedPoint_components {L : ℂ} (hL : Complex.exp L = L)
    (him : 0 < L.im) (hpi : L.im < Real.pi / 2) :
    L.re = fixedPointReal L.im ∧ ‖L‖ = fixedPointNorm L.im ∧ fixedPointEquation L.im = 0 := by
  have hs := sin_pos_on_fixedPointInterval (show L.im ∈ Ioc 0 (Real.pi / 2) from ⟨him, hpi.le⟩)
  have hRe := (Complex.exp_re (x := L)).symm.trans (congrArg Complex.re hL)
  have hIm := (Complex.exp_im (x := L)).symm.trans (congrArg Complex.im hL)
  have hExp : Real.exp L.re = fixedPointNorm L.im := (eq_div_iff hs.ne').mpr hIm
  have hReal : L.re = fixedPointReal L.im := by
    rw [← hRe, hExp]
    unfold fixedPointNorm fixedPointReal
    ring
  have hNorm : ‖L‖ = fixedPointNorm L.im :=
    (congrArg norm hL.symm).trans ((Complex.norm_exp L).trans hExp)
  refine ⟨hReal, hNorm, ?_⟩
  rw [fixedPointEquation, ← hReal, hExp, sub_self]

/-- The exponential map has a fixed point with imaginary part between zero and π/2. -/
theorem exists_fixedPoint : ∃ L : ℂ, Complex.exp L = L ∧ 0 < L.im ∧ L.im < Real.pi / 2 := by
  have hinterval : Icc (6 / 5 : ℝ) (Real.pi / 2) ⊆ Ioc 0 (Real.pi / 2) :=
    fun _ hx => ⟨lower_im_mem.1.trans_le hx.1, hx.2⟩
  have hcts : ContinuousOn fixedPointEquation (Icc (6 / 5) (Real.pi / 2)) :=
    (fixedPointNorm_continuousOn.sub
      (Real.continuous_exp.comp_continuousOn fixedPointReal_continuousOn)).mono hinterval
  obtain ⟨b, hb, heq⟩ :=
    intermediate_value_Icc lower_im_mem.2 hcts ⟨fixedPointEquation_lower.le,
      fixedPointEquation_upper.le⟩
  have hb₀ := (hinterval hb).1
  have hb₁ : b < Real.pi / 2 := lt_of_le_of_ne hb.2 (fun h => by
    rw [h] at heq
    exact fixedPointEquation_upper.ne' heq)
  have hExp : Real.exp (fixedPointReal b) = fixedPointNorm b := (sub_eq_zero.mp heq).symm
  refine ⟨⟨fixedPointReal b, b⟩, ?_, hb₀, hb₁⟩
  apply Complex.ext
  · rw [Complex.exp_re]
    change Real.exp (fixedPointReal b) * Real.cos b = fixedPointReal b
    rw [hExp]
    unfold fixedPointNorm fixedPointReal
    ring
  · rw [Complex.exp_im]
    change Real.exp (fixedPointReal b) * Real.sin b = b
    rw [hExp, fixedPointNorm, div_mul_cancel₀ _ (sin_pos_on_fixedPointInterval (hinterval hb)).ne']

/-- Within this imaginary interval, the exponential fixed point is unique. -/
theorem fixedPoint_unique {L M : ℂ} (hL : Complex.exp L = L) (hM : Complex.exp M = M)
    (hL₀ : 0 < L.im) (hL₁ : L.im < Real.pi / 2)
    (hM₀ : 0 < M.im) (hM₁ : M.im < Real.pi / 2) : L = M := by
  obtain ⟨hLre, _, hLeq⟩ := fixedPoint_components hL hL₀ hL₁
  obtain ⟨hMre, _, hMeq⟩ := fixedPoint_components hM hM₀ hM₁
  have him : L.im = M.im :=
    fixedPointEquation_strictMonoOn.injOn ⟨hL₀, hL₁.le⟩ ⟨hM₀, hM₁.le⟩ (hLeq.trans hMeq.symm)
  exact Complex.ext (by rw [hLre, hMre, him]) him

private theorem fixedPoint_im_gt_lower {L : ℂ} (hL : Complex.exp L = L)
    (him : 0 < L.im) (hpi : L.im < Real.pi / 2) : 6 / 5 < L.im := by
  have heq := (fixedPoint_components hL him hpi).2.2
  by_contra! h
  have hle := fixedPointEquation_strictMonoOn.monotoneOn
    ⟨him, hpi.le⟩ lower_im_mem h
  exact (not_le_of_gt fixedPointEquation_lower) (heq ▸ hle)

/-- The exponential fixed point satisfies the real-part and norm bounds for finite orbit exit. -/
theorem fixedPoint_bounds {L : ℂ} (hL : Complex.exp L = L) (him : 0 < L.im)
    (hpi : L.im < Real.pi / 2) : 0 < L.re ∧ L.re < Real.cos 1 ∧ ‖L‖ < Real.pi / 2 := by
  have hmem : L.im ∈ Ioc 0 (Real.pi / 2) := ⟨him, hpi.le⟩
  obtain ⟨hRe, hNorm, _⟩ := fixedPoint_components hL him hpi
  refine ⟨?_, ?_, ?_⟩
  · rw [hRe, fixedPointReal]
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi⟩
    exact div_pos (mul_pos him hc) (sin_pos_on_fixedPointInterval hmem)
  · rw [hRe]
    exact (fixedPointReal_strictAntiOn lower_im_mem hmem
      (fixedPoint_im_gt_lower hL him hpi)).trans fixedPointReal_lower_lt_cos
  · have h := fixedPointNorm_strictMonoOn hmem ⟨Real.pi_div_two_pos, le_rfl⟩ hpi
    rw [hNorm]
    simpa only [fixedPointNorm, Real.sin_pi_div_two, div_one] using h

/-- The parameters determined by the exponential fixed point give a decay exponent above one. -/
theorem fixedPoint_rho_gt_one {L : ℂ} (hL : Complex.exp L = L) (him : 0 < L.im)
    (hpi : L.im < Real.pi / 2) :
    1 < rho (2 * Real.pi * L.im / ‖L‖ ^ 2) (Real.pi / (Real.pi - L.im)) := by
  have hb := fixedPoint_im_gt_lower hL him hpi
  have hn := (fixedPoint_bounds hL him hpi).2.2
  have hnpos : 0 < ‖L‖ := by
    have h := Complex.abs_im_le_norm L
    exact (abs_pos.mpr him.ne').trans_le h
  have hsq := pow_lt_pow_left₀ hn (norm_nonneg L) (by decide : 2 ≠ 0)
  -- The bounds on the norm and imaginary part suffice to show β > 3 and ν < 2.
  have hprod := mul_lt_mul_of_pos_right
    (show 3 * Real.pi < 8 * L.im by linarith [Real.pi_lt_d2]) Real.pi_pos
  have hβ : (3 : ℝ) < 2 * Real.pi * L.im / ‖L‖ ^ 2 :=
    (lt_div_iff₀ (pow_pos hnpos 2)).mpr (by nlinarith)
  have hd : 0 < Real.pi - L.im := by linarith [Real.pi_pos]
  have hν : Real.pi / (Real.pi - L.im) < 2 := (div_lt_iff₀ hd).mpr (by linarith)
  unfold rho
  apply (lt_div_iff₀ (div_pos Real.pi_pos hd)).mpr
  linarith

end

end FiniteJulia
