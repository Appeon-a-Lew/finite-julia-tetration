import FiniteJulia.Kneser.AbelChart

open Set

namespace FiniteJulia
noncomputable section

private theorem trig_taylor {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)| ≤ x ^ 8 * (9 / 322560) ∧
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)| ≤ x ^ 8 * (9 / 322560) := by
  have hn : ‖(x : ℂ) * Complex.I‖ = x := by simp [abs_of_nonneg hx]
  have h := Complex.exp_bound (x := (x : ℂ) * Complex.I) (n := 8)
    (by rwa [hn]) (by decide)
  have hI₅ : Complex.I ^ 5 = Complex.I := by
    rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, Complex.I_pow_four, pow_one, one_mul]
  have hI₆ : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 4 + 2 by decide, pow_add, Complex.I_pow_four, Complex.I_sq, one_mul]
  have hI₇ : Complex.I ^ 7 = -Complex.I := by
    rw [show (7 : ℕ) = 4 + 3 by decide, pow_add, Complex.I_pow_four, Complex.I_pow_three, one_mul]
  have hSre : (∑ m ∈ Finset.range 8, ((x : ℂ) * Complex.I) ^ m / m.factorial).re =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 := by
    simp [Complex.add_re, Complex.mul_re, mul_pow, ← Complex.ofReal_pow,
      Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, hI₅, hI₆, hI₇,
      Finset.sum_range_succ, Nat.factorial]
    ring
  have hSim : (∑ m ∈ Finset.range 8, ((x : ℂ) * Complex.I) ^ m / m.factorial).im =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by
    simp [Complex.add_im, Complex.mul_im, mul_pow, ← Complex.ofReal_pow,
      Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, hI₅, hI₆, hI₇,
      Finset.sum_range_succ, Nat.factorial]
    ring
  have hRe := (Complex.abs_re_le_norm _).trans h
  have hIm := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_re, hSre] at hRe
  rw [Complex.sub_im, hSim] at hIm
  constructor
  · norm_num [hn, Complex.exp_re, Complex.mul_re, Complex.mul_im, abs_of_nonneg hx,
      Nat.factorial] at hRe ⊢
    exact hRe
  · norm_num [hn, Complex.exp_im, Complex.mul_re, Complex.mul_im, abs_of_nonneg hx,
      Nat.factorial] at hIm ⊢
    exact hIm

private theorem trig_lower_endpoint :
    (0.9725 : ℝ) < Real.sin 1.336 ∧ Real.sin 1.336 < 0.9727 ∧
      (0.2325 : ℝ) < Real.cos 1.336 := by
  obtain ⟨hc, hs⟩ := trig_taylor (x := 0.668) (by norm_num) (by norm_num)
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  norm_num at hc₁ hc₂ hs₁ hs₂
  have hslo : (0.61941 : ℝ) ≤ Real.sin 0.668 := by linarith
  have hshi : Real.sin 0.668 ≤ 0.61943 := by linarith
  have hclo : (0.78505 : ℝ) ≤ Real.cos 0.668 := by linarith
  have hchi : Real.cos 0.668 ≤ 0.78507 := by linarith
  have hlo := mul_le_mul hslo hclo (by norm_num) (by linarith : 0 ≤ Real.sin 0.668)
  have hhi := mul_le_mul hshi hchi (by linarith : 0 ≤ Real.cos 0.668) (by norm_num)
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ Real.sin 0.668) hshi 2
  rw [show (1.336 : ℝ) = 2 * 0.668 by norm_num, Real.sin_two_mul, Real.cos_two_mul']
  refine ⟨by linarith, by linarith, ?_⟩
  linarith [Real.sin_sq_add_cos_sq (0.668 : ℝ)]

private theorem trig_upper_endpoint :
    (0.9731 : ℝ) < Real.sin 1.339 ∧ Real.sin 1.339 < 0.9734 ∧
      Real.cos 1.339 < 0.2299 := by
  obtain ⟨hc, hs⟩ := trig_taylor (x := 0.6695) (by norm_num) (by norm_num)
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  norm_num at hc₁ hc₂ hs₁ hs₂
  have hslo : (0.62058 : ℝ) ≤ Real.sin 0.6695 := by linarith
  have hshi : Real.sin 0.6695 ≤ 0.62061 := by linarith
  have hclo : (0.78412 : ℝ) ≤ Real.cos 0.6695 := by linarith
  have hchi : Real.cos 0.6695 ≤ 0.78415 := by linarith
  have hlo := mul_le_mul hslo hclo (by norm_num) (by linarith : 0 ≤ Real.sin 0.6695)
  have hhi := mul_le_mul hshi hchi (by linarith : 0 ≤ Real.cos 0.6695) (by norm_num)
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.62058) hslo 2
  rw [show (1.339 : ℝ) = 2 * 0.6695 by norm_num, Real.sin_two_mul, Real.cos_two_mul']
  refine ⟨by linarith, by linarith, ?_⟩
  linarith [Real.sin_sq_add_cos_sq (0.6695 : ℝ)]

private def radiusAtIm (b : ℝ) : ℝ := b / Real.sin b

private def realAtIm (b : ℝ) : ℝ := b * Real.cos b / Real.sin b

private theorem sin_pos_at_im {b : ℝ} (hb : b ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin b :=
  Real.sin_pos_of_pos_of_lt_pi hb.1 (hb.2.trans (half_lt_self Real.pi_pos))

private theorem radiusAtIm_strictMono : StrictMonoOn radiusAtIm (Ioo 0 (Real.pi / 2)) := by
  have hc : ContinuousOn radiusAtIm (Ioo 0 (Real.pi / 2)) :=
    continuous_id.continuousOn.div Real.continuous_sin.continuousOn
      (fun _ hx => (sin_pos_at_im hx).ne')
  refine strictMonoOn_of_deriv_pos (convex_Ioo ..) hc ?_
  intro b hb
  have hb' := interior_subset hb
  have hs := sin_pos_at_im hb'
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hb'.1, Real.pi_pos], hb'.2⟩
  have ht := Real.lt_tan hb'.1 hb'.2
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at ht
  have hd := ((hasDerivAt_id b).div (Real.hasDerivAt_sin b) hs.ne').deriv
  change 0 < deriv (id / Real.sin) b
  rw [hd]
  exact div_pos (by simpa only [id_eq, one_mul] using sub_pos.mpr ht) (sq_pos_of_pos hs)

private theorem realAtIm_strictAnti : StrictAntiOn realAtIm (Ioo 0 (Real.pi / 2)) := by
  have hc : ContinuousOn realAtIm (Ioo 0 (Real.pi / 2)) :=
    (continuous_id.mul Real.continuous_cos).continuousOn.div Real.continuous_sin.continuousOn
      (fun _ hx => (sin_pos_at_im hx).ne')
  refine strictAntiOn_of_deriv_neg (convex_Ioo ..) hc ?_
  intro b hb
  have hb' := interior_subset hb
  have hs := sin_pos_at_im hb'
  have hd := (((hasDerivAt_id b).mul (Real.hasDerivAt_cos b)).div
    (Real.hasDerivAt_sin b) hs.ne').deriv
  change deriv (id * Real.cos / Real.sin) b < 0
  rw [hd]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hs)
  simp only [Pi.mul_apply, id_eq, one_mul]
  have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one b) hs.le
  have hsum := congrArg (b * ·) (Real.sin_sq_add_cos_sq b)
  nlinarith [Real.sin_lt hb'.1]

private def imEquation (b : ℝ) := radiusAtIm b - Real.exp (realAtIm b)

private theorem imEquation_strictMono : StrictMonoOn imEquation (Ioo 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  exact sub_lt_sub (radiusAtIm_strictMono hx hy hxy)
    (Real.exp_lt_exp.mpr (realAtIm_strictAnti hx hy hxy))

private theorem imEquation_zero {L : ℂ} (hL : UpperFixed L) : imEquation L.im = 0 := by
  have hs := sin_pos_at_im ⟨hL.pos, hL.lt⟩
  have hRe := (Complex.exp_re (x := L)).symm.trans (congrArg Complex.re hL.fixed)
  have hIm := (Complex.exp_im (x := L)).symm.trans (congrArg Complex.im hL.fixed)
  have hExp : Real.exp L.re = radiusAtIm L.im := (eq_div_iff hs.ne').mpr hIm
  have hReal : L.re = realAtIm L.im := by
    rw [← hRe, hExp, radiusAtIm, realAtIm]
    ring
  rw [imEquation, ← hReal, hExp, sub_self]

private theorem imEquation_lower : imEquation 1.336 < 0 := by
  obtain ⟨hslo, hshi, hc⟩ := trig_lower_endpoint
  have hs : 0 < Real.sin 1.336 := by linarith
  have hR : radiusAtIm 1.336 < 1.374 :=
    (div_lt_iff₀ hs).mpr (by linarith)
  have hA : (0.319 : ℝ) ≤ realAtIm 1.336 :=
    (le_div_iff₀ hs).mpr (by linarith)
  have he := Real.sum_le_exp_of_nonneg (x := (0.319 : ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have he' := (show (1.374 : ℝ) < Real.exp 0.319 by linarith).trans_le (Real.exp_le_exp.mpr hA)
  exact sub_neg.mpr (hR.trans he')

private theorem imEquation_upper : 0 < imEquation 1.339 := by
  obtain ⟨hslo, hshi, hc⟩ := trig_upper_endpoint
  have hs : 0 < Real.sin 1.339 := by linarith
  have hR : (1.375 : ℝ) < radiusAtIm 1.339 :=
    (lt_div_iff₀ hs).mpr (by linarith)
  have hA : realAtIm 1.339 ≤ 0.317 :=
    (div_le_iff₀ hs).mpr (by linarith)
  have he := Real.exp_bound' (x := (0.317 : ℝ)) (n := 4) (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have he' := (Real.exp_le_exp.mpr hA).trans_lt (show Real.exp 0.317 < (1.375 : ℝ) by linarith)
  exact sub_pos.mpr (he'.trans hR)

/-- Rational bounds on the imaginary part of the upper exponential fixed point. -/
theorem UpperFixed.im_bounds {L : ℂ} (hL : UpperFixed L) : 1.336 < L.im ∧ L.im < 1.339 := by
  have hmem : L.im ∈ Ioo 0 (Real.pi / 2) := ⟨hL.pos, hL.lt⟩
  have h₁ : (1.336 : ℝ) ∈ Ioo 0 (Real.pi / 2) := ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
  have h₂ : (1.339 : ℝ) ∈ Ioo 0 (Real.pi / 2) := ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
  have he := imEquation_zero hL
  constructor
  · by_contra! hn
    have h := imEquation_strictMono.monotoneOn hmem h₁ hn
    linarith [imEquation_lower]
  · by_contra! hn
    have h := imEquation_strictMono.monotoneOn h₂ hmem hn
    linarith [imEquation_upper]

private theorem beta_eq_sin {L : ℂ} (hL : UpperFixed L) :
    beta L = 2 * Real.pi * Real.sin L.im ^ 2 / L.im := by
  have hR : ‖L‖ = Real.exp L.re := (congrArg norm hL.fixed).symm.trans (Complex.norm_exp L)
  have hIm := (Complex.exp_im (x := L)).symm.trans (congrArg Complex.im hL.fixed)
  rw [← hR] at hIm
  have hR₀ : ‖L‖ ≠ 0 := by linarith [hL.one_lt]
  have hs : Real.sin L.im = L.im / ‖L‖ := (eq_div_iff hR₀).mpr (by linarith only [hIm])
  rw [beta, hs]
  field_simp [hR₀, hL.pos.ne']

theorem UpperFixed.beta_gt_4437 {L : ℂ} (hL : UpperFixed L) : (4.437 : ℝ) < beta L := by
  obtain ⟨hlo, hhi⟩ := hL.im_bounds
  have hsin : (0.9725 : ℝ) < Real.sin L.im := trig_lower_endpoint.1.trans
    (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [hL.pos, Real.pi_pos], hL.lt.le⟩ hlo)
  have hsq := pow_lt_pow_left₀ hsin (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  have hπ := mul_lt_mul_of_pos_right Real.pi_gt_d4
    (by norm_num : 0 < (0.9725 : ℝ) ^ 2)
  have ht := mul_lt_mul_of_pos_left hsq Real.pi_pos
  rw [beta_eq_sin hL, lt_div_iff₀ hL.pos]
  linarith

theorem UpperFixed.beta_gt_four {L : ℂ} (hL : UpperFixed L) : 4 < beta L :=
  (by norm_num : (4 : ℝ) < 4.437).trans hL.beta_gt_4437

theorem UpperFixed.rate_gt_197 {L : ℂ} (hL : UpperFixed L) : (1.97 : ℝ) < rate L := by
  have hp : (0.5735 : ℝ) < (Real.pi - L.im) / Real.pi :=
    (lt_div_iff₀ Real.pi_pos).mpr (by linarith [hL.im_bounds.2, Real.pi_gt_d4])
  have hβ : (4.437 : ℝ) - 1 < beta L - 1 := sub_lt_sub_right hL.beta_gt_4437 _
  rw [rate, rho, sectorExponent, div_div_eq_mul_div, mul_div_assoc]
  calc
    (1.97 : ℝ) < (4.437 - 1) * 0.5735 := by norm_num
    _ < _ := mul_lt_mul hβ hp.le (by norm_num) (by linarith)

end
end FiniteJulia
