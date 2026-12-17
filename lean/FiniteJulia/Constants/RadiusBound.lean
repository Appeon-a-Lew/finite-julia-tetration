import FiniteJulia.Constants.SharpFixedPoint

namespace FiniteJulia

private theorem fixed_norm_mul_sin {L : ℂ} (hL : UpperFixed L) :
    ‖L‖ * Real.sin L.im = L.im := by
  have hR : ‖L‖ = Real.exp L.re := (congrArg norm hL.fixed).symm.trans (Complex.norm_exp L)
  rw [hR, ← Complex.exp_im, hL.fixed]

private theorem sin_lower_im {b : ℝ} (hb : b < Real.pi / 2) :
    1 - (1.570797 - b) ^ 2 / 2 ≤ Real.sin b := by
  have ht : 0 ≤ Real.pi / 2 - b := by linarith
  have ht' : Real.pi / 2 - b ≤ 1.570797 - b := by linarith [Real.pi_lt_d6]
  have hsq := pow_le_pow_left₀ ht ht' 2
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 2 - b)
  rw [Real.cos_pi_div_two_sub] at hc
  linarith

/-- The upper exponential fixed point lies inside the circle of radius `11 / 8`. -/
theorem UpperFixed.radius_lt_eleven_eighths {L : ℂ} (hL : UpperFixed L) :
    ‖L‖ < 11 / 8 := by
  have hR : ‖L‖ = Real.exp L.re := (congrArg norm hL.fixed).symm.trans (Complex.norm_exp L)
  have hIm := fixed_norm_mul_sin hL
  have hRe : ‖L‖ * Real.cos L.im = L.re := by
    rw [hR, ← Complex.exp_re, hL.fixed]
  have hs := sin_lower_im hL.lt
  have hsin : 0 ≤ Real.sin L.im :=
    (Real.sin_pos_of_pos_of_lt_pi hL.pos (hL.lt.trans (half_lt_self Real.pi_pos))).le
  by_contra! hbig
  have hlow : (11 / 8 : ℝ) * (1 - (1.570797 - L.im) ^ 2 / 2) ≤ L.im := by
    calc
      _ ≤ (11 / 8 : ℝ) * Real.sin L.im := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ ≤ ‖L‖ * Real.sin L.im := mul_le_mul_of_nonneg_right hbig hsin
      _ = L.im := hIm
  have hb : (1.3376 : ℝ) < L.im := by
    by_contra! hb
    have hf : 0 ≤ (1 - (11 / 16 : ℝ) * (2 * 1.570797 - L.im - 1.3376)) := by
      linarith [hL.im_bounds.1]
    have hcomp := mul_nonneg (sub_nonneg.mpr hb) hf
    nlinarith only [hlow, hcomp]
  have hS : (0.9728 : ℝ) ≤ Real.sin L.im := by
    have hsq := pow_le_pow_left₀ (by linarith [hL.lt, Real.pi_lt_d6] :
      0 ≤ 1.570797 - L.im) (by linarith : 1.570797 - L.im ≤ 0.233197) 2
    linarith
  have hC : Real.cos L.im ≤ (0.23124 : ℝ) := by
    rw [← Real.sin_pi_div_two_sub]
    have hmem : Real.pi / 2 - L.im ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hL.lt, Real.pi_pos], by linarith [hL.pos]⟩
    have hmem' : (0.233197 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    have hsin' := Real.strictMonoOn_sin.monotoneOn hmem hmem'
      (show Real.pi / 2 - L.im ≤ 0.233197 by linarith [Real.pi_lt_d6])
    have ht := (abs_le.mp (Real.sin_bound (x := (0.233197 : ℝ)) (by norm_num))).2
    norm_num [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.233197)] at ht
    linarith
  have ha : L.re ≤ (0.31835 : ℝ) := by
    have hprod : Real.sin L.im * L.re = L.im * Real.cos L.im := by
      linear_combination Real.cos L.im * hIm - Real.sin L.im * hRe
    have hbound := calc
      (0.9728 : ℝ) * L.re ≤ Real.sin L.im * L.re :=
        mul_le_mul_of_nonneg_right hS hL.re_pos.le
      _ = L.im * Real.cos L.im := hprod
      _ ≤ L.im * (0.23124 : ℝ) := mul_le_mul_of_nonneg_left hC hL.pos.le
      _ ≤ (1.339 : ℝ) * 0.23124 :=
        mul_le_mul_of_nonneg_right hL.im_bounds.2.le (by norm_num)
    linarith
  have he := Real.exp_bound' (x := (0.31835 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hupper : ‖L‖ ≤ Real.exp 0.31835 := hR.trans_le (Real.exp_le_exp.mpr ha)
  linarith

/-- A two-sided rational bound on the convergence rate. -/
theorem UpperFixed.rate_bounds {L : ℂ} (hL : UpperFixed L) : 1.97 < rate L ∧ rate L < 2 := by
  refine ⟨hL.rate_gt_197, ?_⟩
  have hsin : Real.sin L.im ≤ (0.974 : ℝ) := by
    rw [← Real.cos_pi_div_two_sub]
    have hmem : Real.pi / 2 - L.im ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [hL.lt], by linarith [hL.pos, Real.pi_pos]⟩
    have hmem' : (0.23 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
    have hcos := Real.strictAntiOn_cos.antitoneOn hmem' hmem
      (show (0.23 : ℝ) ≤ Real.pi / 2 - L.im by linarith [hL.im_bounds.2, Real.pi_gt_d6])
    have ht := (abs_le.mp (Real.cos_bound (x := (0.23 : ℝ)) (by norm_num))).2
    norm_num [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.23)] at ht
    linarith
  have hRp : 0 < ‖L‖ := by linarith [hL.one_lt]
  have hs : Real.sin L.im = L.im / ‖L‖ := (eq_div_iff hRp.ne').mpr
    ((mul_comm _ _).trans (fixed_norm_mul_sin hL))
  have hβeq : beta L = 2 * Real.pi * Real.sin L.im ^ 2 / L.im := by
    rw [beta, hs]
    field_simp [hRp.ne', hL.pos.ne']
  have hβ : beta L < (4.462 : ℝ) := by
    rw [hβeq, div_lt_iff₀ hL.pos]
    have hs₀ := Real.sin_pos_of_pos_of_lt_pi hL.pos (hL.lt.trans (half_lt_self Real.pi_pos))
    calc
      2 * Real.pi * Real.sin L.im ^ 2 ≤ 2 * Real.pi * (0.974 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀.le hsin 2) (by positivity)
      _ ≤ 2 * (3.141593 : ℝ) * (0.974 : ℝ) ^ 2 := by
        linarith [Real.pi_lt_d6]
      _ < (4.462 : ℝ) * L.im := by linarith [hL.im_bounds.1]
  have hp : (Real.pi - L.im) / Real.pi ≤ (0.575 : ℝ) :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [hL.im_bounds.1, Real.pi_lt_d6])
  have hp₀ : 0 ≤ (Real.pi - L.im) / Real.pi :=
    div_nonneg (by linarith [hL.lt, Real.pi_pos]) Real.pi_pos.le
  rw [rate, rho, sectorExponent, div_div_eq_mul_div, mul_div_assoc]
  calc
    _ ≤ (4.462 - 1) * ((Real.pi - L.im) / Real.pi) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hβ.le _) hp₀
    _ ≤ (4.462 - 1) * 0.575 := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ < 2 := by norm_num

end FiniteJulia
