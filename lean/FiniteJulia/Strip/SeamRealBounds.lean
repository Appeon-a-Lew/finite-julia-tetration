import FiniteJulia.Strip.SeamTrigBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Bounds on the position, slope and logarithmic curvature of the real seam. -/

open Set

namespace FiniteJulia

noncomputable section

/-- The sector scaling at an upper exponential fixed point. -/
def seamLambda (L : ℂ) : ℝ := Real.pi / (2 * Real.pi - L.im)

theorem seamLambda_bounds {L : ℂ} (h : UpperFixed L) :
    (0.63 : ℝ) < seamLambda L ∧ seamLambda L < 0.64 := by
  have hd : 0 < 2 * Real.pi - L.im := by linarith [h.lt, Real.pi_pos]
  unfold seamLambda
  constructor
  · apply (lt_div_iff₀ hd).mpr
    linarith [h.im_bounds.1, Real.pi_lt_d4]
  · apply (div_lt_iff₀ hd).mpr
    linarith [h.im_bounds.2, Real.pi_gt_d4]

private theorem cot_mul_le_one {t : ℝ} (ht : 0 < t) (htπ : t < Real.pi / 2) :
    t * (Real.cos t / Real.sin t) ≤ 1 := by
  rw [← mul_div_assoc]
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htπ⟩
  have ht' := Real.lt_tan ht htπ
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht'
  exact (div_le_one hs).mpr ht'.le

/-- The seam reparametrization is increasing and has slope between `0.72` and `1`. -/
theorem seamT_deriv_bounds {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    (0.72 : ℝ) ≤ deriv (seamT L.im) x ∧ deriv (seamT L.im) x ≤ 1 := by
  let b := L.im
  let p := seamP b x
  let q := seamQ b x
  have hb := h.pos
  have hbπ : b < Real.pi := by linarith [h.lt, Real.pi_pos]
  have hp : 0 < p := seamP_pos hb x
  have hq : 0 < q := seamQ_pos hb x
  have hpπ : p < Real.pi / 2 := (seamP_lt hb x).trans h.lt
  have hqπ : q < Real.pi / 2 := (seamQ_lt hb x).trans h.lt
  have hsp : 0 < Real.sin p := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
  have hsq : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hq (by linarith [Real.pi_pos])
  change (0.72 : ℝ) ≤ deriv (seamT b) x ∧ deriv (seamT b) x ≤ 1
  constructor
  · rw [seamT_deriv_prod hb hbπ.le]
    have hb72 := seam_sin_div_ge hb (h.im_bounds.2.le.trans (by norm_num : (1.339 : ℝ) ≤ 1.34))
    have hp1 := (one_le_div hsp).mpr (Real.sin_le hp.le)
    have hq1 := (one_le_div hsq).mpr (Real.sin_le hq.le)
    exact hb72.trans ((le_mul_of_one_le_right (by positivity) hp1).trans
      (le_mul_of_one_le_right (by positivity) hq1))
  · have heq : deriv (seamT b) x =
        (q / b) * (p * (Real.cos p / Real.sin p)) + (p / b) * (q * (Real.cos q / Real.sin q)) := by
      rw [seamT_deriv_eq hb hbπ.le, seamSpeed_eq hb]
      dsimp [p, q]
      ring
    rw [heq]
    calc
      _ ≤ q / b * 1 + p / b * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (cot_mul_le_one hp hpπ) (by positivity))
        (mul_le_mul_of_nonneg_left (cot_mul_le_one hq hqπ) (by positivity))
      _ = 1 := by
        rw [mul_one, mul_one, ← add_div, add_comm q p, seamP_add_seamQ, div_self hb.ne']

/-- On the negative half-line the seam parameter lies between `x` and `x + L.re`. -/
theorem seamT_position_bounds {L : ℂ} (h : UpperFixed L) {x : ℝ} (hx : x < 0) :
    x ≤ seamT L.im x ∧ seamT L.im x ≤ x + L.re := by
  let b := L.im
  let p := seamP b x
  let q := seamQ b x
  have hb := h.pos
  have hbπ : b < Real.pi := by linarith [h.lt, Real.pi_pos]
  have hp : 0 < p := seamP_pos hb x
  have hq : 0 < q := seamQ_pos hb x
  have hsp : 0 < Real.sin p := Real.sin_pos_of_pos_of_lt_pi hp ((seamP_lt hb x).trans hbπ)
  have hsq : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hq ((seamQ_lt hb x).trans hbπ)
  change x ≤ seamT b x ∧ seamT b x ≤ x + L.re
  constructor
  · have hd : Differentiable ℝ (seamT b) := fun t => (seamT_analyticAt hb hbπ.le t).differentiableAt
    obtain ⟨t, _, ht⟩ := exists_deriv_eq_slope (seamT b) hx hd.continuous.continuousOn hd.differentiableOn
    have hbound := (seamT_deriv_bounds h t).2
    change deriv (seamT b) t ≤ 1 at hbound
    rw [ht, seamT_zero] at hbound
    linarith [(div_le_iff₀ (sub_pos.mpr hx)).mp hbound]
  · have hqb : q / b ≤ 1 := (div_le_one hb).mpr (seamQ_lt hb x).le
    have hsin : (q / b) * Real.sin b ≤ Real.sin q := by
      have hconc := strictConcaveOn_sin_Icc.concaveOn.2
        (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
        (show b ∈ Icc 0 Real.pi from ⟨hb.le, hbπ.le⟩)
        (sub_nonneg.mpr hqb) (div_nonneg hq.le hb.le) (by ring : 1 - q / b + q / b = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at hconc
      change q / b * Real.sin b ≤ Real.sin (q / b * b) at hconc
      rwa [div_mul_cancel₀ _ hb.ne'] at hconc
    have hbexp : Real.exp L.re * Real.sin b = b :=
      (Complex.exp_im (x := L)).symm.trans (congrArg Complex.im h.fixed)
    have hqexp : q ≤ Real.exp L.re * Real.sin q := by
      apply (mul_le_mul_of_nonneg_left hsin (Real.exp_pos _).le).trans_eq'
      rw [mul_left_comm, hbexp, div_mul_cancel₀ _ hb.ne']
    have hpq : p = Real.exp x * q := by
      rw [← seamP_div_seamQ hb x]
      exact (div_mul_cancel₀ p hq.ne').symm
    have hratio : Real.sin p / Real.sin q ≤ Real.exp x * Real.exp L.re := by
      apply (div_le_iff₀ hsq).mpr
      calc
        _ ≤ p := Real.sin_le hp.le
        _ = Real.exp x * q := hpq
        _ ≤ Real.exp x * (Real.exp L.re * Real.sin q) :=
          mul_le_mul_of_nonneg_left hqexp (Real.exp_pos _).le
        _ = _ := by ring
    change Real.log (Real.sin p / Real.sin q) ≤ x + L.re
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log (div_pos hsp hsq), Real.exp_add]

private theorem rpow_tenth_bound : (0.1 : ℝ) ^ (0.36 : ℝ) ≤ 0.437 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (25 : ℕ) ≠ 0)).mp
  conv_lhs => rw [← Real.rpow_natCast _ 25, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 0.1)]
  rw [show (0.36 : ℝ) * (25 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

private theorem radial_rpow_bound {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    r ^ (0.36 : ℝ) * (1 - r) ≤ 0.3 * (1 + r) ^ 3 := by
  have ht := rpow_one_add_le_one_add_mul_self (s := 10 * r - 1)
    (by linarith) (by norm_num : (0 : ℝ) ≤ 0.36) (by norm_num)
  rw [show 1 + (10 * r - 1) = 10 * r by ring] at ht
  have hbound : r ^ (0.36 : ℝ) ≤ 0.437 * (0.64 + 3.6 * r) := by
    calc
      _ = ((0.1 : ℝ) * (10 * r)) ^ (0.36 : ℝ) := by ring_nf
      _ = (0.1 : ℝ) ^ (0.36 : ℝ) * (10 * r) ^ (0.36 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 0.437 * (1 + 0.36 * (10 * r - 1)) :=
        mul_le_mul rpow_tenth_bound ht (by positivity) (by norm_num)
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr hr1)).trans
  nlinarith only [sq_nonneg (r - 1 / 12), sq_nonneg r, pow_nonneg hr.le 3, hr]

private theorem radial_exp_bound {x ell : ℝ} (hx : x < 0) (hell : ell ≤ 0.64) :
    Real.exp x * (1 - Real.exp x) / (1 + Real.exp x) ^ 3 ≤ 0.3 * Real.exp (ell * x) := by
  let r := Real.exp x
  have hr : 0 < r := Real.exp_pos x
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr hx.le
  have hrp : r ^ (1 - ell) ≤ r ^ (0.36 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hR : r ^ (1 - ell) * Real.exp (ell * x) = r := by
    rw [Real.rpow_def_of_pos hr, show Real.log r = x from Real.log_exp x,
      ← Real.exp_add, show x * (1 - ell) + ell * x = x by ring]
  change r * (1 - r) / (1 + r) ^ 3 ≤ _
  calc
    _ = (r ^ (1 - ell) * (1 - r) / (1 + r) ^ 3) * Real.exp (ell * x) := by
      rw [div_mul_eq_mul_div, mul_right_comm, hR]
    _ ≤ 0.3 * Real.exp (ell * x) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply (div_le_iff₀ (by positivity)).mpr
      exact (mul_le_mul_of_nonneg_right hrp (sub_nonneg.mpr hr1)).trans (radial_rpow_bound hr hr1)

private theorem seamLogSlope_sub_bounds {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q ≤ 1.34) :
    0 < seamLogSlope q - seamLogSlope p ∧ seamLogSlope q - seamLogSlope p ≤ (q - p) / 2 := by
  have hd (u : ℝ) (hu : u ∈ Icc p q) : DifferentiableAt ℝ seamLogSlope u :=
    (seamLogSlope_hasDerivAt (hp.trans_le hu.1) (by linarith [hu.2, Real.pi_gt_three])).differentiableAt
  obtain ⟨u, hu, hu'⟩ := exists_deriv_eq_slope seamLogSlope hpq
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Ioo_subset_Icc_self hu)).differentiableWithinAt)
  have hd' := seamLogSlope_deriv_bounds (hp.trans hu.1) (hu.2.le.trans hq)
  rw [hu'] at hd'
  exact ⟨(div_pos_iff_of_pos_right (sub_pos.mpr hpq)).mp hd'.1,
    by linarith [(div_le_iff₀ (sub_pos.mpr hpq)).mp hd'.2]⟩

/-- The seam has negative logarithmic curvature on the negative half-line,
with a strict lower bound relative to the sector scale. -/
theorem seamT_log_deriv_bounds {L : ℂ} (h : UpperFixed L) {x : ℝ} (hx : x < 0) :
    let ell := seamLambda L;
    -(1 / 4 : ℝ) * ell * (Real.exp (ell * x) +
      deriv (seamT L.im) x * Real.exp (ell * seamT L.im x)) <
      deriv (fun t => Real.log (deriv (seamT L.im) t)) x ∧
      deriv (fun t => Real.log (deriv (seamT L.im) t)) x < 0 := by
  let ell := seamLambda L
  let b := L.im
  let p := seamP b x
  let q := seamQ b x
  let r := Real.exp x
  have hb : 0 < b := h.pos
  have hbπ : b < Real.pi := by linarith [h.lt, Real.pi_pos]
  have hp : 0 < p := seamP_pos hb x
  have hq : 0 < q := seamQ_pos hb x
  have hr : 0 < r := Real.exp_pos x
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr hx
  have hpq : p < q := (div_lt_one hq).mp ((seamP_div_seamQ hb x).trans_lt hr1)
  have hb34 : b ≤ 1.34 := h.im_bounds.2.le.trans (by norm_num)
  have hD := seamLogSlope_sub_bounds hp hpq ((seamQ_lt hb x).le.trans hb34)
  have hvel := seamSpeed_pos hb x
  have het : seamSpeed b x * ((q - p) / 2) = b ^ 2 / 2 * (r * (1 - r) / (1 + r) ^ 3) := by
    dsimp [seamSpeed, p, q, seamP, seamQ, r]
    field_simp
  have himg : seamSpeed b x * ((q - p) / 2) ≤ 0.27 * Real.exp (ell * x) := by
    rw [het]
    apply (mul_le_mul_of_nonneg_left (radial_exp_bound hx (seamLambda_bounds h).2.le) (by positivity)).trans
    have hsq := pow_le_pow_left₀ hb.le hb34 2
    nlinarith only [mul_le_mul_of_nonneg_right hsq (Real.exp_pos (ell * x)).le,
      (Real.exp_pos (ell * x)).le]
  have hbase : 0.27 * Real.exp (ell * x) < ell / 4 * (Real.exp (ell * x) +
      deriv (seamT b) x * Real.exp (ell * seamT b x)) := by
    have hell := (seamLambda_bounds h).1
    have hell0 : 0 ≤ ell := by linarith
    have hq' : Real.exp (ell * x) ≤ Real.exp (ell * seamT b x) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (seamT_position_bounds h hx).1 hell0)
    have hprod : (0.72 : ℝ) * Real.exp (ell * x) ≤ deriv (seamT b) x * Real.exp (ell * seamT b x) :=
      mul_le_mul (seamT_deriv_bounds h x).1 hq' (Real.exp_pos _).le (seamT_deriv_pos hb hbπ x).le
    calc
      _ < (0.63 / 4) * (Real.exp (ell * x) + 0.72 * Real.exp (ell * x)) := by
        nlinarith only [Real.exp_pos (ell * x)]
      _ ≤ _ := mul_le_mul (by linarith) (add_le_add le_rfl hprod) (by positivity) (by positivity)
  change -(1 / 4 : ℝ) * ell * (Real.exp (ell * x) +
    deriv (seamT b) x * Real.exp (ell * seamT b x)) < _ ∧ _
  rw [seamT_log_deriv_eq hb hbπ]
  constructor
  · have hdiff := mul_le_mul_of_nonneg_left hD.2 hvel.le
    linarith only [hdiff, himg, hbase]
  · exact mul_neg_of_pos_of_neg hvel (sub_neg.mpr (sub_pos.mp hD.1))

end

end FiniteJulia
