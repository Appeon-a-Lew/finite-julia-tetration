import FiniteJulia.Strip.SeamReal
import Mathlib.Analysis.Calculus.Taylor

/-! Uniform trigonometric estimates on the imaginary range of the exponential seam. -/

open Set

namespace FiniteJulia

private theorem sin_taylor_lower {t : ℝ} (ht : 0 < t) (htπ : t ≤ Real.pi) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
  have hwithin (k : ℕ) : iteratedDerivWithin k Real.sin (Icc 0 t) 0 = iteratedDeriv k Real.sin 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht) Real.contDiff_sin.contDiffAt
      ⟨le_rfl, ht.le⟩
  have hpoly : taylorWithinEval Real.sin 7 (Icc 0 t) 0 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 := by
    rw [taylor_within_apply]
    simp_rw [hwithin]
    norm_num [Finset.sum_range_succ, Nat.factorial, show iteratedDeriv 1 Real.sin = Real.cos by simp,
      show iteratedDeriv 2 Real.sin = -Real.sin by ext x; simp,
      show iteratedDeriv 3 Real.sin = -Real.cos by ext x; simp,
      show iteratedDeriv 4 Real.sin = Real.sin by ext x; simp,
      show iteratedDeriv 5 Real.sin = Real.cos by ext x; simp,
      show iteratedDeriv 6 Real.sin = -Real.sin by ext x; simp,
      show iteratedDeriv 7 Real.sin = -Real.cos by ext x; simp]
    ring
  obtain ⟨u, hu, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 7) ht Real.contDiff_sin.contDiffOn
  have hderiv : iteratedDeriv 8 Real.sin = Real.sin := by ext x; simp
  norm_num only [hpoly, Nat.reduceAdd, hderiv, sub_zero] at hrem
  exact sub_nonneg.mp (hrem ▸ div_nonneg
    (mul_nonneg (Real.sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans_le htπ)).le (by positivity))
    (by positivity))

private noncomputable def sinLower (y : ℝ) : ℝ := 1 - y / 6 + y ^ 2 / 126

private theorem sinLower_le {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1.34) :
    t * sinLower (t ^ 2) ≤ Real.sin t := by
  have htπ : t ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hs := sin_taylor_lower ht htπ
  have hsquare : t ^ 2 ≤ 9 / 5 := by nlinarith only [ht', mul_nonneg ht.le (sub_nonneg.mpr ht')]
  have hterm := mul_nonneg (pow_nonneg ht.le 5) (sub_nonneg.mpr hsquare)
  dsimp [sinLower]
  nlinarith only [hs, hterm, pow_nonneg ht.le 5]

private theorem sinLower_ge {y : ℝ} (hy : y ≤ 9 / 5) : (0.72 : ℝ) ≤ sinLower y := by
  let w := 9 / 5 - y
  have hw : 0 ≤ w := sub_nonneg.mpr hy
  have h : sinLower y - 0.72 = 1 / 175 + (29 / 210) * w + w ^ 2 / 126 := by
    dsimp [sinLower, w]
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

private theorem sinLower_sq_bound {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 9 / 5) :
    1 ≤ (1 + y / 2) * (sinLower y) ^ 2 := by
  let w := 9 / 5 - y
  have hw : 0 ≤ w := sub_nonneg.mpr hy'
  have h : (1 + y / 2) * (sinLower y) ^ 2 - 1 = y *
      (67 / 183750 + (7219 / 110250) * w + (491 / 37800) * w ^ 2 +
        (41 / 39690) * w ^ 3 + w ^ 4 / 31752) := by
    dsimp [sinLower, w]
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

/-- The lower sinc bound used in the seam slope estimate. -/
theorem seam_sin_div_ge {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1.34) :
    (0.72 : ℝ) ≤ Real.sin t / t := by
  have hsquare : t ^ 2 ≤ 9 / 5 := by nlinarith only [ht', mul_nonneg ht.le (sub_nonneg.mpr ht')]
  exact (sinLower_ge hsquare).trans ((le_div_iff₀ ht).mpr (by simpa only [mul_comm] using sinLower_le ht ht'))

/-- The derivative of `1 / t − cot t` on the positive portion of the seam. -/
theorem seamLogSlope_hasDerivAt {t : ℝ} (ht : 0 < t) (htπ : t < Real.pi) :
    HasDerivAt seamLogSlope (1 / (Real.sin t) ^ 2 - 1 / t ^ 2) t := by
  have hsin := (Real.sin_pos_of_pos_of_lt_pi ht htπ).ne'
  have h := ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht.ne').sub
    ((Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hsin)
  convert h using 1
  have htrig : -Real.sin t * Real.sin t - Real.cos t * Real.cos t = -1 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  simp only [id_eq, zero_mul, mul_one, zero_sub, htrig]
  ring

/-- On the seam range, the derivative of `1 / t − cot t` is positive and bounded by one half. -/
theorem seamLogSlope_deriv_bounds {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1.34) :
    0 < deriv seamLogSlope t ∧ deriv seamLogSlope t ≤ 1 / 2 := by
  have htπ : t < Real.pi := by linarith [Real.pi_gt_three]
  have hs := Real.sin_pos_of_pos_of_lt_pi ht htπ
  have htsq : 0 < t ^ 2 := by positivity
  have hssq : 0 < (Real.sin t) ^ 2 := by positivity
  rw [(seamLogSlope_hasDerivAt ht htπ).deriv]
  constructor
  · apply sub_pos.mpr
    exact one_div_lt_one_div_of_lt hssq (pow_lt_pow_left₀ (Real.sin_lt ht) hs.le (by decide))
  · have hsquare : t ^ 2 ≤ 9 / 5 := by nlinarith only [ht', mul_nonneg ht.le (sub_nonneg.mpr ht')]
    have hAlower : 0 ≤ sinLower (t ^ 2) := (by norm_num : (0 : ℝ) ≤ 0.72).trans (sinLower_ge hsquare)
    have hA := mul_le_mul_of_nonneg_left (sinLower_sq_bound htsq.le hsquare) htsq.le
    have hB := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht.le hAlower)
      (sinLower_le ht ht') 2) (by positivity : 0 ≤ 1 + t ^ 2 / 2)
    have hfinal : t ^ 2 ≤ (1 + t ^ 2 / 2) * (Real.sin t) ^ 2 := by
      calc
        _ ≤ t ^ 2 * ((1 + t ^ 2 / 2) * (sinLower (t ^ 2)) ^ 2) := by simpa using hA
        _ = (1 + t ^ 2 / 2) * (t * sinLower (t ^ 2)) ^ 2 := by ring
        _ ≤ _ := hB
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hssq).mpr
    apply (le_of_mul_le_mul_right _ htsq)
    calc
      _ = t ^ 2 := one_mul _
      _ ≤ _ := hfinal
      _ = _ := by field_simp; ring

end FiniteJulia
