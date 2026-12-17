import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace FiniteJulia

private theorem abs_arg_le_div {t : ℂ} (ht : 0 < t.re) :
    |t.arg| ≤ |t.im| / t.re := by
  have hlow : -(Real.pi / 2) < t.arg :=
    Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl ht)
  have hhigh : t.arg < Real.pi / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl ht)
  have hangle : |t.arg| < Real.pi / 2 := abs_lt.mpr ⟨hlow, hhigh⟩
  have htan : Real.tan |t.arg| = |Real.tan t.arg| := by
    by_cases h : 0 ≤ t.arg
    · rw [abs_of_nonneg h, abs_of_nonneg ((Real.le_tan h hhigh).trans' h)]
    · have hn : 0 ≤ -t.arg := neg_nonneg.mpr (le_of_not_ge h)
      have hn' : -t.arg < Real.pi / 2 := neg_lt.mpr hlow
      have htn : 0 ≤ Real.tan (-t.arg) := hn.trans (Real.le_tan hn hn')
      rw [Real.tan_neg] at htn
      rw [abs_of_nonpos (le_of_not_ge h), Real.tan_neg, abs_of_nonpos (neg_nonneg.mp htn)]
  calc
    _ ≤ Real.tan |t.arg| := Real.le_tan (abs_nonneg _) hangle
    _ = _ := by rw [htan, Complex.tan_arg, abs_div, abs_of_pos ht]

/-- The slope bound of a point in the right half-plane bounds its argument. -/
theorem arg_le_slope {t : ℂ} {θ : ℝ} (ht : 0 < t.re) (h : |t.im| ≤ θ * t.re) :
    |t.arg| ≤ θ :=
  (abs_arg_le_div ht).trans ((div_le_iff₀ ht).mpr h)

/-- The negative logarithm of a point in a disk of radius `exp (-c)` lies in a sector. -/
theorem log_arg_le {z : ℂ} {c : ℝ} (hz : z ≠ 0) (hc : 0 < c)
    (h : ‖z‖ ≤ Real.exp (-c)) : |(-Complex.log z).arg| ≤ Real.pi / c := by
  have hre : c ≤ (-Complex.log z).re := by
    simpa only [Complex.neg_re, Complex.log_re, le_neg] using
      (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mpr h
  have him : |(-Complex.log z).im| ≤ Real.pi := by
    simpa only [Complex.neg_im, Complex.log_im, abs_neg] using Complex.abs_arg_le_pi z
  exact (abs_arg_le_div (hc.trans_le hre)).trans
    ((div_le_div_of_nonneg_right him (hc.trans_le hre).le).trans
      (div_le_div_of_nonneg_left Real.pi_pos.le hc hre))

/-- An angular bound relative to the log radius gives a sector representative
under the negative exponential. -/
theorem exp_in_sector {z : ℂ} {θ : ℝ} (hz : z ≠ 0) (hr : ‖z‖ < 1)
    (h : |z.arg| ≤ θ * (-Real.log ‖z‖)) :
    ∃ t : ℂ, |t.arg| ≤ θ ∧ Complex.exp (-t) = z := by
  have hre : 0 < (-Complex.log z).re := by
    rw [Complex.neg_re, Complex.log_re, neg_pos]
    exact Real.log_neg (norm_pos_iff.mpr hz) hr
  refine ⟨-Complex.log z, arg_le_slope hre ?_, ?_⟩
  · simpa only [Complex.neg_im, Complex.log_im, abs_neg, Complex.neg_re, Complex.log_re] using h
  · rw [neg_neg, Complex.exp_log hz]

end FiniteJulia
