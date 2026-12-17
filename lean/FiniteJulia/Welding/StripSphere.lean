import FiniteJulia.Welding.StripLogStep

open Complex Metric Set
open scoped ComplexConjugate

namespace FiniteJulia

/-- Adding full turns to the strip coordinate leaves its Möbius image fixed. -/
theorem stripBase_add_full_turns (L u : ℂ) (j : ℕ) :
    stripBase L (u + (j : ℂ) * (2 * (Real.pi : ℂ) * I)) = stripBase L u := by
  have he : stripBaseExp L (u + (j : ℂ) * (2 * (Real.pi : ℂ) * I)) = stripBaseExp L u := by
    unfold stripBaseExp
    rw [add_right_comm, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
      one_pow, mul_one]
  rw [stripBase_formula, he, ← stripBase_formula]

private theorem exp_neg_ten_lt : Real.exp (-10) < (0.005 : ℝ) := by
  rw [Real.exp_neg, ← one_div]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  have hsum := Real.sum_le_exp_of_nonneg (x := (10 : ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
  linarith

/-- A small sphere about the fixed point, outside the fixed-point disk,
is parametrized by strip coordinates of height strictly between zero and π. -/
theorem UpperFixed.stripBase_sphere_exterior {L z : ℂ} {x : ℝ} (h : UpperFixed L)
    (hx : x < -10) (hz : z ∈ sphere L (‖L - conj L‖ * Real.exp x))
    (hExt : ‖L‖ < ‖z‖) :
    ∃ u : ℂ, stripBase L u = z ∧ 0 < u.im ∧ u.im < Real.pi ∧ |u.re - x| < (0.01 : ℝ) := by
  let D := ‖L - conj L‖
  let N := ‖z - conj L‖
  let E := Real.exp x
  let t := stripCayley L z
  let p := ((L.im : ℂ) - Real.pi) * I
  let u := log (t * exp (-p))
  have hD : 0 < D := by
    rw [show D = ‖L - conj L‖ from rfl, sub_conj_fixed_norm, abs_of_pos h.pos]
    exact mul_pos zero_lt_two h.pos
  have hE : 0 < E := Real.exp_pos _
  have hEsmall : E < (0.005 : ℝ) := (Real.exp_lt_exp.mpr hx).trans exp_neg_ten_lt
  have hzL : ‖z - L‖ = D * E := by simpa only [dist_eq_norm] using mem_sphere.mp hz
  have hzConj : z ≠ conj L := by
    intro he
    rw [he, norm_sub_rev] at hzL
    exact (mul_lt_of_lt_one_right hD (hEsmall.trans (by norm_num))).ne hzL.symm
  have hN : 0 < N := norm_pos_iff.mpr (sub_ne_zero.mpr hzConj)
  have ht : t ≠ 0 := div_ne_zero (norm_pos_iff.mp (hzL ▸ mul_pos hD hE)) (sub_ne_zero.mpr hzConj)
  have hExp : exp u = t * exp (-p) := exp_log (mul_ne_zero ht (exp_ne_zero _))
  have hξ : stripBaseExp L u = t := by
    rw [stripBaseExp, exp_add, hExp]
    change t * exp (-p) * exp p = t
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hzu := h.stripBase_eq_of_stripBaseExp_eq_stripCayley hzConj hξ
  have hNear : |N - D| ≤ D * E := by
    have he := abs_norm_sub_norm_le (z - conj L) (L - conj L)
    rw [sub_sub_sub_cancel_right, hzL] at he
    exact he
  have hNearRatio : |N / D - 1| ≤ E := by
    rw [show N / D - 1 = (N - D) / D by field_simp, abs_div, abs_of_pos hD,
      div_le_iff₀ hD, mul_comm]
    exact hNear
  have hlogNorm : |Real.log (N / D)| < (0.01 : ℝ) := by
    let e := N / D - 1
    have he : ‖(e : ℂ)‖ < (0.005 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hNearRatio.trans_lt hEsmall
    have heq : 1 + (e : ℂ) = ((N / D : ℝ) : ℂ) := by
      rw [show e = N / D - 1 from rfl, Complex.ofReal_sub, Complex.ofReal_one, add_sub_cancel]
    have hb := norm_log_one_add_le_div (he.trans (by norm_num))
    rw [heq, ← Complex.ofReal_log (div_nonneg hN.le hD.le), Complex.norm_real,
      Real.norm_eq_abs] at hb
    apply hb.trans_lt
    rw [div_lt_iff₀ (by linarith only [he])]
    linarith only [he]
  have huRe : u.re = x - Real.log (N / D) := by
    have hunit : ‖exp (-p)‖ = 1 := by simp [p, Complex.norm_exp, Complex.mul_re]
    change (log (t * exp (-p))).re = _
    rw [Complex.log_re, norm_mul, hunit, mul_one,
      show ‖t‖ = (D * E) / N by
        change ‖stripCayley L z‖ = _
        rw [stripCayley, norm_div, hzL],
      Real.log_div (mul_pos hD hE).ne' hN.ne', Real.log_mul hD.ne' hE.ne',
      show Real.log E = x from Real.log_exp x, Real.log_div hN.ne' hD.ne']
    ring
  have hclose : |u.re - x| < (0.01 : ℝ) := by
    rw [huRe, sub_sub_cancel_left, abs_neg]
    exact hlogNorm
  have huNeg : u.re < 0 := by linarith only [(abs_lt.mp hclose).2, hx]
  have hξ₁ : stripBaseExp L u ≠ 1 := stripBaseExp_ne_one_of_re_neg huNeg
  have hgap := h.stripBase_norm_square_gap hξ₁
  rw [hzu] at hgap
  have hsq : ‖L‖ ^ 2 < ‖z‖ ^ 2 := pow_lt_pow_left₀ hExt (norm_nonneg _) (by decide : 2 ≠ 0)
  have hpos : 0 < 4 * L.im * (‖L‖ * Real.exp u.re * Real.sin u.im) :=
    hgap ▸ mul_pos (sub_pos.mpr hsq) (normSq_pos.mpr (sub_ne_zero.mpr hξ₁.symm))
  have hsin : 0 < Real.sin u.im := by
    apply (mul_pos_iff_of_pos_left (mul_pos (zero_lt_one.trans h.one_lt) (Real.exp_pos _))).mp
    exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num) h.pos)).mp hpos
  have him : 0 < u.im := lt_of_not_ge fun he =>
    hsin.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le he (Complex.neg_pi_lt_log_im _).le)
  have hπ : u.im < Real.pi := (Complex.log_im_le_pi _).lt_of_ne fun he => by
    rw [he, Real.sin_pi] at hsin
    exact hsin.false
  exact ⟨u, hzu, him, hπ, hclose⟩

end FiniteJulia
