import FiniteJulia.Welding.StripLogStep

open Complex

namespace FiniteJulia

private theorem exp_neg_nine_lt : Real.exp (-9) < (0.0003 : ℝ) := by
  rw [Real.exp_neg, ← one_div]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  have hsum := Real.sum_le_exp_of_nonneg (x := (9 : ℝ)) (by norm_num) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
  linarith

private theorem exp_neg_point_two_le : Real.exp (-(0.2 : ℝ)) ≤ 5 / 6 := by
  rw [Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith [Real.add_one_le_exp (0.2 : ℝ)]

/-- A point far to the left has a representative for every iterated
logarithm with a uniform error from the corresponding translation. -/
theorem UpperFixed.stripBase_log_iterate {L u : ℂ} (h : UpperFixed L)
    (hu : u.re < -9) (n : ℕ) :
    ∃ v : ℂ, stripBase L v = Complex.log^[n] (stripBase L u) ∧
      ‖v - (u - (n : ℂ) * L)‖ < (0.015 : ℝ) ∧
      Complex.exp^[n] (stripBase L v) = stripBase L u := by
  have hsum (k : ℕ) : ∃ v : ℂ, v.re ≤ u.re ∧
      stripBase L v = Complex.log^[k] (stripBase L u) ∧
      Complex.exp^[k] (stripBase L v) = stripBase L u ∧
      ‖v - (u - (k : ℂ) * L)‖ ≤ 50 * (Real.exp u.re - Real.exp v.re) := by
    induction k with
    | zero => exact ⟨u, le_rfl, by simp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨p, hp, hpLog, hpExp, hpBound⟩ := ih
      have hp' : p.re < -9 := hp.trans_lt hu
      obtain ⟨v, hvLog, hvAbs, hvBound⟩ :=
        h.stripBase_log_step_bounds (u := p) (by linarith only [hp'])
      have hdrop : v.re ≤ p.re - (0.2 : ℝ) := by
        have hIm := (abs_re_le_norm (v - (p - L))).trans_lt hvAbs
        rw [Complex.sub_re, Complex.sub_re] at hIm
        linarith only [(abs_lt.mp hIm).2, h.precise_bounds.1]
      have hvu : v.re ≤ u.re := by linarith only [hdrop, hp]
      have hVexp : Real.exp v.re ≤ (5 / 6 : ℝ) * Real.exp p.re := by
        apply (Real.exp_le_exp.mpr hdrop).trans
        rw [sub_eq_add_neg, Real.exp_add, mul_comm]
        exact mul_le_mul_of_nonneg_right exp_neg_point_two_le (Real.exp_nonneg _)
      have hVstep : ‖v - (p - L)‖ ≤ 50 * (Real.exp p.re - Real.exp v.re) :=
        hvBound.trans (by linarith only [hVexp, Real.exp_nonneg p.re])
      have hpUpper : stripBase L p ∈ upperPlane :=
        h.stripBase_mem_upperPlane (by linarith only [hp'])
      have hpNe : stripBase L p ≠ 0 :=
        slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hpUpper)))
      have hExpStep : Complex.exp (stripBase L v) = stripBase L p := by
        rw [hvLog, Complex.exp_log hpNe]
      refine ⟨v, hvu, ?_, ?_, ?_⟩
      · rw [hvLog, hpLog, Function.iterate_succ_apply']
      · rw [Function.iterate_succ_apply, hExpStep, hpExp]
      · rw [show v - (u - (↑(k + 1) : ℂ) * L) =
          (v - (p - L)) + (p - (u - (k : ℂ) * L)) by push_cast; ring]
        exact (norm_add_le _ _).trans ((add_le_add hVstep hpBound).trans_eq (by ring))
  obtain ⟨v, _, hvLog, hvExp, hClose⟩ := hsum n
  refine ⟨v, hvLog, hClose.trans_lt ?_, hvExp⟩
  have hsmall := (Real.exp_lt_exp.mpr hu).trans exp_neg_nine_lt
  linarith only [hsmall, Real.exp_nonneg v.re]

end FiniteJulia
