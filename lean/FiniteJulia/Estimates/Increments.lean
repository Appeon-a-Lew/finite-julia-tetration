import FiniteJulia.Systems.JuliaPolynomials
import FiniteJulia.Estimates.Coefficients

/-! Each update of the truncated Julia system depends on a single inverse column. -/
open Filter Matrix Polynomial
open scoped Asymptotics Topology

namespace FiniteJulia

noncomputable section

/-- The first residual coefficient beyond the equations imposed in degree `n`. -/
def weightResidual (n : ℕ) : ℚ :=
  ((linearSystem (n + 1)) *ᵥ Fin.snoc (weights n) 0) (Fin.last n) -
    forcing (n + 1) (Fin.last n)

/-- The last column of the rational inverse at degree `n + 1`. -/
def inverseLastColumn (n : ℕ) : Fin (n + 1) → ℚ :=
  fun j => ((linearSystem (n + 1))⁻¹) j (Fin.last n)

private theorem weights_solve (n : ℕ) : linearSystem n *ᵥ weights n = forcing n := by
  rw [weights, mulVec_mulVec, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (linearSystem_det_ne_zero n)), one_mulVec]

theorem weightResidual_cast_complex (n : ℕ) :
    (weightResidual n : ℂ) = residualCoeff (fun j : Fin n => (weights n j : ℂ)) n := by
  simp only [weightResidual, residualCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, Fin.val_last, Fin.coe_castSucc,
    linearSystem, forcing]
  push_cast
  simp only [apply_ite (fun q : ℚ => (q : ℂ)), Rat.cast_one, Rat.cast_zero]
  rw [sub_eq_add_neg, add_comm, neg_sub]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The first `n` equations still hold after extending the vector by zero.
Applying the larger inverse to its last residual gives the entire update. -/
theorem weights_succ_sub (n : ℕ) (j : Fin (n + 1)) :
    weights (n + 1) j - (Fin.snoc (weights n) 0 : Fin (n + 1) → ℚ) j =
      -weightResidual n * inverseLastColumn n j := by
  let M := linearSystem (n + 1)
  let x : Fin (n + 1) → ℚ := Fin.snoc (weights n) 0
  have hhead (i : Fin n) : (M *ᵥ x) i.castSucc = forcing (n + 1) i.castSucc := by
    simpa [M, x, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, linearSystem, forcing] using
      congr_fun (weights_solve n) i
  have hMv : M *ᵥ (weights (n + 1) - x) = Pi.single (Fin.last n) (-weightResidual n) := by
    rw [mulVec_sub, show M *ᵥ weights (n + 1) = forcing (n + 1) from weights_solve _]
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [weightResidual, M, x]
    · simp [hhead k]
  have h : M⁻¹ *ᵥ (M *ᵥ (weights (n + 1) - x)) =
      M⁻¹ *ᵥ Pi.single (Fin.last n) (-weightResidual n) := congrArg (M⁻¹ *ᵥ ·) hMv
  rw [mulVec_mulVec, nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (linearSystem_det_ne_zero (n + 1))), one_mulVec, mulVec_single] at h
  have hj := congr_fun h j
  change weights (n + 1) j - x j = M⁻¹ j (Fin.last n) * (-weightResidual n) at hj
  simpa [M, x, inverseLastColumn, mul_comm] using hj

/-- The difference of successive polynomials is the last inverse column,
viewed as a polynomial, times the negative first omitted residual coefficient. -/
theorem juliaPoly_succ_sub (n : ℕ) :
    juliaPoly (n + 1) - juliaPoly n =
      C (-(residualCoeff (fun j : Fin n => (weights n j : ℂ)) n)) *
        ∑ j : Fin (n + 1), monomial (j.val + 1) (inverseLastColumn n j : ℂ) := by
  apply Polynomial.funext
  intro z
  have hprev : (juliaPoly n).eval z =
      1 + ∑ j : Fin (n + 1), ((Fin.snoc (weights n) 0 : Fin (n + 1) → ℚ) j : ℂ) *
        z ^ (j.val + 1) := by
    simp [juliaPoly, fromTail_eval, Fin.sum_univ_castSucc]
  have hnext : (juliaPoly (n + 1)).eval z =
      1 + ∑ j : Fin (n + 1), (weights (n + 1) j : ℂ) * z ^ (j.val + 1) := fromTail_eval _ _
  rw [eval_sub, hnext, hprev, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [eval_mul, eval_C, eval_finset_sum, eval_monomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← sub_mul, ← Rat.cast_sub, weights_succ_sub]
  push_cast
  rw [weightResidual_cast_complex]
  ring

/-- The weighted coefficient norm of the exact degree increment, expressed
entirely in terms of the rational solve. -/
def incrementBound (R : ℝ) (n : ℕ) : ℝ :=
  |(weightResidual n : ℝ)| *
    ∑ j : Fin (n + 1), |(inverseLastColumn n j : ℝ)| * R ^ (j.val + 1)

theorem incrementBound_nonneg {R : ℝ} (hR : 0 ≤ R) (n : ℕ) : 0 ≤ incrementBound R n := by
  unfold incrementBound
  positivity

private theorem eval_succ_sub_le_incrementBound {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖(juliaPoly (n + 1)).eval z - (juliaPoly n).eval z‖ ≤ incrementBound R n := by
  rw [← eval_sub, juliaPoly_succ_sub, eval_mul, norm_mul, eval_C, norm_neg,
    ← weightResidual_cast_complex, Complex.norm_ratCast, incrementBound]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simp only [eval_finset_sum, eval_monomial]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_ratCast]
  gcongr

/-- A bound for the circle maximum obtained by adding the norms of the
successive updates to the constant polynomial at degree zero. -/
theorem juliaPoly_circleMax_le_sum_increments {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    circleMax (juliaPoly n) R ≤ 1 + ∑ k ∈ Finset.range n, incrementBound R k := by
  apply Real.sSup_le
  · rintro _ ⟨z, hz, rfl⟩
    have hzR := (mem_sphere_zero_iff_norm.mp hz).le
    change ‖(juliaPoly n).eval z‖ ≤ _
    induction n with
    | zero => simp [juliaPoly, fromTail_eval]
    | succ n ih =>
      calc
        ‖(juliaPoly (n + 1)).eval z‖ ≤ ‖(juliaPoly n).eval z‖ +
            ‖(juliaPoly (n + 1)).eval z - (juliaPoly n).eval z‖ :=
          norm_le_norm_add_norm_sub' _ _
        _ ≤ (1 + ∑ k ∈ Finset.range n, incrementBound R k) + incrementBound R n :=
          add_le_add ih (eval_succ_sub_le_incrementBound hzR n)
        _ = _ := by rw [Finset.sum_range_succ, add_assoc]
  · exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => incrementBound_nonneg hR k)

theorem juliaPoly_circleMax_le_tsum_increments {R : ℝ} (hR : 0 ≤ R)
    (h : Summable (incrementBound R)) (n : ℕ) :
    circleMax (juliaPoly n) R ≤ 1 + ∑' k, incrementBound R k :=
  (juliaPoly_circleMax_le_sum_increments hR n).trans
    (add_le_add_left (h.sum_le_tsum _ (fun k _ => incrementBound_nonneg hR k)) 1)

private theorem eventually_juliaPoly_circleMax_le_linear_of_increment_bound {R C : ℝ}
    (hR : 0 ≤ R) (h : ∀ n, incrementBound R n ≤ C) :
    ∀ᶠ n : ℕ in atTop, circleMax (juliaPoly n) R ≤ (C + 1) * n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    circleMax (juliaPoly n) R ≤ 1 + ∑ k ∈ Finset.range n, incrementBound R k :=
      juliaPoly_circleMax_le_sum_increments hR n
    _ ≤ 1 + ∑ _k ∈ Finset.range n, C :=
      add_le_add_left (Finset.sum_le_sum fun k _ => h k) 1
    _ ≤ (C + 1) * ↑n := by simp; linarith

theorem juliaPoly_circleMax_isBigO_of_increment_bound {R C : ℝ}
    (hR : 0 ≤ R) (h : ∀ n, incrementBound R n ≤ C) :
    (fun n => circleMax (juliaPoly n) R) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨C + 1, (eventually_juliaPoly_circleMax_le_linear_of_increment_bound hR h).mono
    (fun n hn => ?_)⟩
  simpa only [Real.norm_of_nonneg (circleMax_nonneg _ _), Real.norm_of_nonneg (Nat.cast_nonneg n)]
    using hn

theorem juliaPoly_circleMax_growth_of_increment_bound {R C r : ℝ}
    (hr : 1 < r) (hR : 0 ≤ R) (h : ∀ n, incrementBound R n ≤ C) :
    Tendsto (fun n : ℕ => circleMax (juliaPoly n) R / (n : ℝ) ^ r) atTop (𝓝 0) :=
  linear_growth hr (fun n => circleMax_nonneg (juliaPoly n) R) (C + 1)
    (eventually_juliaPoly_circleMax_le_linear_of_increment_bound hR h)

theorem juliaPoly_circleMax_growth_of_summable_increments {R r : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (h : Summable (incrementBound R)) :
    Tendsto (fun n : ℕ => circleMax (juliaPoly n) R / (n : ℝ) ^ r) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop).const_mul
    (1 + ∑' k, incrementBound R k)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (circleMax_nonneg (juliaPoly n) R) (by positivity)
  · apply Eventually.of_forall
    intro n
    change circleMax (juliaPoly n) R / (n : ℝ) ^ r ≤
      (1 + ∑' k, incrementBound R k) * (n : ℝ) ^ (-r)
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (juliaPoly_circleMax_le_tsum_increments hR h n) (by positivity)

end

end FiniteJulia
