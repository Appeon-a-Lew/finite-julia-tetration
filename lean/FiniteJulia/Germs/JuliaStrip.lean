import FiniteJulia.Euler.EulerTube

open Finset
open scoped BigOperators

namespace FiniteJulia

/-- Positive-index Euler moment estimates give a uniform complex bound for the
Julia polynomials in exponential neighborhoods of the real unit interval. -/
theorem julia_strip_of_moments
    (h : ∃ B A : ℝ, 0 ≤ B ∧ 1 ≤ A ∧ ∀ (n m : ℕ) (x : ℝ), 0 < x → x < 1 →
      |∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => 0 < j.val),
        (weights n j : ℝ) * (j.val : ℝ) ^ m * x ^ j.val| ≤ B * A ^ m * (m.factorial : ℝ)) :
    ∃ B A : ℝ, 0 ≤ B ∧ 1 ≤ A ∧ ∀ n : ℕ, ∀ x : ℝ, 0 < x → x < 1 →
      ∀ t : ℂ, ‖t‖ ≤ 1 / (2 * A) → ‖juliaEval n ((x : ℂ) * Complex.exp t)‖ ≤ B := by
  obtain ⟨B, A, hB, hA, hmom⟩ := h
  obtain ⟨D, hD, hsmall⟩ := julia_weight_uniform_small
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  refine ⟨1 + Real.exp 1 * (2 * B + D), A, by positivity, hA, ?_⟩
  intro n x hx hx' t ht
  let c (j : Fin n) : ℝ := if 0 < j.val then (weights n j : ℝ) else 0
  let z : ℂ := (x : ℂ) * Complex.exp t
  let P : Finset (Fin n) := Finset.univ.filter (fun j => 0 < j.val)
  let Z : Finset (Fin n) := Finset.univ.filter (fun j => ¬ 0 < j.val)
  have hc (m : ℕ) : |∑ j : Fin n, c j * (j.val : ℝ) ^ m * x ^ j.val| ≤
      B * A ^ m * (m.factorial : ℝ) := by
    have heq : (∑ j : Fin n, c j * (j.val : ℝ) ^ m * x ^ j.val) =
        ∑ j ∈ P, (weights n j : ℝ) * (j.val : ℝ) ^ m * x ^ j.val := by
      unfold P
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : 0 < j.val <;> simp [c, hj]
    rw [heq]
    exact hmom n m x hx hx'
  have hstrip : ‖∑ j : Fin n, (c j : ℂ) * z ^ j.val‖ ≤ 2 * B :=
    exponential_strip hB hA hc ht
  have hpositive : (∑ j ∈ P, (weights n j : ℂ) * z ^ j.val) =
      ∑ j : Fin n, (c j : ℂ) * z ^ j.val := by
    unfold P
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 0 < j.val <;> simp [c, hj]
  have hZ (j : Fin n) (hj : j ∈ Z) : j.val = 0 :=
    Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hj).2
  have hZcard : Z.card ≤ 1 := Finset.card_le_one.mpr
    (fun j hj k hk => Fin.ext ((hZ j hj).trans (hZ k hk).symm))
  have hzero : ‖∑ j ∈ Z, (weights n j : ℂ) * z ^ j.val‖ ≤ D := by
    calc
      _ ≤ ∑ j ∈ Z, ‖(weights n j : ℂ) * z ^ j.val‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Z, D := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj₀ := hZ j hj
        rw [hj₀, pow_zero, mul_one, Complex.norm_ratCast]
        exact hsmall n j (by omega)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_of_le_one_left hD₀ (by exact_mod_cast hZcard)
  have hsum : ‖∑ j : Fin n, (weights n j : ℂ) * z ^ j.val‖ ≤ 2 * B + D := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => 0 < j.val)
      (fun j => (weights n j : ℂ) * z ^ j.val)]
    change ‖(∑ j ∈ P, (weights n j : ℂ) * z ^ j.val) +
      (∑ j ∈ Z, (weights n j : ℂ) * z ^ j.val)‖ ≤ _
    rw [hpositive]
    exact (norm_add_le _ _).trans (add_le_add hstrip hzero)
  have hz : ‖z‖ ≤ Real.exp 1 := by
    have hA₀ : (0 : ℝ) < 2 * A := by linarith
    have ht' : ‖t‖ ≤ 1 := ht.trans ((div_le_iff₀ hA₀).mpr (by linarith))
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, Complex.norm_exp]
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) hx'.le).trans
      (Real.exp_le_exp.mpr ((Complex.re_le_norm t).trans ht'))
  have heval : juliaEval n z = 1 + z * ∑ j : Fin n, (weights n j : ℂ) * z ^ j.val := by
    rw [juliaEval, juliaPoly, fromTail_eval, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]
    ring
  change ‖juliaEval n z‖ ≤ _
  rw [heval]
  apply (norm_add_le _ _).trans
  rw [norm_one, norm_mul]
  exact add_le_add_left (mul_le_mul hz hsum (norm_nonneg _) (Real.exp_nonneg _)) _

end FiniteJulia
