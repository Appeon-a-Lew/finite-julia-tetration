import FiniteJulia.Sparse.TinyMass
import FiniteJulia.Sparse.ThinMoment
import FiniteJulia.Estimates.DiskEstimate

/-! A uniform exponential envelope for the coefficients of the actual finite systems.
The base is independent of the degree and dimension. It does not yet give the
critical radius of the Kneser solution. -/

open Finset Metric
namespace FiniteJulia
noncomputable section

/-- The three low weights, for which the elementary exterior geometric
sum would not converge, are uniformly bounded as well. -/
theorem julia_weight_uniform_small :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (j : Fin n), j.val < 3 → |(weights n j : ℝ)| ≤ C := by
  obtain ⟨K,hK,h⟩ := free_nodes_moment
  exact tiny_weight_of_moment hK h

/-- The same coefficient bound holds for every finite Julia system. -/
theorem julia_coeff_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n k : ℕ, ‖(juliaPoly n).coeff k‖ ≤ C^k := by
  obtain ⟨A,hA,hsmall⟩ := julia_weight_uniform_small
  obtain ⟨B,hB,hbig⟩ := julia_coeff_uniform_tail
  let C := max A B
  have hAC : A ≤ C := le_max_left _ _
  have hBC : B ≤ C := le_max_right _ _
  have hC := hA.trans hAC
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨C,hC,fun n k => ?_⟩
  by_cases hk : 4 ≤ k
  · exact (hbig n k hk).trans (pow_le_pow_left₀ (zero_le_one.trans hB) hBC k)
  by_cases hz : k = 0
  · rw [hz, Polynomial.coeff_zero_eq_eval_zero,(juliaPoly_system n).2.1,norm_one,pow_zero]
  by_cases hkn : k ≤ n
  · let j : Fin n := ⟨k-1,by omega⟩
    have he : j.val + 1 = k := by dsimp [j]; omega
    have he' : (juliaPoly n).coeff k = (weights n j : ℂ) := by
      rw [← he]; exact fromTail_coeff _ j
    rw [he',Complex.norm_ratCast]
    exact (hsmall n j (by omega)).trans (hAC.trans (le_self_pow₀ hC hz))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((juliaPoly_system n).1.trans_lt (by omega)),
      norm_zero]
    positivity

/-- Uniform boundedness of the weighted absolute sum for a fixed, positive radius. -/
theorem julia_uniform_weighted_disk :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ,
      ∑ k ∈ range (n+1), ‖(juliaPoly n).coeff k‖ * d^k ≤ 2 := by
  obtain ⟨C,hC,h⟩ := julia_coeff_uniform
  have hC0 := zero_lt_one.trans_le hC
  let d := 1 / (2*C)
  have hd : 0 < d := by unfold d; positivity
  have he : C*d = 1/2 := by unfold d; field_simp
  refine ⟨d,hd,fun n => ?_⟩
  apply le_trans _ (sum_geometric_two_le (n+1))
  apply sum_le_sum
  intro k _
  apply (mul_le_mul_of_nonneg_right (h n k) (pow_nonneg hd.le k)).trans_eq
  rw [← mul_pow,he]

/-- All the original polynomials, without any rescaling, are bounded on a
single fixed disk about zero. -/
theorem julia_uniform_disk :
    ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (z : ℂ), z ∈ closedBall (0:ℂ) d → ‖juliaEval n z‖ ≤ 2 := by
  obtain ⟨d,hd,h⟩ := julia_uniform_weighted_disk
  refine ⟨d,hd,fun n z hz => ?_⟩
  rw [juliaEval,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system _).1)]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (h n)
  exact sum_le_sum fun k _ => by
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) _) (norm_nonneg _)

end
end FiniteJulia
