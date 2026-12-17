import FiniteJulia.Estimates.Main
import FiniteJulia.Constants.RadiusBound
import FiniteJulia.Coefficients.FiniteWeights

/-! Apply the rational certificates at 11/8 to the boundary value M
appearing in the convergence criterion. -/

namespace FiniteJulia

theorem boundary_le_rational_sum (n : ℕ) : M n ≤ (weightedJuliaCoeffSum n : ℝ) := by
  apply (circleMax_le_weighted_coeff_sum (juliaPoly_system n).1 (norm_nonneg _)).trans
  have hR := upperFixedPoint_spec.radius_lt_eleven_eighths.le
  refine (Finset.sum_le_sum (g := fun j => ‖(juliaPoly n).coeff j‖ * (11/8 : ℝ)^j)
    fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR j)
      (norm_nonneg _)).trans_eq ?_
  rw [Finset.sum_range_succ',← Fin.sum_univ_eq_sum_range,add_comm]
  have htail (j : Fin n) : (juliaPoly n).coeff (j.val + 1) = (weights n j : ℂ) :=
    fromTail_coeff _ j
  simp only [Polynomial.coeff_zero_eq_eval_zero,(juliaPoly_system n).2.1,
    norm_one,pow_zero,mul_one,htail,Complex.norm_ratCast,weightedJuliaCoeffSum]
  push_cast
  rfl

theorem finite_boundary_bound (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ 48) :
    M n < 3.56849357128637 := by
  have h : weightedJuliaCoeffSum n ≤ weightedJuliaCoeffSum 16 := by
    by_cases he : n = 16
    · exact he ▸ le_rfl
    exact (finite_weighted_coeff_sum_strict_max n hn hN he).le
  have ht := (Rat.cast_lt (K := ℝ)).mpr (h.trans_lt finite_weighted_coeff_sum_sixteen.2)
  apply (boundary_le_rational_sum n).trans_lt
  norm_num at ht ⊢
  exact ht

end FiniteJulia
