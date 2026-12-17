import FiniteJulia.Estimates.Main
import FiniteJulia.Estimates.Coefficients

/-! Sufficient growth conditions on sums of radius-weighted coefficients. -/
open Filter Metric Set
open scoped Asymptotics Topology

namespace FiniteJulia

noncomputable section

private theorem boundaryMax_le_sqrt_of_weighted_l2 {C : ℝ}
    (hw : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), (‖(juliaPoly n).coeff j‖ * R ^ j) ^ 2) ≤ C)
    {n : ℕ} (hn : 0 < n) :
    M n ≤ (Real.sqrt 2 * Real.sqrt C) * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    M n ≤ Real.sqrt (n + 1) *
        Real.sqrt (∑ j ∈ Finset.range (n + 1), (‖(juliaPoly n).coeff j‖ * R ^ j) ^ 2) :=
      circleMax_le_weighted_coeff_l2 (juliaPoly_system n).1 (norm_nonneg _)
    _ ≤ Real.sqrt (n + 1) * Real.sqrt C :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hw n)) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (2 * (n : ℝ)) * Real.sqrt C :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow (n : ℝ)]
      ring

/-- A uniform bound on the weighted squares gives the compact error
exponent `1 / 2 - ρ`. -/
theorem l2_estimate {C : ℝ}
    (hw : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), (‖(juliaPoly n).coeff j‖ * R ^ j) ^ 2) ≤ C)
    {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ ball 0 R) :
    ∃ C' : ℝ, ∀ n : ℕ, 0 < n → ∀ z ∈ K,
      ‖juliaEval n z - P z‖ ≤ C' * (n : ℝ) ^ ((1 / 2 : ℝ) - ρ) := by
  obtain ⟨B, hB⟩ := compact_estimate hk hs
  refine ⟨max 0 B * (Real.sqrt 2 * Real.sqrt C), ?_⟩
  intro n hn z hz
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    ‖juliaEval n z - P z‖ ≤ B * (n : ℝ) ^ (-ρ) * M n := hB n hn z hz
    _ ≤ max 0 B * (n : ℝ) ^ (-ρ) * M n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 0 B) (by positivity))
        (circleMax_nonneg _ _)
    _ ≤ max 0 B * (n : ℝ) ^ (-ρ) * ((Real.sqrt 2 * Real.sqrt C) * (n : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (boundaryMax_le_sqrt_of_weighted_l2 hw hn) (by positivity)
    _ = _ := by
      rw [sub_eq_add_neg, Real.rpow_add hnp]
      ring

theorem convergence_of_l2 {C : ℝ}
    (hw : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), (‖(juliaPoly n).coeff j‖ * R ^ j) ^ 2) ≤ C) :
    JuliaLimit upperFixedPoint kneser := by
  apply convergence_of_linear (C := Real.sqrt 2 * Real.sqrt C)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n : ℝ) ^ (1 / 2 : ℝ) ≤ n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn' (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  exact (boundaryMax_le_sqrt_of_weighted_l2 hw hn).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))

/-- Little-o growth of the weighted absolute coefficient sums suffices
for compact-uniform convergence and convergence of the coefficients. -/
theorem convergence_of_weighted_l1_little_o
    (hw : (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), ‖(juliaPoly n).coeff j‖ * R ^ j)
      =o[atTop] (fun n : ℕ => (n : ℝ) ^ ρ)) :
    JuliaLimit upperFixedPoint kneser := by
  apply kneser_chart.julia_limit
  have ht := hw.tendsto_div_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · exact fun n => div_nonneg (circleMax_nonneg _ _) (by positivity)
  · intro n
    exact div_le_div_of_nonneg_right
      (circleMax_le_weighted_coeff_sum (juliaPoly_system n).1 (norm_nonneg _)) (by positivity)

end

end FiniteJulia
