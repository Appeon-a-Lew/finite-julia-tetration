import FiniteJulia.Germs.SmallCoefficients

/-! Split off the terms of degrees zero, one and two from the sufficient
coefficient growth bound. The remaining tail is an explicit hypothesis. -/

open Filter Finset Topology
namespace FiniteJulia
noncomputable section

def weightedTail (n : ℕ) : ℝ :=
  ∑ k ∈ Ico 3 (n+1), ‖(juliaPoly n).coeff k‖ * R^k

theorem weighted_head_little_o :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ range 3, ‖(juliaPoly n).coeff k‖ * R^k) / (n:ℝ)^ρ) atTop (𝓝 0) := by
  have h0 := (tendsto_rpow_neg_atTop (zero_lt_one.trans upperFixedPoint_spec.rate_gt_one)).comp
    tendsto_natCast_atTop_atTop
  have h1 := (first_two_at_rate (k := 1) le_rfl (by decide)).mul_const R
  have h2 := (first_two_at_rate (k := 2) (by decide) le_rfl).mul_const (R^2)
  have h : Tendsto (fun n : ℕ => (1:ℝ) / (n:ℝ)^ρ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_neg (Nat.cast_nonneg _), one_div] using h0
  have hs := (h.add h1).add h2
  simp only [zero_mul,zero_add] at hs
  simp only [sum_range_succ,sum_range_zero,zero_add,add_div,Polynomial.coeff_zero_eq_eval_zero,
    (juliaPoly_system _).2.1,norm_one,pow_zero,pow_one,mul_one,mul_div_right_comm]
  exact hs

theorem growth_of_weighted_tail
    (h : Tendsto (fun n : ℕ => weightedTail n / (n:ℝ)^ρ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => M n / (n:ℝ)^ρ) atTop (𝓝 0) := by
  have ht := weighted_head_little_o.add h
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => div_nonneg (circleMax_nonneg _ _) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [weightedTail, ← add_div,sum_range_add_sum_Ico _ (by omega)]
  exact div_le_div_of_nonneg_right
    (circleMax_le_weighted_coeff_sum (juliaPoly_system n).1 (norm_nonneg _)) (by positivity)

/-- Sufficient remaining estimate. No terms of degree zero through two
occur in the hypothesis. -/
theorem convergence_of_weighted_tail
    (h : Tendsto (fun n : ℕ => weightedTail n / (n:ℝ)^ρ) atTop (𝓝 0)) :
    JuliaLimit upperFixedPoint kneser :=
  kneser_chart.julia_limit (growth_of_weighted_tail h)

end
end FiniteJulia
