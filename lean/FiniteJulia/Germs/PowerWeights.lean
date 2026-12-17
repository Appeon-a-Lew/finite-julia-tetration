import FiniteJulia.Sparse.CardinalRank
import FiniteJulia.Sparse.SparseLift
import FiniteJulia.Germs.PowerLimit
import FiniteJulia.Germs.PowerProduct
import FiniteJulia.Coefficients.DefectMoment
import FiniteJulia.Germs.SmallCoefficients

/-! All Julia coefficients admit one exponential envelope in their degree,
with a common subquadratic prefactor in the system size. -/

open Finset Filter Topology
namespace FiniteJulia
noncomputable section

theorem shiftAverage_le_defectAverage (n : ℕ) : shiftAverage n ≤ defectAverage n := by
  apply frozenAverage_mono
  intro s
  apply le_mul_of_one_le_left (prod_nonneg fun _ _ => shiftFactor_nonneg _)
  exact_mod_cast Nat.factorial_pos (prefixDefect s)

private theorem exponential_defect_cost (j m : ℕ) :
    (j:ℝ)^m ≤ Real.exp 1 ^ j * (m.factorial : ℝ) := by
  rw [← Real.exp_nat_mul, mul_one]
  exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp j
    (Nat.cast_nonneg j) m)

theorem julia_weight_power_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (j : Fin n), 2 ≤ j.val →
      |(weights n j : ℝ)| ≤ C^(j.val+1) * ((n:ℝ)^2 * defectAverage n) := by
  obtain ⟨D,hD,hprod⟩ := power_product_bound
  have hD0 := zero_lt_one.trans_le hD
  let C := 8 * (Real.exp 1 * D)
  have hC : 8 ≤ C := by
    have h₁ := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)) hD
    exact le_mul_of_one_le_right (by norm_num) h₁
  have hC0 : 0 < C := by linarith
  have hex : Real.exp 1 * D ≤ C := le_mul_of_one_le_left (by positivity) (by norm_num)
  refine ⟨C,by linarith,fun n j hj => ?_⟩
  have hn : 2 ≤ n := by omega
  rw [defectAverage, ← frozenAverage_mul, ← frozenAverage_mul]
  apply julia_weight_le_average
  · intro s
    have ht : 0 ≤ ∏ k ∈ s, shiftFactor k.val :=
      prod_nonneg fun _ _ => shiftFactor_nonneg _
    positivity
  intro s hjs ht
  let Y := otherNodes s j
  have hnot := not_mem_otherNodes s j
  have hroots := cardinalNumerator_zero s j
  have hs := cardinalNumerator_sparse hjs ht
  have hg := cardinalNumerator_grid hjs
  have hdet := frozen_det_nonneg s
  have hb := power_limit_bound hj hnot hroots hs (by positivity :
      0 ≤ (j.val:ℝ)^(prefixDefect s) * |(cardinalNumerator s j).eval (j.val:ℝ)|)
    (sparse_lift hj hnot hroots hs hg)
  rw [cardinalNumerator_node j j hjs, if_pos rfl, abs_of_nonneg hdet] at hb
  have hY := hprod j.val (Y.erase 0) (by omega) (fun h => hnot (mem_of_mem_erase h))
    (fun k hk => Nat.pos_of_ne_zero (mem_erase.mp hk).1)
  have hcost := exponential_defect_cost j.val (prefixDefect s)
  have hc : 8 * (Real.exp 1 * D)^j.val ≤ C^(j.val + 1) := by
    rw [pow_succ', mul_comm C]
    rw [mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hex _) hC (by norm_num) (by positivity)
  have hp : 0 ≤ ∏ k ∈ Y.erase 0, (k:ℝ)^(33/32:ℝ) /
      |(k:ℝ)^(33/32:ℝ) - (j.val:ℝ)^(33/32:ℝ)| :=
    prod_nonneg fun _ _ => by positivity
  have hS : 0 ≤ ∏ k ∈ Y, (shiftFactor k)⁻¹ :=
    prod_nonneg fun _ _ => inv_nonneg.mpr (shiftFactor_nonneg _)
  have hT : 0 ≤ ∏ k ∈ s, shiftFactor k.val :=
    prod_nonneg fun _ _ => shiftFactor_nonneg _
  apply hb.trans
  apply (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost hdet)
      (by norm_num : (0:ℝ) ≤ 8)) hY hp (by positivity))
    (otherNodes_tilt_le hn s j) hS (by positivity)).trans
  rw [mul_pow] at hc
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (n:ℝ)^2 * (((prefixDefect s).factorial:ℝ) *
      ∏ k ∈ s, shiftFactor k.val))) hdet)
  exact le_of_eq (by ring)

/-- One constant works for all k, including k depending on n. -/
theorem julia_coeff_power_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ k : ℕ,
      ‖(juliaPoly n).coeff k‖ ≤ C^k * (1 + (n:ℝ)^2 * defectAverage n) := by
  obtain ⟨C,hC,hweight⟩ := julia_weight_power_bound
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨C,hC,fun n hn k => ?_⟩
  have ha := defectAverage_nonneg n
  by_cases hk : k = 0
  · rw [hk,Polynomial.coeff_zero_eq_eval_zero, (juliaPoly_system _).2.1,norm_one,
      pow_zero,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  by_cases hsmall : k ≤ 2
  · apply (first_two_bound hn (by omega) hsmall).trans
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (shiftAverage_le_defectAverage n)
      (by positivity : 0 ≤ (n:ℝ)^2))).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC))
  by_cases hkn : k ≤ n
  · let j : Fin n := ⟨k-1, by omega⟩
    have he : j.val + 1 = k := by dsimp [j]; omega
    have hcoeff : (juliaPoly n).coeff k = (weights n j : ℂ) := by
      rw [← he]
      exact fromTail_coeff _ j
    have h := hweight n j (by omega)
    rw [he] at h
    rw [hcoeff,Complex.norm_ratCast]
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((juliaPoly_system n).1.trans_lt (by omega)),
      norm_zero]
    positivity

theorem defect_prefactor_little_o {r : ℝ} (hr : 1.97 < r) :
    Tendsto (fun n : ℕ => (1 + (n:ℝ)^2 * defectAverage n) / (n:ℝ)^r) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := defectAverage_moment
  exact tendsto_of_moment hr defectAverage_nonneg hC
    (fun n => by have := defectAverage_nonneg n; positivity)
    (Eventually.of_forall fun _ => le_rfl)

/-- At the exponent of the compact estimate, each individual coefficient
is negligible, without any bound assumed on the remaining coefficients. -/
theorem julia_coeff_little_o {r : ℝ} (hr : 1.97 < r) (k : ℕ) :
    Tendsto (fun n : ℕ => ‖(juliaPoly n).coeff k‖ / (n:ℝ)^r) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := julia_coeff_power_bound
  have hh := (defect_prefactor_little_o hr).const_mul (C^k)
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => div_nonneg (norm_nonneg _) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hC n hn k) (by positivity)

theorem julia_coeff_at_rate (k : ℕ) :
    Tendsto (fun n : ℕ => ‖(juliaPoly n).coeff k‖ / (n:ℝ)^ρ) atTop (𝓝 0) :=
  julia_coeff_little_o rate_lower k

end
end FiniteJulia
