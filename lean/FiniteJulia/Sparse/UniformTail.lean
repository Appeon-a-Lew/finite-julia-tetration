import FiniteJulia.Sparse.MassBelow
import FiniteJulia.Sparse.MassAbove
import FiniteJulia.Sparse.MassCriterion

/-! The envelope for all coefficients of degree at least four is
independent of the dimension of the finite Julia system. -/

open Finset
namespace FiniteJulia
noncomputable section

theorem exp_one_le_eleven_fourths : Real.exp 1 ≤ 11/4 := by
  have h := Real.exp_bound' (x := 1) (by norm_num) le_rfl (n := 3) (by decide)
  apply h.trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem power_factorial_discount (k : ℕ) :
    (k:ℝ)^k / ((k+1).factorial:ℝ) ≤ (Real.exp 1)^k := by
  calc
    _ ≤ (k:ℝ)^k / (k.factorial:ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    _ ≤ Real.exp k := Real.pow_div_factorial_le_exp k (Nat.cast_nonneg _) k
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

private theorem factorial_discount (k : ℕ) :
    1 / ((k+1).factorial:ℝ) ≤ (1 / 2:ℝ)^k := by
  have hf : 2^k ≤ (k+1).factorial := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ',Nat.factorial_succ (k+1)]
      exact Nat.mul_le_mul (by omega) ih
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hf)

theorem mass_above_discount {n : ℕ} (j : Fin n) (hj : 3 ≤ j.val) {k : ℕ} (hk : j.val < k) :
    cardinalMass j k / ((k+1).factorial:ℝ) ≤ Real.exp 2 ^ j.val * (11 / 12:ℝ)^k := by
  have hjR : (3:ℝ) ≤ j.val := by exact_mod_cast hj
  have hj₀ : (0:ℝ) < j.val := by linarith
  have he : Real.exp 1 / (j.val:ℝ) ≤ 11/12 :=
    (div_le_iff₀ hj₀).mpr (by linarith [exp_one_le_eleven_fourths])
  apply (div_le_div_of_nonneg_right (cardinalMass_above j (by omega) hk)
    (by positivity : 0 ≤ ((k+1).factorial:ℝ))).trans
  rw [mul_comm 2, Real.exp_nat_mul, mul_comm, mul_div_assoc, div_pow, div_right_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_div_of_nonneg_right (power_factorial_discount k)
    (by positivity : 0 ≤ (j.val:ℝ)^k)).trans
      (by rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) he _)

theorem julia_weight_uniform_tail :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (j : Fin n), 3 ≤ j.val →
      |(weights n j : ℝ)| ≤ C^(j.val+1) := by
  obtain ⟨B,hB,hbelow⟩ := cardinalMass_below
  let C := max 49 (max B (Real.exp 2))
  have h49 : 49 ≤ C := le_max_left _ _
  have hBC : B ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hEC : Real.exp 2 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC := hB.trans hBC
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨C,hC,fun n j hj => ?_⟩
  have hB0 := zero_lt_one.trans_le hB
  let W := C^j.val
  have hW : 1 ≤ W := one_le_pow₀ hC
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hl (x : ℕ) (hx : 0 < x) (hxj : x ≤ j.val) : cardinalMass j x ≤ W :=
    (hbelow n j x hx hxj).trans (pow_le_pow_left₀ hB0.le hBC j.val)
  let r := (11 / 12:ℝ)
  have hr : 0 ≤ r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  have hterm (k : ℕ) (hk : k ∈ Ico 1 n) :
      ((if k = j.val then 1 else 0) + cardinalMass j k) / ((k+1).factorial:ℝ)
        ≤ 2 * W * r^k := by
    by_cases hk' : k ≤ j.val
    · have hA : (if k = j.val then (1:ℝ) else 0) + cardinalMass j k ≤ 2 * W := by
        rw [two_mul]
        exact add_le_add (by split; exact hW; exact hW0.le) (hl k (mem_Ico.mp hk).1 hk')
      apply (div_le_div_of_nonneg_right hA (by positivity : 0 ≤ ((k+1).factorial:ℝ))).trans
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left ((factorial_discount k).trans
        (pow_le_pow_left₀ (by positivity) (by norm_num [r]) _)) (by positivity)
    · rw [if_neg (by omega),zero_add]
      apply (mass_above_discount j hj (by omega : j.val < k)).trans
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) hEC j.val).trans
          (by change W ≤ 2 * W; linarith)) (by positivity)
  have hsum : ∑ k ∈ Ico 1 n, 2 * W * r^k ≤ 2 * W * 12 := by
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply ((summable_geometric_of_lt_one hr hr').sum_le_tsum (Ico 1 n)
      (fun k _ => pow_nonneg hr k)).trans
    rw [tsum_geometric_of_lt_one hr hr']
    norm_num [r]
  apply (julia_weight_le_mass j).trans
  rw [if_neg (by omega),zero_add]
  apply (add_le_add (hl 1 (by decide) (by omega)) (mul_le_mul_of_nonneg_left
    ((sum_le_sum hterm).trans hsum) (by norm_num : (0:ℝ) ≤ 2))).trans
  rw [pow_succ]
  change W + 2 * (2 * W * 12) ≤ W * C
  nlinarith

/-- A common exponential constant in k, with no factor depending on n. -/
theorem julia_coeff_uniform_tail :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n k : ℕ, 4 ≤ k → ‖(juliaPoly n).coeff k‖ ≤ C^k := by
  obtain ⟨C,hC,h⟩ := julia_weight_uniform_tail
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨C,hC,fun n k hk => ?_⟩
  by_cases hkn : k ≤ n
  · let j : Fin n := ⟨k-1,by omega⟩
    have he : j.val+1 = k := by dsimp [j]; omega
    rw [← he,show (juliaPoly n).coeff (j.val+1) = (weights n j : ℂ) from fromTail_coeff _ j,
      Complex.norm_ratCast]
    exact h n j (by omega)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((juliaPoly_system n).1.trans_lt (by omega)),
      norm_zero]
    positivity

end
end FiniteJulia
