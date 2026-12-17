import FiniteJulia.Sparse.SparseCardinal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

open Finset Polynomial
open scoped BigOperators

namespace FiniteJulia

private theorem factorial_le_prod_of_positive (S : Finset ℕ) (h0 : 0 ∉ S) :
    S.card.factorial ≤ ∏ k ∈ S, k := by
  induction S using Finset.induction_on_max with
  | h0 => simp
  | step a S hmax ih =>
    have ha : a ∉ S := fun h => (hmax a h).false
    have hS₀ : 0 ∉ S := fun h => h0 (Finset.mem_insert_of_mem h)
    have ha₀ : 0 < a := Nat.pos_of_ne_zero fun h => h0 (h ▸ Finset.mem_insert_self a S)
    have hsub : insert a S ⊆ Icc 1 a := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Finset.mem_Icc.mpr ⟨ha₀, le_rfl⟩
      · exact Finset.mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero fun h => hS₀ (h ▸ hk), (hmax k hk).le⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ha, Nat.card_Icc, Nat.add_sub_cancel] at hcard
    rw [Finset.card_insert_of_notMem ha, Nat.factorial_succ, Finset.prod_insert ha]
    exact Nat.mul_le_mul hcard (ih hS₀)

private theorem prod_neg_C_mul_X (S : Finset ℕ) :
    (∏ k ∈ S, -(C ((k : ℝ)⁻¹) * X)) =
      C (∏ k ∈ S, -((k : ℝ)⁻¹)) * X ^ S.card := by
  simp_rw [← neg_mul, ← map_neg]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]

private theorem factorial_mul_abs_prod_coeff_le_one (S : Finset ℕ) (h0 : 0 ∉ S) (i : ℕ) :
    (i.factorial : ℝ) * |(∏ k ∈ S, -(C ((k : ℝ)⁻¹) * X)).coeff i| ≤ 1 := by
  rw [prod_neg_C_mul_X, Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i = S.card
  · rw [if_pos hi, Finset.abs_prod]
    simp_rw [abs_neg, abs_inv, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
    have hpos : 0 < ∏ k ∈ S, (k : ℝ) := by
      apply Finset.prod_pos
      intro k hk
      exact_mod_cast Nat.pos_of_ne_zero (fun h => h0 (h ▸ hk))
    apply (div_le_iff₀ hpos).mpr
    rw [one_mul, hi, ← Nat.cast_prod]
    exact_mod_cast factorial_le_prod_of_positive S h0
  · simp [hi]

/-- The factorial-weighted coefficients of a product over distinct positive roots. -/
theorem root_product_factorial_bound {Y : Finset ℕ} {m : ℕ} (hcard : Y.card ≤ m)
    (h0 : 0 ∉ Y) (i : ℕ) :
    (i.factorial : ℝ) *
        |(∏ k ∈ Y, (1 - Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X)).coeff i| ≤
      (2 : ℝ) ^ m := by
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_one_add, Polynomial.finset_sum_coeff]
  let term : Finset ℕ → ℝ := fun S => (∏ k ∈ S, -(C ((k : ℝ)⁻¹) * X)).coeff i
  change (i.factorial : ℝ) * |∑ S ∈ Y.powerset, term S| ≤ _
  calc
    _ ≤ (i.factorial : ℝ) * ∑ S ∈ Y.powerset, |term S| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ S ∈ Y.powerset, (i.factorial : ℝ) * |term S| := Finset.mul_sum _ _ _
    _ ≤ ∑ _S ∈ Y.powerset, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro S hS
      exact factorial_mul_abs_prod_coeff_le_one S (fun h => h0 (Finset.mem_powerset.mp hS h)) i
    _ = (2 : ℝ) ^ Y.card := by simp [Finset.card_powerset]
    _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hcard

end FiniteJulia
