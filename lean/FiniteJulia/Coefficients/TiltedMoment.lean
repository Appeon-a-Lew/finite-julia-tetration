import FiniteJulia.Coefficients.FrozenMoment
import FiniteJulia.Coefficients.PrefixProbability
import FiniteJulia.Coefficients.ShiftFactor

/-! The relative determinant for the reduced subdiagonal weights
(k−1)/(k+1) tends to zero at a power rate. -/

open Finset
open scoped Classical
namespace FiniteJulia
noncomputable section

private theorem geometric_first_moment (n : ℕ) :
    (∑ k ∈ range n, (k:ℝ) / 2^k) + 2 * ((n:ℝ)+1) / 2^n = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,pow_succ]
    apply Eq.trans _ ih
    rw [div_mul_eq_div_div]
    ring

private theorem rare_sum (n : ℕ) :
    (∑ m ∈ range n, (m:ℝ) * rareMass n m) ≤ 4098 := by
  calc
    _ ≤ ∑ m ∈ range n, ((if m < 64 then (64:ℝ) else 0) + (m:ℝ)/2^m) := by
      refine sum_le_sum fun m hm => ?_
      split_ifs with h
      · have h64 : (m:ℝ) < 64 := by exact_mod_cast h
        apply le_add_of_le_of_nonneg _ (by positivity)
        exact (mul_le_of_le_one_right (by positivity) (rareMass_le_one n m)).trans h64.le
      · rw [zero_add,← mul_one_div (m:ℝ)]
        exact mul_le_mul_of_nonneg_left (rareMass_le (not_lt.mp h) (mem_range.mp hm))
          (by positivity)
    _ ≤ 4096 + 2 := by
      rw [sum_add_distrib]
      apply add_le_add
      · rw [← sum_filter]
        have h : (range n).filter (fun m => m < 64) ⊆ range 64 :=
          fun _ hm => mem_range.mpr (mem_filter.mp hm).2
        apply (sum_le_sum_of_subset_of_nonneg h (f := fun _ => (64:ℝ))
          (by intros; norm_num)).trans
        norm_num
      · exact (le_add_of_nonneg_right (by positivity)).trans_eq (geometric_first_moment n)
    _ = _ := by norm_num

private theorem average_penalty (n : ℕ) :
    frozenAverage n (fun s => ∑ m ∈ range n, if rarePrefix s m then (m : ℝ) else 0) =
      ∑ m ∈ range n, (m:ℝ) * rareMass n m := by
  have h (s : Finset (Fin n)) (m : ℕ) :
      (if rarePrefix s m then (m:ℝ) else 0) =
        (m:ℝ) * (if rarePrefix s m then 1 else 0) := by split <;> simp
  simp only [h, rareMass, frozenAverage, sum_mul, ← mul_div_assoc]
  simp only [mul_assoc, mul_sum, ← sum_div]
  rw [sum_comm]

def shiftAverage (n : ℕ) : ℝ :=
  frozenAverage n (fun s => ∏ k ∈ s, shiftFactor k.val)

theorem shiftAverage_nonneg (n : ℕ) : 0 ≤ shiftAverage n :=
  frozenAverage_nonneg fun _ => prod_nonneg fun _ _ => shiftFactor_nonneg _

/-- A fixed power saving in the normalized determinant. -/
theorem shiftAverage_moment (n : ℕ) :
    ((n:ℝ)+1) * (shiftAverage n)^32 ≤ 4164 := by
  let f (s : Finset (Fin n)) := ∏ k ∈ s, shiftFactor k.val
  have hf (s : Finset (Fin n)) : 0 ≤ f s :=
    prod_nonneg fun _ _ => shiftFactor_nonneg _
  apply (mul_le_mul_of_nonneg_left (frozenAverage_pow_le n f hf 32)
    (by positivity : 0 ≤ (n:ℝ)+1)).trans
  rw [← frozenAverage_mul]
  apply (frozenAverage_mono (prefix_prod_pow_le (n := n))).trans
  rw [frozenAverage_add,frozenAverage_const,average_penalty]
  exact (add_le_add le_rfl (rare_sum n)).trans_eq (by norm_num)

theorem shifted_det_moment (n : ℕ) :
    ((n:ℝ)+1) * ((shiftedVandermonde (fun j : Fin n => shiftFactor j.val)).det /
      (realMatrix n).det)^32 ≤ 4164 := by
  rw [← frozenAverage_prod]
  exact shiftAverage_moment n

end
end FiniteJulia
