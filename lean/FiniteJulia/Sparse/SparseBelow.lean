import FiniteJulia.Sparse.SparseLift

/-! Power-grid bounds at integer arguments below the normalization node. -/

open Polynomial Finset
open scoped BigOperators

namespace FiniteJulia

/-- The power-grid comparison holds at every positive integer below the
normalization node, including between the prescribed roots. -/
theorem sparse_lift_below {q : ℝ[X]} {j : ℕ} {Y : Finset ℕ} {B : ℕ} (hj : 2 ≤ j)
    (hnot : j ∉ Y) (hr : ∀ l ∈ Y, q.eval (l : ℝ) = 0)
    (hs : q.support.card + (if 0 ∈ Y then 1 else 0) ≤ Y.card + 1)
    (hg : ∀ e ∈ q.support, 33 * (q.support.filter (· < e)).card ≤ 32 * e + B)
    {k : ℕ} (hk : 1 ≤ k) (hkj : k < j) :
    |q.eval (k : ℝ)| ≤ ((j : ℝ) ^ B * |q.eval (j : ℝ)|) *
      ∏ l ∈ Y.erase 0, (|(l : ℝ) ^ (33 / 32 : ℝ) - (k : ℝ) ^ (33 / 32 : ℝ)| /
        |(l : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|) := by
  let t := (k : ℝ) ^ (1 / 32 : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have htj : t < (j : ℝ) ^ (1 / 32 : ℝ) :=
    Real.rpow_lt_rpow (Nat.cast_nonneg k) (by exact_mod_cast hkj) (by norm_num)
  have ht32 : t ^ (32 : ℕ) = (k : ℝ) := by
    change ((k : ℝ) ^ (1 / 32 : ℝ)) ^ (32 : ℕ) = (k : ℝ)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
    norm_num
  have ht33 : t ^ (33 : ℕ) = (k : ℝ) ^ (33 / 32 : ℝ) := by
    change ((k : ℝ) ^ (1 / 32 : ℝ)) ^ (33 : ℕ) = (k : ℝ) ^ (33 / 32 : ℝ)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
    congr 1
    norm_num
  have h := sparse_lift_at hj hnot hr hs hg t (zero_lt_one.trans_le ht) htj
  rw [ht32, ht33] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ ht)).trans h

end FiniteJulia
