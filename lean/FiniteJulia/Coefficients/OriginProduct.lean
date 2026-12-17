import FiniteJulia.Coefficients.CardinalProduct
import Mathlib.Tactic.FieldSimp

open Finset
open scoped BigOperators

namespace FiniteJulia

theorem prod_telescoping_ratio {n : ℕ} (hn : 2 ≤ n) :
    (∏ k ∈ Ico 2 n, ((k : ℝ) + 1) / ((k : ℝ) - 1)) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => norm_num
  | succ m ih =>
    change (∏ k ∈ Ico 2 (2 + m + 1), ((k : ℝ) + 1) / ((k : ℝ) - 1)) =
      ((2 + m + 1 : ℕ) : ℝ) * (((2 + m + 1 : ℕ) : ℝ) - 1) / 2
    rw [Finset.prod_Ico_succ_top (by omega : 2 ≤ 2 + m), ih]
    have h : (((2 + m : ℕ) : ℝ) - 1) ≠ 0 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    field_simp
    push_cast
    ring

/-- The product of the interpolation factors over a subset of `Ico 2 n`. -/
theorem origin_product_bound {Y : Finset ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hlo : ∀ k ∈ Y, 2 ≤ k) (hy : ∀ k ∈ Y, k < n) :
    (∏ k ∈ Y, (((k : ℝ) + 1) / ((k : ℝ) - 1))) ≤
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [← prod_telescoping_ratio hn]
  let ratio : ℕ → ℝ := fun k => ((k : ℝ) + 1) / ((k : ℝ) - 1)
  change (∏ k ∈ Y, ratio k) ≤ ∏ k ∈ Ico 2 n, ratio k
  have hsub : Y ⊆ Ico 2 n := fun k hk => Finset.mem_Ico.mpr ⟨hlo k hk, hy k hk⟩
  have hge (k : ℕ) (hk : k ∈ Ico 2 n) : 1 ≤ ratio k := by
    have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    change 1 ≤ ((k : ℝ) + 1) / ((k : ℝ) - 1)
    rw [le_div_iff₀ (by linarith), one_mul]
    linarith
  have hcompl : 1 ≤ ∏ k ∈ Ico 2 n \ Y, ratio k := by
    simpa using (Finset.prod_le_prod (s := Ico 2 n \ Y) (f := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) (fun k hk => hge k (Finset.mem_sdiff.mp hk).1))
  calc
    (∏ k ∈ Y, ratio k) ≤ (∏ k ∈ Ico 2 n \ Y, ratio k) * (∏ k ∈ Y, ratio k) :=
      le_mul_of_one_le_left
        (Finset.prod_nonneg fun k hk => zero_le_one.trans (hge k (hsub hk)))
        hcompl
    _ = ∏ k ∈ Ico 2 n, ratio k := Finset.prod_sdiff hsub

end FiniteJulia
