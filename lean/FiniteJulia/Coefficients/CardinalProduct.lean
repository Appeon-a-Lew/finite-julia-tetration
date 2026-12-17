import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

namespace FiniteJulia

private noncomputable def cardinalFactor (j k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / |(k : ℝ) - (j : ℝ)|

private theorem cardinalFactor_nonneg (j k : ℕ) : 0 ≤ cardinalFactor j k := by
  unfold cardinalFactor
  positivity

private theorem cardinalFactor_left {j k : ℕ} (h : k ≤ j) :
    cardinalFactor j k = ((k : ℝ) + 1) / ((j : ℝ) - k) := by
  rw [cardinalFactor, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]

private theorem cardinalFactor_right {j k : ℕ} (h : j ≤ k) :
    cardinalFactor j k = ((k : ℝ) + 1) / ((k : ℝ) - j) := by
  rw [cardinalFactor, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private theorem prod_subset_of_one_le {s t : Finset ℕ} {f : ℕ → ℝ}
    (hst : s ⊆ t) (hf : ∀ k ∈ t, 1 ≤ f k) :
    (∏ k ∈ s, f k) ≤ ∏ k ∈ t, f k := by
  have hprod : 1 ≤ ∏ k ∈ t \ s, f k := by
    simpa using (Finset.prod_le_prod (s := t \ s) (f := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) (fun k hk => hf k (Finset.mem_sdiff.mp hk).1))
  calc
    (∏ k ∈ s, f k) ≤ (∏ k ∈ t \ s, f k) * (∏ k ∈ s, f k) :=
      le_mul_of_one_le_left (Finset.prod_nonneg (fun k hk => zero_le_one.trans (hf k (hst hk))))
        hprod
    _ = _ := Finset.prod_sdiff hst

private theorem choose_eq_descending_product {j r : ℕ} (hr : r ≤ j) :
    (∏ t ∈ range r, (((j : ℝ) - t) / ((t : ℝ) + 1))) = (j.choose r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ j := by omega
    rw [Finset.prod_range_succ, ih hr', ← mul_div_assoc]
    apply (div_eq_iff (by positivity)).mpr
    have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq j r)
    push_cast [Nat.cast_sub hr'] at h ⊢
    exact h.symm

private theorem prod_cardinalFactor_left_interval {j r : ℕ} (hr : r ≤ j) :
    (∏ k ∈ Ico (j - r) j, cardinalFactor j k) = (j.choose r : ℝ) := by
  rw [← choose_eq_descending_product hr]
  symm
  refine Finset.prod_nbij' (fun t => j - (t + 1)) (fun k => j - (k + 1)) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_range, mem_Ico]
    omega
  · simp only [mem_range, mem_Ico]
    omega
  · simp only [mem_range]
    omega
  · simp only [mem_Ico]
    omega
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    change _ = cardinalFactor j (j - (t + 1))
    rw [cardinalFactor_left (Nat.sub_le ..), Nat.cast_sub (by omega : t + 1 ≤ j)]
    push_cast
    congr 1 <;> ring

private theorem prod_cardinalFactor_right_interval {j n : ℕ} (hj : j < n) :
    (∏ k ∈ Ico (j + 1) n, cardinalFactor j k) = (n.choose (j + 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
  clear hj
  induction m with
  | zero => simp
  | succ m ih =>
    change (∏ k ∈ Ico (j + 1) (j + 1 + m + 1), cardinalFactor j k) =
      ((j + 1 + m + 1).choose (j + 1) : ℝ)
    have hprev : j + 1 ≤ j + 1 + m := by omega
    have hnext : j ≤ j + 1 + m := by omega
    rw [Finset.prod_Ico_succ_top hprev, ih, cardinalFactor_right hnext, ← mul_div_assoc]
    apply (div_eq_iff (by push_cast; linarith)).mpr
    have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_mul_succ_eq (j + 1 + m) (j + 1))
    push_cast [Nat.cast_sub (by omega : j + 1 ≤ j + 1 + m + 1)] at h ⊢
    rw [Nat.cast_sub hnext] at h
    push_cast at h
    exact h

private theorem prod_cardinalFactor_left_bound {j : ℕ} {S : Finset ℕ}
    (hS : ∀ k ∈ S, k < j) :
    (∏ k ∈ S, cardinalFactor j k) ≤ (2 : ℝ) ^ j := by
  let p : ℕ → Prop := fun k => j - j / 2 ≤ k
  have hsmall : (∏ k ∈ S.filter (fun k => ¬ p k), cardinalFactor j k) ≤ 1 := by
    refine Finset.prod_le_one (fun k _ => cardinalFactor_nonneg j k) ?_
    intro k hk
    have hkj := hS k (Finset.mem_filter.mp hk).1
    have hp : k < j - j / 2 := Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2
    rw [cardinalFactor_left hkj.le, div_le_iff₀ (sub_pos.mpr (by exact_mod_cast hkj))]
    have h' : (k : ℝ) + 1 + k ≤ j := by
      exact_mod_cast (show k + 1 + k ≤ j by omega)
    linarith
  have hlarge : (∏ k ∈ S.filter p, cardinalFactor j k) ≤ (j.choose (j / 2) : ℝ) := by
    rw [← prod_cardinalFactor_left_interval (by omega : j / 2 ≤ j)]
    apply prod_subset_of_one_le
    · intro k hk
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, hS k (Finset.mem_filter.mp hk).1⟩
    · intro k hk
      obtain ⟨hklo, hkhi⟩ := Finset.mem_Ico.mp hk
      rw [cardinalFactor_left hkhi.le, le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hkhi)), one_mul]
      have h : (j : ℝ) ≤ k + 1 + (k : ℝ) := by
        exact_mod_cast (show j ≤ k + 1 + k by omega)
      linarith
  rw [← Finset.prod_filter_mul_prod_filter_not S p (cardinalFactor j)]
  apply (mul_le_mul hlarge hsmall (Finset.prod_nonneg (fun k _ => cardinalFactor_nonneg j k))
    (by positivity)).trans
  rw [mul_one]
  exact_mod_cast Nat.choose_le_two_pow j (j / 2)

/-- The product of the cardinal interpolation factors on a subset of `range n` avoiding `j`. -/
theorem cardinal_product_bound {Y : Finset ℕ} {n j : ℕ} (hj : j < n) (hnot : j ∉ Y)
    (hy : ∀ k ∈ Y, k < n) :
    (∏ k ∈ Y, (((k : ℝ) + 1) / |(k : ℝ) - (j : ℝ)|)) ≤
      (2 : ℝ) ^ j * (n.choose (j + 1) : ℝ) := by
  change (∏ k ∈ Y, cardinalFactor j k) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not Y (fun k => k < j) (cardinalFactor j)]
  have hlo := prod_cardinalFactor_left_bound (S := Y.filter (fun k => k < j))
    (fun k hk => (Finset.mem_filter.mp hk).2)
  have hhi : (∏ k ∈ Y.filter (fun k => ¬ k < j), cardinalFactor j k) ≤
      (n.choose (j + 1) : ℝ) := by
    rw [← prod_cardinalFactor_right_interval hj]
    apply prod_subset_of_one_le
    · intro k hk
      obtain ⟨hkY, hkj⟩ := Finset.mem_filter.mp hk
      have hne : j ≠ k := by rintro rfl; exact hnot hkY
      exact Finset.mem_Ico.mpr ⟨by omega, hy k hkY⟩
    · intro k hk
      have hkj : j < k := (Finset.mem_Ico.mp hk).1
      rw [cardinalFactor_right hkj.le, le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hkj))]
      have hj₀ : (0 : ℝ) ≤ j := by positivity
      linarith
  exact mul_le_mul hlo hhi (Finset.prod_nonneg (fun k _ => cardinalFactor_nonneg j k))
    (by positivity)

end FiniteJulia
