import FiniteJulia.Coefficients.FrozenTerminal
import FiniteJulia.Coefficients.FrozenFischer

/-! Quantitative comparisons for adding a set of shifted columns. -/

open Finset
namespace FiniteJulia
noncomputable section
variable {n : ℕ}

theorem frozen_det_insert_cost (s : Finset (Fin n)) {j : Fin n} (hjt : j.val+1 < n) :
    (frozen s).det ≤ (4:ℝ)^n * (frozen (insert j s)).det := by
  by_cases hjs : j ∈ s
  · rw [insert_eq_of_mem hjs]
    exact le_mul_of_one_le_left (frozen_det_nonneg _) (one_le_pow₀ (by norm_num))
  by_cases hs : ∀ k ∈ s, k.val+1 < n
  · let t := univ.filter fun k : Fin n => k.val+1 < n ∧ k ≠ j
    have hst : s ⊆ t := fun k hk =>
      mem_filter.mpr ⟨mem_univ _,hs k hk,fun he => hjs (he ▸ hk)⟩
    have ht (k : Fin n) (hk : k ∈ t) := (mem_filter.mp hk).2.1
    have hj : j ∉ t := by simp [t]
    have he := frozen_det_le_four_pow_mul_terminal ht hj hjt
      (fun k h he => mem_filter.mpr ⟨mem_univ _,h,he⟩)
    apply le_of_mul_le_mul_right _ (frozen_det_pos ht)
    calc
      _ ≤ (frozen s).det * (4^n * (frozen (insert j t)).det) :=
        mul_le_mul_of_nonneg_left he (frozen_det_nonneg _)
      _ = 4^n * ((frozen (insert j t)).det * (frozen s).det) := by ring
      _ ≤ 4^n * ((frozen (insert j s)).det * (frozen t).det) :=
        mul_le_mul_of_nonneg_left (frozen_det_marginal hst hj) (by positivity)
      _ = _ := by ring
  · push_neg at hs
    obtain ⟨k,hk,h⟩ := hs
    rw [frozen_det_zero_of_terminal hk (not_lt_of_ge h)]
    exact mul_nonneg (by positivity) (frozen_det_nonneg _)

theorem frozen_det_union_cost (s : Finset (Fin n)) {u : Finset (Fin n)}
    (hu : ∀ k ∈ u, k.val + 1 < n) :
    (frozen s).det ≤ (4:ℝ)^(n*u.card) * (frozen (s ∪ u)).det := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert k u hk ih =>
    rw [card_insert_of_notMem hk,Nat.mul_add,Nat.mul_one,pow_add,union_insert,mul_assoc]
    exact (ih (fun _ hi => hu _ (mem_insert_of_mem hi))).trans
      (mul_le_mul_of_nonneg_left (frozen_det_insert_cost _ (hu k (mem_insert_self _ _)))
        (by positivity))

/-- The gain from adding a prescribed group of shifts is smallest
when all of the other eligible columns are already shifted. -/
theorem frozen_det_union_marginal {s t u : Finset (Fin n)} (hst : s ⊆ t)
    (hu : ∀ k ∈ u, k ∈ t → k ∈ s) :
    (frozen (t ∪ u)).det * (frozen s).det ≤ (frozen (s ∪ u)).det * (frozen t).det := by
  induction u using Finset.induction_on with
  | empty => simp [mul_comm]
  | @insert k u hk ih =>
    have hsu : s ∪ u ⊆ t ∪ u := union_subset_union hst Subset.rfl
    have hprev := ih (fun l hl => hu l (mem_insert_of_mem hl))
    rw [union_insert,union_insert]
    by_cases hkt : k ∈ t
    · rwa [insert_eq_of_mem (mem_union_left u hkt),
        insert_eq_of_mem (mem_union_left u (hu k (mem_insert_self _ _) hkt))]
    by_cases ht : ∀ l ∈ t ∪ u, l.val+1 < n
    · have hku : k ∉ t ∪ u := by simp [hkt,hk]
      apply le_of_mul_le_mul_right _ (frozen_det_pos ht)
      calc
        _ = (frozen (insert k (t ∪ u))).det *
            ((frozen (t ∪ u)).det * (frozen s).det) := by ring
        _ ≤ (frozen (insert k (t ∪ u))).det *
            ((frozen (s ∪ u)).det * (frozen t).det) :=
          mul_le_mul_of_nonneg_left hprev (frozen_det_nonneg _)
        _ = ((frozen (insert k (t ∪ u))).det * (frozen (s ∪ u)).det) * (frozen t).det :=
          (mul_assoc _ _ _).symm
        _ ≤ ((frozen (insert k (s ∪ u))).det * (frozen (t ∪ u)).det) * (frozen t).det :=
          mul_le_mul_of_nonneg_right (frozen_det_marginal hsu hku) (frozen_det_nonneg _)
        _ = _ := by ring
    · push_neg at ht
      obtain ⟨l,hl,h⟩ := ht
      rw [frozen_det_zero_of_terminal (show l ∈ insert k (t ∪ u) from mem_insert_of_mem hl) (not_lt_of_ge h),zero_mul]
      exact mul_nonneg (frozen_det_nonneg _) (frozen_det_nonneg _)

end
end FiniteJulia
