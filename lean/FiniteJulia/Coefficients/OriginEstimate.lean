import FiniteJulia.Coefficients.FrozenAverage
import FiniteJulia.Coefficients.ShiftFactor
import FiniteJulia.Sparse.SparseMonotone

/-! Bounding the linear coefficient requires the cardinal polynomial at zero.
The prescribed node one, when present, is handled by its derivative. -/
open Polynomial Finset
namespace FiniteJulia
noncomputable section

private theorem origin_ratio_product_nonneg {Y : Finset ℕ} (hlo : ∀ k ∈ Y, 2 ≤ k) :
    0 ≤ ∏ k ∈ Y, (((k : ℝ) + 1) / ((k : ℝ) - 1)) := by
  apply prod_nonneg
  intro k hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hlo k hk
  exact div_nonneg (by positivity) (by linarith)

private theorem two_le_of_mem_erase_one {Y : Finset ℕ} (h0 : 0 ∉ Y) :
    ∀ k ∈ Y.erase 1, 2 ≤ k := by
  intro k hk
  have hk0 : k ≠ 0 := fun he => h0 (he ▸ mem_of_mem_erase hk)
  have hk1 := (mem_erase.mp hk).1
  omega

private theorem origin_comparison {s : ℝ[X]} {Y : Finset ℕ}
    (hlo : ∀ k ∈ Y, 2 ≤ k) (hs : |s.eval (-1)| ≤ |s.eval 1|) :
    |(s * ∏ k ∈ Y, (X - C (k : ℝ))).eval (-1)| ≤
      (∏ k ∈ Y, (((k : ℝ) + 1) / ((k : ℝ) - 1))) *
        |(s * ∏ k ∈ Y, (X - C (k : ℝ))).eval 1| := by
  let f (k : ℕ) := ((k : ℝ) + 1) / ((k : ℝ) - 1)
  have hmul : (∏ k ∈ Y, |-1 - (k : ℝ)|) =
      (∏ k ∈ Y, f k) * ∏ k ∈ Y, |1 - (k : ℝ)| := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro k hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hlo k hk
    rw [abs_of_neg (by linarith : -1 - (k : ℝ) < 0),
      abs_sub_comm,abs_of_pos (by linarith : 0 < (k : ℝ) - 1)]
    dsimp [f]
    rw [div_mul_cancel₀ _ (by linarith)]
    ring
  simp only [eval_mul,eval_prod,eval_sub,eval_X,eval_C,abs_mul,abs_prod]
  rw [hmul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs (prod_nonneg fun _ _ => abs_nonneg _))
    (origin_ratio_product_nonneg hlo)

private theorem origin_cardinal {q : ℝ[X]} {Y : Finset ℕ} (h0 : 0 ∉ Y)
    (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : (q.support ∪ {0, 1}).card ≤ Y.card + 1) :
    |q.eval (-1)| ≤
      (2 * ∏ k ∈ Y.erase 1, (((k : ℝ) + 1) / ((k : ℝ) - 1))) * |q.eval 0| := by
  have hc : q.support.card ≤ Y.card + 1 := (card_le_card subset_union_left).trans hs
  obtain ⟨s, hfac, hmono⟩ := sparse_factor_at_nodes hr (by simp [h0, hc])
  have hrest := two_le_of_mem_erase_one h0
  have hcmp := origin_comparison hrest (hmono (x := -1) (y := 1) (by norm_num))
  have hprod := origin_ratio_product_nonneg hrest
  have hc' : ((q.support.erase 0).erase 1).card + 1 ≤ Y.card := by
    have he : q.support ∪ {0,1} = insert 0 (insert 1 ((q.support.erase 0).erase 1)) := by
      ext i
      simp
      tauto
    rw [he,card_insert_of_notMem (by simp),card_insert_of_notMem (by simp)] at hs
    omega
  by_cases h1 : 1 ∈ Y
  · have hd := sparse_deriv_unit_le_eval_zero h0 h1 hr hc'
    let g := s * ∏ k ∈ Y.erase 1, (X - C (k : ℝ))
    have he : q = g * (X - 1) := by
      rw [hfac, ← mul_prod_erase Y _ h1]
      simp [g,mul_left_comm,mul_comm]
    have he' : q.derivative.eval 1 = g.eval 1 := by
      rw [he,derivative_mul]
      simp
    rw [he'] at hd
    have hneg : |q.eval (-1)| = 2 * |g.eval (-1)| := by
      rw [he,eval_mul,eval_sub,eval_X,eval_one,abs_mul]
      norm_num
      ring
    rw [hneg]
    apply (mul_le_mul_of_nonneg_left hcmp (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) hprod)
  · rw [erase_eq_of_notMem h1, ← hfac] at hcmp
    have hc0 : (q.support.erase 0).card ≤ Y.card := by
      by_cases h : 1 ∈ q.support.erase 0
      · rw [card_erase_of_mem h] at hc'
        omega
      · rw [erase_eq_of_notMem h] at hc'
        omega
    have heval := sparse_eval_unit_le h0 hr hc0 zero_le_one le_rfl
    rw [erase_eq_of_notMem h1] at hprod ⊢
    exact hcmp.trans (mul_le_mul (by linarith) heval (abs_nonneg _) (by positivity))

private theorem origin_frozen {n : ℕ} (hn : 2 ≤ n) {s : Finset (Fin n)} (j : Fin n)
    (hj : j.val = 0) (hjs : j ∉ s) (ht : ∀ k ∈ s, k.val + 1 < n) :
    |(cardinalNumerator s j).eval 0 - (cardinalNumerator s j).eval (-1)| ≤
      (1 + 2 * ∏ k ∈ (otherNodes s j).erase 1, (((k : ℝ) + 1) / ((k : ℝ) - 1))) *
        (frozen s).det := by
  have h0 := not_mem_otherNodes s j
  rw [hj] at h0
  have hu : ({0,1} : Finset ℕ) ⊆ range n := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    exact mem_range.mpr (by omega)
  have hfree : ∀ k ∈ s, k.val + 1 ∉ ({0,1} : Finset ℕ) := by
    intro k hk
    have hne : k.val ≠ j.val := fun he => hjs (Fin.ext he ▸ hk)
    simp only [mem_insert,mem_singleton]
    omega
  have he := origin_cardinal h0 (cardinalNumerator_zero s j) (cardinalNumerator_support_union hjs ht hu hfree)
  have hd := cardinalNumerator_node j j hjs
  rw [if_pos rfl,hj,Nat.cast_zero] at hd
  refine (abs_sub _ _).trans ((add_le_add le_rfl he).trans_eq ?_)
  rw [hd,abs_of_nonneg (frozen_det_nonneg s),add_mul,one_mul]

/-- A polynomial bound for the first weight, including the column omitted
from the positive-node interpolation estimate. -/
theorem julia_weight_origin {n : ℕ} (hn : 2 ≤ n) (j : Fin n) (hj : j.val = 0) :
    |(weights n j : ℝ)| ≤ 1 + (n : ℝ) * (n - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) * (n - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  apply julia_weight_le_of_frozen j (by positivity)
  intro s hjs ht
  have h0 := not_mem_otherNodes s j
  rw [hj] at h0
  have hb := origin_product_bound hn (two_le_of_mem_erase_one h0)
    (fun k hk => otherNodes_lt s j k (mem_of_mem_erase hk))
  exact (origin_frozen hn j hj hjs ht).trans
    (mul_le_mul_of_nonneg_right (by linarith) (frozen_det_nonneg s))

theorem julia_linear_coeff_bound (n : ℕ) :
    ‖(juliaPoly n).coeff 1‖ ≤ 1 + (n : ℝ) * (n - 1) := by
  by_cases hn : 2 ≤ n
  · let j : Fin n := ⟨0,by omega⟩
    have hc : (juliaPoly n).coeff 1 = (weights n j : ℂ) := fromTail_coeff _ j
    rw [hc,Complex.norm_ratCast]
    exact julia_weight_origin hn j rfl
  · have he : (juliaPoly n).coeff 1 = 0 := by
      have hd : (juliaPoly n).natDegree < 1 + 1 := (juliaPoly_system n).1.trans_lt (by omega)
      have h1 := juliaPoly_eval_one n
      rw [eval_eq_sum_range' hd] at h1
      simp only [sum_range_succ,sum_range_zero,zero_add,coeff_zero_eq_eval_zero,
        (juliaPoly_system n).2.1,one_pow,mul_one] at h1
      exact add_eq_left.mp h1
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> norm_num [he]

private theorem one_frozen {n : ℕ} {s : Finset (Fin n)} (j : Fin n)
    (hj : j.val = 1) (hjs : j ∉ s) (ht : ∀ k ∈ s, k.val + 1 < n) :
    |(cardinalNumerator s j).eval 0 - (cardinalNumerator s j).eval (-1)| ≤
      (2 * ∏ k ∈ (otherNodes s j).erase 0, (((k : ℝ) + 1) / ((k : ℝ) - 1))) *
        (frozen s).det := by
  let Y := otherNodes s j
  have h1 : 1 ∉ Y := hj ▸ not_mem_otherNodes s j
  have H := sparse_cardinal_bound (q := cardinalNumerator s j) (Y := Y) (j := 1)
    Nat.zero_lt_one h1 (cardinalNumerator_zero s j) (cardinalNumerator_sparse hjs ht)
  have hprod : (∏ k ∈ Y, (((k : ℝ) + 1) / |(k : ℝ) - 1|)) =
       ∏ k ∈ Y.erase 0, (((k : ℝ) + 1) / ((k : ℝ) - 1)) := by
    calc
      _ = ∏ k ∈ Y.erase 0, (((k : ℝ) + 1) / |(k : ℝ) - 1|) := by
        by_cases hz : 0 ∈ Y
        · rw [← mul_prod_erase Y _ hz]
          norm_num
        · rw [erase_eq_of_notMem hz]
      _ = _ := by
        apply prod_congr rfl
        intro k hk
        have hk0 := (mem_erase.mp hk).1
        have hk1 : k ≠ 1 := fun h => h1 (h ▸ mem_of_mem_erase hk)
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
        rw [abs_of_nonneg (by linarith)]
  have hnode := cardinalNumerator_node j j hjs
  rw [if_pos rfl, hj, Nat.cast_one] at hnode
  rw [Nat.cast_one, hnode, abs_of_nonneg (frozen_det_nonneg s), hprod] at H
  exact H.trans_eq (by ring)

/-- The first two weights are bounded by a quadratic envelope times the
average of the product of the frozen-column factors. -/
theorem small_weight_average {n : ℕ} (hn : 2 ≤ n) (j : Fin n) (hj : j.val < 2) :
    |(weights n j : ℝ)| ≤ 1 + (n : ℝ) ^ 2 * frozenAverage n (fun s => ∏ k ∈ s, shiftFactor k.val) := by
  let P (s : Finset (Fin n)) := ∏ k ∈ s, shiftFactor k.val
  have hP (s : Finset (Fin n)) : 0 ≤ P s :=
    prod_nonneg (fun k _ => (shiftFactor_pos k.val).le)
  have hb (s : Finset (Fin n)) (hjs : j ∉ s) (ht : ∀ k ∈ s, k.val + 1 < n) :
      |(cardinalNumerator s j).eval 0 - (cardinalNumerator s j).eval (-1)| ≤
        (1 + (n : ℝ) ^ 2 * P s) * (frozen s).det := by
    have hprod := other_product_eq hn s j hj
    have htt : (n : ℝ) * ((n : ℝ) - 1) * P s ≤ (n : ℝ) ^ 2 * P s := by
      apply mul_le_mul_of_nonneg_right _ (hP s)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)
    apply le_trans _ (mul_le_mul_of_nonneg_right (add_le_add_left htt 1) (frozen_det_nonneg s))
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
    · have h := origin_frozen hn j h0 hjs ht
      rw [h0, Nat.sub_zero] at hprod
      rw [hprod] at h
      exact h.trans_eq (by dsimp [P]; ring)
    · have h := one_frozen j h1 hjs ht
      rw [h1, Nat.sub_self] at hprod
      rw [hprod] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (by dsimp [P]; linarith) (frozen_det_nonneg s))
  have h := julia_weight_le_average j (fun s => 1 + (n : ℝ) ^ 2 * P s)
      (fun s => by have := hP s; positivity) hb
  rw [frozenAverage_add, frozenAverage_const, frozenAverage_mul] at h
  exact h

end
end FiniteJulia
