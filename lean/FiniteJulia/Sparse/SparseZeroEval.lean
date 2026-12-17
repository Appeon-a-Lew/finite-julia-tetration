import FiniteJulia.Sparse.SparseMonotone
import FiniteJulia.Sparse.SparseTailEval
import FiniteJulia.Sparse.BelowProduct

open Finset Polynomial
open scoped BigOperators

namespace FiniteJulia

noncomputable section

/-- An exterior value of a sparse polynomial normalized at zero is bounded
using the factorial of the number of prescribed positive roots. -/
theorem sparse_zero_eval {q : ℝ[X]} {Y : Finset ℕ} {x : ℕ} (hx : 0 < x)
    (hy : ∀ k ∈ Y, 0 < k ∧ k < x) (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : q.support.card ≤ Y.card + 1) (hd : q.natDegree ≤ x)
    (hq : q.eval 0 ≠ 0) :
    |q.eval (x : ℝ)| ≤ |q.eval 0| * (2 * (x : ℝ))^x / (Y.card.factorial : ℝ) := by
  have hzero : 0 ∉ Y := fun h => (hy 0 h).1.false
  have hqne : q ≠ 0 := fun h => hq (by simp [h])
  have hq0 : 0 ∈ q.support :=
    mem_support_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
  have hsupport : (q.support.erase 0).card ≤ Y.card := by
    rw [card_erase_of_mem hq0]
    omega
  have hhalf : |q.eval (1 / 2)| ≤ |q.eval 0| :=
    sparse_eval_unit_le hzero hr hsupport (by norm_num) (by norm_num)
  obtain ⟨s, hfactor, hsign⟩ := sparse_factor_at_nodes_coeff_sign hr
    (by simpa [hzero] using hs)
  have hsne : s ≠ 0 := fun h => hqne (by simp [hfactor, h])
  have hrootne : (∏ k ∈ Y, (X - C (k : ℝ))) ≠ 0 :=
    fun h => hqne (by rw [hfactor, h, mul_zero])
  have hsdeg : s.natDegree ≤ x - Y.card := by
    rw [hfactor, natDegree_mul hsne hrootne,
      natDegree_finset_prod_X_sub_C_eq_card] at hd
    omega
  have hcard : Y.card ≤ x := by
    simpa using card_le_card (show Y ⊆ range x from fun k hk => mem_range.mpr (hy k hk).2)
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hscale : |s.eval (x : ℝ)| ≤ (2 * (x : ℝ))^(x - Y.card) * |s.eval (1 / 2)| := by
    have h := eval_abs_scaled_of_coeff_sign (u := (1 / 2 : ℝ)) (v := (x : ℝ))
      (by norm_num) (by linarith) hsign hsdeg
    rwa [show (x : ℝ) / (1 / 2) = 2 * x by ring] at h
  have heval (z : ℝ) : |q.eval z| = |s.eval z| * ∏ k ∈ Y, |z - (k : ℝ)| := by
    rw [hfactor, eval_mul, abs_mul, eval_prod, Finset.abs_prod]
    simp
  have hxprod : (∏ k ∈ Y, |(x : ℝ) - (k : ℝ)|) ≤ (x : ℝ)^Y.card := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro k hk
    have hkx : (k : ℝ) ≤ x := by exact_mod_cast (hy k hk).2.le
    rw [abs_of_nonneg (sub_nonneg.mpr hkx)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod : (Y.card.factorial : ℝ) ≤
      (∏ k ∈ Y, |1 / 2 - (k : ℝ)|) * (2 : ℝ)^Y.card := by
    apply (div_le_iff₀ (by positivity)).mp
    calc
      _ ≤ (∏ k ∈ Y, (k : ℝ)) / (2 : ℝ)^Y.card :=
        div_le_div_of_nonneg_right (by
          rw [← Nat.cast_prod]
          exact_mod_cast factorial_le_prod_positive Y hzero) (by positivity)
      _ = ∏ k ∈ Y, (k : ℝ) / 2 := by rw [prod_div_distrib, prod_const]
      _ ≤ _ := by
        apply prod_le_prod (fun _ _ => by positivity)
        intro k hk
        have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (hy k hk).1
        rw [abs_of_nonpos (by linarith : (1 / 2 : ℝ) - k ≤ 0)]
        linarith
  have hsval : |s.eval (1 / 2)| * (Y.card.factorial : ℝ) ≤
      |q.eval 0| * (2 : ℝ)^Y.card := by
    calc
      _ ≤ |s.eval (1 / 2)| * ((∏ k ∈ Y, |1 / 2 - (k : ℝ)|) * (2 : ℝ)^Y.card) :=
        mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      _ = |q.eval (1 / 2)| * (2 : ℝ)^Y.card := by rw [heval, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hhalf (by positivity)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (((2 * (x : ℝ))^(x - Y.card) * |s.eval (1 / 2)|) * (x : ℝ)^Y.card) *
        (Y.card.factorial : ℝ) := by
      rw [heval]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hscale hxprod (prod_nonneg fun _ _ => abs_nonneg _) (by positivity))
        (by positivity)
    _ = ((2 * (x : ℝ))^(x - Y.card) * (x : ℝ)^Y.card) *
        (|s.eval (1 / 2)| * (Y.card.factorial : ℝ)) := by ring
    _ ≤ ((2 * (x : ℝ))^(x - Y.card) * (x : ℝ)^Y.card) *
        (|q.eval 0| * (2 : ℝ)^Y.card) :=
      mul_le_mul_of_nonneg_left hsval (by positivity)
    _ = |q.eval 0| * ((2 * (x : ℝ))^(x - Y.card) * (2 * (x : ℝ))^Y.card) := by
      rw [mul_pow]; ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hcard]

/-- A common factorial-denominator bound works at zero and at every positive
integer normalization node below the exterior point. -/
theorem sparse_tiny_eval {q : ℝ[X]} {Y : Finset ℕ} {j x : ℕ} (hjx : j < x)
    (hnot : j ∉ Y) (hy : ∀ k ∈ Y, 0 < k ∧ k < x)
    (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0) (hs : q.support.card ≤ Y.card + 1)
    (hd : q.natDegree ≤ x) (hq : q.eval (j : ℝ) ≠ 0) :
    |q.eval (x : ℝ)| ≤ |q.eval (j : ℝ)| * (2 * (x : ℝ))^x / (Y.card.factorial : ℝ) := by
  by_cases hj : j = 0
  · subst j
    simpa using sparse_zero_eval hjx hy hr hs hd (by simpa using hq)
  have hjpos := Nat.pos_of_ne_zero hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hjpos
  have hcard : Y.card ≤ x := by
    simpa using card_le_card (show Y ⊆ range x from fun k hk => mem_range.mpr (hy k hk).2)
  have hbase : (x : ℝ) / (j : ℝ) ≤ 2 * (x : ℝ) :=
    (div_le_self (Nat.cast_nonneg _) hjR).trans (by linarith [Nat.cast_nonneg (α := ℝ) x])
  calc
    _ ≤ |q.eval (j : ℝ)| * ((x : ℝ) / (j : ℝ))^(x - Y.card) *
        ∏ k ∈ Y, ((x : ℝ) / |(j : ℝ) - (k : ℝ)|) :=
      sparse_tail_eval hjpos hjx hnot hy hr hs hd
    _ ≤ |q.eval (j : ℝ)| * (2 * (x : ℝ))^(x - Y.card) *
        ((2 * (x : ℝ))^Y.card / (Y.card.factorial : ℝ)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (abs_nonneg _)
      · exact small_node_product x j Y hjpos hnot
      · exact prod_nonneg fun _ _ => by positivity
      · positivity
    _ = (|q.eval (j : ℝ)| * ((2 * (x : ℝ))^(x - Y.card) * (2 * (x : ℝ))^Y.card)) /
        (Y.card.factorial : ℝ) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hcard]

end

end FiniteJulia
