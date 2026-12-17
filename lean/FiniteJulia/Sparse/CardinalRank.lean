import FiniteJulia.Coefficients.ShiftFactor

/-! The missing exponents in each Cramer polynomial force a spacing gain
relative to the grid of consecutive integers. -/

open Finset Polynomial
namespace FiniteJulia
noncomputable section

variable {n : ℕ} {s : Finset (Fin n)} {j : Fin n}

theorem cardinalNumerator_support_lt {e : ℕ} (he : e ∈ (cardinalNumerator s j).support) :
    e < n := by
  by_contra! h
  apply mem_support_iff.mp he
  unfold cardinalNumerator
  rw [finset_sum_coeff]
  apply sum_eq_zero
  intro i _
  rw [coeff_monomial,if_neg (by have := i.isLt; omega)]

/-- When the exponent e occurs, every shift strictly below e removes one
of its potential predecessors. In particular there is no shift at e−1. -/
theorem cardinalNumerator_rank_count (hj : j ∉ s) {e : ℕ}
    (he : e ∈ (cardinalNumerator s j).support) :
    ((cardinalNumerator s j).support.filter (· < e)).card + prefixCount s e ≤ e ∧
    ∀ k ∈ s, k.val + 1 ≠ e := by
  let T := s.filter (fun k => k.val < e)
  let U := T.image (fun k => k.val + 1)
  let V := (cardinalNumerator s j).support.filter (· < e)
  have hn := cardinalNumerator_support_lt he
  have hmiss (k : Fin n) (hk : k ∈ s) : k.val + 1 ≠ e := by
    rintro rfl
    exact mem_support_iff.mp he (omitted_coefficient hj hk hn)
  have hU : U.card = prefixCount s e :=
    card_image_of_injective _ (fun i l hil => Fin.ext (Nat.succ.inj hil))
  have hd : Disjoint V U := by
    apply disjoint_left.mpr
    intro i hi hiu
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hiu
    exact mem_support_iff.mp (mem_filter.mp hi).1
      (omitted_coefficient hj (mem_filter.mp hk).1 ((mem_filter.mp hi).2.trans hn))
  have hsub : V ∪ U ⊆ range e := by
    intro i hi
    apply mem_range.mpr
    rcases mem_union.mp hi with hv|hu
    · exact (mem_filter.mp hv).2
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    obtain ⟨hs,hlt⟩ := mem_filter.mp hk
    exact lt_of_le_of_ne hlt (hmiss k hs)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hd,hU,card_range] at hcard
  exact ⟨hcard,hmiss⟩

theorem cardinalNumerator_grid (hj : j ∉ s) (e : ℕ)
    (he : e ∈ (cardinalNumerator s j).support) :
    33 * ((cardinalNumerator s j).support.filter (· < e)).card ≤
      32 * e + prefixDefect s := by
  obtain ⟨hc,hmiss⟩ := cardinalNumerator_rank_count hj he
  by_cases h : 32 * prefixCount s e < e
  · have hb := le_prefixDefect (cardinalNumerator_support_lt he) ⟨h,hmiss⟩
    omega
  · omega

theorem shiftFactor_le_one (k : ℕ) : shiftFactor k ≤ 1 := by
  unfold shiftFactor
  split
  · exact le_rfl
  · rw [div_le_iff₀ (by positivity)]
    linarith

theorem otherNodes_tilt_le (hn : 2 ≤ n) (s : Finset (Fin n)) (j : Fin n) :
    (∏ k ∈ otherNodes s j, (shiftFactor k)⁻¹) ≤
      (n:ℝ)^2 * ∏ k ∈ s, shiftFactor k.val := by
  rw [otherNodes, prod_image Fin.val_injective.injOn]
  calc
    _ ≤ ∏ k ∈ univ \ s, (shiftFactor k.val)⁻¹ := by
      by_cases h : j ∈ univ \ s
      · rw [← mul_prod_erase _ (fun k : Fin n => (shiftFactor k.val)⁻¹) h]
        exact le_mul_of_one_le_left
          (prod_nonneg fun _ _ => inv_nonneg.mpr (shiftFactor_nonneg _))
          ((one_le_inv₀ (shiftFactor_pos _)).mpr (shiftFactor_le_one _))
      · rw [erase_eq_of_notMem h]
    _ ≤ _ := by
      rw [origin_product_eq hn s]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        (prod_nonneg fun _ _ => shiftFactor_nonneg _)

end
end FiniteJulia
