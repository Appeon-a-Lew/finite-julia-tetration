import FiniteJulia.Coefficients.FrozenCramer
import FiniteJulia.Sparse.SparseCardinal
import FiniteJulia.Coefficients.CardinalProduct

/-! An unconditional all-degree coefficient envelope. Only the
monomials of degree at least two are needed since p(0) = p(1) = 1. -/
open Matrix Finset
namespace FiniteJulia
noncomputable section
variable {n : ℕ}

theorem real_cramer (j : Fin n) :
    ((realMatrix n).updateCol j (fun i => (forcing n i : ℝ))).det =
      (weights n j : ℝ) * (realMatrix n).det := by
  have he : (realMatrix n).updateCol j (fun i => (forcing n i : ℝ)) =
      (Rat.castHom ℝ).mapMatrix ((linearSystem n).updateCol j (forcing n)) := by
    ext i k
    by_cases h : k = j <;> simp [realMatrix,h]
  have hu : (linearSystem n).det ≠ 0 := linearSystem_det_ne_zero _
  have hw : forcing n = (linearSystem n) *ᵥ weights n := by
    rw [weights,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),one_mulVec]
  have hd : ((linearSystem n).updateCol j (forcing n)).det =
      weights n j * (linearSystem n).det := by
    rw [hw]
    have hx : (linearSystem n) *ᵥ weights n =
        fun k => ∑ i, weights n i • linearSystem n k i := by
      ext k
      simp [mulVec,dotProduct,mul_comm]
    rw [hx,det_updateCol_sum,smul_eq_mul]
  rw [he,realMatrix,← RingHom.map_det,← RingHom.map_det,hd,map_mul]
  rfl

/-- Cramer's rule retains the determinant weights of the individual
interpolation problems, allowing estimates which depend on the chosen columns. -/
theorem julia_weight_le_frozen_sum (j : Fin n) (B : Finset (Fin n) → ℝ)
    (hB : ∀ s, 0 ≤ B s)
    (hbound : ∀ s : Finset (Fin n), j ∉ s → (∀ k ∈ s, k.val + 1 < n) →
      |(cardinalNumerator s j).eval 0 - (cardinalNumerator s j).eval (-1)| ≤
        B s * (frozen s).det) :
    |(weights n j : ℝ)| * (realMatrix n).det ≤
      ∑ s ∈ (univ.erase j).powerset, B s * (frozen s).det := by
  let b (i : Fin n) := (forcing n i : ℝ)
  have hd : 0 < (realMatrix n).det := by
    rw [realMatrix_eq]
    exact shiftedVandermonde_det_pos _ (fun _ => zero_le_one)
  have he (s : Finset (Fin n)) (hs : s ∈ (univ.erase j).powerset) :
      |((frozen s).updateCol j b).det| ≤ B s * (frozen s).det := by
    have hjs : j ∉ s := fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl
    have hD := frozen_det_nonneg s
    by_cases ht : ∀ k ∈ s, k.val + 1 < n
    · unfold b
      rw [cardinalNumerator_forcing]
      exact hbound s hjs ht
    push Not at ht
    obtain ⟨k,hk,hkn⟩ := ht
    have hkj : k ≠ j := by rintro rfl; exact hjs hk
    have hz : ((frozen s).updateCol j b).det = 0 := by
      apply det_eq_zero_of_column_eq_zero k
      intro i
      have hi : i.val ≠ k.val + 1 := by have := i.isLt; omega
      rw [updateCol_ne hkj]
      simp [frozen,hk,hi]
    rw [hz,abs_zero]
    exact mul_nonneg (hB s) hD
  rw [← abs_of_pos hd,← abs_mul,← real_cramer,det_replace_expand]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum he)

/-- A common estimate for the unfrozen interpolation problems passes
to the actual rational solution by determinant positivity. -/
theorem julia_weight_le_of_frozen (j : Fin n) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ s : Finset (Fin n), j ∉ s → (∀ k ∈ s, k.val + 1 < n) →
      |(cardinalNumerator s j).eval 0 - (cardinalNumerator s j).eval (-1)| ≤
        B * (frozen s).det) :
    |(weights n j : ℝ)| ≤ B := by
  have hd : 0 < (realMatrix n).det := by
    rw [realMatrix_eq]
    exact shiftedVandermonde_det_pos _ (fun _ => zero_le_one)
  apply le_of_mul_le_mul_right _ hd
  refine (julia_weight_le_frozen_sum j (fun _ => B) (fun _ => hB) hbound).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (det_expand_le j) hB

theorem julia_weight_cramer_bound (j : Fin n) (hj : 0 < j.val) :
    |(weights n j : ℝ)| ≤ (2:ℝ)^(j.val+1) * (n.choose (j.val+1) : ℝ) := by
  apply julia_weight_le_of_frozen j (by positivity)
  intro s hjs ht
  have hD := frozen_det_nonneg s
  have hc := sparse_cardinal_bound hj (not_mem_otherNodes s j)
    (cardinalNumerator_zero s j) (cardinalNumerator_sparse hjs ht)
  rw [cardinalNumerator_node j j hjs,if_pos rfl,abs_of_nonneg hD] at hc
  apply hc.trans
  apply (mul_le_mul_of_nonneg_left
    (cardinal_product_bound j.isLt (not_mem_otherNodes s j) (otherNodes_lt s j))
    (by positivity : 0 ≤ 2 * (frozen s).det)).trans_eq
  rw [pow_succ]
  ring

/-- A uniform binomial envelope, independent of a growth hypothesis. -/
theorem julia_coeff_cramer_bound (n k : ℕ) (hk : 2 ≤ k) :
    ‖(juliaPoly n).coeff k‖ ≤ (2:ℝ)^k * (n.choose k : ℝ) := by
  by_cases hn : k ≤ n
  · let j : Fin n := ⟨k-1,by omega⟩
    have hj : 0 < j.val := by dsimp [j]; omega
    have he : j.val + 1 = k := by dsimp [j]; omega
    have hc : (juliaPoly n).coeff k = (weights n j : ℂ) := by
      rw [← he]
      exact fromTail_coeff _ j
    rw [hc,Complex.norm_ratCast]
    simpa only [he] using julia_weight_cramer_bound j hj
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((juliaPoly_system n).1.trans_lt (by omega)),
      norm_zero]
    positivity

end
end FiniteJulia
