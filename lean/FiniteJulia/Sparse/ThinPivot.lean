import FiniteJulia.Sparse.PivotRank
import FiniteJulia.Sparse.PivotProduct
import FiniteJulia.Sparse.PivotDiscount
import FiniteJulia.Sparse.PivotBound
import FiniteJulia.Sparse.SparseSites

/-! Sparsity of the unshifted nodes also incurs a cost. Freeing one
appropriately chosen column increases the weight by an exponential factor. -/

open Finset Polynomial
namespace FiniteJulia
noncomputable section

set_option exponentiation.threshold 1026 in
theorem pivotWindow_lower : 8192 ≤ pivotWindow := by
  change 2^13 ≤ (2:ℕ)^1025
  exact Nat.pow_le_pow_right (by decide) (by decide)

private theorem pivot_rank_bound {m n x : ℕ} {s : Finset (Fin n)} {j : Fin n}
    (hm : 4 ≤ m) (hx : pivotWindow*m ≤ x) (hj : j ∉ s)
    (ht : ∀ k ∈ s, k.val+1 < n)
    (hj1 : m ≤ j.val) (hj2 : j.val ≤ 2*m)
    (hcount : 4096 * (freeNodes s x).card ≤ m)
    (hdef : ∀ f < n, f ≤ 32 * prefixCount s f + 33*m)
    (hleft : ∀ t, t < j.val →
      2 * ((freeNodes s x).filter (fun l => t ≤ l ∧ l < j.val)).card ≤ j.val-t)
    (hright : ∀ t, j.val < t →
      2 * ((freeNodes s x).filter (fun l => j.val < l ∧ l ≤ t)).card ≤ t-j.val) :
    |(cardinalNumerator s j).coeff (j.val+1)| * (j.val:ℝ)^(j.val+1) ≤
      (frozen s).det * Real.exp ((j.val:ℝ)/4) := by
  have hD := frozen_det_nonneg s
  by_cases he : j.val+1 ∈ (cardinalNumerator s j).support
  · have hR := cardinalNumerator_pivot_rank hm
      ((Nat.mul_le_mul_right m pivotWindow_lower).trans hx) hj hj1 hj2 hcount hdef hleft hright
    have hnot := not_mem_otherNodes s j
    have hb := sparse_pivot_bound (by omega : 0 < j.val) hnot (cardinalNumerator_zero s j)
      (cardinalNumerator_sparse hj ht) he hR
    rw [cardinalNumerator_node j j hj,if_pos rfl,abs_of_nonneg hD] at hb
    apply hb.trans
    refine mul_le_mul_of_nonneg_left (sparse_pivot_product (by omega : 0 < m) hj1 hj2
      (fun h => hnot (mem_of_mem_erase h))
      (fun k hk => Nat.pos_of_ne_zero (mem_erase.mp hk).1) ?_) hD
    apply le_trans _ hcount
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro k hk
    obtain ⟨hl,hk⟩ := mem_filter.mp hk
    obtain ⟨l,hl',rfl⟩ := mem_image.mp (mem_of_mem_erase hl)
    exact mem_freeNodes.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase hl')).2,hk.trans_le hx⟩
  · rw [notMem_support_iff.mp he, abs_zero, zero_mul]
    positivity

theorem thin_pivot_step {n m x : ℕ} (hm : 12 ≤ m) (hx : pivotWindow*m ≤ x)
    (hn : x ≤ n) (s : Finset (Fin n)) (hD : 0 < (frozen s).det)
    (hthin : 4096 * ((freeNodes s x).card+1) ≤ m)
    (hdef : ∀ f < n, f ≤ 32 * prefixCount s f + 32*m) :
    ∃ j ∈ s, j.val ≤ 2*m ∧ Real.exp ((m:ℝ)/8) * (frozen s).det ≤
      (frozen (s.erase j)).det := by
  obtain ⟨k,hk1,hk2,hfree,hleft,hright⟩ := exists_sparse_site
    (by omega : 0 < m) (freeNodes s x) (by omega)
  have hx' := (Nat.mul_le_mul_right m pivotWindow_lower).trans hx
  let j : Fin n := ⟨k,by omega⟩
  have hjv : j.val = k := rfl
  have hj : j ∈ s := by
    by_contra h
    exact hfree ((mem_freeNodes (j := j)).mpr ⟨h,by omega⟩)
  have hfree' := freeNodes_erase (s := s) (j := j) (x := x) (by omega)
  have ht (i : Fin n) (hi : i ∈ s.erase j) : i.val+1 < n := by
    by_contra h
    exact hD.ne' (frozen_det_zero_of_terminal (mem_of_mem_erase hi) h)
  have hcount : 4096 * (freeNodes (s.erase j) x).card ≤ m := by
    rw [hfree',card_insert_of_notMem (show j.val ∉ freeNodes s x from hfree)]
    exact hthin
  have hdef' (f : ℕ) (hf : f < n) : f ≤ 32 * prefixCount (s.erase j) f + 33*m := by
    have := hdef f hf
    have := prefixCount_le_erase_add s j f
    omega
  have hb := pivot_rank_bound (s := s.erase j) (j := j)
    (by omega : 4 ≤ m) hx (notMem_erase _ _) ht hk1 hk2 hcount hdef'
    (fun t h => by rw [hfree',filter_insert,if_neg (by simp)]; exact hleft _ h)
    (fun t h => by rw [hfree',filter_insert,if_neg (by simp)]; exact hright _ h)
  refine ⟨j,hj,hk2,?_⟩
  simpa only [insert_erase hj] using pivot_discount hm hk1 (by omega) hb

end
end FiniteJulia
