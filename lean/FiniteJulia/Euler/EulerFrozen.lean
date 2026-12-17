import FiniteJulia.Euler.EulerPrefix
import FiniteJulia.Euler.EulerBound
import FiniteJulia.Germs.FreeMoments
import FiniteJulia.Sparse.ShiftTransfer

/-! Applying the Euler prefix bound to the exact moments of a frozen cardinal row. -/

open Finset Polynomial
open scoped BigOperators

namespace FiniteJulia

noncomputable section

/-- The positive unfrozen indices, regarded as natural nodes. -/
theorem positive_free_nodes {n : ℕ} (s : Finset (Fin n)) :
    (((univ \ s).filter (fun j : Fin n => 0 < j.val)).image Fin.val) =
      (freeNodes s n).filter (0 < ·) := by
  ext k
  constructor
  · intro hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    obtain ⟨hjs, hjpos⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_freeNodes.mpr ⟨(mem_sdiff.mp hjs).2, j.isLt⟩, hjpos⟩
  · intro hk
    obtain ⟨hfree, hpos⟩ := mem_filter.mp hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_filter.mp hfree).1
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, hpos⟩, rfl⟩

/-- A free prefix and the tail of a subset of free nodes are disjoint. -/
theorem free_prefix_tail_card_le {n : ℕ} (s : Finset (Fin n))
    {J : Finset ℕ} (hJ : J ⊆ freeNodes s n) {k : ℕ} (hk : k ≤ n) :
    (freeNodes s k).card + (J.filter (k ≤ ·)).card ≤ (freeNodes s n).card := by
  have hdis : Disjoint (freeNodes s k) (J.filter (k ≤ ·)) := by
    apply disjoint_left.mpr
    intro j hfree htail
    exact (not_lt_of_ge (mem_filter.mp htail).2) (mem_filter.mp hfree).2
  rw [← card_union_of_disjoint hdis]
  apply card_le_card (union_subset ?_ (filter_subset _ _ |>.trans hJ))
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2.trans_le hk⟩

/-- An Euler-weighted row of a frozen cardinal system is controlled by the
coefficients at the first free nodes. -/
theorem euler_frozen {n : ℕ} (s : Finset (Fin n)) (e m : ℕ) {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1) :
    |∑ j ∈ (univ \ s).filter (fun j : Fin n => 0 < j.val),
      (cardinalNumerator s j).coeff e * (j.val : ℝ) ^ m * x ^ j.val| ≤
      ∑ j ∈ (univ \ s).filter (fun j : Fin n => 0 < j.val),
        (if (freeNodes s j.val).card ≤ m + 1 then |(cardinalNumerator s j).coeff e| else 0) *
          (j.val : ℝ) ^ m := by
  classical
  let U := (univ \ s).filter (fun j : Fin n => 0 < j.val)
  by_cases ht : ∀ k ∈ s, k.val + 1 < n
  · let J := U.image Fin.val
    let F := (range n).filter (fun f => ∀ k ∈ s, k.val + 1 ≠ f)
    let G := F.filter (fun f => m < f ∧ f ≠ e)
    let E := G.image (fun f => f - m)
    let a (j : ℕ) := if hj : j < n then (cardinalNumerator s ⟨j, hj⟩).coeff e else 0
    let c (j : ℕ) := a j * (j : ℝ) ^ m
    have hJ : J = (freeNodes s n).filter (0 < ·) := positive_free_nodes s
    have hJsub : J ⊆ freeNodes s n := by rw [hJ]; exact filter_subset _ _
    have hJpos (j : ℕ) (hj : j ∈ J) : 0 < j := by
      rw [hJ] at hj
      exact (mem_filter.mp hj).2
    have hGsub : F ⊆ insert e (G ∪ range (m + 1)) := by
      intro f hf
      by_cases hfm : m < f
      · by_cases he : f = e
        · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hf, hfm, he⟩))
      · exact mem_insert_of_mem (mem_union_right _ (mem_range.mpr (by omega)))
    have hEcard : E.card = G.card := by
      apply card_image_of_injOn
      intro a ha b hb h
      have ha' := (mem_filter.mp ha).2.1
      have hb' := (mem_filter.mp hb).2.1
      dsimp at h
      omega
    have hFcard : F.card = (freeNodes s n).card := free_exponents_card s ht
    have hbudget : (freeNodes s n).card ≤ E.card + (m + 2) := by
      rw [← hFcard, hEcard]
      have h₁ := card_le_card hGsub
      have h₂ := card_insert_le e (G ∪ range (m + 1))
      have h₃ := card_union_le G (range (m + 1))
      rw [card_range] at h₃
      omega
    have hm (k : ℕ) (hk : k ∈ E) : ∑ j ∈ J, c j * (j : ℝ) ^ k = 0 := by
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hk
      obtain ⟨hfF, hfm, hfe⟩ := mem_filter.mp hf
      obtain ⟨hfn, hfshift⟩ := mem_filter.mp hfF
      have hfn' : f < n := mem_range.mp hfn
      calc
        _ = ∑ j ∈ J, a j * (j : ℝ) ^ f := by
          apply sum_congr rfl
          intro j _
          rw [show c j = a j * (j : ℝ) ^ m from rfl, mul_assoc, ← pow_add,
            show m + (f - m) = f by omega]
        _ = ∑ j ∈ freeNodes s n, a j * (j : ℝ) ^ f := by
          apply sum_subset hJsub
          intro j hj hnj
          have hj0 : j = 0 := by
            by_contra hj0
            exact hnj (hJ.symm ▸ mem_filter.mpr ⟨hj, Nat.pos_of_ne_zero hj0⟩)
          rw [hj0, Nat.cast_zero, zero_pow (by omega : f ≠ 0), mul_zero]
        _ = _ := free_moments s ht e f hfn' hfshift hfe
    have hcut (j : ℕ) (hjn : j ≤ n) (hj : (J.filter (· < j)).card + E.card < J.card) :
        (freeNodes s j).card ≤ m + 1 := by
      have htail := free_prefix_tail_card_le s hJsub hjn
      have hsplit := filter_card_add_filter_neg_card_eq_card (s := J) (· < j)
      simp only [not_lt] at hsplit
      omega
    have hEuler : EulerMomentBound := @euler_moment_bound
    have hsum := euler_prefix_bound hEuler hJpos hm hx hx1
    have hsum' :
        |∑ j ∈ U, (cardinalNumerator s j).coeff e * (j.val : ℝ) ^ m * x ^ j.val| ≤
          ∑ j ∈ U, if (J.filter (· < j.val)).card + E.card < J.card then |c j.val| else 0 := by
      change |∑ j ∈ U.image Fin.val, c j * x ^ j| ≤
        ∑ j ∈ U.image Fin.val, if (J.filter (· < j)).card + E.card < J.card then |c j| else 0
        at hsum
      simp only [sum_image Fin.val_injective.injOn, c, a, Fin.isLt, dif_pos, Fin.eta] at hsum ⊢
      exact hsum
    apply hsum'.trans
    apply sum_le_sum
    intro j _
    by_cases hR : (J.filter (· < j.val)).card + E.card < J.card
    · rw [if_pos hR, if_pos (hcut j.val j.isLt.le hR)]
      have hm0 : 0 ≤ (j.val : ℝ) ^ m := by positivity
      simp only [c, a, Fin.isLt, dif_pos, Fin.eta, abs_mul, abs_of_nonneg hm0, le_refl]
    · rw [if_neg hR]
      split <;> positivity
  · push Not at ht
    obtain ⟨k, hk, hkt⟩ := ht
    have hz (j : Fin n) (hj : j ∈ U) : cardinalNumerator s j = 0 := by
      apply Polynomial.funext
      intro z
      rw [eval_zero]
      exact cardinalNumerator_zero_of_terminal (mem_sdiff.mp (mem_filter.mp hj).1).2 hk
        (not_lt.mpr hkt) z
    have hs : ∑ j ∈ U, (cardinalNumerator s j).coeff e * (j.val : ℝ) ^ m * x ^ j.val = 0 :=
      sum_eq_zero (fun j hj => by simp [hz j hj])
    change |∑ j ∈ U, (cardinalNumerator s j).coeff e * (j.val : ℝ) ^ m * x ^ j.val| ≤ _
    rw [hs, abs_zero]
    apply sum_nonneg
    intro j _
    split <;> positivity

end

end FiniteJulia
