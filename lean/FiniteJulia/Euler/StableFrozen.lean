import FiniteJulia.Euler.EulerFrozen
import FiniteJulia.Euler.EulerTest
import FiniteJulia.Euler.SpacedExponents

/-! A frozen cardinal estimate controlled by the transfer-stable defect. -/

open Finset Polynomial
open scoped BigOperators

namespace FiniteJulia

/-- The Euler test bound for a frozen row depends only on the first free nodes
up to its stable defect. -/
theorem stable_frozen {n : ℕ} {f : ℝ → ℝ} {B : ℝ}
    (ha : AnalyticOnNhd ℝ f (Set.Ioi 0)) (hB : 0 ≤ B)
    (hb : ∀ E : List ℕ, EulerSpaced (32 / 33) E → ∀ x : ℝ, 0 < x →
      |eulerApply E f x| ≤ B) (s : Finset (Fin n)) (e : ℕ) :
    |∑ j ∈ (univ \ s).filter (fun j : Fin n => 0 < j.val),
      (cardinalNumerator s j).coeff e * f j.val| ≤
      B * ∑ j ∈ (univ \ s).filter (fun j : Fin n => 0 < j.val),
        if (freeNodes s j.val).card ≤ stableDefect s + 2
        then |(cardinalNumerator s j).coeff e| else 0 := by
  classical
  let U := (univ \ s).filter (fun j : Fin n => 0 < j.val)
  by_cases ht : ∀ k ∈ s, k.val + 1 < n
  · obtain ⟨E, hnd, hsp, hfrees, hbudget⟩ := spaced_exponents s e
    let J := U.image Fin.val
    let c (j : ℕ) := if hj : j < n then (cardinalNumerator s ⟨j, hj⟩).coeff e else 0
    have hJ : J = (freeNodes s n).filter (0 < ·) := positive_free_nodes s
    have hJsub : J ⊆ freeNodes s n := hJ ▸ filter_subset _ _
    have hJpos (j : ℕ) (hj : j ∈ J) : 0 < j := (mem_filter.mp (hJ ▸ hj)).2
    have hEpos (k : ℕ) (hk : k ∈ E) : 0 < k := (hfrees k hk).1
    have hm (k : ℕ) (hk : k ∈ E) : ∑ j ∈ J, c j * (j : ℝ) ^ k = 0 := by
      obtain ⟨hkpos, hkn, hks, hke⟩ := hfrees k hk
      calc
        _ = ∑ j ∈ freeNodes s n, c j * (j : ℝ) ^ k := by
          apply sum_subset hJsub
          intro j hj hnj
          have hj0 : j = 0 := by
            by_contra hj0
            exact hnj (hJ.symm ▸ mem_filter.mpr ⟨hj, Nat.pos_of_ne_zero hj0⟩)
          rw [hj0, Nat.cast_zero, zero_pow hkpos.ne', mul_zero]
        _ = 0 := free_moments s ht e k hkn hks hke
    have hcut (j : ℕ) (hjn : j ≤ n) (hj : (J.filter (· < j)).card + E.length < J.card) :
        (freeNodes s j).card ≤ stableDefect s + 2 := by
      have htail := free_prefix_tail_card_le s hJsub hjn
      have hsplit := filter_card_add_filter_neg_card_eq_card (s := J) (· < j)
      simp only [not_lt] at hsplit
      omega
    have hsum := euler_test_bound hnd hEpos hJpos hm ha hB (hb E hsp)
    change |∑ j ∈ U.image Fin.val, c j * f j| ≤
      B * ∑ j ∈ U.image Fin.val,
        if (J.filter (· < j)).card + E.length < J.card then |c j| else 0 at hsum
    simp only [sum_image Fin.val_injective.injOn, c, Fin.isLt, dif_pos, Fin.eta] at hsum
    apply hsum.trans (mul_le_mul_of_nonneg_left ?_ hB)
    apply sum_le_sum
    intro j _
    by_cases hR : (J.filter (· < j.val)).card + E.length < J.card
    · rw [if_pos hR, if_pos (hcut j.val j.isLt.le hR)]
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
    have hs : ∑ j ∈ U, (cardinalNumerator s j).coeff e * f j.val = 0 :=
      sum_eq_zero (fun j hj => by simp [hz j hj])
    change |∑ j ∈ U, (cardinalNumerator s j).coeff e * f j.val| ≤ _
    rw [hs, abs_zero]
    apply mul_nonneg hB (sum_nonneg ?_)
    intro j _
    split <;> positivity

end FiniteJulia
