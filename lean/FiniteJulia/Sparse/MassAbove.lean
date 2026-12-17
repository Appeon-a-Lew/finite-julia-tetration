import FiniteJulia.Sparse.CardinalMass
import FiniteJulia.Sparse.SparseTruncation
import FiniteJulia.Sparse.SparseTailEval

/-! Truncate all roots above an exterior evaluation node before applying
the elementary degree bound. -/
open Finset Polynomial
namespace FiniteJulia
noncomputable section

variable {n : ℕ}

def earlierNodes (s : Finset (Fin n)) (j : Fin n) (x : ℕ) :=
  ((otherNodes s j).erase 0).filter (· < x)

theorem earlierNodes_not_mem (s : Finset (Fin n)) (j : Fin n) (x : ℕ) :
    j.val ∉ earlierNodes s j x :=
  fun h => not_mem_otherNodes s j (mem_of_mem_erase (mem_filter.mp h).1)

theorem earlierNodes_pos_lt (s : Finset (Fin n)) (j : Fin n) (x : ℕ) :
    ∀ k ∈ earlierNodes s j x, 0 < k ∧ k < x :=
  fun _ h => ⟨Nat.pos_of_ne_zero (mem_erase.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

theorem cardinalNumerator_truncate {s : Finset (Fin n)} {j : Fin n} {x : ℕ}
    (hj : j ∉ s) (ht : ∀ k ∈ s, k.val + 1 < n) (hjx : j.val < x)
    (hx : x ∉ otherNodes s j) :
    ∃ p : ℝ[X], p.eval (j.val:ℝ) = (frozen s).det ∧
      (∀ k ∈ earlierNodes s j x, p.eval (k:ℝ) = 0) ∧
      p.support.card ≤ (earlierNodes s j x).card + 1 ∧ p.natDegree ≤ x ∧
      |(cardinalNumerator s j).eval (x:ℝ)| ≤ |p.eval (x:ℝ)| := by
  let Y := (otherNodes s j).erase 0
  have hzero : (cardinalNumerator s j).eval (j.val:ℝ) = (frozen s).det := by
    rw [cardinalNumerator_node j j hj, if_pos rfl]
  have hs : (cardinalNumerator s j).support.card ≤ Y.card + 1 := by
    have h := cardinalNumerator_sparse hj ht
    unfold Y
    by_cases hz : 0 ∈ otherNodes s j
    · rw [card_erase_of_mem hz]
      rw [if_pos hz] at h
      omega
    · rw [erase_eq_of_notMem hz]
      omega
  have h := sparse_truncate_nonneg (q := cardinalNumerator s j) (Y := Y) hjx
    (fun h => not_mem_otherNodes s j (mem_of_mem_erase h))
    (fun h => hx (mem_of_mem_erase h))
    (fun k h => Nat.pos_of_ne_zero (mem_erase.mp h).1)
    (fun k h => cardinalNumerator_zero s j k (mem_of_mem_erase h)) hs
    (hzero.trans_ne (frozen_det_pos ht).ne') (cardinalNumerator_count_above hj hjx hx)
  rw [hzero] at h
  exact h

theorem cardinalMass_above (j : Fin n) {x : ℕ} (hj : 0 < j.val) (hjx : j.val < x) :
    cardinalMass j x ≤ ((x:ℝ) / (j.val:ℝ))^x * Real.exp (2 * (j.val:ℝ)) := by
  refine (cardinalMass_le_average j x (fun _ => ((x:ℝ) / (j.val:ℝ))^x *
    Real.exp (2 * (j.val:ℝ))) (fun _ => by positivity) ?_).trans_eq (frozenAverage_const n _)
  intro s hjs ht
  have hD := frozen_det_nonneg s
  by_cases hx : x ∈ otherNodes s j
  · rw [cardinalNumerator_zero s j x hx,abs_zero]; positivity
  obtain ⟨p,hp,hp0,hc,hd,hle⟩ := cardinalNumerator_truncate hjs ht hjx hx
  have hb := sparse_tail_eval_exp hj hjx (earlierNodes_not_mem s j x)
    (earlierNodes_pos_lt s j x) hp0 hc hd
  rw [hp,abs_of_nonneg hD] at hb
  exact hle.trans (hb.trans_eq (by ring))

end
end FiniteJulia
