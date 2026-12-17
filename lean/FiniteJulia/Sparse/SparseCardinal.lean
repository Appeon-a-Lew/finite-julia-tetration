import FiniteJulia.Systems.LinearSystem

open Polynomial
open scoped BigOperators

namespace FiniteJulia

noncomputable section

private theorem factor_at_nodes {q : ℝ[X]} {Y : Finset ℕ}
    (hroot : ∀ k ∈ Y, q.eval (k : ℝ) = 0) :
    ∃ s : ℝ[X], q = s * ∏ k ∈ Y, (X - C (k : ℝ)) := by
  induction Y using Finset.induction_on generalizing q with
  | empty => exact ⟨q, by simp⟩
  | @insert k Y hk ih =>
    obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr (hroot k (Finset.mem_insert_self _ _))
    have hproot (i : ℕ) (hi : i ∈ Y) : p.eval (i : ℝ) = 0 := by
      have h := hroot i (Finset.mem_insert_of_mem hi)
      rw [hp, eval_mul, eval_sub, eval_X, eval_C] at h
      have hne : (i : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr
        (by exact_mod_cast (show i ≠ k from fun h => hk (h ▸ hi)))
      exact (mul_eq_zero.mp h).resolve_left hne
    obtain ⟨s, hs⟩ := ih hproot
    refine ⟨s, ?_⟩
    rw [hp, hs, Finset.prod_insert hk, mul_left_comm]

private def AlternatingCoefficients.mul_X {q : ℝ[X]} {k : ℕ} (h : AlternatingCoefficients q k) :
    AlternatingCoefficients (q * X) k where
  index := fun i => h.index i + 1
  increasing := fun _ _ hi => Nat.add_lt_add_right (h.increasing hi) 1
  nonzero := fun i => by simpa only [coeff_mul_X] using h.nonzero i
  opposite := fun i => by simpa only [coeff_mul_X] using h.opposite i
  last := by
    have hq : q ≠ 0 := fun hz => h.nonzero (Fin.last k) (by simp [hz])
    rw [h.last, natDegree_mul_X hq]

private theorem AlternatingCoefficients.mul_rootFactors {q : ℝ[X]} {m : ℕ}
    (h : AlternatingCoefficients q m) (Y : Finset ℕ) :
    Nonempty (AlternatingCoefficients (q * ∏ k ∈ Y, (X - C (k : ℝ))) (m + (Y.erase 0).card)) := by
  induction Y using Finset.induction_on with
  | empty => simpa using (⟨h⟩ : Nonempty (AlternatingCoefficients q m))
  | @insert k Y hk ih =>
    obtain ⟨ih⟩ := ih
    rw [Finset.prod_insert hk, mul_left_comm, mul_comm (X - C (k : ℝ))]
    by_cases hzero : k = 0
    · subst k
      rw [Finset.erase_insert hk, Nat.cast_zero, map_zero, sub_zero]
      exact ⟨by simpa only [Finset.erase_eq_of_notMem hk] using ih.mul_X⟩
    · have hk' : k ∉ Y.erase 0 := fun h => hk (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hzero, Finset.card_insert_of_notMem hk', ← Nat.add_assoc]
      exact ⟨ih.mul_X_sub_C (by exact_mod_cast Nat.pos_of_ne_zero hzero)⟩

private theorem AlternatingCoefficients.card_le_support {q : ℝ[X]} {m : ℕ}
    (h : AlternatingCoefficients q m) : m + 1 ≤ q.support.card := by
  let f (i : Fin (m + 1)) : q.support :=
    ⟨h.index i, mem_support_iff.mpr (h.nonzero i)⟩
  have hf : Function.Injective f := fun _ _ e => h.increasing.injective (congrArg Subtype.val e)
  simpa using Fintype.card_le_of_injective f hf

private def AlternatingCoefficients.of_opposite_leading {q : ℝ[X]} {t : ℕ}
    (h : q.coeff t * q.leadingCoeff < 0) : AlternatingCoefficients q 1 := by
  have ht : q.coeff t ≠ 0 := fun ht => by simp [ht] at h
  have hl : q.leadingCoeff ≠ 0 := fun hl => by simp [hl] at h
  have ht' : t < q.natDegree := (le_natDegree_of_ne_zero ht).lt_of_ne (fun he => by
    rw [he] at h
    exact (mul_self_nonneg _).not_gt h)
  refine ⟨Fin.cons t (fun _ => q.natDegree), ?_, ?_, ?_, rfl⟩
  · exact Fin.strictMono_iff_lt_succ.mpr (fun i => by
      have he : i = 0 := Subsingleton.elim _ _
      simpa [he] using ht')
  · intro i
    exact Fin.cases ht (fun _ => hl) i
  · intro i
    have he : i = 0 := Subsingleton.elim _ _
    subst i
    exact h

private theorem abs_eval_le_of_nonneg_coeff {q : ℝ[X]} {x y : ℝ}
    (hc : ∀ k, 0 ≤ q.coeff k) (hxy : |x| ≤ y) :
    |q.eval x| ≤ |q.eval y| := by
  rw [eval_eq_sum, eval_eq_sum]
  change |∑ k ∈ q.support, q.coeff k * x ^ k| ≤ |∑ k ∈ q.support, q.coeff k * y ^ k|
  calc
    _ ≤ ∑ k ∈ q.support, |q.coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ q.support, q.coeff k * y ^ k := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_of_nonneg (hc k), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hxy _) (hc k)
    _ ≤ _ := le_abs_self _

private theorem abs_eval_le_of_coeff_mul_leading_nonneg {q : ℝ[X]} {x y : ℝ}
    (hc : ∀ k, 0 ≤ q.coeff k * q.leadingCoeff) (hxy : |x| ≤ y) :
    |q.eval x| ≤ |q.eval y| := by
  rcases lt_trichotomy q.leadingCoeff 0 with hl | hl | hl
  · have hn (k : ℕ) : 0 ≤ (-q).coeff k := by
      rw [coeff_neg, neg_nonneg]
      exact nonpos_of_mul_nonneg_left (hc k) hl
    simpa only [eval_neg, abs_neg] using abs_eval_le_of_nonneg_coeff hn hxy
  · simp [leadingCoeff_eq_zero.mp hl]
  · exact abs_eval_le_of_nonneg_coeff (fun k => nonneg_of_mul_nonneg_left (hc k) hl) hxy

/-- After removing the prescribed roots, each remaining coefficient has
nonnegative product with the leading coefficient. -/
theorem sparse_factor_at_nodes_coeff_sign {q : Polynomial ℝ} {Y : Finset ℕ}
    (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : q.support.card + (if 0 ∈ Y then 1 else 0) ≤ Y.card + 1) :
    ∃ s : ℝ[X], q = s * ∏ k ∈ Y, (X - C (k : ℝ)) ∧
      ∀ i, 0 ≤ s.coeff i * s.leadingCoeff := by
  obtain ⟨s, hfactor⟩ := factor_at_nodes hr
  have hcard : q.support.card ≤ (Y.erase 0).card + 1 := by
    by_cases h : 0 ∈ Y
    · have hy := Finset.card_pos.mpr ⟨0, h⟩
      simp only [if_pos h] at hs
      rw [Finset.card_erase_of_mem h]
      omega
    · simpa [h, Finset.erase_eq_of_notMem h] using hs
  have hsign (i : ℕ) : 0 ≤ s.coeff i * s.leadingCoeff := by
    by_contra! h
    obtain ⟨hAlt⟩ := (AlternatingCoefficients.of_opposite_leading h).mul_rootFactors Y
    have hc := hAlt.card_le_support
    rw [← hfactor] at hc
    omega
  exact ⟨s, hfactor, hsign⟩

/-- A sparse polynomial after removing its prescribed real roots has
nondecreasing absolute evaluation as the nonnegative argument increases. -/
theorem sparse_factor_at_nodes {q : Polynomial ℝ} {Y : Finset ℕ}
    (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : q.support.card + (if 0 ∈ Y then 1 else 0) ≤ Y.card + 1) :
    ∃ s : ℝ[X], q = s * ∏ k ∈ Y, (X - C (k : ℝ)) ∧
      ∀ {x y : ℝ}, |x| ≤ y → |s.eval x| ≤ |s.eval y| := by
  obtain ⟨s, hfactor, hsign⟩ := sparse_factor_at_nodes_coeff_sign hr hs
  exact ⟨s, hfactor, fun {_ _} => abs_eval_le_of_coeff_mul_leading_nonneg hsign⟩

/-- A sparse polynomial with prescribed nonnegative integer roots has its difference of
values at zero and minus one bounded by its value at a positive integer outside the root set.
A prescribed zero root consumes the constant coefficient in the support budget. -/
theorem sparse_cardinal_bound {q : Polynomial ℝ} {Y : Finset ℕ} {j : ℕ}
    (hj : 0 < j) (hnot : j ∉ Y) (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : q.support.card + (if 0 ∈ Y then 1 else 0) ≤ Y.card + 1) :
    |q.eval 0 - q.eval (-1)| ≤
      2 * |q.eval (j : ℝ)| * ∏ k ∈ Y, (((k : ℝ) + 1) / |(k : ℝ) - (j : ℝ)|) := by
  obtain ⟨s, hfactor, hbound⟩ := sparse_factor_at_nodes hr hs
  let B := ∏ k ∈ Y, (((k : ℝ) + 1) / |(k : ℝ) - (j : ℝ)|)
  have hpoint (x : ℝ) (hx : |x| ≤ 1) : |q.eval x| ≤ |q.eval (j : ℝ)| * B := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hsval := hbound (hx.trans hj')
    have heval (z : ℝ) : |q.eval z| = |s.eval z| * ∏ k ∈ Y, |z - (k : ℝ)| := by
      rw [hfactor, eval_mul, abs_mul, eval_prod, Finset.abs_prod]
      simp
    have hyprod : (∏ k ∈ Y, |(j : ℝ) - (k : ℝ)|) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      rw [abs_ne_zero, sub_ne_zero]
      exact_mod_cast (show j ≠ k from fun h => hnot (h ▸ hk))
    rw [heval, heval]
    calc
      _ ≤ |s.eval (j : ℝ)| * ∏ k ∈ Y, ((k : ℝ) + 1) := by
        refine mul_le_mul hsval (Finset.prod_le_prod (fun _ _ => abs_nonneg _) ?_)
          (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (abs_nonneg _)
        intro k _
        calc
          |x - (k : ℝ)| ≤ |x| + |(k : ℝ)| := abs_sub _ _
          _ ≤ (k : ℝ) + 1 := by rw [abs_of_nonneg (show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]; linarith
      _ = _ := by
        have hB : B = (∏ k ∈ Y, ((k : ℝ) + 1)) / ∏ k ∈ Y, |(j : ℝ) - (k : ℝ)| := by
          dsimp [B]
          rw [Finset.prod_div_distrib]
          congr 1
          exact Finset.prod_congr rfl (fun k _ => abs_sub_comm _ _)
        rw [hB, mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hyprod]
  calc
    _ ≤ |q.eval 0| + |q.eval (-1)| := abs_sub _ _
    _ ≤ |q.eval (j : ℝ)| * B + |q.eval (j : ℝ)| * B :=
      add_le_add (hpoint 0 (by norm_num)) (hpoint (-1) (by norm_num))
    _ = _ := by change _ = 2 * |q.eval (j : ℝ)| * B; ring

end

end FiniteJulia
