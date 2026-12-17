import FiniteJulia.Sparse.SparseZeroEval
import FiniteJulia.Sparse.MassAbove
import FiniteJulia.Sparse.NodePrefix
import FiniteJulia.Sparse.UniformTail

/-! A factorial moment of the free-node count controls the first three weights. -/

open Finset Polynomial
open scoped BigOperators Matrix

namespace FiniteJulia

noncomputable section

private theorem freeNodes_card_le_earlier_add_two {n : ℕ} (s : Finset (Fin n)) (j : Fin n)
    (x : ℕ) : (freeNodes s x).card ≤ (earlierNodes s j x).card + 2 := by
  have hsub : freeNodes s x ⊆ insert 0 (insert j.val (earlierNodes s j x)) := by
    intro k hk
    by_cases h0 : k = 0
    · exact mem_insert.mpr (Or.inl h0)
    by_cases hj : k = j.val
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hj))
    obtain ⟨hkF, hkx⟩ := mem_filter.mp hk
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hkF
    have hlj : l ≠ j := fun he => hj (congrArg Fin.val he)
    have hlO : l.val ∈ otherNodes s j := mem_image.mpr ⟨l, mem_erase.mpr ⟨hlj, hl⟩, rfl⟩
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨h0, hlO⟩, hkx⟩))
  have h := card_le_card hsub
  have h0 := card_insert_le 0 (insert j.val (earlierNodes s j x))
  have hj := card_insert_le j.val (earlierNodes s j x)
  omega

/-- After dividing by the coefficient factorial, the exterior mass is
controlled by the average reciprocal factorial of the free-node count. -/
theorem mass_above_tiny {n : ℕ} (j : Fin n) {x : ℕ} (hx : j.val < x) :
    cardinalMass j x / ((x + 1).factorial : ℝ) ≤
      (6 : ℝ) ^ x * frozenAverage n (fun s => 1 / (((freeNodes s x).card - 2).factorial : ℝ)) := by
  let F (s : Finset (Fin n)) := 1 / (((freeNodes s x).card - 2).factorial : ℝ)
  have hF (s : Finset (Fin n)) : 0 ≤ F s := by dsimp [F]; positivity
  have hmass : cardinalMass j x ≤ (2 * (x : ℝ)) ^ x * frozenAverage n F := by
    rw [← frozenAverage_mul]
    apply cardinalMass_le_average j x _ (fun s => mul_nonneg (by positivity) (hF s))
    intro s hj ht
    by_cases hroot : x ∈ otherNodes s j
    · rw [cardinalNumerator_zero s j x hroot, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (hF s)) (frozen_det_nonneg s)
    obtain ⟨p, hp, hroots, hc, hd, hle⟩ := cardinalNumerator_truncate hj ht hx hroot
    have hpos := frozen_det_pos ht
    have he := sparse_tiny_eval hx (earlierNodes_not_mem s j x)
      (earlierNodes_pos_lt s j x) hroots hc hd (hp.trans_ne hpos.ne')
    rw [hp, abs_of_pos hpos] at he
    have hcnt : (freeNodes s x).card - 2 ≤ (earlierNodes s j x).card := by
      have h := freeNodes_card_le_earlier_add_two s j x
      omega
    have hf : 1 / ((earlierNodes s j x).card.factorial : ℝ) ≤ F s := by
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le hcnt)
    apply hle.trans (he.trans _)
    rw [← mul_one_div]
    exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by ring)
  have hdiscount : (2 * (x : ℝ)) ^ x / ((x + 1).factorial : ℝ) ≤ (6 : ℝ) ^ x := by
    rw [mul_pow, mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left (power_factorial_discount x) (by positivity)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [exp_one_le_eleven_fourths]) _
  apply (div_le_div_of_nonneg_right hmass (by positivity)).trans
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hdiscount (frozenAverage_nonneg hF)

/-- A uniform exponential factorial-moment bound gives a uniform bound on the
weights with index less than three. -/
theorem tiny_weight_of_moment {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n x : ℕ, x < n →
      (12 : ℝ) ^ x * frozenAverage n (fun s => 1 / (((freeNodes s x).card - 2).factorial : ℝ)) ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (j : Fin n), j.val < 3 → |(weights n j : ℝ)| ≤ C := by
  obtain ⟨B, hB, hbelow⟩ := cardinalMass_below
  let W := 4 * (1 + B ^ 2) + K
  let C := 1 + B ^ 2 + K + 4 * W
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith [sq_nonneg B]
  refine ⟨C, hC, fun n j hj => ?_⟩
  by_cases hn : 2 ≤ n
  · have hfar (k : ℕ) (hkn : k < n) (hjk : j.val < k) :
        cardinalMass j k / ((k + 1).factorial : ℝ) ≤ K * (1 / 2 : ℝ) ^ k := by
      let A := frozenAverage n (fun s => 1 / (((freeNodes s k).card - 2).factorial : ℝ))
      calc
        _ ≤ (6 : ℝ) ^ k * A := mass_above_tiny j hjk
        _ = ((12 : ℝ) ^ k * A) * (1 / 2 : ℝ) ^ k := by
          rw [show (6 : ℝ) ^ k = (12 : ℝ) ^ k * (1 / 2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (h n k hkn) (by positivity)
    have hnear (k : ℕ) (hk : 0 < k) (hkj : k ≤ j.val) : cardinalMass j k ≤ B ^ 2 :=
      (hbelow n j k hk hkj).trans (pow_le_pow_right₀ hB (by omega))
    have hfirst : cardinalMass j 1 ≤ B ^ 2 + K := by
      by_cases h0 : j.val = 0
      · have h1 := hfar 1 (by omega) (by omega)
        norm_num [Nat.factorial] at h1
        linarith [sq_nonneg B]
      · exact (hnear 1 (by decide) (by omega)).trans (le_add_of_nonneg_right hK)
    have hterm (k : ℕ) (hk : k ∈ Ico 1 n) :
        ((if k = j.val then 1 else 0) + cardinalMass j k) / ((k + 1).factorial : ℝ) ≤
          W * (1 / 2 : ℝ) ^ k := by
      by_cases hkj : k ≤ j.val
      · have hb : (if k = j.val then (1 : ℝ) else 0) + cardinalMass j k ≤ 1 + B ^ 2 :=
          add_le_add (by split <;> norm_num) (hnear k (mem_Ico.mp hk).1 hkj)
        have hfact : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (k + 1)
        apply ((div_le_div_of_nonneg_right hb (by positivity)).trans
          (div_le_self (by positivity) hfact)).trans
        have hW4 : 4 * (1 + B ^ 2) ≤ W := le_add_of_nonneg_right hK
        apply le_trans _ (mul_le_mul_of_nonneg_right hW4 (by positivity))
        rcases (show k = 1 ∨ k = 2 by have := (mem_Ico.mp hk).1; omega) with rfl | rfl <;>
          norm_num <;> linarith [sq_nonneg B]
      · rw [if_neg (by omega), zero_add]
        exact (hfar k (mem_Ico.mp hk).2 (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 4 * (1 + B ^ 2)))
            (by positivity))
    have hsum : (∑ k ∈ Ico 1 n, W * (1 / 2 : ℝ) ^ k) ≤ W * 2 := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hW
      apply ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).sum_le_tsum
        (Ico 1 n) (fun k _ => by positivity)).trans
      rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
      norm_num
    apply (julia_weight_le_mass j).trans
    have hif : (if j.val = 0 then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
    exact (add_le_add (add_le_add hif hfirst)
      (mul_le_mul_of_nonneg_left ((sum_le_sum hterm).trans hsum) (by norm_num))).trans_eq
      (by dsimp [C]; ring)
  · have hn' : n = 1 := by have := j.isLt; omega
    subst n
    have hzero : forcing 1 = 0 := by
      funext i
      simp [forcing]
    simpa [weights, hzero, Matrix.mulVec_zero] using zero_le_one.trans hC

end

end FiniteJulia
