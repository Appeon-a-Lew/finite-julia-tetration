import FiniteJulia.Coefficients.PrefixProduct
import FiniteJulia.Coefficients.OriginProduct
import FiniteJulia.Coefficients.FrozenCramer

open Finset
open scoped BigOperators

namespace FiniteJulia

/-- Each shift tilt is strictly positive. -/
theorem shiftFactor_pos (k : ℕ) : 0 < shiftFactor k := by
  by_cases hk : k < 2
  · simp [shiftFactor, hk]
  · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_gt hk
    rw [shiftFactor, if_neg hk]
    exact div_pos (by linarith) (by positivity)

private theorem shiftFactor_inv_of_le {k : ℕ} (hk : 2 ≤ k) :
    (shiftFactor k)⁻¹ = ((k : ℝ) + 1) / ((k : ℝ) - 1) := by
  rw [shiftFactor, if_neg (Nat.not_lt.mpr hk), inv_div]

/-- The product of inverse tilts on the complementary shifts is the full
telescoping product multiplied by the selected tilts. -/
theorem origin_product_eq {n : ℕ} (hn : 2 ≤ n) (s : Finset (Fin n)) :
    (∏ k ∈ univ \ s, (shiftFactor k.val)⁻¹) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 * ∏ k ∈ s, shiftFactor k.val := by
  have hall : (∏ k : Fin n, (shiftFactor k.val)⁻¹) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Fin.prod_univ_eq_prod_range (fun k => (shiftFactor k)⁻¹) n,
      ← prod_range_mul_prod_Ico (fun k => (shiftFactor k)⁻¹) hn]
    have hsmall : ∏ k ∈ range 2, (shiftFactor k)⁻¹ = 1 := by
      apply prod_eq_one
      intro k hk
      rw [shiftFactor, if_pos (mem_range.mp hk), inv_one]
    rw [hsmall, one_mul, ← prod_telescoping_ratio hn]
    exact prod_congr rfl fun k hk => shiftFactor_inv_of_le (mem_Ico.mp hk).1
  have hs : (∏ k ∈ s, shiftFactor k.val) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => (shiftFactor_pos k.val).ne'
  calc
    _ = ((∏ k ∈ univ \ s, (shiftFactor k.val)⁻¹) *
        (∏ k ∈ s, (shiftFactor k.val)⁻¹)) * ∏ k ∈ s, shiftFactor k.val := by
      rw [mul_assoc, prod_inv_distrib (s := s) (fun k : Fin n => shiftFactor k.val),
        inv_mul_cancel₀ hs, mul_one]
    _ = _ := by rw [prod_sdiff (subset_univ s), hall]

/-- Dropping the two small indices from the set of other nodes leaves exactly
the complementary shifts with nontrivial tilts. -/
theorem other_product_eq {n : ℕ} (hn : 2 ≤ n) (s : Finset (Fin n))
    (j : Fin n) (hj : j.val < 2) :
    (∏ k ∈ (otherNodes s j).erase (1 - j.val), (((k : ℝ) + 1) / ((k : ℝ) - 1))) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 * ∏ k ∈ s, shiftFactor k.val := by
  let T := (univ \ s).filter fun k => 2 ≤ k.val
  have hT : (otherNodes s j).erase (1 - j.val) = T.image Fin.val := by
    ext k
    simp only [T, otherNodes, mem_erase, mem_image, mem_filter, mem_sdiff, mem_univ,
      true_and]
    constructor
    · rintro ⟨hsmall, l, ⟨hlj, hls⟩, rfl⟩
      have hval : l.val ≠ j.val := fun h => hlj (Fin.ext h)
      exact ⟨l, ⟨hls, by omega⟩, rfl⟩
    · rintro ⟨l, ⟨hls, hl₂⟩, rfl⟩
      refine ⟨by omega, l, ⟨?_, hls⟩, rfl⟩
      intro he
      have := congrArg Fin.val he
      omega
  rw [hT, prod_image Fin.val_injective.injOn, ← origin_product_eq hn s]
  calc
    _ = ∏ k ∈ T, (shiftFactor k.val)⁻¹ := by
      exact prod_congr rfl fun k hk => (shiftFactor_inv_of_le (mem_filter.mp hk).2).symm
    _ = _ := by
      unfold T
      apply prod_filter_of_ne
      intro k _ h
      by_contra! hk
      exact h (by simp [shiftFactor, hk])

end FiniteJulia
