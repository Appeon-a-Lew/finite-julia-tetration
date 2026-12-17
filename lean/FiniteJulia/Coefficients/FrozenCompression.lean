import FiniteJulia.Coefficients.FrozenAverage
import FiniteJulia.Systems.DetGrowth

/-! Combinatorial bounds for sums of frozen determinants. -/

open Finset
open scoped BigOperators

namespace FiniteJulia

noncomputable section

/-- Forcing a set of columns into each summand costs at most one factor of two
per forced column in the determinant sum. -/
theorem frozen_sum_union_le {n : ℕ} (u : Finset (Fin n)) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, (frozen (s ∪ u)).det) ≤
      (2 : ℝ) ^ u.card * (realMatrix n).det := by
  let U : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powerset
  let e : Finset (Fin n) ↪ Finset (Fin n) × Finset (Fin n) :=
    ⟨fun s => (s ∩ u, s ∪ u), by
      intro a b h
      have h₁ : a ∩ u = b ∩ u := congrArg Prod.fst h
      have h₂ : a ∪ u = b ∪ u := congrArg Prod.snd h
      ext k
      by_cases hk : k ∈ u
      · simpa [hk] using (show k ∈ a ∩ u ↔ k ∈ b ∩ u by rw [h₁])
      · simpa [hk] using (show k ∈ a ∪ u ↔ k ∈ b ∪ u by rw [h₂])⟩
  have he : U.map e ⊆ u.powerset ×ˢ U := by
    intro p hp
    obtain ⟨s, _, rfl⟩ := mem_map.mp hp
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr (subset_univ _)⟩
  calc
    _ = ∑ p ∈ U.map e, (frozen p.2).det := by simp [e, U]
    _ ≤ ∑ p ∈ u.powerset ×ˢ U, (frozen p.2).det :=
      sum_le_sum_of_subset_of_nonneg he (fun p _ _ => frozen_det_nonneg p.2)
    _ = _ := by
      rw [sum_product]
      change (∑ _ ∈ u.powerset, ∑ s ∈ (univ : Finset (Fin n)).powerset, (frozen s).det) = _
      rw [← realMatrix_det_sum, sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]

/-- The determinant lower bound forces at least one frozen summand to be large. -/
theorem frozen_exists_large (n : ℕ) :
    ∃ u : Finset (Fin n), (2 : ℝ) ^ ((n - 1) ^ 2 / 4) ≤
      (2 : ℝ) ^ n * (frozen u).det := by
  let U : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powerset
  obtain ⟨u, _, hu⟩ := exists_max_image U (fun s => (frozen s).det)
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hdet : (2 : ℝ) ^ ((n - 1) ^ 2 / 4) ≤ (realMatrix n).det := by
    unfold realMatrix
    rw [← RingHom.map_det]
    change (2 : ℝ) ^ ((n - 1) ^ 2 / 4) ≤ ((linearSystem n).det : ℝ)
    exact_mod_cast linearSystem_det_lower n
  refine ⟨u, ?_⟩
  calc
    _ ≤ (realMatrix n).det := hdet
    _ = ∑ s ∈ U, (frozen s).det := realMatrix_det_sum n
    _ ≤ ∑ _ ∈ U, (frozen u).det := sum_le_sum hu
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      simp only [U, card_powerset, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

end

end FiniteJulia
