import FiniteJulia.Coefficients.FrozenAverage

open Finset Matrix
open scoped BigOperators

namespace FiniteJulia

/-- A determinant compression which removes only prefix columns costs at most
one factor of two for each column in that prefix. -/
theorem frozen_prefix_sum_bound {n m : ℕ} {P : Finset (Fin n) → Prop} [DecidablePred P]
    (A : ℝ) (h : ∀ s : Finset (Fin n), P s → ∃ t : Finset (Fin n), t ⊆ s ∧
      (∀ j ∈ s, j ∉ t → j.val ≤ 2 * m) ∧ A * (frozen s).det ≤ (frozen t).det) :
    A * frozenAverage n (fun s => if P s then 1 else 0) ≤ (2 : ℝ) ^ (2 * m + 1) := by
  classical
  let U : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powerset
  let V := U.filter P
  let u := (univ : Finset (Fin n)).filter (fun i => i.val ≤ 2 * m)
  let t (s : Finset (Fin n)) :=
    if hs : P s then Classical.choose (h s hs) else s
  let e (s : Finset (Fin n)) := (s \ t s, t s)
  have ht (s : Finset (Fin n)) (hs : s ∈ V) :
      t s ⊆ s ∧ (∀ j ∈ s, j ∉ t s → j.val ≤ 2 * m) ∧
        A * (frozen s).det ≤ (frozen (t s)).det := by
    have hs' := (Finset.mem_filter.mp hs).2
    simpa only [t, dif_pos hs'] using Classical.choose_spec (h s hs')
  have hrec (s : Finset (Fin n)) (hs : s ∈ V) : (e s).1 ∪ (e s).2 = s :=
    Finset.sdiff_union_of_subset (ht s hs).1
  have hinj : Set.InjOn e V := by
    intro s hs r hr hpair
    rw [← hrec s hs, ← hrec r hr, hpair]
  have he : V.image e ⊆ u.powerset ×ˢ U := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_,
      Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
    intro j hj
    obtain ⟨hjs, hjt⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ht s hs).2.1 j hjs hjt⟩
  have hcard : u.card ≤ 2 * m + 1 := by
    rw [← Finset.card_range (2 * m + 1)]
    apply Finset.card_le_card_of_injOn Fin.val
    · intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
    · intro k _ l _ hkl
      exact Fin.ext hkl
  rw [frozenAverage, ← mul_div_assoc, Finset.mul_sum]
  apply (div_le_iff₀ (realMatrix_det_pos n)).mpr
  change (∑ s ∈ U, A * ((if P s then 1 else 0) * (frozen s).det)) ≤ _
  calc
    _ = ∑ s ∈ V, A * (frozen s).det := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : P s <;> simp [hs]
    _ ≤ ∑ s ∈ V, (frozen (t s)).det := Finset.sum_le_sum fun s hs => (ht s hs).2.2
    _ = ∑ p ∈ V.image e, (frozen p.2).det := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑ p ∈ u.powerset ×ˢ U, (frozen p.2).det :=
      Finset.sum_le_sum_of_subset_of_nonneg he (fun p _ _ => frozen_det_nonneg p.2)
    _ = (2 : ℝ) ^ u.card * (realMatrix n).det := by
      rw [Finset.sum_product]
      change (∑ _ ∈ u.powerset, ∑ s ∈ (univ : Finset (Fin n)).powerset, (frozen s).det) = _
      rw [← realMatrix_det_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_powerset,
        Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard)
      (realMatrix_det_pos n).le

/-- An exponential gain from the compression bounds the normalized weight of the predicate. -/
theorem frozen_prefix_exp_bound {n m l : ℕ} {P : Finset (Fin n) → Prop} [DecidablePred P]
    (h : ∀ s : Finset (Fin n), P s → ∃ t : Finset (Fin n), t ⊆ s ∧
      (∀ j ∈ s, j ∉ t → j.val ≤ 2 * m) ∧
      Real.exp ((l : ℝ) * (m : ℝ) / 8) * (frozen s).det ≤ (frozen t).det) :
    frozenAverage n (fun s => if P s then 1 else 0) ≤
      Real.exp ((2 * (m : ℝ) + 1) - (l : ℝ) * (m : ℝ) / 8) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  apply (frozen_prefix_sum_bound _ h).trans
  have hbase : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ Real.exp 1 ^ (2 * m + 1) := pow_le_pow_left₀ (by norm_num) hbase _
    _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

end FiniteJulia
