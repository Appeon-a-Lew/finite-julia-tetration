import FiniteJulia.Coefficients.FrozenSigns
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Determinant inequalities for nested choices of frozen columns. -/

open Matrix Finset
open scoped Matrix

namespace FiniteJulia

noncomputable section

variable {n : ℕ}

/-- Replacing two columns of the identity reduces its determinant to a two-by-two minor. -/
theorem det_update_two_one {j k : Fin n} (hjk : j ≠ k) (u v : Fin n → ℝ) :
    (((1 : Matrix (Fin n) (Fin n) ℝ).updateCol j u).updateCol k v).det =
      u j * v k - v j * u k := by
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  let U : Matrix (Fin n) (Fin 2) ℝ := fun i r =>
    if r = 0 then u i - I i j else v i - I i k
  let V : Matrix (Fin 2) (Fin n) ℝ := fun r l =>
    if r = 0 then I j l else I k l
  have hm : (I.updateCol j u).updateCol k v = I + U * V := by
    ext i l
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, U, V, if_true,
      show (1 : Fin 2) ≠ 0 by decide, if_false]
    by_cases hlk : l = k
    · subst l
      simp [I, Matrix.one_apply, hjk]
    · by_cases hlj : l = j
      · subst l
        simp [I, Matrix.one_apply, hlk, hjk.symm]
      · simp [I, Matrix.one_apply, hlk, hlj, Ne.symm hlk, Ne.symm hlj]
  have hVU (r l : Fin 2) : (V * U) r l = if r = 0 then U j l else U k l := by
    by_cases hr : r = 0
    · simp [Matrix.mul_apply, V, hr, I, Matrix.one_apply, ite_mul]
    · simp [Matrix.mul_apply, V, hr, I, Matrix.one_apply, ite_mul]
  change ((I.updateCol j u).updateCol k v).det = _
  rw [hm, show I = 1 by rfl, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  simp only [Matrix.add_apply, hVU]
  simp [U, I, Matrix.one_apply, hjk, hjk.symm,
    show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]

private theorem det_update_two {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det)
    {j k : Fin n} (hjk : j ≠ k) (b c : Fin n → ℝ) :
    ((A.updateCol j b).updateCol k c).det * A.det =
      (A.updateCol j b).det * (A.updateCol k c).det -
        (A.updateCol j c).det * (A.updateCol k b).det := by
  let u := A⁻¹ *ᵥ b
  let v := A⁻¹ *ᵥ c
  have hu : A *ᵥ u = b := by
    change A *ᵥ (A⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv hA, Matrix.one_mulVec]
  have hv : A *ᵥ v = c := by
    change A *ᵥ (A⁻¹ *ᵥ c) = c
    rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv hA, Matrix.one_mulVec]
  have hm : A * (((1 : Matrix (Fin n) (Fin n) ℝ).updateCol j u).updateCol k v) =
      (A.updateCol j b).updateCol k c := by
    rw [Matrix.mul_updateCol, Matrix.mul_updateCol, Matrix.mul_one, hu, hv]
  have hcr (d : Fin n → ℝ) (i : Fin n) :
      (A.updateCol i d).det = A.det * (A⁻¹ *ᵥ d) i := by
    exact (congrFun (A.det_smul_inv_mulVec_eq_cramer d hA) i).symm
  rw [← hm, Matrix.det_mul, det_update_two_one hjk, hcr, hcr, hcr, hcr]
  change A.det * (u j * v k - v j * u k) * A.det =
    (A.det * u j) * (A.det * v k) - (A.det * v j) * (A.det * u k)
  ring

private theorem frozen_updateCol (s : Finset (Fin n)) (j : Fin n) :
    (frozen s).updateCol j (frozenShiftColumn j) = frozen (insert j s) := by
  ext i l
  by_cases h : l = j
  · subst l
    simp [frozen, frozenShiftColumn]
  · simp [frozen, h]

theorem frozen_det_zero_of_terminal {s : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ s) (ht : ¬j.val + 1 < n) : (frozen s).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  simp [frozen, hj, show i.val ≠ j.val + 1 from fun h => ht (h ▸ i.isLt)]

/-- The product of the unfrozen and doubly frozen determinants is bounded by
the product of the two singly frozen determinants. -/
theorem frozen_det_fischer {s : Finset (Fin n)} {j k : Fin n}
    (hj : j ∉ s) (hk : k ∉ s) (hjk : j ≠ k) :
    (frozen (insert j (insert k s))).det * (frozen s).det ≤
      (frozen (insert j s)).det * (frozen (insert k s)).det := by
  by_cases ht : ∀ l ∈ insert j (insert k s), l.val + 1 < n
  · have hts (l : Fin n) (hl : l ∈ s) : l.val + 1 < n :=
      ht l (mem_insert_of_mem (mem_insert_of_mem hl))
    have hjt := ht j (mem_insert_self _ _)
    have hkt := ht k (mem_insert_of_mem (mem_insert_self _ _))
    have hA : IsUnit (frozen s).det := isUnit_iff_ne_zero.mpr (frozen_det_pos hts).ne'
    have hid := det_update_two hA hjk (frozenShiftColumn j) (frozenShiftColumn k)
    simp only [frozen_updateCol, insert_comm k j s] at hid
    have hcross :
        0 ≤ ((frozen s).updateCol j (frozenShiftColumn k)).det *
          ((frozen s).updateCol k (frozenShiftColumn j)).det := by
      rw [frozen_updateCol_shift_det s j k hkt, frozen_updateCol_shift_det s k j hjt]
      have hcoeff := cardinalNumerator_cross_coeff_mul_nonneg hts hj hk hjt hkt
      calc
        0 ≤ ((k.val + 1).factorial * (j.val + 1).factorial : ℝ) *
            ((cardinalNumerator s j).coeff (k.val + 1) *
              (cardinalNumerator s k).coeff (j.val + 1)) := mul_nonneg (by positivity) hcoeff
        _ = _ := by ring
    linarith only [hid, hcross]
  · push_neg at ht
    obtain ⟨l, hl, hlt⟩ := ht
    rw [frozen_det_zero_of_terminal hl (not_lt_of_ge hlt), zero_mul]
    exact mul_nonneg (frozen_det_nonneg _) (frozen_det_nonneg _)

/-- Freezing an additional column has a decreasing determinant ratio as the
set of columns already frozen grows. -/
theorem frozen_det_marginal {s t : Finset (Fin n)} {j : Fin n}
    (hst : s ⊆ t) (hj : j ∉ t) :
    (frozen (insert j t)).det * (frozen s).det ≤
      (frozen (insert j s)).det * (frozen t).det := by
  by_cases ht : ∀ l ∈ t, l.val + 1 < n
  · suffices h : ∀ u ⊆ t \ s,
      (frozen (insert j (u ∪ s))).det * (frozen s).det ≤
        (frozen (insert j s)).det * (frozen (u ∪ s)).det by
      simpa [sdiff_union_of_subset hst] using h (t \ s) Subset.rfl
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert k u hk ih =>
      intro hu
      have hkt := (mem_sdiff.mp (hu (mem_insert_self _ _))).1
      have hks := (mem_sdiff.mp (hu (mem_insert_self _ _))).2
      have hut : u ⊆ t \ s := fun l hl => hu (mem_insert_of_mem hl)
      have hust : u ∪ s ⊆ t := union_subset (hut.trans sdiff_subset) hst
      have hjus : j ∉ u ∪ s := fun h => hj (hust h)
      have hkus : k ∉ u ∪ s := by simp [hk, hks]
      have hjk : j ≠ k := fun h => hj (h ▸ hkt)
      have hpos := frozen_det_pos (fun l hl => ht l (hust hl))
      rw [insert_union]
      apply le_of_mul_le_mul_right _ hpos
      calc
        _ = ((frozen (insert j (insert k (u ∪ s)))).det * (frozen (u ∪ s)).det) *
            (frozen s).det := by ring
        _ ≤ ((frozen (insert j (u ∪ s))).det * (frozen (insert k (u ∪ s))).det) *
            (frozen s).det :=
          mul_le_mul_of_nonneg_right (frozen_det_fischer hjus hkus hjk) (frozen_det_nonneg _)
        _ = ((frozen (insert j (u ∪ s))).det * (frozen s).det) *
            (frozen (insert k (u ∪ s))).det := by ring
        _ ≤ ((frozen (insert j s)).det * (frozen (u ∪ s)).det) *
            (frozen (insert k (u ∪ s))).det :=
          mul_le_mul_of_nonneg_right (ih hut) (frozen_det_nonneg _)
        _ = _ := by ring
  · push_neg at ht
    obtain ⟨l, hl, hlt⟩ := ht
    rw [frozen_det_zero_of_terminal (mem_insert_of_mem hl) (not_lt_of_ge hlt),
      frozen_det_zero_of_terminal hl (not_lt_of_ge hlt), zero_mul, mul_zero]

end

end FiniteJulia
