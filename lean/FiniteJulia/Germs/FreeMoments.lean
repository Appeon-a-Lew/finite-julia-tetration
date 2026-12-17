import FiniteJulia.Coefficients.FrozenCramer
import FiniteJulia.Sparse.NodePrefix

/-! The free columns and rows of a frozen matrix satisfy exact moment identities. -/

open Finset Polynomial Matrix
open scoped BigOperators

namespace FiniteJulia

noncomputable section

private theorem freeNodes_full {n : ℕ} (s : Finset (Fin n)) :
    freeNodes s n = ((univ : Finset (Fin n)) \ s).image Fin.val := by
  ext k
  rw [freeNodes, mem_filter]
  refine ⟨And.left, fun hk => ⟨hk, ?_⟩⟩
  obtain ⟨i, _, rfl⟩ := mem_image.mp hk
  exact i.isLt

private theorem cardinalNumerator_coeff_fin {n : ℕ} (s : Finset (Fin n)) (j l : Fin n) :
    (cardinalNumerator s j).coeff l.val = (frozen s).adjugate j l / (l.val.factorial : ℝ) := by
  simp [cardinalNumerator, finset_sum_coeff, coeff_monomial, Fin.val_inj]

/-- The moment at a free exponent vanishes in every different coefficient row. -/
theorem free_moments {n : ℕ} (s : Finset (Fin n)) (_ht : ∀ k ∈ s, k.val + 1 < n)
    (e : ℕ) (f : ℕ) (hf : f < n) (hs : ∀ k ∈ s, k.val + 1 ≠ f) (hne : f ≠ e) :
    ∑ j ∈ freeNodes s n,
      (if hj : j < n then (cardinalNumerator s ⟨j, hj⟩).coeff e else 0) * (j : ℝ) ^ f = 0 := by
  rw [freeNodes_full, sum_image Fin.val_injective.injOn]
  simp only [Fin.isLt, dif_pos, Fin.eta]
  by_cases he : e < n
  · let i : Fin n := ⟨f, hf⟩
    let l : Fin n := ⟨e, he⟩
    let F := frozen s
    have hil : i ≠ l := fun h => hne (congrArg Fin.val h)
    have hrow (j : Fin n) (hj : j ∈ s) : F i j = 0 := by
      simp [F, frozen, hj, i, (hs j hj).symm]
    have hMat := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i l) (mul_adjugate F)
    change (F * F.adjugate) i l = (F.det • (1 : Matrix (Fin n) (Fin n) ℝ)) i l at hMat
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne hil, smul_zero] at hMat
    have hsum : ∑ j ∈ univ \ s, F i j * F.adjugate j l = 0 := by
      rw [sum_subset (subset_univ _) (fun j _ hj => ?_), hMat]
      simp [hrow j (by simpa using hj)]
    calc
      _ = ((f.factorial : ℝ) / (e.factorial : ℝ)) *
          ∑ j ∈ univ \ s, F i j * F.adjugate j l := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        change (cardinalNumerator s j).coeff l.val * (j.val : ℝ) ^ f = _
        rw [cardinalNumerator_coeff_fin]
        have hv : F i j = (j.val : ℝ) ^ f / (f.factorial : ℝ) := by
          simp [F, frozen, i, (mem_sdiff.mp hj).2]
        rw [hv]
        change F.adjugate j l / (e.factorial : ℝ) * (j.val : ℝ) ^ f = _
        field_simp
      _ = _ := by rw [hsum, mul_zero]
  · apply sum_eq_zero
    intro j _
    have hz : (cardinalNumerator s j).coeff e = 0 := notMem_support_iff.mp
      (fun h => he (cardinalNumerator_support_lt h))
    simp [hz]

/-- The number of free exponents is the number of free nodes. -/
theorem free_exponents_card {n : ℕ} (s : Finset (Fin n))
    (ht : ∀ k ∈ s, k.val + 1 < n) :
    ((range n).filter (fun f => ∀ k ∈ s, k.val + 1 ≠ f)).card = (freeNodes s n).card := by
  let T := s.image (fun k => k.val + 1)
  have hT : T ⊆ range n := by
    intro f hf
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hf
    exact mem_range.mpr (ht k hk)
  have hTc : T.card = s.card := card_image_of_injective _
    (fun _ _ h => Fin.ext (Nat.succ.inj h))
  have hE : (range n).filter (fun f => ∀ k ∈ s, k.val + 1 ≠ f) = range n \ T := by
    ext f
    simp [T]
  rw [hE, card_sdiff_of_subset hT, card_range, hTc, freeNodes_full,
    card_image_of_injective _ Fin.val_injective, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin]

/-- A selected shift deletes the coefficient in the row it occupies. -/
theorem cardinalNumerator_coeff_zero_of_shift {n : ℕ} {s : Finset (Fin n)} {j k : Fin n}
    (hj : j ∉ s) (hk : k ∈ s) (ht : k.val + 1 < n) :
    (cardinalNumerator s j).coeff (k.val + 1) = 0 :=
  omitted_coefficient hj hk ht

end

end FiniteJulia
