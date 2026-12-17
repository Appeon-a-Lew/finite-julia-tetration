import FiniteJulia.Constants.Transcendence
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! Convert the transcendence-degree formulation over the generated field
into the finite algebraic-matroid rank bound used by the exponent proof. -/

open Set Cardinal AlgebraicIndependent
namespace FiniteJulia

private theorem mem_closure_of_mem_field {s : Set ℂ} {z : ℂ}
    (hz : z ∈ IntermediateField.adjoin ℚ s) : z ∈ (matroid ℚ ℂ).closure s := by
  rw [matroid_closure_eq]
  change IsAlgebraic (Algebra.adjoin ℚ s) z
  refine IntermediateField.adjoin_induction ℚ
    (p := fun x _ => IsAlgebraic (Algebra.adjoin ℚ s) x) ?_ ?_ ?_ ?_ ?_ hz
  · exact fun x hx => isAlgebraic_algebraMap (A := ℂ)
      (⟨x,Algebra.subset_adjoin hx⟩ : Algebra.adjoin ℚ s)
  · exact fun q => isAlgebraic_algebraMap (A := ℂ)
      (⟨_,(Algebra.adjoin ℚ s).algebraMap_mem q⟩ : Algebra.adjoin ℚ s)
  · exact fun _ _ _ _ ha hb => ha.add hb
  · exact fun _ _ ha => ha.inv
  · exact fun _ _ _ _ ha hb => ha.mul hb

/-- No finiteness assumption on the generating set is needed. -/
theorem encard_fin_le_rank_of_trdeg {n : ℕ} {s : Set ℂ}
    (h : (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s)) :
    (univ : Set (Fin n)).encard ≤ (matroid ℚ ℂ).eRk s := by
  let K := IntermediateField.adjoin ℚ s
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis ℚ K
  have hcard : #(Fin n) ≤ #T := by
    rw [hT.cardinalMk_eq_trdeg,mk_fin]
    exact h
  obtain ⟨i⟩ := (show Nonempty (Fin n ↪ T) from hcard)
  let y : Fin n → ℂ := K.val ∘ (fun t : T => t.val) ∘ i
  have hy : AlgebraicIndependent ℚ y :=
    (hT.1.comp i i.injective).map' (f := K.val) Subtype.val_injective
  have hi : (matroid ℚ ℂ).Indep (range y) :=
    matroid_indep_iff.mpr hy.to_subtype_range
  have hsub : range y ⊆ (matroid ℚ ℂ).closure s := by
    rintro _ ⟨j,rfl⟩
    exact mem_closure_of_mem_field (i j).val.property
  have hlow := hi.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq, ← image_univ, (hy.injective.injOn).encard_image] at hlow
  exact hlow

theorem schanuel_of_trdeg
    (h : ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
      (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (range z ∪ range (Complex.exp ∘ z)))) :
    Schanuel :=
  fun n z hz => encard_fin_le_rank_of_trdeg (h n z hz)

end FiniteJulia
