import FiniteJulia.Sparse.ShiftTransfer
import FiniteJulia.Coefficients.FrozenAverage

/-! Normalize absolute evaluations of the Cramer polynomials. Inserting
a shift transfers an off-diagonal coefficient sum into one such evaluation
sum, divided by the factorial of its degree. -/

open Finset Polynomial
namespace FiniteJulia
noncomputable section

variable {n : ℕ}

def cardinalMass (j : Fin n) (x : ℕ) : ℝ :=
  (∑ s ∈ (univ.erase j).powerset, |(cardinalNumerator s j).eval (x:ℝ)|) /
    (realMatrix n).det

theorem cardinalMass_nonneg (j : Fin n) (x : ℕ) : 0 ≤ cardinalMass j x :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (realMatrix_det_pos _).le

theorem cardinalMass_le_average (j : Fin n) (x : ℕ) (B : Finset (Fin n) → ℝ)
    (hB : ∀ s, 0 ≤ B s)
    (h : ∀ s : Finset (Fin n), j ∉ s → (∀ k ∈ s, k.val + 1 < n) →
      |(cardinalNumerator s j).eval (x:ℝ)| ≤ B s * (frozen s).det) :
    cardinalMass j x ≤ frozenAverage n B := by
  apply div_le_div_of_nonneg_right _ (realMatrix_det_pos n).le
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset j _))
    (fun s _ _ => mul_nonneg (hB s) (frozen_det_nonneg _)))
  apply sum_le_sum
  intro s hs
  have hj : j ∉ s := fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl
  by_cases ht : ∀ k ∈ s, k.val + 1 < n
  · exact h s hj ht
  push Not at ht
  obtain ⟨k,hk,hkt⟩ := ht
  rw [cardinalNumerator_zero_of_terminal hj hk (not_lt.mpr hkt), abs_zero]
  exact mul_nonneg (hB s) (frozen_det_nonneg _)

theorem cardinalMass_self_le_one (j : Fin n) : cardinalMass j j.val ≤ 1 := by
  refine (cardinalMass_le_average j _ (fun _ => 1) (fun _ => zero_le_one) ?_).trans_eq
    (frozenAverage_const n _)
  intro s hj _
  rw [cardinalNumerator_node j j hj, if_pos rfl, abs_of_nonneg (frozen_det_nonneg _),one_mul]

def coeffMass (j : Fin n) (e : ℕ) : ℝ :=
  (∑ s ∈ (univ.erase j).powerset, |(cardinalNumerator s j).coeff e|) /
    (realMatrix n).det

private theorem coeffMass_insert_sum (j k : Fin n) (hk : k.val + 1 < n) :
    ((k.val+1).factorial:ℝ) * coeffMass j (k.val+1) =
      (∑ s ∈ ((univ.erase j).erase k).powerset,
        ((k.val+1).factorial:ℝ) * |(cardinalNumerator s j).coeff (k.val+1)|) /
        (realMatrix n).det := by
  rw [coeffMass, ← mul_div_assoc, mul_sum]
  congr 1
  symm
  apply sum_subset (powerset_mono.mpr (erase_subset _ _))
  intro s hs h
  have hj : j ∉ s := fun t => (mem_erase.mp (mem_powerset.mp hs t)).1 rfl
  have hks : k ∈ s := by
    by_contra hk'
    exact h (mem_powerset.mpr fun l hl => mem_erase.mpr
      ⟨fun he => hk' (he ▸ hl), mem_powerset.mp hs hl⟩)
  rw [omitted_coefficient hj hks hk, abs_zero, mul_zero]

private theorem insert_injective_on (j k : Fin n) :
    Set.InjOn (insert k : Finset (Fin n) → Finset (Fin n))
      ↑(((univ.erase j).erase k).powerset) := by
  intro s hs t ht he
  have h₁ : k ∉ s := fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl
  have h₂ : k ∉ t := fun h => (mem_erase.mp (mem_powerset.mp ht h)).1 rfl
  simpa only [erase_insert h₁,erase_insert h₂] using congrArg (fun A : Finset (Fin n) => A.erase k) he

/-- Exact off-diagonal transfer, including all subsets of columns. -/
theorem coeffMass_transfer (j k : Fin n) (hne : j ≠ k) (hk : k.val + 1 < n) :
    ((k.val+1).factorial:ℝ) * coeffMass j (k.val+1) = cardinalMass j k.val := by
  rw [coeffMass_insert_sum j k hk, cardinalMass]
  congr 1
  let S := ((univ.erase j).erase k).powerset
  calc
    _ = ∑ s ∈ S.image (insert k), |(cardinalNumerator s j).eval (k.val:ℝ)| := by
      rw [sum_image (insert_injective_on j k)]
      apply sum_congr rfl
      intro s hs
      have hks : k ∉ s := fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl
      rw [← cardinalNumerator_transfer j k hne hks hk, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((k.val+1).factorial:ℝ))]
    _ = _ := by
      apply sum_subset
      · intro s hs
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
        exact mem_powerset.mpr (insert_subset (mem_erase.mpr ⟨hne.symm,mem_univ _⟩)
          ((mem_powerset.mp ht).trans (erase_subset _ _)))
      intro s hs h
      have hks : k ∉ s := by
        intro hk'
        apply h
        refine mem_image.mpr ⟨s.erase k,mem_powerset.mpr ?_,insert_erase hk'⟩
        exact erase_subset_erase k (mem_powerset.mp hs)
      rw [cardinalNumerator_node j k hks, if_neg hne.symm, abs_zero]

theorem coeffMass_diagonal (j : Fin n) (hj : j.val + 1 < n) :
    ((j.val+1).factorial:ℝ) * coeffMass j (j.val+1) ≤ 1 := by
  rw [coeffMass_insert_sum j j hj, div_le_iff₀ (realMatrix_det_pos _), one_mul,
    realMatrix_det_sum]
  let S := ((univ.erase j).erase j).powerset
  calc
    _ = ∑ s ∈ S.image (insert j), (frozen s).det := by
      rw [sum_image (insert_injective_on j j)]
      apply sum_congr rfl
      intro s _
      have h := congrArg abs (frozen_diagonal_coeff s j hj)
      rwa [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ ((j.val+1).factorial:ℝ)),
        abs_of_nonneg (frozen_det_nonneg _)] at h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun s _ => mem_powerset.mpr (subset_univ s))
      fun _ _ _ => frozen_det_nonneg _

theorem coeffMass_bound (j : Fin n) {k : ℕ} (hk : k < n) :
    coeffMass j (k+1) ≤
      ((if k = j.val then 1 else 0) + cardinalMass j k) / ((k+1).factorial:ℝ) := by
  by_cases ht : k+1 < n
  · let i : Fin n := ⟨k,hk⟩
    have hi : i.val = k := rfl
    rw [le_div_iff₀ (by positivity),mul_comm,← hi]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl]
      exact (coeffMass_diagonal i ht).trans
        (le_add_of_nonneg_right (cardinalMass_nonneg _ _))
    · rw [if_neg (fun h' => h (Fin.ext h'.symm)), zero_add, coeffMass_transfer j i h ht]
  · have hz (s : Finset (Fin n)) : (cardinalNumerator s j).coeff (k+1) = 0 :=
      notMem_support_iff.mp (fun h => ht (cardinalNumerator_support_lt h))
    simp only [coeffMass,hz,abs_zero,sum_const_zero,zero_div]
    exact div_nonneg (add_nonneg (by split <;> norm_num) (cardinalMass_nonneg _ _)) (by positivity)

end
end FiniteJulia
