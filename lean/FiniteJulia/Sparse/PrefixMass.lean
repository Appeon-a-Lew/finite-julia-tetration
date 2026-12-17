import FiniteJulia.Germs.FreeMoments
import FiniteJulia.Sparse.CardinalMass

/-! Transfer of Cramer coefficients restricted to columns of low rank among
the free nodes. Inserting a shift can only decrease that rank. -/

open Finset Polynomial
namespace FiniteJulia
noncomputable section

variable {n : ℕ}

def prefixEval (j : Fin n) (m x : ℕ) : ℝ :=
  (∑ s ∈ (univ.erase j).powerset, if (freeNodes s j.val).card ≤ m+1 then
    |(cardinalNumerator s j).eval (x:ℝ)| else 0) / (realMatrix n).det

def prefixCoeff (j : Fin n) (m e : ℕ) : ℝ :=
  (∑ s ∈ (univ.erase j).powerset, if (freeNodes s j.val).card ≤ m+1 then
    |(cardinalNumerator s j).coeff e| else 0) / (realMatrix n).det

theorem prefixEval_nonneg (j : Fin n) (m x : ℕ) : 0 ≤ prefixEval j m x :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> positivity) (realMatrix_det_pos _).le

theorem prefixEval_le (j : Fin n) (m x : ℕ) : prefixEval j m x ≤ cardinalMass j x :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => by split <;> simp) (realMatrix_det_pos _).le

theorem prefixCoeff_le (j : Fin n) (m e : ℕ) : prefixCoeff j m e ≤ coeffMass j e :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => by split <;> simp) (realMatrix_det_pos _).le

private theorem prefixCoeff_transfer (j k : Fin n) (m : ℕ)
    (hne : j ≠ k) (hk : k.val+1 < n) :
    ((k.val+1).factorial:ℝ) * prefixCoeff j m (k.val+1) ≤ prefixEval j m k.val := by
  let S := (univ.erase j).powerset
  let T := ((univ.erase j).erase k).powerset
  let f (s : Finset (Fin n)) := if (freeNodes s j.val).card ≤ m+1 then
    |(cardinalNumerator s j).coeff (k.val+1)| else 0
  let g (s : Finset (Fin n)) := if (freeNodes s j.val).card ≤ m+1 then
    |(cardinalNumerator s j).eval (k.val:ℝ)| else 0
  have hsub : T ⊆ S := powerset_mono.mpr (erase_subset _ _)
  have hks (s : Finset (Fin n)) (hs : s ∈ T) : k ∉ s :=
    fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl
  have heq : ∑ s ∈ T, f s = ∑ s ∈ S, f s := by
    apply sum_subset hsub
    intro s hs h
    have hj : j ∉ s := fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl
    have hks' : k ∈ s := by
      by_contra hk'
      exact h (mem_powerset.mpr fun l hl => mem_erase.mpr
        ⟨fun he => hk' (he ▸ hl), mem_powerset.mp hs hl⟩)
    simp [f, omitted_coefficient hj hks' hk]
  have hinj : Set.InjOn (insert k : Finset (Fin n) → Finset (Fin n)) ↑T := by
    intro s hs t ht he
    simpa only [erase_insert (hks s hs),erase_insert (hks t ht)] using
      congrArg (fun A : Finset (Fin n) => A.erase k) he
  have hi : T.image (insert k) ⊆ S := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (insert_subset (mem_erase.mpr ⟨hne.symm,mem_univ _⟩)
      (mem_powerset.mp (hsub ht)))
  change _ * ((∑ s ∈ S, f s) / _) ≤ (∑ s ∈ S, g s) / _
  rw [← heq,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (realMatrix_det_pos _).le
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi (f := g)
    (fun s _ _ => by unfold g; split <;> positivity))
  rw [sum_image hinj]
  apply sum_le_sum
  intro s hs
  have hcount : (freeNodes (insert k s) j.val).card ≤ (freeNodes s j.val).card := by
    apply card_le_card
    apply filter_subset_filter
    intro l hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hi).2 (mem_insert_of_mem h)⟩)
  unfold f g
  by_cases h : (freeNodes s j.val).card ≤ m+1
  · rw [if_pos h, if_pos (hcount.trans h),← cardinalNumerator_transfer j k hne (hks s hs) hk,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((k.val+1).factorial:ℝ))]
  · rw [if_neg h,mul_zero]
    split <;> positivity

theorem prefixCoeff_bound (j : Fin n) (m : ℕ) {k : ℕ} (hk : k < n) :
    prefixCoeff j m (k+1) ≤
      ((if k = j.val then 1 else 0) + prefixEval j m k) / ((k+1).factorial:ℝ) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  by_cases ht : k+1 < n
  · let i : Fin n := ⟨k,hk⟩
    have hi : i.val = k := rfl
    rw [← hi]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl]
      exact (mul_le_mul_of_nonneg_left (prefixCoeff_le i m _) (by positivity)).trans
        ((coeffMass_diagonal i ht).trans (le_add_of_nonneg_right (prefixEval_nonneg _ _ _)))
    · rw [if_neg (fun h' => h (Fin.ext h'.symm)), zero_add]
      exact prefixCoeff_transfer j i m h ht
  · have hz (s : Finset (Fin n)) : (cardinalNumerator s j).coeff (k+1) = 0 :=
      notMem_support_iff.mp (fun h => ht (cardinalNumerator_support_lt h))
    simp only [prefixCoeff, hz,abs_zero,ite_self,sum_const_zero,zero_div,mul_zero]
    exact add_nonneg (by split <;> norm_num) (prefixEval_nonneg _ _ _)

end
end FiniteJulia
