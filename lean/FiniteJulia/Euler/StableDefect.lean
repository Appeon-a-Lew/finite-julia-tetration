import FiniteJulia.Coefficients.PrefixProduct

/-! One auxiliary shift suffices to give a cutoff controlled both before
and after a coefficient transfer. -/

open Finset
namespace FiniteJulia
noncomputable section
variable {n : ℕ}

private def oneShift (s : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  insert s (univ.image (fun k => insert k s))

private theorem oneShift_nonempty (s : Finset (Fin n)) : (oneShift s).Nonempty :=
  ⟨s,mem_insert_self _ _⟩

def stableDefect (s : Finset (Fin n)) : ℕ :=
  ((oneShift s).image prefixDefect).min' ((oneShift_nonempty s).image _)

theorem stableDefect_le (s : Finset (Fin n)) : stableDefect s ≤ prefixDefect s :=
  min'_le _ _ (mem_image_of_mem _ (mem_insert_self _ _))

theorem stableDefect_le_insert (s : Finset (Fin n)) (k : Fin n) :
    stableDefect s ≤ prefixDefect (insert k s) :=
  min'_le _ _ (mem_image_of_mem _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ k))))

theorem stableDefect_witness (s : Finset (Fin n)) :
    ∃ t : Finset (Fin n), s ⊆ t ∧ t.card ≤ s.card + 1 ∧ prefixDefect t = stableDefect s := by
  have h : stableDefect s ∈ (oneShift s).image prefixDefect := min'_mem _ _
  obtain ⟨t,ht,hf⟩ := mem_image.mp h
  rcases mem_insert.mp ht with rfl|hi
  · exact ⟨_,Subset.rfl,Nat.le_succ _,hf⟩
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  exact ⟨_,subset_insert _ _,card_insert_le _ _,hf⟩

end
end FiniteJulia
