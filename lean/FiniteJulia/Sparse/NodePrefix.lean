import FiniteJulia.Sparse.CardinalRank

/-! Counting the unshifted nodes in a prefix of a frozen matrix. -/
open Finset
namespace FiniteJulia

variable {n : ℕ}

def freeNodes (s : Finset (Fin n)) (x : ℕ) : Finset ℕ :=
  ((univ \ s).image Fin.val).filter (· < x)

@[simp] theorem mem_freeNodes {s : Finset (Fin n)} {x : ℕ} {j : Fin n} :
    j.val ∈ freeNodes s x ↔ j ∉ s ∧ j.val < x := by
  simp [freeNodes,Fin.val_inj]

theorem freeNodes_erase {s : Finset (Fin n)} {x : ℕ} {j : Fin n} (h : j.val < x) :
    freeNodes (s.erase j) x = insert j.val (freeNodes s x) := by
  ext k
  by_cases hk : k < n
  · let l : Fin n := ⟨k,hk⟩
    change l.val ∈ freeNodes (s.erase j) x ↔ l.val ∈ insert j.val (freeNodes s x)
    by_cases he : l = j
    · simp [he,h]
    · simp [Fin.val_inj, he]
  · have hnone (t : Finset (Fin n)) : k ∉ freeNodes t x := by
      intro ha
      obtain ⟨l,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
      exact hk l.isLt
    simp [hnone, show k ≠ j.val from fun he => hk (he.symm ▸ j.isLt)]

theorem prefixCount_le_erase_add (s : Finset (Fin n)) (j : Fin n) (f : ℕ) :
    prefixCount s f ≤ prefixCount (s.erase j) f + 1 := by
  unfold prefixCount
  apply le_trans _ (card_insert_le j _)
  apply card_le_card
  intro k hk
  obtain ⟨hks,hk⟩ := mem_filter.mp hk
  by_cases he : k=j
  · exact mem_insert.mpr (Or.inl he)
  · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨he,hks⟩,hk⟩)

end FiniteJulia
