import FiniteJulia.Euler.StableDefect
import FiniteJulia.Germs.FreeMoments
import FiniteJulia.Euler.EulerJets

open Finset
open scoped Classical

namespace FiniteJulia

private theorem free_prefix_rank {n k : ℕ} {t : Finset (Fin n)} {L : List ℕ}
    (hnd : L.Nodup) (hL : ∀ a ∈ L, 0 < a ∧ a ≤ k ∧ ∀ i ∈ t, i.val + 1 ≠ a) :
    L.length + prefixCount t k ≤ k := by
  let U := (t.filter (fun i => i.val < k)).image (fun i => i.val + 1)
  have hU : U ⊆ Icc 1 k := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (Finset.mem_filter.mp hi).2⟩
  have hUcard : U.card = prefixCount t k := by
    unfold U prefixCount
    exact Finset.card_image_of_injective _ (fun i j h => Fin.ext (Nat.succ.inj h))
  have hsub : L.toFinset ⊆ Icc 1 k \ U := by
    intro a ha
    obtain ⟨ha₀, hak, hfree⟩ := hL a (List.mem_toFinset.mp ha)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨ha₀, hak⟩, ?_⟩
    intro h
    obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp h
    exact hfree i (Finset.mem_filter.mp hi).1 hia
  have hlen := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at hlen
  have hcard := Finset.card_sdiff_add_card_eq_card hU
  rw [hUcard, Nat.card_Icc, Nat.add_sub_cancel] at hcard
  omega

private theorem spaced_of_descending {n : ℕ} (t : Finset (Fin n)) {L : List ℕ}
    (hnd : L.Nodup) (hsorted : L.Pairwise (· ≥ ·))
    (hL : ∀ k ∈ L, prefixDefect t < k ∧ k < n ∧ ∀ i ∈ t, i.val + 1 ≠ k) :
    EulerSpaced (32 / 33) L := by
  induction L with
  | nil => trivial
  | cons k L ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsorted
    have htail' (a : ℕ) (ha : a ∈ L) := hL a (List.mem_cons_of_mem k ha)
    have hk := hL k (by simp)
    have hcut : k ≤ 32 * prefixCount t k := by
      by_contra! h
      exact (not_le_of_gt hk.1) (le_prefixDefect hk.2.1 ⟨h, hk.2.2⟩)
    have hlen : (k :: L).length + prefixCount t k ≤ k := by
      apply free_prefix_rank hnd
      intro a ha
      have h := hL a ha
      have ha₀ : 0 < a := (Nat.zero_le _).trans_lt h.1
      have hak : a ≤ k := (List.mem_cons.mp ha).elim (fun h => h.le) (fun h => hhead a h)
      exact ⟨ha₀, hak, h.2.2⟩
    have hnat : 33 * (L.length + 1) ≤ 32 * k := by
      simp only [List.length_cons] at hlen
      omega
    constructor
    · have hreal : (33 : ℝ) * ((L.length : ℝ) + 1) ≤ 32 * (k : ℝ) := by exact_mod_cast hnat
      linarith
    · exact ih (List.nodup_cons.mp hnd).2 htail htail'

private theorem freeNodes_card_full (s : Finset (Fin n)) :
    (freeNodes s n).card = n - s.card := by
  have hfull : freeNodes s n = (univ \ s).image Fin.val := by
    unfold freeNodes
    apply Finset.filter_true_of_mem
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact i.isLt
  rw [hfull, Finset.card_image_of_injective _ Fin.val_injective,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-- Above a transfer-stable defect, the free exponents admit the descending
rank bound needed for iterated Euler differentiation. -/
theorem spaced_exponents (s : Finset (Fin n)) (e : ℕ) :
    ∃ E : List ℕ, E.Nodup ∧ EulerSpaced (32 / 33) E ∧
      (∀ k ∈ E, 0 < k ∧ k < n ∧ (∀ j ∈ s, j.val + 1 ≠ k) ∧ k ≠ e) ∧
      (freeNodes s n).card ≤ E.length + (stableDefect s + 3) := by
  obtain ⟨t, hst, htcard, hd⟩ := stableDefect_witness s
  let d := stableDefect s
  let T := t.image (fun j => j.val + 1)
  let F := range n \ T
  let S := (F \ range (d + 1)).erase e
  let E := S.sort (· ≥ ·)
  have hmem (k : ℕ) (hk : k ∈ E) :
      d < k ∧ k < n ∧ (∀ j ∈ t, j.val + 1 ≠ k) ∧ k ≠ e := by
    have hkS' : k ∈ S := by simpa [E] using hk
    obtain ⟨hke, hkS⟩ := Finset.mem_erase.mp hkS'
    obtain ⟨hkF, hkD⟩ := Finset.mem_sdiff.mp hkS
    obtain ⟨hkn, hkT⟩ := Finset.mem_sdiff.mp hkF
    have hkd : d < k := Nat.lt_of_not_ge (fun h => hkD (mem_range.mpr (Nat.lt_succ_of_le h)))
    exact ⟨hkd, Finset.mem_range.mp hkn,
      fun j hj h => hkT (Finset.mem_image.mpr ⟨j, hj, h⟩), hke⟩
  have hE : E.Nodup := Finset.sort_nodup _ _
  refine ⟨E, hE, ?_, ?_, ?_⟩
  · apply spaced_of_descending t hE (Finset.sort_sorted _ _)
    intro k hk
    obtain ⟨hkd, hkn, hkfree, _⟩ := hmem k hk
    exact ⟨by rw [hd]; exact hkd, hkn, hkfree⟩
  · intro k hk
    obtain ⟨hkd, hkn, hkfree, hke⟩ := hmem k hk
    exact ⟨(Nat.zero_le _).trans_lt hkd, hkn, fun j hj => hkfree j (hst hj), hke⟩
  · have hF : n ≤ F.card + t.card := by
      have hT : T.card ≤ t.card := Finset.card_image_le
      have h := Finset.card_le_card_sdiff_add_card (s := range n) (t := T)
      rw [Finset.card_range] at h
      exact h.trans (Nat.add_le_add_left hT _)
    have hS₁ : F.card ≤ (F \ range (d + 1)).card + (d + 1) := by
      simpa only [Finset.card_range] using
        (Finset.card_le_card_sdiff_add_card (s := F) (t := range (d + 1)))
    have hS₂ : (F \ range (d + 1)).card - 1 ≤ S.card := Finset.pred_card_le_card_erase
    have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
    rw [freeNodes_card_full, show E.length = S.card by simp [E]]
    change n - s.card ≤ S.card + (d + 3)
    omega

end FiniteJulia
