import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

open Finset

namespace FiniteJulia

private def leftDense {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    (T : Finset α) (j : α) : Prop :=
  ∃ t < j, (Ioc t j).card < 2 * (T.filter fun l => t ≤ l ∧ l < j).card

/-- Charge the bad sites in a witnessing interval to its points of `T`.
Sites lying before the interval can only use points preceding the interval. -/
private theorem card_leftDense_le {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    (B T : Finset α) (hB : ∀ j ∈ B, leftDense T j) : B.card ≤ 2 * T.card := by
  classical
  induction B using Finset.strongInductionOn generalizing T with
  | _ B ih =>
      by_cases hne : B.Nonempty
      · let j := B.max' hne
        have hj : j ∈ B := B.max'_mem hne
        obtain ⟨t, ht, hcost⟩ := hB j hj
        let A := B.filter fun b => b ≤ t
        let U := T.filter fun l => l < t
        let V := T.filter fun l => t ≤ l ∧ l < j
        have hA : A ⊂ B := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
          intro he
          have hjA : j ∈ A := he ▸ hj
          exact ht.not_ge (mem_filter.mp hjA).2
        have hAcard : A.card ≤ 2 * U.card := by
          apply ih A hA
          intro b hb
          obtain ⟨hbB, hbt⟩ := mem_filter.mp hb
          obtain ⟨a, hab, hbad⟩ := hB b hbB
          refine ⟨a, hab, hbad.trans_le (Nat.mul_le_mul_left 2 ?_)⟩
          apply card_le_card
          intro l hl
          obtain ⟨hlT, hal, hlb⟩ := mem_filter.mp hl
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hlT, hlb.trans_le hbt⟩, hal, hlb⟩
        have hBcard : (B.filter fun b => ¬ b ≤ t).card ≤ (Ioc t j).card := by
          apply card_le_card
          intro b hb
          obtain ⟨hbB, hbt⟩ := mem_filter.mp hb
          exact mem_Ioc.mpr ⟨lt_of_not_ge hbt, B.le_max' b hbB⟩
        have hUV : Disjoint U V := by
          apply disjoint_left.mpr
          intro l hlu hlv
          exact (mem_filter.mp hlu).2.not_ge (mem_filter.mp hlv).2.1
        have hTcard : U.card + V.card ≤ T.card := by
          rw [← card_union_of_disjoint hUV]
          exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
        have hpart : A.card + (B.filter fun b => ¬ b ≤ t).card = B.card :=
          filter_card_add_filter_neg_card_eq_card (fun b : α => b ≤ t) (s := B)
        change (Ioc t j).card < 2 * V.card at hcost
        omega
      · simp [not_nonempty_iff_eq_empty.mp hne]

/-- A short finite set leaves a site in `[m, 2m]` with density at most
one half in every adjacent interval on either side. -/
theorem exists_sparse_site {m : ℕ} (hm : 0 < m) (T : Finset ℕ) (ht : 4096 * T.card ≤ m) :
    ∃ j : ℕ, m ≤ j ∧ j ≤ 2*m ∧ j ∉ T ∧
      (∀ t, t < j → 2 * (T.filter (fun l => t ≤ l ∧ l < j)).card ≤ j-t) ∧
      (∀ t, j < t → 2 * (T.filter (fun l => j < l ∧ l ≤ t)).card ≤ t-j) := by
  classical
  let W := Icc m (2*m)
  let L := W.filter (leftDense T)
  let R := W.filter (fun j => leftDense (α := ℕᵒᵈ) T (OrderDual.toDual j))
  have hL : L.card ≤ 2 * T.card :=
    card_leftDense_le L T (fun _ h => (mem_filter.mp h).2)
  have hR : R.card ≤ 2 * T.card :=
    card_leftDense_le (α := ℕᵒᵈ) R T (fun _ h => (mem_filter.mp h).2)
  have hW : W.card = m + 1 := by
    change (Icc m (2*m)).card = m + 1
    rw [Nat.card_Icc]
    omega
  let bad := T ∪ L ∪ R
  have hbad : bad.card ≤ 5 * T.card := by
    have h₁ := card_union_le T L
    have h₂ := card_union_le (T ∪ L) R
    change (T ∪ L ∪ R).card ≤ _
    omega
  have hnsub : ¬ W ⊆ bad := fun h => by
    have := card_le_card h
    omega
  obtain ⟨j, hjW, hjbad⟩ := not_subset.mp hnsub
  obtain ⟨hjm, hj2m⟩ := mem_Icc.mp hjW
  refine ⟨j, hjm, hj2m, ?_, ?_, ?_⟩
  · exact fun hjT => hjbad (mem_union_left _ (mem_union_left _ hjT))
  · intro t htj
    by_contra! hbad
    apply hjbad
    apply mem_union_left _
    apply mem_union_right _
    refine mem_filter.mpr ⟨hjW, t, htj, ?_⟩
    rwa [Nat.card_Ioc]
  · intro t hjt
    by_contra! hbad
    apply hjbad
    apply mem_union_right _
    refine mem_filter.mpr ⟨hjW, OrderDual.toDual t, hjt, ?_⟩
    rw [Ioc_toDual, card_map, Nat.card_Ico]
    simpa only [and_comm] using hbad

end FiniteJulia
