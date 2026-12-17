import FiniteJulia.Sparse.NodePrefix
import Mathlib.Data.Nat.Dist

/-! The local free-node conditions give the required rank gaps at a pivot. -/

open Finset Polynomial

namespace FiniteJulia

noncomputable section

private theorem card_filter_lt_add_between (E : Finset ℕ) {a b : ℕ} (hab : a ≤ b) :
    (E.filter (· < a)).card + (E.filter (fun l => a ≤ l ∧ l < b)).card =
      (E.filter (· < b)).card := by
  have hd : Disjoint (E.filter (· < a)) (E.filter (fun l => a ≤ l ∧ l < b)) := by
    apply disjoint_left.mpr
    intro l h₁ h₂
    exact (not_lt_of_ge (mem_filter.mp h₂).2.1) (mem_filter.mp h₁).2
  rw [← card_union_of_disjoint hd]
  congr 1
  ext l
  by_cases hl : l ∈ E
  · simp [hl]
    omega
  · simp [hl]

private theorem support_node_mem_freeNodes {n x : ℕ} {s : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ s) {e : ℕ} (he : e ∈ (cardinalNumerator s j).support)
    (hepos : 0 < e) (hex : e - 1 < x) :
    e - 1 ∈ freeNodes s x := by
  have hen := cardinalNumerator_support_lt he
  let k : Fin n := ⟨e - 1, by omega⟩
  have hkval : k.val + 1 = e := by dsimp [k]; omega
  have hks : k ∉ s := fun hk => (cardinalNumerator_rank_count hj he).2 k hk hkval
  exact mem_freeNodes.mpr ⟨hks, hex⟩

/-- The support rank around the pivot obeys the power-grid gap condition when
the free nodes are sparse locally and the prefix defect is controlled globally. -/
theorem cardinalNumerator_pivot_rank {n m x : ℕ} {s : Finset (Fin n)} {j : Fin n}
    (hm : 4 ≤ m) (hx : 8192 * m ≤ x) (hj : j ∉ s)
    (hj1 : m ≤ j.val) (hj2 : j.val ≤ 2 * m)
    (hcount : 4096 * (freeNodes s x).card ≤ m)
    (hdef : ∀ f < n, f ≤ 32 * prefixCount s f + 33 * m)
    (hleft : ∀ t, t < j.val →
      2 * ((freeNodes s x).filter (fun l => t ≤ l ∧ l < j.val)).card ≤ j.val - t)
    (hright : ∀ t, j.val < t →
      2 * ((freeNodes s x).filter (fun l => j.val < l ∧ l ≤ t)).card ≤ t - j.val)
    (f : ℕ) (hf : f ∈ (cardinalNumerator s j).support) :
    33 * Nat.dist ((cardinalNumerator s j).support.filter (· < j.val + 1)).card
      ((cardinalNumerator s j).support.filter (· < f)).card ≤ 32 * Nat.dist (j.val + 1) f := by
  let E := (cardinalNumerator s j).support
  let R (a : ℕ) := (E.filter (· < a)).card
  let p := j.val + 1
  change 33 * Nat.dist (R p) (R f) ≤ 32 * Nat.dist p f
  have hpx : p < x := by dsimp [p]; omega
  have hR (a b : ℕ) (hab : a ≤ b) : R a ≤ R b :=
    card_le_card (fun _ hl => mem_filter.mpr ⟨(mem_filter.mp hl).1, (mem_filter.mp hl).2.trans_le hab⟩)
  by_cases hfar : x ≤ f
  · have hpf : p ≤ f := hpx.le.trans hfar
    have hc := (cardinalNumerator_rank_count hj hf).1
    have hd := hdef f (cardinalNumerator_support_lt hf)
    change R f + prefixCount s f ≤ f at hc
    rw [Nat.dist_eq_sub_of_le (hR _ _ hpf), Nat.dist_eq_sub_of_le hpf]
    dsimp [p]
    omega
  have hfx : f < x := not_le.mp hfar
  by_cases hf0 : f = 0
  · subst f
    have hz : R 0 = 0 := by simp [R]
    have hb : (E.filter (fun l => 0 < l ∧ l < p)).card ≤ (freeNodes s x).card := by
      apply card_le_card_of_injOn (fun l => l - 1)
      · intro l hl
        obtain ⟨hEl, h0l, hlp⟩ := mem_filter.mp hl
        exact support_node_mem_freeNodes hj hEl h0l (by omega)
      · intro a ha b hb hab
        have ha' := (mem_filter.mp ha).2.1
        have hb' := (mem_filter.mp hb).2.1
        dsimp at hab
        omega
    have hR0 := card_filter_lt_add_between E (a := 1) (b := p) (by dsimp [p]; omega)
    have hfirst : R 1 ≤ 1 := by
      have hsub : E.filter (· < 1) ⊆ range 1 := fun k hk =>
        mem_range.mpr (mem_filter.mp hk).2
      simpa [R] using card_le_card hsub
    have hR0' : R 1 + (E.filter (fun l => 0 < l ∧ l < p)).card = R p := by
      simpa only [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hR0
    rw [hz, Nat.dist_zero_right, Nat.dist_zero_right]
    have hp : m + 1 ≤ p := by dsimp [p]; omega
    omega
  by_cases hfp : f = p
  · simp [hfp]
  rcases lt_or_gt_of_ne hfp with hlf | hrf
  · have hfl : f - 1 < j.val := by dsimp [p] at hlf; omega
    have hL := hleft (f - 1) hfl
    have hb : (E.filter (fun l => f ≤ l ∧ l < p)).card ≤
        ((freeNodes s x).filter (fun l => f - 1 ≤ l ∧ l < j.val)).card := by
      apply card_le_card_of_injOn (fun l => l - 1)
      · intro l hl
        obtain ⟨hEl, hfl', hlp⟩ := mem_filter.mp hl
        have hp' := hlp
        dsimp [p] at hp'
        exact mem_filter.mpr ⟨support_node_mem_freeNodes hj hEl (by omega) (by omega), by
          change f - 1 ≤ l - 1 ∧ l - 1 < j.val
          omega⟩
      · intro a ha b hb hab
        have ha' := (mem_filter.mp ha).2.1
        have hb' := (mem_filter.mp hb).2.1
        dsimp at hab
        omega
    have heq := card_filter_lt_add_between E (a := f) (b := p) hlf.le
    change R f + (E.filter (fun l => f ≤ l ∧ l < p)).card = R p at heq
    rw [Nat.dist_eq_sub_of_le_right (hR _ _ hlf.le), Nat.dist_eq_sub_of_le_right hlf.le]
    dsimp [p] at *
    omega
  · have hfr : j.val < f - 1 := by dsimp [p] at hrf; omega
    have hU := hright (f - 1) hfr
    have hb : (E.filter (fun l => p ≤ l ∧ l < f)).card ≤
        ((freeNodes s x).filter (fun l => j.val < l ∧ l ≤ f - 1)).card := by
      apply card_le_card_of_injOn (fun l => (if l = p then f else l) - 1)
      · intro l hl
        obtain ⟨hEl, hpl, hlf⟩ := mem_filter.mp hl
        let g := if l = p then f else l
        have hg : g ∈ E ∧ p < g ∧ g ≤ f := by
          by_cases h : l = p
          · exact ⟨by simpa [g, h, E] using hf, by simpa [g, h] using hrf, by simp [g, h]⟩
          · exact ⟨by simpa [g, h] using hEl, by simp [g, h]; omega, by simp [g, h]; omega⟩
        have hp' := hg.2.1
        dsimp [p] at hp'
        exact mem_filter.mpr ⟨support_node_mem_freeNodes hj hg.1 (by omega) (by omega), by
          change j.val < g - 1 ∧ g - 1 ≤ f - 1
          omega⟩
      · intro a ha b hb hab
        have ha' := (mem_filter.mp ha).2
        have hb' := (mem_filter.mp hb).2
        dsimp at hab
        by_cases hap : a = p <;> by_cases hbp : b = p <;>
          simp only [hap, hbp, if_true, if_false] at hab <;> omega
    have heq := card_filter_lt_add_between E (a := p) (b := f) hrf.le
    change R p + (E.filter (fun l => p ≤ l ∧ l < f)).card = R f at heq
    rw [Nat.dist_eq_sub_of_le (hR _ _ hrf.le), Nat.dist_eq_sub_of_le hrf.le]
    dsimp [p] at *
    omega

end

end FiniteJulia
