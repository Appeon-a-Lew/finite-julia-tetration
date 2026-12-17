import FiniteJulia.Sparse.NodePrefix
import FiniteJulia.Coefficients.FrozenAverage
import Mathlib.Analysis.SpecialFunctions.Exp

open Finset

namespace FiniteJulia

/-- The last exceptional cutoff controls all prefix density deficits. -/
theorem prefixCount_bound_of_defect {n m : ℕ} {s : Finset (Fin n)}
    (hdef : prefixDefect s ≤ m) (f : ℕ) (hf : f < n) :
    f ≤ 32 * prefixCount s f + m := by
  induction f with
  | zero => omega
  | succ f ih =>
      let k : Fin n := ⟨f, by omega⟩
      have hval : k.val = f := rfl
      by_cases hk : k ∈ s
      · have hnot : k ∉ s.filter (fun a => a.val < f) := by simp [hval]
        have hsub : insert k (s.filter (fun a => a.val < f)) ⊆
            s.filter (fun a => a.val < f + 1) := by
          intro a ha
          rcases mem_insert.mp ha with rfl | ha
          · exact mem_filter.mpr ⟨hk, by omega⟩
          · obtain ⟨has, ha⟩ := mem_filter.mp ha
            exact mem_filter.mpr ⟨has, by omega⟩
        have hcard := card_le_card hsub
        rw [card_insert_of_notMem hnot] at hcard
        change prefixCount s f + 1 ≤ prefixCount s (f + 1) at hcard
        have hprev := ih (by omega)
        omega
      · have hmiss : ∀ j ∈ s, j.val + 1 ≠ f + 1 := by
          intro j hj he
          have hjk : j = k := Fin.ext (by omega)
          exact hk (hjk ▸ hj)
        by_cases hr : rarePrefix s (f + 1)
        · exact ((le_prefixDefect hf hr).trans hdef).trans (Nat.le_add_left _ _)
        · have hdense : f + 1 ≤ 32 * prefixCount s (f + 1) :=
            Nat.le_of_not_gt (fun h => hr ⟨h, hmiss⟩)
          omega

/-- Iterating the one-step determinant gain consumes at most one free node
per step and increases the prefix deficit allowance by at most 32. -/
theorem thin_iteration {n m x l : ℕ} (hm : 12 ≤ m) (hl : 8192 * l ≤ m) (hx : 2*m < x)
    (hstep : ∀ s : Finset (Fin n), 0 < (frozen s).det →
      4096 * ((freeNodes s x).card + 1) ≤ m →
      (∀ f < n, f ≤ 32 * prefixCount s f + 32*m) →
      ∃ j ∈ s, j.val ≤ 2*m ∧
        Real.exp ((m : ℝ) / 8) * (frozen s).det ≤ (frozen (s.erase j)).det)
    (s : Finset (Fin n)) (hthin : 8192 * ((freeNodes s x).card + 1) ≤ m)
    (hdef : prefixDefect s ≤ m) :
    ∃ t : Finset (Fin n), t ⊆ s ∧ (∀ j ∈ s, j ∉ t → j.val ≤ 2*m) ∧
      Real.exp ((l : ℝ) * m / 8) * (frozen s).det ≤ (frozen t).det := by
  by_cases hpos : 0 < (frozen s).det
  · have hiter (k : ℕ) (hk : k ≤ l) :
        ∃ t : Finset (Fin n), t ⊆ s ∧ (∀ j ∈ s, j ∉ t → j.val ≤ 2*m) ∧
          (freeNodes t x).card ≤ (freeNodes s x).card + k ∧
          (∀ f < n, f ≤ 32 * prefixCount t f + m + 32*k) ∧
          Real.exp ((k : ℝ) * m / 8) * (frozen s).det ≤ (frozen t).det := by
      induction k with
      | zero =>
          refine ⟨s, Subset.rfl, fun j hj hn => (hn hj).elim, by simp, ?_, by simp⟩
          intro f hf
          simpa using prefixCount_bound_of_defect hdef f hf
      | succ k ih =>
          obtain ⟨t, hts, hremoved, hnfree, hdensity, hgain⟩ := ih (by omega)
          have htpos : 0 < (frozen t).det :=
            (mul_pos (Real.exp_pos _) hpos).trans_le hgain
          have htthin : 4096 * ((freeNodes t x).card + 1) ≤ m := by omega
          have hmargin : m + 32*k < 32*m := by
            have hmpos : 0 < m := (by decide : 0 < 12).trans_le hm
            omega
          have htdense (f : ℕ) (hf : f < n) : f ≤ 32 * prefixCount t f + 32*m := by
            have := hdensity f hf
            omega
          obtain ⟨j, hjt, hj, hstepgain⟩ := hstep t htpos htthin htdense
          refine ⟨t.erase j, (erase_subset _ _).trans hts, ?_, ?_, ?_, ?_⟩
          · intro a ha hna
            by_cases hat : a ∈ t
            · have he : a = j := by
                by_contra hne
                exact hna (mem_erase.mpr ⟨hne, hat⟩)
              simpa [he] using hj
            · exact hremoved a ha hat
          · rw [freeNodes_erase (hj.trans_lt hx)]
            have hc := card_insert_le j.val (freeNodes t x)
            omega
          · intro f hf
            have hc := prefixCount_le_erase_add t j f
            have hb := hdensity f hf
            omega
          · calc
              _ = Real.exp ((m : ℝ) / 8) *
                  (Real.exp ((k : ℝ) * m / 8) * (frozen s).det) := by
                rw [Nat.cast_succ, show ((k : ℝ) + 1) * m / 8 =
                  (m : ℝ) / 8 + (k : ℝ) * m / 8 by ring, Real.exp_add, mul_assoc]
              _ ≤ Real.exp ((m : ℝ) / 8) * (frozen t).det :=
                mul_le_mul_of_nonneg_left hgain (Real.exp_pos _).le
              _ ≤ _ := hstepgain
    obtain ⟨t, ht, hremoved, _, _, hgain⟩ := hiter l le_rfl
    exact ⟨t, ht, hremoved, hgain⟩
  · have hz : (frozen s).det = 0 := le_antisymm (le_of_not_gt hpos) (frozen_det_nonneg s)
    exact ⟨s, Subset.rfl, fun j hj hn => (hn hj).elim, by simp [hz]⟩

end FiniteJulia
