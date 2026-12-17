import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators Classical

namespace FiniteJulia

/-- The number of selected shifts strictly before the cutoff. -/
def prefixCount {n : ℕ} (s : Finset (Fin n)) (m : ℕ) : ℕ :=
  (s.filter fun k => k.val < m).card

/-- A sparse prefix whose final index is absent. -/
def rarePrefix {n : ℕ} (s : Finset (Fin n)) (m : ℕ) : Prop :=
  32 * prefixCount s m < m ∧ ∀ k ∈ s, k.val + 1 ≠ m

/-- The tilt applied to each selected shift from index two onward. -/
noncomputable def shiftFactor (k : ℕ) : ℝ :=
  if k < 2 then 1 else ((k : ℝ) - 1) / (k + 1)

private def largePrefix {n : ℕ} (s : Finset (Fin n)) (m : ℕ) : Finset (Fin n) :=
  s.filter fun k => 2 ≤ k.val ∧ k.val < m

private theorem prefixCount_le_largePrefix {n : ℕ} (s : Finset (Fin n)) (m : ℕ) :
    prefixCount s m ≤ (largePrefix s m).card + 2 := by
  let p := s.filter fun k => k.val < m
  have hlarge : p.filter (fun k => 2 ≤ k.val) = largePrefix s m := by
    ext k
    simp [p, largePrefix, and_left_comm, and_comm, and_assoc]
  have hsmall : (p.filter (fun k => ¬ 2 ≤ k.val)).card ≤ 2 := by
    change _ ≤ (range 2).card
    apply card_le_card_of_injOn Fin.val
    · intro k hk
      exact mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hk).2)
    · intro i _ j _ h
      exact Fin.ext h
  have hpart := filter_card_add_filter_neg_card_eq_card (fun k : Fin n => 2 ≤ k.val) (s := p)
  rw [hlarge] at hpart
  change p.card ≤ _
  omega

private theorem largePrefix_succ {n : ℕ} (s : Finset (Fin n)) (k : Fin n) :
    largePrefix s (k.val + 1) =
      if k ∈ s ∧ 2 ≤ k.val then insert k (largePrefix s k.val) else largePrefix s k.val := by
  by_cases hk : k ∈ s ∧ 2 ≤ k.val
  · rw [if_pos hk]
    ext i
    by_cases hi : i = k
    · subst i
      simp [largePrefix, hk.1, hk.2]
    · have hval : i.val ≠ k.val := fun h => hi (Fin.ext h)
      have hlt : i.val < k.val + 1 ↔ i.val < k.val := by omega
      simp [largePrefix, hi, hlt]
  · rw [if_neg hk]
    ext i
    by_cases hi : i = k
    · subst i
      simp [largePrefix, hk]
    · have hval : i.val ≠ k.val := fun h => hi (Fin.ext h)
      have hlt : i.val < k.val + 1 ↔ i.val < k.val := by omega
      simp [largePrefix, hlt]

theorem shiftFactor_nonneg (k : ℕ) : 0 ≤ shiftFactor k := by
  by_cases hk : k < 2
  · simp [shiftFactor, hk]
  · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_gt hk
    rw [shiftFactor, if_neg hk]
    exact div_nonneg (by linarith) (by positivity)

private theorem shift_step {k : ℕ} {x : ℝ} (hk : 2 ≤ k) (hx : (k : ℝ) ≤ x) :
    (x + 32) * shiftFactor k ^ 32 ≤ x := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < (k : ℝ) - 1 := by linarith
  have hx' : 0 ≤ x := by linarith
  let u : ℝ := 2 / ((k : ℝ) - 1)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hbern : 1 + 32 * u ≤ (1 + u) ^ 32 := by
    simpa using one_add_mul_le_pow (show (-2 : ℝ) ≤ u by linarith) 32
  have hcost : x + 32 ≤ x * (1 + u) ^ 32 := by
    calc
      _ ≤ x * (1 + 32 * u) := by
        have hmul : x * (32 * u) = (64 * x) / ((k : ℝ) - 1) := by
          dsimp [u]
          ring
        have hle : 32 ≤ (64 * x) / ((k : ℝ) - 1) :=
          (le_div_iff₀ hd).mpr (by linarith)
        rw [mul_add, mul_one, hmul]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hbern hx'
  have hinv : (1 + u) * shiftFactor k = 1 := by
    rw [shiftFactor, if_neg (by omega)]
    have hkp : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp [u]
    field_simp [hd.ne', hkp]
    ring
  calc
    _ ≤ (x * (1 + u) ^ 32) * shiftFactor k ^ 32 :=
      mul_le_mul_of_nonneg_right hcost (pow_nonneg (shiftFactor_nonneg k) _)
    _ = x := by rw [mul_assoc, ← mul_pow, hinv, one_pow, mul_one]

/-- The last cutoff before n at which the shift density is too low. -/
noncomputable def prefixDefect {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  ((range n).filter (rarePrefix s)).sup id

theorem le_prefixDefect {n m : ℕ} {s : Finset (Fin n)}
    (hm : m < n) (hs : rarePrefix s m) : m ≤ prefixDefect s :=
  le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr hm, hs⟩)

theorem prefixDefect_cases {n : ℕ} (s : Finset (Fin n)) :
    prefixDefect s = 0 ∨ (prefixDefect s < n ∧ rarePrefix s (prefixDefect s)) := by
  by_cases h : ((range n).filter (rarePrefix s)).Nonempty
  · obtain ⟨k, hk, he⟩ := exists_mem_eq_sup _ h id
    right
    unfold prefixDefect
    rw [he]
    exact ⟨mem_range.mp (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩
  · left
    simp [prefixDefect, not_nonempty_iff_eq_empty.mp h]

/-- Only the last exceptional cutoff is needed to control the shift product. -/
theorem prefix_prod_pow_le_defect {n : ℕ} (s : Finset (Fin n)) :
    ((n : ℝ) + 1) * (∏ k ∈ s, shiftFactor k.val)^32 ≤
      66 + (prefixDefect s : ℝ) := by
  let B : ℕ := 64 + prefixDefect s
  let A : ℝ := (B : ℝ) + 2
  -- The allowance 64 accounts for the two unweighted indices.
  have hcount (m : ℕ) (hm : m < n) : m ≤ B + 32 * (largePrefix s m).card := by
    induction m with
    | zero => omega
    | succ m ih =>
        let k : Fin n := ⟨m, by omega⟩
        have hval : k.val = m := rfl
        by_cases hs : k ∈ s
        · by_cases hk : 2 ≤ m
          · have hnmem : k ∉ largePrefix s m := by simp [largePrefix, hval]
            have he := largePrefix_succ s k
            rw [if_pos ⟨hs, hk⟩, hval] at he
            rw [he, card_insert_of_notMem hnmem]
            have hi := ih (by omega)
            omega
          · dsimp [B]
            omega
        · have hmiss : ∀ j ∈ s, j.val + 1 ≠ m + 1 := by
            intro j hj he
            have hjk : j = k := Fin.ext (by omega)
            exact hs (hjk ▸ hj)
          by_cases hr : rarePrefix s (m + 1)
          · have ht := le_prefixDefect hm hr
            dsimp [B]
            omega
          · have hp : m + 1 ≤ 32 * prefixCount s (m + 1) :=
              Nat.le_of_not_gt (fun h => hr ⟨h, hmiss⟩)
            have hc := prefixCount_le_largePrefix s (m + 1)
            dsimp [B]
            omega
  -- The terminal cutoff is outside the rare-prefix sum.
  have hncount : n ≤ B + 1 + 32 * (largePrefix s n).card := by
    by_cases hn : n = 0
    · omega
    · have hprev := hcount (n - 1) (by omega)
      have hsub : largePrefix s (n - 1) ⊆ largePrefix s n := by
        intro k hk
        simp only [largePrefix, mem_filter] at hk ⊢
        exact ⟨hk.1, hk.2.1, hk.2.2.trans_le (Nat.sub_le _ _)⟩
      have hc := card_le_card hsub
      omega
  have hpressure (m : ℕ) (hm : m ≤ n) :
      (A + 32 * ((largePrefix s m).card : ℝ)) *
        (∏ k ∈ largePrefix s m, shiftFactor k.val)^32 ≤ A := by
    induction m with
    | zero => simp [largePrefix]
    | succ m ih =>
        let k : Fin n := ⟨m, by omega⟩
        have hval : k.val = m := rfl
        have hi := ih (by omega)
        have he := largePrefix_succ s k
        by_cases hk : k ∈ s ∧ 2 ≤ k.val
        · rw [if_pos hk, hval] at he
          have hnmem : k ∉ largePrefix s m := by simp [largePrefix, hval]
          rw [he, card_insert_of_notMem hnmem, prod_insert hnmem, mul_pow, Nat.cast_add,
            Nat.cast_one]
          let x : ℝ := A + 32 * ((largePrefix s m).card : ℝ)
          have hc := hcount m (by omega)
          have hc' : (m : ℝ) ≤ (B : ℝ) + 32 * ((largePrefix s m).card : ℝ) := by
            exact_mod_cast hc
          have hx : (k.val : ℝ) ≤ x := by
            dsimp [x, A, hval]
            linarith
          have hl := shift_step hk.2 hx
          have hP : 0 ≤ (∏ l ∈ largePrefix s m, shiftFactor l.val)^32 :=
            pow_nonneg (prod_nonneg fun l _ => shiftFactor_nonneg l.val) _
          calc
            _ = ((x + 32) * shiftFactor k.val^32) *
                (∏ l ∈ largePrefix s m, shiftFactor l.val)^32 := by dsimp [x]; ring
            _ ≤ x * (∏ l ∈ largePrefix s m, shiftFactor l.val)^32 :=
              mul_le_mul_of_nonneg_right hl hP
            _ ≤ A := hi
        · rw [if_neg hk, hval] at he
          rwa [he]
  have hprod : (∏ k ∈ largePrefix s n, shiftFactor k.val) = ∏ k ∈ s, shiftFactor k.val := by
    have hlarge : largePrefix s n = s.filter fun k => 2 ≤ k.val := by
      ext k
      simp [largePrefix]
    have hsmall : ∏ k ∈ s.filter (fun k => ¬ 2 ≤ k.val), shiftFactor k.val = 1 := by
      apply prod_eq_one
      intro k hk
      simp [shiftFactor, Nat.lt_of_not_ge (mem_filter.mp hk).2]
    rw [hlarge, ← prod_filter_mul_prod_filter_not s (fun k => 2 ≤ k.val)
      (fun k => shiftFactor k.val), hsmall, mul_one]
  have hcoeff : (n : ℝ) + 1 ≤ A + 32 * ((largePrefix s n).card : ℝ) := by
    have hc : (n : ℝ) ≤ (B : ℝ) + 1 + 32 * ((largePrefix s n).card : ℝ) := by
      exact_mod_cast hncount
    dsimp [A]
    linarith
  have hA : A = 66 + (prefixDefect s : ℝ) := by
    simp only [A, B, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [← hA, ← hprod]
  exact (mul_le_mul_of_nonneg_right hcoeff
    (pow_nonneg (prod_nonneg fun k _ => shiftFactor_nonneg k.val) _)).trans (hpressure n le_rfl)

theorem prefix_prod_pow_le {n : ℕ} (s : Finset (Fin n)) :
    ((n : ℝ) + 1) * (∏ k ∈ s, shiftFactor k.val)^32 ≤
      66 + ∑ m ∈ range n, if rarePrefix s m then (m : ℝ) else 0 := by
  refine (prefix_prod_pow_le_defect s).trans (add_le_add le_rfl ?_)
  have hn (m : ℕ) (_ : m ∈ range n) : 0 ≤ (if rarePrefix s m then (m : ℝ) else 0) :=
    by split <;> positivity
  rcases prefixDefect_cases s with he | ⟨hm,hr⟩
  · rw [he, Nat.cast_zero]; exact sum_nonneg hn
  · simpa only [if_pos hr] using single_le_sum hn (mem_range.mpr hm)

end FiniteJulia
