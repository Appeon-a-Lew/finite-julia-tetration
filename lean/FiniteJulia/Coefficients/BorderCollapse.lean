import FiniteJulia.Coefficients.FrozenBorder

open Matrix Finset

namespace FiniteJulia

noncomputable section

private def borderShifts {m n : ℕ} (h : m ≤ n) (s : Finset (Fin m)) :
    Finset (Fin (n + 1)) :=
  s.map (Fin.castLEEmb (Nat.le_succ_of_le h)) ∪ shiftSuffix m (n + 1)

private theorem mem_borderShifts {m n : ℕ} (h : m ≤ n) (s : Finset (Fin m))
    (j : Fin (n + 1)) :
    j ∈ borderShifts h s ↔
      (∃ k ∈ s, k.val = j.val) ∨ (m ≤ j.val ∧ j.val + 1 < n + 1) := by
  rw [borderShifts, mem_union, mem_map, mem_shiftSuffix]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨k, hk, he⟩
    exact ⟨k, hk, congrArg Fin.val he⟩
  · rintro ⟨k, hk, he⟩
    exact ⟨k, hk, Fin.ext he⟩

private def suffixBorder {m n : ℕ} (h : m ≤ n) (s : Finset (Fin m)) (t : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (frozen (borderShifts h s)).updateCol (Fin.last n)
    (fun i => (t : ℝ) ^ i.val / (i.val.factorial : ℝ))

private theorem suffixBorder_det {m n : ℕ} (h : m ≤ n) (s : Finset (Fin m)) (t : ℕ) :
    (suffixBorder h s t).det = (frozenBorder s t).det := by
  induction n, h using Nat.le_induction with
  | base =>
      have hS : shiftSuffix m (m + 1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        have := mem_shiftSuffix.mp hj
        omega
      simp only [suffixBorder, frozenBorder, borderShifts, hS, union_empty]
      rfl
  | succ n h ih =>
      let p : Fin (n + 2) := (Fin.last n).castSucc
      let r : Fin (n + 2) := Fin.last (n + 1)
      let A := suffixBorder (Nat.le_succ_of_le h) s t
      have hpr : p ≠ r := by simp [p, r]
      have hp : p ∈ borderShifts (Nat.le_succ_of_le h) s := by
        apply (mem_borderShifts _ _ _).mpr
        right
        simp [p, h]
      have hcolumn (i : Fin (n + 2)) :
          A i p = if i = r then -1 else 0 := by
        have he : i.val = p.val + 1 ↔ i = r := by
          simpa [p, r] using (Fin.val_inj (a := i) (b := r))
        simp [A, suffixBorder, frozen, hpr, hp, he, r]
      have hminor :
          A.submatrix r.succAbove p.succAbove = suffixBorder h s t := by
        ext i j
        rw [submatrix_apply, show r.succAbove = Fin.castSucc from Fin.succAbove_last]
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [p, A, suffixBorder]
        · have hcol : p.succAbove k.castSucc = k.castSucc.castSucc :=
            Fin.succAbove_castSucc_of_lt _ _ (Fin.castSucc_lt_last k)
          rw [hcol]
          have hshift :
              k.castSucc.castSucc ∈ borderShifts (Nat.le_succ_of_le h) s ↔
                k.castSucc ∈ borderShifts h s := by
            rw [mem_borderShifts, mem_borderShifts]
            change ((∃ l ∈ s, l.val = k.val) ∨ (m ≤ k.val ∧ k.val + 1 < n + 2)) ↔
              ((∃ l ∈ s, l.val = k.val) ∨ (m ≤ k.val ∧ k.val + 1 < n + 1))
            apply or_congr Iff.rfl
            have hk₁ : k.val + 1 < n + 1 := by have := k.isLt; omega
            have hk₂ : k.val + 1 < n + 2 := by omega
            simp [hk₁, hk₂]
          simp [A, suffixBorder, frozen, hshift]
      show A.det = _
      rw [det_succ_column A p, sum_eq_single r]
      · rw [hcolumn, if_pos rfl, hminor, ih]
        have he : (r.val + p.val) = 2 * n + 1 := by
          simp [r, p]
          omega
        rw [he, pow_add, pow_mul]
        norm_num
      · intro i _ hir
        simp [hcolumn, hir]
      · simp

/-- A suffix of pure shift columns collapses to a single terminal Vandermonde column. -/
theorem frozen_det_suffix {m n : ℕ} (h : m < n) (s : Finset (Fin m)) :
    (frozen (s.map (Fin.castLEEmb h.le) ∪ shiftSuffix m n)).det =
      (frozenBorder s (n - 1)).det := by
  cases n with
  | zero => omega
  | succ n =>
      have hn : m ≤ n := Nat.le_of_lt_succ h
      have hlast : Fin.last n ∉ borderShifts hn s := by
        rw [mem_borderShifts]
        rintro (⟨k, _, hk⟩ | ⟨_, hk⟩)
        · have := k.isLt
          simp only [Fin.val_last] at hk
          omega
        · simp at hk
      have hm : suffixBorder hn s n = frozen (borderShifts hn s) := by
        ext i j
        by_cases hj : j = Fin.last n
        · subst j
          simp [suffixBorder, frozen, hlast]
        · simp [suffixBorder, hj]
      change (frozen (borderShifts hn s)).det = (frozenBorder s n).det
      rw [← hm]
      exact suffixBorder_det hn s n

end

end FiniteJulia
