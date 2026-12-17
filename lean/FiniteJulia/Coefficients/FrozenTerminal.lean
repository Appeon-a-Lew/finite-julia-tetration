import FiniteJulia.Coefficients.FrozenSigns
import Mathlib.Analysis.Complex.Exponential

open Matrix Finset

namespace FiniteJulia

noncomputable section

/-- If only the terminal column and column `j` are unfrozen, the determinant
ratio for freezing `j` is the difference of their entries in row `j + 1`. -/
theorem frozen_det_terminal_eq {n : ℕ} {s : Finset (Fin n)} {j : Fin n}
    (ht : ∀ k ∈ s, k.val + 1 < n) (hj : j ∉ s) (hjt : j.val + 1 < n)
    (hfull : ∀ k : Fin n, k.val + 1 < n → k ≠ j → k ∈ s) :
    (frozen s).det =
      (((n - 1 : ℕ) : ℝ) ^ (j.val + 1) - (j.val : ℝ) ^ (j.val + 1)) /
        ((j.val + 1).factorial : ℝ) * (frozen (insert j s)).det := by
  let last : Fin n := ⟨n - 1, by have := j.isLt; omega⟩
  have hn : 0 < n := by have := j.isLt; omega
  have hlastval : last.val = n - 1 := rfl
  have hlastj : last ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    omega
  have hlasts : last ∉ s := by
    intro hs
    have := ht _ hs
    omega
  have hlastinsert : last ∉ insert j s := by simp [hlastj, hlasts]
  let A := frozen (insert j s)
  let v (k : Fin n) (i : ℕ) : ℝ := (k.val : ℝ) ^ i / (i.factorial : ℝ)
  let c (k : Fin n) : ℝ := if k = last then 1 else v last (k.val + 1) - v j (k.val + 1)
  have hlast (i : Fin n) : A i last = v last i.val := by
    simp [A, v, frozen, hlastinsert]
  have hshift (i k : Fin n) (hk : k ≠ last) :
      A i k = if i.val = k.val + 1 then -1 else 0 := by
    have hklt : k.val + 1 < n := by
      have := k.isLt
      have hne : k.val ≠ last.val := fun h => hk (Fin.ext h)
      omega
    have hmem : k ∈ insert j s := by
      by_cases hkj : k = j
      · exact hkj ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (hfull k hklt hkj)
    simp [A, frozen, hmem]
  have hsum (i : Fin n) : ∑ k : Fin n, c k • A i k = v j i.val := by
    have hrest : ∑ k ∈ univ.erase last, c k • A i k = v j i.val - v last i.val := by
      by_cases hi : i.val = 0
      · rw [sum_eq_zero]
        · simp [v, hi]
        · intro k hk
          rw [hshift i k (mem_erase.mp hk).1, if_neg (by omega : i.val ≠ k.val + 1)]
          simp
      · let k : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hik : i.val = k.val + 1 := by
          dsimp [k]
          omega
        have hklast : k ≠ last := by
          intro h
          have hv := congrArg Fin.val h
          have := i.isLt
          omega
        rw [sum_eq_single k]
        · rw [hshift i k hklast, if_pos hik]
          simp [c, hklast, smul_eq_mul, ← hik]
        · intro l hl hlk
          have hval : i.val ≠ l.val + 1 := fun h =>
            hlk (Fin.ext (by omega))
          rw [hshift i l (mem_erase.mp hl).1, if_neg hval]
          simp
        · simp [hklast]
    rw [← univ.add_sum_erase _ (mem_univ last), hrest, hlast]
    simp [c, smul_eq_mul]
  have hmatrix : frozen s = A.updateCol j (fun i => ∑ k, c k • A i k) := by
    ext i k
    by_cases hkj : k = j
    · subst k
      rw [updateCol_self]
      simpa [frozen, hj, v] using (hsum i).symm
    · simp [A, frozen, hkj]
  rw [hmatrix, det_updateCol_sum, smul_eq_mul]
  simp only [A, c, if_neg (Ne.symm hlastj), v, hlastval, sub_div]

/-- The cost of adding the last available proper shift is at most `4^n`. -/
theorem frozen_det_le_four_pow_mul_terminal {n : ℕ} {s : Finset (Fin n)} {j : Fin n}
    (ht : ∀ k ∈ s, k.val + 1 < n) (hj : j ∉ s) (hjt : j.val + 1 < n)
    (hfull : ∀ k : Fin n, k.val + 1 < n → k ≠ j → k ∈ s) :
    (frozen s).det ≤ (4 : ℝ)^n * (frozen (insert j s)).det := by
  rw [frozen_det_terminal_eq ht hj hjt hfull]
  apply mul_le_mul_of_nonneg_right _ (frozen_det_nonneg _)
  have hhalf : Real.exp (1 / 2) ≤ 2 := by
    calc
      _ ≤ 1 / (1 - 1 / 2) :=
        Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have hexp : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    calc
      _ ≤ 2 * 2 := mul_le_mul hhalf hhalf (Real.exp_pos _).le (by norm_num)
      _ = 4 := by norm_num
  calc
    _ ≤ (((n - 1 : ℕ) : ℝ) ^ (j.val + 1)) / ((j.val + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
    _ ≤ Real.exp ((n - 1 : ℕ) : ℝ) :=
      Real.pow_div_factorial_le_exp _ (by positivity) _
    _ ≤ Real.exp (n : ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast Nat.sub_le n 1)
    _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (4 : ℝ)^n := pow_le_pow_left₀ (Real.exp_pos _).le hexp _

end

end FiniteJulia
