import FiniteJulia.Coefficients.FrozenFischer
import FiniteJulia.Sparse.CardinalRank

/-! Transfer a coefficient of a frozen Cramer polynomial to an evaluation
of the polynomial obtained by adding a single shift. -/
open Finset Matrix Polynomial
namespace FiniteJulia
noncomputable section

variable {n : ℕ} {s : Finset (Fin n)} {j k : Fin n}

theorem frozen_diagonal_coeff (s : Finset (Fin n)) (k : Fin n)
    (hk : k.val + 1 < n) :
    -((k.val + 1).factorial : ℝ) * (cardinalNumerator s k).coeff (k.val + 1) =
      (frozen (insert k s)).det := by
  rw [← frozen_updateCol_shift_det s k k hk]
  congr 1
  ext i l
  by_cases he : l = k <;> simp [frozen, frozenShiftColumn, he]

/-- The off-diagonal formula has a plus sign, since the column exchange
cancels the minus sign in the shift column. -/
theorem cardinalNumerator_transfer (j k : Fin n) (hne : j ≠ k)
    (hk : k ∉ s) (ht : k.val + 1 < n) :
    ((k.val + 1).factorial : ℝ) * (cardinalNumerator s j).coeff (k.val + 1) =
      (cardinalNumerator (insert k s) j).eval (k.val : ℝ) := by
  let b (i : Fin n) := (k.val : ℝ)^i.val / (i.val.factorial : ℝ)
  let A := (frozen s).updateCol j (frozenShiftColumn k)
  have he : (frozen (insert k s)).updateCol j b =
      A.submatrix id (Equiv.swap j k) := by
    ext i l
    by_cases h : l = j
    · subst l
      simp [A,b,hne.symm,frozen,hk]
    by_cases h' : l = k
    · subst l
      simp [A, hne.symm, frozen,frozenShiftColumn]
    simp [A, h, h', Equiv.swap_apply_of_ne_of_ne h h', frozen]
  rw [cardinalNumerator_eval]
  change _ = ((frozen (insert k s)).updateCol j b).det
  rw [he, det_permute',Equiv.Perm.sign_swap hne]
  simp [A, frozen_updateCol_shift_det s j k ht]

/-- The last shift has no row and gives the zero polynomial
if it is selected and the interpolated column is different. -/
theorem cardinalNumerator_zero_of_terminal (hj : j ∉ s)
    (hk : k ∈ s) (hkt : ¬ k.val+1 < n) (x : ℝ) :
    (cardinalNumerator s j).eval x = 0 := by
  have hkj : k ≠ j := by rintro rfl; exact hj hk
  rw [cardinalNumerator_eval]
  apply Matrix.det_eq_zero_of_column_eq_zero k
  intro i
  have hi : i.val ≠ k.val+1 := by omega
  rw [updateCol_ne hkj]
  simp [frozen,hk,hi]

/-- Above a missing node x greater than the distinguished node, each
remaining positive exponent has a distinct corresponding root above x. -/
theorem cardinalNumerator_count_above (hj : j ∉ s) {x : ℕ}
    (hjx : j.val < x) (hx : x ∉ otherNodes s j) :
    ((cardinalNumerator s j).support.filter (x < ·)).card ≤
      (((otherNodes s j).erase 0).filter (x < ·)).card := by
  apply card_le_card_of_injOn (fun e => e-1)
  · intro e he
    obtain ⟨he,hxe⟩ := mem_filter.mp he
    have hn := cardinalNumerator_support_lt he
    let i : Fin n := ⟨e-1,by omega⟩
    have hiv : i.val + 1 = e := by dsimp [i]; omega
    have hi : i ∉ s := fun hi => (cardinalNumerator_rank_count hj he).2 i hi hiv
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
    have hmem : e-1 ∈ otherNodes s j :=
      mem_image.mpr ⟨i,mem_erase.mpr ⟨hij, mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩,rfl⟩
    have hne : e-1 ≠ x := fun h => hx (h ▸ hmem)
    have hgt : x < e-1 := by omega
    have hp : e-1 ≠ 0 := by omega
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hp,hmem⟩,hgt⟩
  · intro i hi l hl heq
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hl).2
    dsimp at heq
    omega

end
end FiniteJulia
