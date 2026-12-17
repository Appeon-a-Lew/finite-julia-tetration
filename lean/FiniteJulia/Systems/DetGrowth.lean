import FiniteJulia.Coefficients.Frozen

/-! A determinant lower bound from freezing alternating subdiagonal columns. -/

open scoped BigOperators Matrix

namespace FiniteJulia

noncomputable section

private def alternatingCore (r e : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => (2 * (j.val : ℝ) + 1 + e) ^ (2 * i.val + e) / ((2 * i.val + e).factorial : ℝ)

private theorem prod_range_desc (j : ℕ) :
    ∏ i ∈ Finset.range j, ((j : ℝ) - i) = (j.factorial : ℝ) := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
    ← Finset.prod_range_reflect (fun i => ((i + 1 : ℕ) : ℝ)) j]
  exact Finset.prod_congr rfl fun i hi => by
    have h := Finset.mem_range.mp hi
    rw [show j - 1 - i + 1 = j - i by omega, Nat.cast_sub h.le]

private theorem factorial_split (j e : ℕ) :
    ((j + e).factorial : ℝ) * ∏ i ∈ Finset.range j, ((j : ℝ) + i + e + 1)
      = ((2 * j + e).factorial : ℝ) := by
  conv_rhs =>
    rw [show 2 * j + e = (j + e) + j by omega, Nat.factorial_eq_prod_range_add_one,
      Nat.cast_prod, Finset.prod_range_add]
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by ring

private theorem alternating_column_prod (j e : ℕ) (he : e ≤ 1) :
    (2 * (j : ℝ) + 1 + e) ^ e *
        (∏ i ∈ Finset.range j, ((2 * (j : ℝ) + 1 + e) ^ 2 -
          (2 * (i : ℝ) + 1 + e) ^ 2)) =
      2 ^ (2 * j + e) * ((2 * j + e).factorial : ℝ) := by
  have hd (i : ℕ) : (2 * (j : ℝ) + 1 + e) ^ 2 - (2 * (i : ℝ) + 1 + e) ^ 2 =
        4 * ((j : ℝ) - i) * ((j : ℝ) + i + e + 1) := by ring
  simp_rw [hd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, prod_range_desc]
  have hp : (4 : ℝ) ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
  rw [hp, pow_add]
  have hfac := factorial_split j e
  interval_cases e
  · norm_num at hfac ⊢
    rw [mul_assoc, hfac]
  · norm_num at hfac ⊢
    rw [Nat.factorial_succ] at hfac
    push_cast at hfac
    calc
      _ = (2 ^ (2 * j) * 2) *
          (((j : ℝ) + 1) * (j.factorial : ℝ) *
            ∏ i ∈ Finset.range j, ((j : ℝ) + i + 1 + 1)) := by ring
      _ = _ := by rw [hfac]

private theorem alternatingCore_det (r e : ℕ) (he : e ≤ 1) :
    (alternatingCore r e).det = (2 : ℝ) ^ (r * (r - 1) + r * e) := by
  let x : Fin r → ℝ := fun j => 2 * (j.val : ℝ) + 1 + e
  let d : Fin r → ℝ := fun i => ((2 * i.val + e).factorial : ℝ)
  let V := Matrix.vandermonde (fun j => x j ^ 2)
  have hm : Matrix.diagonal d * alternatingCore r e = V.transpose * Matrix.diagonal (fun j => x j ^ e) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
    dsimp [V]
    change d i * (x j ^ (2 * i.val + e) / d i) = (x j ^ 2) ^ i.val * x j ^ e
    rw [← pow_mul, ← pow_add]
    have hdi : d i ≠ 0 := by dsimp [d]; positivity
    field_simp
  have hv : V.det = ∏ j : Fin r, ∏ i ∈ Finset.Iio j, (x j ^ 2 - x i ^ 2) := by
    dsimp [V]
    rw [Matrix.det_vandermonde]
    rw [Finset.prod_comm' (s' := Finset.Iio) (t' := Finset.univ) (by simp)]
  have hp (j : Fin r) :
      x j ^ e * (∏ i ∈ Finset.Iio j, (x j ^ 2 - x i ^ 2)) = 2 ^ (2 * j.val + e) * d j := by
    let f : ℕ → ℝ := fun i => x j ^ 2 - (2 * (i : ℝ) + 1 + e) ^ 2
    have hh : (∏ i ∈ Finset.Iio j, (x j ^ 2 - x i ^ 2)) =
        ∏ i ∈ Finset.range j.val, f i := by
      change (∏ i ∈ Finset.Iio j, f (Fin.valEmbedding i)) = _
      rw [← Finset.prod_map, Fin.map_valEmbedding_Iio, Nat.Iio_eq_range]
    rw [hh]
    simpa [x, d, f] using alternating_column_prod j.val e he
  have hs : ∑ j : Fin r, (2 * j.val + e) = r * (r - 1) + r * e := by
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 * j + e)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_comm 2, Finset.sum_range_id_mul_two]
    rfl
  have hdet := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, hv, mul_comm (∏ _ : Fin r, ∏ _ ∈ _, _), ← Finset.prod_mul_distrib] at hdet
  rw [Finset.prod_congr rfl (fun j _ => hp j), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hs] at hdet
  have hd : (∏ j : Fin r, d j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by dsimp [d]; positivity)
  exact mul_left_cancel₀ hd (hdet.trans (mul_comm _ _))

private def parityEquiv (r : ℕ) : Fin r ⊕ Fin r ≃ Fin (2 * r) where
  toFun := Sum.elim (fun i => ⟨2 * i.val, by have := i.isLt; omega⟩)
    (fun i => ⟨2 * i.val + 1, by have := i.isLt; omega⟩)
  invFun := fun i => if i.val % 2 = 0 then
    Sum.inl ⟨i.val / 2, by have := i.isLt; omega⟩
    else Sum.inr ⟨i.val / 2, by have := i.isLt; omega⟩
  left_inv := by
    intro i
    cases i with
    | inl i => simp only [Sum.elim_inl, show (2 * i.val) % 2 = 0 by omega, if_true,
        Sum.inl.injEq, Fin.ext_iff]; omega
    | inr i => simp only [Sum.elim_inr, show (2 * i.val + 1) % 2 ≠ 0 by omega, if_false,
        Sum.inr.injEq, Fin.ext_iff]; omega
  right_inv := by
    intro i
    apply Fin.ext
    dsimp only
    split <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega

private def alternatingSet (r e : ℕ) : Finset (Fin (2 * r + e)) :=
  Finset.univ.filter fun j => e ≤ j.val ∧ (j.val - e) % 2 = 0

private def tailIndex {r : ℕ} (e : ℕ) (i : Fin (2 * r)) : Fin (2 * r + e) :=
  ⟨i.val + e, Nat.add_lt_add_right i.isLt _⟩

private def alternatingTail (r e : ℕ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ :=
  (frozen (alternatingSet r e)).submatrix (tailIndex e) (tailIndex e)

private theorem alternatingTail_apply (r e : ℕ) (i j : Fin (2 * r)) :
    alternatingTail r e i j =
      if j.val % 2 = 0 then (if i.val = j.val + 1 then -1 else 0)
        else ((j.val : ℝ) + e) ^ (i.val + e) / ((i.val + e).factorial : ℝ) := by
  have hrow : i.val + e = j.val + e + 1 ↔ i.val = j.val + 1 := by omega
  simp [alternatingTail, frozen, alternatingSet, tailIndex, hrow]

private theorem abs_alternatingTail_det (r e : ℕ) (he : e ≤ 1) :
    |(alternatingTail r e).det| = (2 : ℝ) ^ (r * (r - 1) + r * e) := by
  let er := parityEquiv r
  let ec := (Equiv.sumComm (Fin r) (Fin r)).trans er
  let B : Matrix (Fin r) (Fin r) ℝ :=
    fun i j => (2 * (j.val : ℝ) + 1 + e) ^ (2 * i.val + 1 + e) /
      ((2 * i.val + 1 + e).factorial : ℝ)
  have hb : (alternatingTail r e).submatrix er ec =
      Matrix.fromBlocks (alternatingCore r e) 0 B (-1) := by
    ext i j
    cases i <;> cases j
    · simp [er, ec, parityEquiv, alternatingTail_apply, alternatingCore]
    · simp [er, ec, parityEquiv, alternatingTail_apply, show ∀ a b : ℕ, 2 * a ≠ 2 * b + 1 by omega]
    · simp [er, ec, parityEquiv, alternatingTail_apply, B]
    · simp [er, ec, parityEquiv, alternatingTail_apply, Matrix.one_apply, Fin.ext_iff]
      split <;> simp
  have h := Matrix.abs_det_submatrix_equiv_equiv er ec (alternatingTail r e)
  rw [hb, Matrix.det_fromBlocks_zero₁₂, alternatingCore_det r e he] at h
  simp only [abs_mul, Matrix.det_neg, Matrix.det_one, mul_one, abs_pow, abs_neg, abs_one,
    one_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  exact h.symm

private theorem alternatingTail_zero (r : ℕ) :
    alternatingTail r 0 = frozen (alternatingSet r 0) := by
  rfl

private theorem alternatingTail_one_det (r : ℕ) :
    (alternatingTail r 1).det = (frozen (alternatingSet r 1)).det := by
  let F := frozen (alternatingSet r 1)
  change (alternatingTail r 1).det = F.det
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin (2 * r + 1))]
  · have hzero : F 0 0 = 1 := by simp [F, frozen, alternatingSet]
    have ht : (tailIndex 1 : Fin (2 * r) → Fin (2 * r + 1)) = Fin.succ := rfl
    simp [hzero, alternatingTail, ht, F]
  · intro i _ hi
    have hz : (i.val : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [F, frozen, alternatingSet, zero_pow hz]
  · simp

/-- In even dimension, freezing the even columns yields a squared-node Vandermonde determinant. -/
theorem linearSystem_det_lower_even (r : ℕ) :
    (2 : ℚ) ^ (r * (r - 1)) ≤ (linearSystem (2 * r)).det := by
  have h := abs_alternatingTail_det r 0 (by decide)
  rw [alternatingTail_zero, abs_of_nonneg (frozen_det_nonneg _)] at h
  have hb := frozen_det_le (alternatingSet r 0)
  rw [h, Nat.mul_zero, Nat.add_zero] at hb
  exact_mod_cast hb

/-- In odd dimension, the zero column splits off before freezing the odd columns. -/
theorem linearSystem_det_lower_odd (r : ℕ) :
    (2 : ℚ) ^ (r * r) ≤ (linearSystem (2 * r + 1)).det := by
  have h := abs_alternatingTail_det r 1 (by decide)
  rw [alternatingTail_one_det, abs_of_nonneg (frozen_det_nonneg _)] at h
  have hb := frozen_det_le (alternatingSet r 1)
  have hex : r * (r - 1) + r * 1 = r * r := by
    rw [← Nat.mul_add]
    cases r <;> simp
  rw [h, hex] at hb
  exact_mod_cast hb

/-- The determinant in dimension `n` is at least `2 ^ (⌊(n - 1)^2 / 4⌋)`. -/
theorem linearSystem_det_lower (n : ℕ) :
    (2 : ℚ) ^ ((n - 1) ^ 2 / 4) ≤ (linearSystem n).det := by
  by_cases h : n % 2 = 0
  · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r := ⟨n / 2, by omega⟩
    have hx : (2 * r - 1) ^ 2 / 4 = r * (r - 1) := by
      cases r with
      | zero => decide
      | succ r =>
        rw [show 2 * r.succ - 1 = 2 * r + 1 by omega,
          show (2 * r + 1) ^ 2 = 4 * (r.succ * r) + 1 by
            rw [Nat.succ_eq_add_one]
            ring,
          Nat.mul_add_div (by decide : 0 < 4)]
        simp
    rw [hx]
    exact linearSystem_det_lower_even r
  · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r + 1 := ⟨n / 2, by omega⟩
    rw [Nat.add_sub_cancel,
      show (2 * r) ^ 2 = 4 * (r * r) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    exact linearSystem_det_lower_odd r

end

end FiniteJulia
