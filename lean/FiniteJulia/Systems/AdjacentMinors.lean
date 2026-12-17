import FiniteJulia.Coefficients.FrozenFischer
import FiniteJulia.Coefficients.FrozenAverage

/-! Nonnegative adjacent minors of the inverse of the real Julia matrix. -/

open Matrix Finset Polynomial

namespace FiniteJulia

noncomputable section

private def powerMatrix {n : ℕ} (e : Fin n → ℕ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => x j ^ e i

private theorem powerMatrix_det_ne_zero {n : ℕ} {e : Fin n → ℕ} {x : Fin n → ℝ}
    (he : StrictMono e) (hx : StrictMono x) (hp : ∀ j, 0 < x j) :
    (powerMatrix e x).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  let p : ℝ[X] := ∑ i : Fin n, monomial (e i) (v i)
  have hcoeff (i : Fin n) : p.coeff (e i) = v i := by
    simp [p, finset_sum_coeff, coeff_monomial, he.injective.eq_iff]
  have hp0 : p ≠ 0 := by
    intro h
    apply hv
    funext i
    simpa [h] using (hcoeff i).symm
  let Z := univ.image x
  have hroots (z : ℝ) (hz : z ∈ Z) : p.eval z = 0 := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    have h := congrFun hvM j
    simpa [p, eval_finset_sum, eval_monomial, Matrix.vecMul, dotProduct, powerMatrix] using h
  have hZ (z : ℝ) (hz : z ∈ Z) : 0 < z := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    exact hp j
  have hsub : p.support ⊆ univ.image e := by
    intro k hk
    by_contra! hke
    apply mem_support_iff.mp hk
    rw [show p = ∑ i : Fin n, monomial (e i) (v i) from rfl, finset_sum_coeff]
    apply sum_eq_zero
    intro i _
    have h : e i ≠ k := fun h => hke (mem_image.mpr ⟨i, mem_univ i, h⟩)
    simp [coeff_monomial, h]
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ he.injective] at hcard
  have hc := support_card_gt_positive_roots hp0 Z hZ hroots
  rw [show Z.card = (univ : Finset (Fin n)).card from card_image_of_injective _ hx.injective] at hc
  exact hc.not_ge hcard

private theorem powerMatrix_det_nonneg {n : ℕ} {e : Fin n → ℕ} {x : Fin n → ℝ}
    (he : StrictMono e) (hx : StrictMono x) (hp : ∀ j, 0 ≤ x j) :
    0 ≤ (powerMatrix e x).det := by
  let z (t : ℝ) (j : Fin n) := (1 - t) * x j + t * 2 ^ j.val
  let d (t : ℝ) := (powerMatrix e (z t)).det
  have hcont : Continuous d := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    change Continuous (fun t : ℝ => ((1 - t) * x j + t * 2 ^ j.val) ^ e i)
    fun_prop
  have hd0 : d 0 = (powerMatrix e x).det := by simp [d, z]
  have hd1 : d 1 = (vandermonde (fun i => (2 : ℝ) ^ e i)).det := by
    change (powerMatrix e (z 1)).det = _
    congr 1
    ext i j
    simp only [powerMatrix, z, sub_self, zero_mul, one_mul, zero_add, vandermonde_apply,
      ← pow_mul]
    rw [mul_comm]
  have hdpos : 0 < d 1 := by
    rw [hd1, det_vandermonde]
    apply prod_pos
    intro i _
    apply prod_pos
    intro j hj
    exact sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (he (mem_Ioi.mp hj)))
  by_contra! hn
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (d 0) (d 1) from ⟨hd0.symm ▸ hn.le, hdpos.le⟩)
  have ht0 : 0 < t := by
    apply ht.1.lt_of_ne
    intro eq
    exact hn.ne (hd0.symm.trans (eq ▸ hz))
  have hzt (j : Fin n) : 0 < z t j :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hp j))
      (mul_pos ht0 (by positivity))
  have hzmono : StrictMono (z t) := by
    intro i j hij
    exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (hx hij).le (sub_nonneg.mpr ht.2))
      (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) hij) ht0)
  exact powerMatrix_det_ne_zero he hzmono hzt hz

private def shiftedCore {n : ℕ} (e c : Fin n → ℕ) (s : Finset ℕ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  (c j : ℝ) ^ e i / ((e i).factorial : ℝ) +
    (if c j ∈ s ∧ e i = c j + 1 then -1 else 0)

private theorem shiftedCore_empty_nonneg {n : ℕ} {e c : Fin n → ℕ}
    (he : StrictMono e) (hc : StrictMono c) : 0 ≤ (shiftedCore e c ∅).det := by
  let d : Fin n → ℝ := fun i => ((e i).factorial : ℝ)⁻¹
  have hm : shiftedCore e c ∅ = diagonal d * powerMatrix e (fun j => c j) := by
    ext i j
    rw [diagonal_mul]
    simp [shiftedCore, d, powerMatrix, div_eq_mul_inv, mul_comm]
  rw [hm, det_mul, det_diagonal]
  apply mul_nonneg (prod_nonneg fun _ _ => by dsimp [d]; positivity)
  apply powerMatrix_det_nonneg he
  · intro i j hij
    change (c i : ℝ) < (c j : ℝ)
    exact_mod_cast hc hij
  · intro j
    positivity

private theorem succAbove_val {n : ℕ} (p : Fin (n + 1)) (q : Fin n) :
    (p.succAbove q).val = if q.val < p.val then q.val else q.val + 1 := by
  split
  · rename_i h
    rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rename_i h
    rw [Fin.succAbove_of_le_castSucc _ _ (show p.val ≤ q.val from Nat.le_of_not_gt h)]
    rfl

private theorem succAbove_val_lt {n : ℕ} (p : Fin (n + 1)) (q : Fin n) :
    (p.succAbove q).val < p.val ↔ q.val < p.val := by
  rw [succAbove_val]
  split <;> omega

private theorem det_of_single_column {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {i j : Fin (n + 1)} (h : ∀ k, k ≠ i → A k j = 0) :
    A.det = (-1 : ℝ) ^ (i.val + j.val) * A i j *
      (A.submatrix i.succAbove j.succAbove).det := by
  rw [det_succ_column A j, sum_eq_single i]
  · intro k _ hk
    rw [h k hk, mul_zero, zero_mul]
  · simp

/-- Deleting a matching shifted row and column preserves the parity condition
for every other shift because the matching pairs are in the same order. -/
private theorem shiftedCore_det_nonneg {n : ℕ} (e c : Fin n → ℕ) (s : Finset ℕ)
    (he : StrictMono e) (hc : StrictMono c)
    (hpar : ∀ i j, c j ∈ s → e i = c j + 1 → (i.val + j.val) % 2 = 1) :
    0 ≤ (shiftedCore e c s).det := by
  classical
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    induction s using Finset.induction_on with
    | empty => exact shiftedCore_empty_nonneg he hc
    | @insert k s hk ihs =>
      have hpars (i j : Fin (n + 1)) (hj : c j ∈ s) (hm : e i = c j + 1) :=
        hpar i j (mem_insert_of_mem hj) hm
      have hnonneg := ihs hpars
      by_cases H : ∃ j, c j = k
      · obtain ⟨j, hj⟩ := H
        let A := shiftedCore e c s
        let w (i : Fin (n + 1)) : ℝ := if e i = k + 1 then -1 else 0
        have hA : shiftedCore e c (insert k s) = A.updateCol j ((fun i => A i j) + w) := by
          ext i l
          by_cases hl : l = j
          · subst l
            by_cases hi : e i = k + 1 <;> simp [A, w, shiftedCore, hj, hk, hi]
          · have hn : c l ≠ k := fun H => hl (hc.injective (H.trans hj.symm))
            simp [A, shiftedCore, hl, hn]
        rw [hA, det_updateCol_add, updateCol_eq_self]
        apply add_nonneg hnonneg
        by_cases HI : ∃ i, e i = k + 1
        · obtain ⟨i, hi⟩ := HI
          have hlap := det_of_single_column (A := A.updateCol j w) (i := i) (j := j)
            (fun p hp => by
              have heq : e p ≠ k + 1 := fun h => hp (he.injective (h.trans hi.symm))
              simp [w, heq])
          rw [hlap, updateCol_self]
          have hodd := hpar i j (by simp [hj]) (by simpa [hj] using hi)
          have hsign : (-1 : ℝ) ^ (i.val + j.val) = -1 := by
            rw [show i.val + j.val = 2 * ((i.val + j.val) / 2) + 1 by omega,
              pow_succ, pow_mul]
            norm_num
          simp only [hsign, w, hi, if_true, neg_mul_neg, one_mul]
          have hsub : (A.updateCol j w).submatrix i.succAbove j.succAbove =
              shiftedCore (e ∘ i.succAbove) (c ∘ j.succAbove) s := by
            ext p q
            simp [A, shiftedCore, Fin.succAbove_ne]
          rw [hsub]
          apply ih _ _ _ (he.comp (Fin.strictMono_succAbove _)) (hc.comp (Fin.strictMono_succAbove _))
          intro p q hq hpq
          change c (j.succAbove q) ∈ s at hq
          change e (i.succAbove p) = c (j.succAbove q) + 1 at hpq
          have hfull := hpars (i.succAbove p) (j.succAbove q) hq hpq
          have hlt : (i.succAbove p).val < i.val ↔ (j.succAbove q).val < j.val := by
            change i.succAbove p < i ↔ j.succAbove q < j
            rw [← he.lt_iff_lt, ← hc.lt_iff_lt, hi, hpq, ← hj]
            omega
          rw [succAbove_val_lt, succAbove_val_lt] at hlt
          rw [succAbove_val, succAbove_val] at hfull
          by_cases hp : p.val < i.val
          · rw [if_pos hp, if_pos (hlt.mp hp)] at hfull
            exact hfull
          · rw [if_neg hp, if_neg (fun hq => hp (hlt.mpr hq))] at hfull
            omega
        · apply ge_of_eq
          apply det_eq_zero_of_column_eq_zero j
          intro i
          have hi : e i ≠ k + 1 := fun h => HI ⟨i, h⟩
          simp [w, hi]
      · have hsame : shiftedCore e c (insert k s) = shiftedCore e c s := by
          ext i j
          simp [shiftedCore, show c j ≠ k from fun h => H ⟨j, h⟩]
        rwa [hsame]

private def unitColumn {n : ℕ} (i : Fin n) (l : Fin n) : ℝ := if l = i then 1 else 0

private theorem succAbove_adjacent_val {n : ℕ} (i : Fin (n + 1)) (p : Fin n) :
    (i.castSucc.succAbove (i.succAbove p)).val = if p.val < i.val then p.val else p.val + 2 := by
  rw [succAbove_val, succAbove_val]
  by_cases h : p.val < i.val
  · simp [h]
  · have h' : ¬p.val + 1 < i.val := by omega
    simp [h, h']

private theorem realMatrix_replace_adjacent_det_nonneg {n : ℕ} (i j : Fin (n + 1)) :
    0 ≤ (((realMatrix (n + 2)).updateCol j.castSucc (unitColumn i.castSucc)).updateCol
      j.succ (unitColumn i.succ)).det := by
  let A := realMatrix (n + 2)
  let B := (A.updateCol j.castSucc (unitColumn i.castSucc)).updateCol j.succ (unitColumn i.succ)
  let C := B.submatrix i.castSucc.succAbove j.castSucc.succAbove
  have hj : j.castSucc ≠ j.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hB (k : Fin (n + 2)) : B k j.castSucc = unitColumn i.castSucc k := by
    simp [B, hj]
  have hC (k : Fin (n + 1)) : C k j = unitColumn i k := by
    simp only [C, B, submatrix_apply, Fin.succAbove_castSucc_self, updateCol_self, unitColumn]
    rw [← Fin.succAbove_castSucc_self i]
    exact if_congr ((Fin.strictMono_succAbove _).injective.eq_iff) rfl rfl
  have hlapB := det_of_single_column (A := B) (i := i.castSucc) (j := j.castSucc)
    (fun k hk => by simp [hB, unitColumn, hk])
  have hlapC := det_of_single_column (A := C) (i := i) (j := j)
    (fun k hk => by simp [hC, unitColumn, hk])
  let r (p : Fin n) := i.castSucc.succAbove (i.succAbove p)
  let c (q : Fin n) := j.castSucc.succAbove (j.succAbove q)
  have hcore : C.submatrix i.succAbove j.succAbove =
      shiftedCore (fun p => (r p).val) (fun q => (c q).val) (range (n + 2)) := by
    ext p q
    have hc₁ : c q ≠ j.castSucc := Fin.succAbove_ne _ _
    have hc₂ : c q ≠ j.succ := by
      rw [← Fin.succAbove_castSucc_self j]
      exact fun h => Fin.succAbove_ne j q ((Fin.strictMono_succAbove _).injective h)
    change B (r p) (c q) = _
    simp only [B, updateCol_ne hc₂, updateCol_ne hc₁, A, realMatrix_eq,
      shiftedVandermonde, shiftedCore, mem_range.mpr (c q).isLt, true_and]
    split <;> simp_all [sub_eq_add_neg]
  have hcore_nonneg : 0 ≤ (C.submatrix i.succAbove j.succAbove).det := by
    rw [hcore]
    apply shiftedCore_det_nonneg _ _ _
      (Fin.val_strictMono.comp ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)))
      (Fin.val_strictMono.comp ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)))
    intro p q _ hmatch
    change (i.castSucc.succAbove (i.succAbove p)).val =
      (j.castSucc.succAbove (j.succAbove q)).val + 1 at hmatch
    rw [succAbove_adjacent_val, succAbove_adjacent_val] at hmatch
    split at hmatch <;> split at hmatch <;> omega
  change 0 ≤ B.det
  rw [hlapB, hB, show B.submatrix i.castSucc.succAbove j.castSucc.succAbove = C from rfl,
    hlapC, hC]
  simp only [unitColumn, if_true, mul_one, Fin.coe_castSucc, ← mul_assoc, ← pow_add]
  rw [show i.val + j.val + (i.val + j.val) = 2 * (i.val + j.val) by omega, pow_mul]
  norm_num
  exact hcore_nonneg

/-- The two-by-two inverse minor on consecutive rows and consecutive columns
is nonnegative. -/
theorem inverse_adjacent_nonneg {n : ℕ} {i j : Fin n}
    (hi : i.val + 1 < n) (hj : j.val + 1 < n) :
    let u : Fin n := ⟨i.val + 1, hi⟩
    let v : Fin n := ⟨j.val + 1, hj⟩
    0 ≤ (realMatrix n)⁻¹ j i * (realMatrix n)⁻¹ v u -
      (realMatrix n)⁻¹ j u * (realMatrix n)⁻¹ v i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let a : Fin (m + 1) := ⟨i.val, by omega⟩
  let b : Fin (m + 1) := ⟨j.val, by omega⟩
  have ha : a.castSucc = i := Fin.ext rfl
  have hb : b.castSucc = j := Fin.ext rfl
  let A := realMatrix (m + 2)
  change 0 ≤ A⁻¹ j i * A⁻¹ b.succ a.succ - A⁻¹ j a.succ * A⁻¹ b.succ i
  rw [← ha, ← hb]
  have hA : 0 < A.det := realMatrix_det_pos _
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.ne'
  have hcol (s : Fin (m + 2)) : A *ᵥ (fun k => A⁻¹ k s) = unitColumn s := by
    funext k
    have heq := congrArg (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ => M k s)
      (A.mul_nonsing_inv hunit)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, unitColumn] using heq
  let I : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := 1
  let B := (I.updateCol b.castSucc (fun k => A⁻¹ k a.castSucc)).updateCol
    b.succ (fun k => A⁻¹ k a.succ)
  have hm : A * B = (A.updateCol b.castSucc (unitColumn a.castSucc)).updateCol
      b.succ (unitColumn a.succ) := by
    simp only [B, mul_updateCol, I, mul_one, hcol]
  have hne : b.castSucc ≠ b.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have h := realMatrix_replace_adjacent_det_nonneg a b
  rw [show realMatrix (m + 2) = A from rfl, ← hm, det_mul,
    show B = _ from rfl, det_update_two_one hne] at h
  exact nonneg_of_mul_nonneg_right h hA

end

end FiniteJulia
