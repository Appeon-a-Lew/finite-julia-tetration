import FiniteJulia.Coefficients.FrozenBorder
import FiniteJulia.Coefficients.RootProduct
import FiniteJulia.Coefficients.CardinalProduct
import Mathlib.Tactic.FieldSimp

open Finset Matrix Polynomial
open scoped BigOperators Matrix

namespace FiniteJulia

noncomputable section

private def borderNode {m : ℕ} (t : ℕ) (k : Fin (m + 1)) : ℕ :=
  if k.val = m then t else k.val

private theorem borderNode_strictMono {m t : ℕ} (ht : m ≤ t) :
    StrictMono (borderNode (m := m) t) := by
  intro k l h
  have ha : k.val < l.val := h
  have hkb : k.val ≠ m := by omega
  unfold borderNode
  rw [if_neg hkb]
  split <;> omega

private theorem border_empty_apply {m t : ℕ} (i k : Fin (m + 1)) :
    frozenBorder (∅ : Finset (Fin m)) t i k =
      (borderNode t k : ℝ) ^ i.val / (i.val.factorial : ℝ) := by
  by_cases hk : k = Fin.last m
  · subst k
    simp [frozenBorder, borderNode]
  · have hk' : k.val ≠ m := by
      intro h
      exact hk (Fin.ext h)
    simp [frozenBorder, frozen, borderNode, hk, hk']

private theorem border_empty_det_nonneg {m t : ℕ} (ht : m ≤ t) :
    0 ≤ (frozenBorder (∅ : Finset (Fin m)) t).det := by
  let x (i : Fin (m + 1)) : ℝ := borderNode t i
  let d (i : Fin (m + 1)) : ℝ := (i.val.factorial : ℝ)⁻¹
  have he : frozenBorder (∅ : Finset (Fin m)) t =
      Matrix.diagonal d * (Matrix.vandermonde x).transpose := by
    ext i k
    rw [border_empty_apply, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.vandermonde_apply]
    simp [d, x, div_eq_mul_inv, mul_comm]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, Matrix.det_vandermonde]
  refine mul_nonneg (Finset.prod_nonneg (fun i _ => by positivity)) ?_
  refine Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun l hl => sub_nonneg.mpr ?_
  have h := borderNode_strictMono ht (Finset.mem_Ioi.mp hl)
  change (borderNode t k : ℝ) ≤ (borderNode t l : ℝ)
  exact_mod_cast h.le

private theorem border_singleton_update {m t : ℕ} (j : Fin m) :
    frozenBorder {j} t =
      (frozenBorder (∅ : Finset (Fin m)) t).updateCol j.castSucc (Pi.single j.succ (-1)) := by
  ext i k
  by_cases hkl : k = Fin.last m
  · subst k
    simp [frozenBorder, Ne.symm (Fin.castSucc_ne_last j)]
  · by_cases hkj : k = j.castSucc
    · subst k
      simp [frozenBorder, frozen, hkl, Pi.single_apply, Fin.ext_iff]
    · simp [frozenBorder, frozen, hkl, hkj]

private def innerBorderRoots (m j : ℕ) : Finset ℕ := ((range m).erase 0).erase j

private theorem innerBorderRoots_mem {m j k : ℕ} :
    k ∈ innerBorderRoots m j ↔ k ≠ j ∧ k ≠ 0 ∧ k < m := by
  simp [innerBorderRoots]

private theorem innerBorderRoots_card {m : ℕ} (j : Fin m) :
    (innerBorderRoots m j).card + 1 + (if j.val = 0 then 0 else 1) = m := by
  have hm : 0 ∈ range m := Finset.mem_range.mpr (by have := j.isLt; omega)
  by_cases hj : j.val = 0
  · rw [innerBorderRoots, hj, Finset.erase_idem, if_pos rfl, Finset.card_erase_of_mem hm,
      Finset.card_range]
    omega
  · have hj' : j.val ∈ (range m).erase 0 :=
      Finset.mem_erase.mpr ⟨hj, Finset.mem_range.mpr j.isLt⟩
    rw [innerBorderRoots, if_neg hj, Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hm,
      Finset.card_range]
    have := j.isLt
    omega

private def borderRootPoly (Y : Finset ℕ) : ℝ[X] :=
  ∏ k ∈ Y, (1 - C ((k : ℝ)⁻¹) * X)

private theorem borderRootPoly_degree (Y : Finset ℕ) : (borderRootPoly Y).natDegree ≤ Y.card := by
  unfold borderRootPoly
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Y, 1 := Finset.sum_le_sum (fun k _ => by
      have hC : (C ((k : ℝ)⁻¹) * X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      simpa using
        Polynomial.natDegree_sub_le_of_le (show (1 : ℝ[X]).natDegree ≤ 0 by simp) hC)
    _ = _ := by simp

private theorem borderRootPoly_eval (Y : Finset ℕ) (x : ℝ) :
    (borderRootPoly Y).eval x = ∏ k ∈ Y, (1 - (k : ℝ)⁻¹ * x) := by
  simp [borderRootPoly, Polynomial.eval_prod]

private theorem borderRootPoly_eval_at_root {Y : Finset ℕ} {k : ℕ} (hk : k ∈ Y) (hk₀ : k ≠ 0) :
    (borderRootPoly Y).eval (k : ℝ) = 0 := by
  rw [borderRootPoly_eval]
  apply Finset.prod_eq_zero hk
  rw [inv_mul_cancel₀ (by exact_mod_cast hk₀), sub_self]

private theorem inv_abs_linear_factor {k j : ℕ} (hk : 0 < k) :
    |(1 : ℝ) - (k : ℝ)⁻¹ * (j : ℝ)|⁻¹ = (k : ℝ) / |(k : ℝ) - (j : ℝ)| := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [show (1 : ℝ) - (k : ℝ)⁻¹ * (j : ℝ) = ((k : ℝ) - j) / (k : ℝ) by
    field_simp, abs_div, abs_of_pos hkR, inv_div]

private theorem innerBorderRatio_bound {m j : ℕ} (hj : 0 < j) (hjm : j < m) :
    (∏ k ∈ insert m (innerBorderRoots m j), (k : ℝ) / |(k : ℝ) - (j : ℝ)|) ≤
      (4 : ℝ) ^ m := by
  let T := (range m).erase (j - 1)
  have heq :
      (∏ k ∈ insert m (innerBorderRoots m j), (k : ℝ) / |(k : ℝ) - (j : ℝ)|) =
        ∏ k ∈ T, (((k : ℝ) + 1) / |(k : ℝ) - ((j - 1 : ℕ) : ℝ)|) := by
    refine Finset.prod_nbij' (fun k => k - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_insert, innerBorderRoots_mem, T, mem_erase, mem_range]
      omega
    · simp only [mem_insert, innerBorderRoots_mem, T, mem_erase, mem_range]
      omega
    · simp only [mem_insert, innerBorderRoots_mem]
      omega
    · intro k _
      change k + 1 - 1 = k
      omega
    · intro k hk
      have hk' : 1 ≤ k := by
        simp only [mem_insert, innerBorderRoots_mem] at hk
        omega
      change (k : ℝ) / |(k : ℝ) - (j : ℝ)| =
        (((k - 1 : ℕ) : ℝ) + 1) / |((k - 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ)|
      rw [Nat.cast_sub hk', Nat.cast_sub (by omega : 1 ≤ j)]
      push_cast
      congr 2 <;> ring
  rw [heq]
  have hT : ∀ k ∈ T, k < m := fun k hk => mem_range.mp (mem_erase.mp hk).2
  have h := cardinal_product_bound (Y := T) (j := j - 1) (by omega) (by simp [T]) hT
  apply h.trans
  rw [show j - 1 + 1 = j by omega]
  have hchoose : (m.choose j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.choose_le_two_pow m j
  calc
    _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hchoose (by positivity) (by positivity)
    _ = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num

private theorem borderRootPoly_inv_eval_bound {m t j : ℕ}
    (hj : 0 < j) (hjm : j < m) (ht : m ≤ t) :
    |(borderRootPoly (insert t (innerBorderRoots m j))).eval (j : ℝ)|⁻¹ ≤
      (4 : ℝ) ^ m := by
  have hpos {k : ℕ} (hk : k ∈ insert t (innerBorderRoots m j)) : 0 < k := by
    simp only [mem_insert, innerBorderRoots_mem] at hk
    omega
  have ht' : t ∉ innerBorderRoots m j := fun h => (not_lt_of_ge ht) (innerBorderRoots_mem.mp h).2.2
  have hm' : m ∉ innerBorderRoots m j := fun h => (Nat.lt_irrefl m) (innerBorderRoots_mem.mp h).2.2
  have htm : (m : ℝ) ≤ t := by exact_mod_cast ht
  have hjmR : (j : ℝ) < m := by exact_mod_cast hjm
  have hjtR : (j : ℝ) < t := hjmR.trans_le htm
  have hratio : (t : ℝ) / |(t : ℝ) - (j : ℝ)| ≤ (m : ℝ) / |(m : ℝ) - (j : ℝ)| := by
    rw [abs_of_pos (sub_pos.mpr hjtR), abs_of_pos (sub_pos.mpr hjmR)]
    apply (div_le_div_iff₀ (sub_pos.mpr hjtR) (sub_pos.mpr hjmR)).mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr htm)]
  rw [borderRootPoly_eval, Finset.abs_prod, ← Finset.prod_inv_distrib]
  calc
    _ = ∏ k ∈ insert t (innerBorderRoots m j), (k : ℝ) / |(k : ℝ) - (j : ℝ)| :=
      Finset.prod_congr rfl fun _ hk => inv_abs_linear_factor (hpos hk)
    _ ≤ ∏ k ∈ insert m (innerBorderRoots m j), (k : ℝ) / |(k : ℝ) - (j : ℝ)| := by
      rw [Finset.prod_insert ht', Finset.prod_insert hm']
      exact mul_le_mul_of_nonneg_right hratio (Finset.prod_nonneg (fun k _ => by positivity))
    _ ≤ (4 : ℝ) ^ m := innerBorderRatio_bound hj hjm

private theorem border_cardinal {m t : ℕ} (j : Fin m) (ht : m ≤ t) :
    ∃ q : ℝ[X], q.natDegree ≤ m ∧
      (∀ k : Fin (m + 1), q.eval (borderNode t k : ℝ) =
        if k = j.castSucc then q.eval (j.val : ℝ) else 0) ∧
      q.eval (j.val : ℝ) ≠ 0 ∧
      ((j.val + 1).factorial : ℝ) * |q.coeff (j.val + 1)| * |q.eval (j.val : ℝ)|⁻¹ ≤
        (16 : ℝ) ^ m := by
  let Y := insert t (innerBorderRoots m j.val)
  let Q := borderRootPoly Y
  let e := if j.val = 0 then (0 : ℕ) else 1
  let q := X ^ e * Q
  have hjm := j.isLt
  have hm : 0 < m := by omega
  have ht' : t ∉ innerBorderRoots m j.val := fun h => (not_lt_of_ge ht) (innerBorderRoots_mem.mp h).2.2
  have hYcard : Y.card + e = m := by
    rw [show Y = insert t (innerBorderRoots m j.val) from rfl, Finset.card_insert_of_notMem ht']
    exact innerBorderRoots_card j
  have hY₀ : 0 ∉ Y := by
    simp only [Y, mem_insert, innerBorderRoots_mem]
    omega
  have hYj : j.val ∉ Y := by
    simp only [Y, mem_insert, innerBorderRoots_mem]
    omega
  have hQne : Q.eval (j.val : ℝ) ≠ 0 := by
    unfold Q
    rw [borderRootPoly_eval]
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    have hk₀ : (k : ℝ) ≠ 0 := by
      exact_mod_cast (show k ≠ 0 from fun h => hY₀ (h ▸ hk))
    have hkj : (k : ℝ) ≠ j.val := by
      exact_mod_cast (show k ≠ j.val from fun h => hYj (h ▸ hk))
    rw [show (1 : ℝ) - (k : ℝ)⁻¹ * (j.val : ℝ) = ((k : ℝ) - j.val) / (k : ℝ) by
      field_simp]
    exact div_ne_zero (sub_ne_zero.mpr hkj) hk₀
  have hqdegree : q.natDegree ≤ m := by
    calc
      _ ≤ (X ^ e : ℝ[X]).natDegree + Q.natDegree := Polynomial.natDegree_mul_le
      _ ≤ e + Y.card := by simpa using add_le_add_left (borderRootPoly_degree Y) e
      _ = _ := by omega
  refine ⟨q, hqdegree, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = j.castSucc
    · subst k
      simp [borderNode, show j.val ≠ m by omega]
    · rw [if_neg hk, show q = X ^ e * Q from rfl, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X]
      by_cases hkₘ : k.val = m
      · have hmem : t ∈ Y := Finset.mem_insert_self _ _
        have ht₀ : t ≠ 0 := by omega
        simp [borderNode, hkₘ, Q, borderRootPoly_eval_at_root hmem ht₀]
      · rw [borderNode, if_neg hkₘ]
        have hkj : k.val ≠ j.val := fun h => hk (Fin.ext h)
        by_cases hk₀ : k.val = 0
        · have he : e = 1 := if_neg (by omega)
          simp [hk₀, he]
        · have hmem : k.val ∈ Y := Finset.mem_insert_of_mem
            (innerBorderRoots_mem.mpr ⟨hkj, hk₀, by have := k.isLt; omega⟩)
          rw [show Q.eval (k.val : ℝ) = 0 from borderRootPoly_eval_at_root hmem hk₀, mul_zero]
  · rw [show q = X ^ e * Q from rfl, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hj₀ : j.val = 0
    · have he : e = 0 := if_pos hj₀
      simpa [he] using hQne
    · exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hj₀)) hQne
  · have hYle : Y.card ≤ m := by omega
    by_cases hj₀ : j.val = 0
    · have he : e = 0 := if_pos hj₀
      have heval : Q.eval 0 = 1 := by simp [Q, borderRootPoly_eval]
      rw [show q = Q by simp [q, he], hj₀, Nat.cast_zero, heval, abs_one, inv_one, mul_one]
      exact (root_product_factorial_bound hYle hY₀ (0 + 1)).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    · have he : e = 1 := if_neg hj₀
      have hjR : (0 : ℝ) < j.val := by exact_mod_cast Nat.pos_of_ne_zero hj₀
      have hd : ((j.val : ℝ) + 1) * (j.val : ℝ)⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hjR]
        have hjone : (1 : ℝ) ≤ j.val := by exact_mod_cast Nat.pos_of_ne_zero hj₀
        linarith
      have hcoeff := root_product_factorial_bound hYle hY₀ j.val
      have htval := borderRootPoly_inv_eval_bound (Nat.pos_of_ne_zero hj₀) hjm ht
      rw [show q = X * Q by simp [q, he], Polynomial.coeff_X_mul, Polynomial.eval_mul,
        Polynomial.eval_X, abs_mul, abs_of_pos hjR, mul_inv, Nat.factorial_succ]
      push_cast
      calc
        _ = (((j.val : ℝ) + 1) * (j.val : ℝ)⁻¹) *
            ((j.val.factorial : ℝ) * |Q.coeff j.val|) * |Q.eval (j.val : ℝ)|⁻¹ := by ring
        _ ≤ 2 * (2 : ℝ) ^ m * (4 : ℝ) ^ m :=
          mul_le_mul (mul_le_mul hd hcoeff (by positivity) (by norm_num)) htval
            (by positivity) (by positivity)
        _ = 2 * (8 : ℝ) ^ m := by rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ (2 : ℝ) ^ m * (8 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right
            ((show (2 : ℝ) = 2 ^ (1 : ℕ) by norm_num).trans_le
              (pow_le_pow_right₀ (by norm_num) hm)) (by positivity)
        _ = (16 : ℝ) ^ m := by rw [← mul_pow]; norm_num

/-- A singleton shift is bounded by the empty border determinant times `16 ^ m`. -/
theorem frozenBorder_singleton_upper {m t : ℕ} (j : Fin m) (ht : m ≤ t) :
    (frozenBorder {j} t).det ≤ (16 : ℝ) ^ m * (frozenBorder (∅ : Finset (Fin m)) t).det := by
  obtain ⟨q, hdeg, hq, hqne, hbound⟩ := border_cardinal j ht
  let A := frozenBorder (∅ : Finset (Fin m)) t
  let u (i : Fin (m + 1)) : ℝ := (i.val.factorial : ℝ) * q.coeff i.val
  let b : Fin (m + 1) → ℝ := Pi.single j.succ (-1)
  have hu : u ᵥ* A = Pi.single j.castSucc (q.eval (j.val : ℝ)) := by
    funext k
    rw [Pi.single_apply, ← hq k]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
      ← Fin.sum_univ_eq_sum_range]
    unfold Matrix.vecMul dotProduct A
    refine Finset.sum_congr rfl fun i _ => ?_
    change u i * frozenBorder ∅ t i k = _
    rw [border_empty_apply]
    dsimp [u]
    field_simp
  have he : q.eval (j.val : ℝ) * (frozenBorder {j} t).det = A.det * (-u j.succ) := by
    rw [border_singleton_update, ← Matrix.cramer_apply]
    change q.eval (j.val : ℝ) * (A.cramer b) j.castSucc = _
    calc
      _ = (Pi.single j.castSucc (q.eval (j.val : ℝ))) ⬝ᵥ A.cramer b :=
        (single_dotProduct _ _ _).symm
      _ = u ⬝ᵥ (A *ᵥ A.cramer b) := by rw [dotProduct_mulVec, hu]
      _ = _ := by
        rw [Matrix.mulVec_cramer, dotProduct_smul, dotProduct_single]
        simp [smul_eq_mul]
  have hA : 0 ≤ A.det := border_empty_det_nonneg ht
  have habs := congrArg abs he
  simp only [abs_mul, abs_neg, abs_of_nonneg hA] at habs
  calc
    _ ≤ |(frozenBorder {j} t).det| := le_abs_self _
    _ = (|q.eval (j.val : ℝ)| * |(frozenBorder {j} t).det|) * |q.eval (j.val : ℝ)|⁻¹ := by
      rw [mul_comm |q.eval (j.val : ℝ)|, mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hqne), mul_one]
    _ = (((j.val + 1).factorial : ℝ) * |q.coeff (j.val + 1)| * |q.eval (j.val : ℝ)|⁻¹) *
        A.det := by
      rw [habs]
      simp only [u, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), Fin.val_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound hA

end
end FiniteJulia
