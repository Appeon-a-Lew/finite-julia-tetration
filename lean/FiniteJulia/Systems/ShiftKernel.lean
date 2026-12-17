import FiniteJulia.Systems.JuliaMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import FiniteJulia.Basic

/-! A rank-two determinant calculation for the finite Julia system.
Column i contributes its shift in row i+1. This accounts for the offset
in the inverse entries considered below. -/

open Matrix
namespace FiniteJulia
noncomputable section
variable {n : ℕ}

def shiftEntry (i j : Fin n) : ℚ :=
  -(linearSystem (n + 1))⁻¹ i.castSucc j.succ

def varyShifts (i j : Fin n) (s t : ℚ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun r c => linearSystem (n + 1) r c -
    (if r = i.succ ∧ c = i.castSucc then s else 0) -
    (if r = j.succ ∧ c = j.castSucc then t else 0)

theorem det_varyShifts (h : (linearSystem (n + 1)).det ≠ 0) (i j : Fin n)
    (s t : ℚ) :
    (varyShifts i j s t).det = (linearSystem (n + 1)).det *
      ((1 + s * shiftEntry i i) * (1 + t * shiftEntry j j) -
        s * t * (shiftEntry i j * shiftEntry j i)) := by
  let M := linearSystem (n + 1)
  let U : Matrix (Fin (n + 1)) (Fin 2) ℚ :=
    fun r k => if r = (![i.succ,j.succ] k) then -1 else 0
  let V : Matrix (Fin 2) (Fin (n + 1)) ℚ :=
    fun k c => if c = (![i.castSucc,j.castSucc] k) then ![s,t] k else 0
  have he : varyShifts i j s t = M + U * V := by
    ext r c
    simp only [varyShifts, M, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, U, V,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, neg_mul, one_mul, ← ite_and]
    simp [sub_eq_add_neg, add_assoc, and_comm]
    split_ifs <;> simp
  have hv (k : Fin 2) (c : Fin (n + 1)) :
      (V * M⁻¹) k c = ![s,t] k * M⁻¹ (![i.castSucc,j.castSucc] k) c := by
    simp [Matrix.mul_apply,V,ite_mul]
  have hu (k l : Fin 2) :
      (V * M⁻¹ * U) k l = -(![s,t] k * M⁻¹ (![i.castSucc,j.castSucc] k)
        (![i.succ,j.succ] l)) := by
    simp [Matrix.mul_apply,U,mul_ite,hv]
  rw [he, Matrix.det_add_mul U V (isUnit_iff_ne_zero.mpr h), Matrix.det_fin_two]
  simp only [Matrix.add_apply,Matrix.one_apply,hu,Matrix.cons_val_zero,Matrix.cons_val_one,
    M,shiftEntry]
  congr 1
  norm_num
  ring

private lemma slope_nonneg {a b : ℚ} (h : ∀ x : ℚ, -1 ≤ x → 0 < a + x * b) :
    0 ≤ b := by
  by_contra! hb
  have ha : 0 < a := by simpa using h 0 (by norm_num)
  have hv := div_pos ha (neg_pos.mpr hb)
  have hn := h (a / (-b)) (le_trans (by norm_num) hv.le)
  rw [div_neg,neg_mul,div_mul_cancel₀ _ hb.ne] at hn
  linarith

/-- For a positive two-variable determinant on the entire nonnegative
weight orthant, the two diagonal entries are marginal probabilities and
the negative product of the two cross entries is their covariance. -/
theorem shiftEntry_bounds_of_pos (i j : Fin n) (hM : 0 < (linearSystem (n + 1)).det)
    (h : ∀ s t : ℚ, -1 ≤ s → -1 ≤ t → 0 < (varyShifts i j s t).det) :
    0 ≤ shiftEntry i i ∧ shiftEntry i i < 1 ∧
      |shiftEntry i j * shiftEntry j i| ≤ 1 / 4 := by
  let x := shiftEntry i i
  let y := shiftEntry j j
  let z := shiftEntry i j * shiftEntry j i
  let p := x * y - z
  have h₁ (s t : ℚ) (hs : -1 ≤ s) (ht : -1 ≤ t) :
      0 < 1 + s * x + t * y + s * t * p := by
    have H := h s t hs ht
    rw [det_varyShifts hM.ne'] at H
    have ht' := pos_of_mul_pos_right H hM.le
    convert ht' using 1
    dsimp [x,y,z,p]
    ring
  have ha (t : ℚ) (ht : -1 ≤ t) : 0 ≤ x + t * p := by
    apply slope_nonneg (a := 1 + t * y)
    intro s hs
    convert h₁ s t hs ht using 1
    ring
  have hb : 0 ≤ y + -1 * p := by
    apply slope_nonneg (a := 1 - x)
    intro t ht
    convert h₁ (-1) t (le_refl _) ht using 1
    ring
  have hp : 0 ≤ p := by
    by_contra! hneg
    have hnn := ha ((x + 1) / -p) (by
      have hx : 0 ≤ x := by simpa using ha 0 (by norm_num)
      exact le_trans (by norm_num) (div_pos (by linarith) (neg_pos.mpr hneg)).le)
    rw [div_neg,neg_mul,div_mul_cancel₀ _ hneg.ne] at hnn
    linarith
  have hc := ha (-1) le_rfl
  have hd := h₁ (-1) (-1) le_rfl le_rfl
  change 0 ≤ x ∧ x < 1 ∧ |z| ≤ 1 / 4
  refine ⟨by linarith, by linarith [h₁ (-1) 0 le_rfl (by norm_num)], abs_le.mpr ⟨?_,?_⟩⟩
  · change _ ≤ z
    unfold p at *
    rcases le_total x y with hxy|hyx
    · nlinarith [sq_nonneg (x - 1 / 2),mul_le_mul_of_nonneg_left hxy (by linarith : 0 ≤ x)]
    · nlinarith [sq_nonneg (y - 1 / 2),mul_le_mul_of_nonneg_right hyx (by linarith : 0 ≤ y)]
  · unfold p at *
    have hx : 0 ≤ x := by linarith
    have hy : 0 ≤ y := by linarith
    have hxy : x + y ≤ 2 := by
      linarith [h₁ (-1) 0 le_rfl (by norm_num),h₁ 0 (-1) (by norm_num) le_rfl]
    rcases le_total (x + y) 1 with hl|hg
    · nlinarith [sq_nonneg (x - y), pow_le_pow_left₀ (by linarith) hl 2]
    · have hl : 2 - x - y ≤ 1 := by linarith
      nlinarith [sq_nonneg (x - y), pow_le_pow_left₀ (by linarith) hl 2]

end
end FiniteJulia
