import FiniteJulia.Sparse.CardinalMass
import Mathlib.Analysis.SpecialFunctions.Exp

/-! An exponentially favorable weight change from freeing a pivot
with a small normalized diagonal interpolation coefficient. -/
open Finset
namespace FiniteJulia
noncomputable section

private theorem pivot_factorial (j : ℕ) (hj : 12 ≤ j) :
    ((j+1).factorial:ℝ) / (j:ℝ)^(j+1) * Real.exp ((j:ℝ)/4) ≤
      Real.exp (-(j:ℝ)/8) := by
  have h : (12:ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0:ℝ) < j := by linarith
  let f (i : ℕ) : ℝ := ((i:ℝ)+1)/j - 1
  have hsum : (∑ i ∈ range (j+1), (i:ℝ))*2 = ((j:ℝ)+1)*j := by
    have he := sum_range_id_mul_two (j+1)
    rw [Nat.add_sub_cancel] at he
    have he' := congrArg (Nat.cast : ℕ → ℝ) he
    push_cast at he'
    exact he'
  have he : (∑ i ∈ range (j+1), f i) + (j:ℝ)/4 ≤ -(j:ℝ)/8 := by
    dsimp [f]
    rw [sum_sub_distrib,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,
      Nat.cast_one,mul_one]
    field_simp
    nlinarith
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  calc
    _ = (∏ i ∈ range (j+1), ((i:ℝ)+1)/(j:ℝ)) * Real.exp ((j:ℝ)/4) := by
      simp only [prod_div_distrib,prod_const,card_range,Nat.cast_add,Nat.cast_one]
    _ ≤ (∏ i ∈ range (j+1), Real.exp (f i)) * Real.exp ((j:ℝ)/4) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      refine prod_le_prod (fun i _ => by positivity) (fun i _ => ?_)
      simpa only [f,sub_add_cancel] using Real.add_one_le_exp (f i)
    _ ≤ _ := by rw [← Real.exp_sum,← Real.exp_add]; exact Real.exp_le_exp.mpr he

theorem pivot_discount {n m : ℕ} {s : Finset (Fin n)} {j : Fin n} (hm : 12 ≤ m)
    (hj : m ≤ j.val) (ht : j.val+1 < n)
    (hb : |(cardinalNumerator s j).coeff (j.val+1)| * (j.val:ℝ)^(j.val+1) ≤
      (frozen s).det * Real.exp ((j.val:ℝ)/4)) :
    Real.exp ((m:ℝ)/8) * (frozen (insert j s)).det ≤ (frozen s).det := by
  have hj₀ : (0:ℝ) < j.val := by exact_mod_cast (show 0 < j.val by omega)
  have he := congrArg abs (frozen_diagonal_coeff s j ht)
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ ((j.val+1).factorial:ℝ)),
    abs_of_nonneg (frozen_det_nonneg _)] at he
  have hdet := frozen_det_nonneg s
  have hfac := pivot_factorial j.val (hm.trans hj)
  have he' : (frozen (insert j s)).det ≤ (frozen s).det * Real.exp (-(j.val:ℝ)/8) := by
    rw [← he]
    apply le_trans _ (mul_le_mul_of_nonneg_left hfac hdet)
    apply le_trans _ (le_of_eq (by ring :
      (((j.val+1).factorial:ℝ) / (j.val:ℝ)^(j.val+1)) *
        ((frozen s).det * Real.exp ((j.val:ℝ)/4)) = _))
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity))
    field_simp
    exact le_rfl
  apply (mul_le_mul_of_nonneg_left he' (Real.exp_nonneg _)).trans
  rw [mul_left_comm,← Real.exp_add]
  apply mul_le_of_le_one_right hdet
  rw [Real.exp_le_one_iff]
  have hm' : (m:ℝ) ≤ j.val := by exact_mod_cast hj
  linarith

end
end FiniteJulia
