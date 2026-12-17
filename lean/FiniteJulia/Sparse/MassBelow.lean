import FiniteJulia.Sparse.CardinalMass
import FiniteJulia.Sparse.SparseBelow
import FiniteJulia.Sparse.BelowProduct
import FiniteJulia.Coefficients.DefectMoment

/-! An estimate at earlier integer nodes, uniform in the system size. -/
open Finset
namespace FiniteJulia
noncomputable section

theorem cardinalMass_below :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (j : Fin n) (x : ℕ), 0 < x → x ≤ j.val →
      cardinalMass j x ≤ C^j.val := by
  obtain ⟨D,hD,hd⟩ := below_product_bound
  obtain ⟨K,hK,hk⟩ := prefix_factorial_bound
  have hD0 := zero_lt_one.trans_le hD
  have hK0 := zero_lt_one.trans_le hK
  let C := Real.exp 1 * D
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hD
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨C*K,one_le_mul_of_one_le_of_one_le hC hK,fun n j x hx hxj => ?_⟩
  rcases hxj.eq_or_lt with rfl|hlt
  · exact (cardinalMass_self_le_one j).trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC hK))
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((hk n).trans (le_self_pow₀ hK (by omega : j.val ≠ 0))) (by positivity : 0 ≤ C^j.val))
  rw [← frozenAverage_mul]
  apply cardinalMass_le_average _ _ _ (fun s => by positivity)
  intro s hjs ht
  let Y := (otherNodes s j).erase 0
  have hY := not_mem_otherNodes s j
  have hP := hd j.val x Y hx hlt (fun h => hY (mem_of_mem_erase h))
    (fun k h => Nat.pos_of_ne_zero (mem_erase.mp h).1)
  have hb := sparse_lift_below (by omega : 2 ≤ j.val) hY (cardinalNumerator_zero s j)
    (cardinalNumerator_sparse hjs ht) (cardinalNumerator_grid hjs) hx hlt
  have hdet := frozen_det_nonneg s
  rw [cardinalNumerator_node j j hjs, if_pos rfl,abs_of_nonneg hdet] at hb
  apply hb.trans
  have hcost : (j.val:ℝ)^(prefixDefect s) ≤
      Real.exp 1 ^ j.val * ((prefixDefect s).factorial:ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
    exact (div_le_iff₀ (by positivity)).mp
      (Real.pow_div_factorial_le_exp j.val (Nat.cast_nonneg j.val) _)
  have hp : 0 ≤ ∏ k ∈ Y, |(k : ℝ) ^ (33 / 32 : ℝ) - (x : ℝ) ^ (33 / 32 : ℝ)| /
      |(k : ℝ) ^ (33 / 32 : ℝ) - (j.val : ℝ) ^ (33 / 32 : ℝ)| :=
    prod_nonneg fun _ _ => by positivity
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hcost hdet) hP hp (by positivity)).trans_eq
  dsimp [C]
  rw [mul_pow]
  ring

end
end FiniteJulia
