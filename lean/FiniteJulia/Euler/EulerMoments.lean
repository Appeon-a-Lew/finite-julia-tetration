import FiniteJulia.Euler.EulerFrozen
import FiniteJulia.Euler.EulerReduction

/-! Bounds on all real Euler moments of the positive-index weights, with
constants uniform in the finite system size. -/

open Finset
namespace FiniteJulia
noncomputable section

private theorem moment_power (j m : ℕ) :
    (3/4:ℝ)^j * (j:ℝ)^m ≤ (8:ℝ)^m * (m.factorial:ℝ) * (15/16:ℝ)^j := by
  have he : Real.exp (1/8) ≤ 5/4 := by
    apply (Real.exp_bound' (x := 1/8) (by norm_num) (by norm_num) (n := 1) (by decide)).trans
    norm_num
  have hp := (div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp (j * (1/8:ℝ)) (by positivity) m)
  rw [Real.exp_nat_mul] at hp
  calc
    _ = (3/4:ℝ)^j * 8^m * ((j:ℝ)*(1/8))^m := by
      rw [mul_assoc,← mul_pow]
      ring_nf
    _ ≤ (3/4:ℝ)^j * 8^m * ((5/4:ℝ)^j * (m.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_nonneg _) he j) (by positivity))) (by positivity)
    _ = _ := by
      rw [show (15/16:ℝ) = 3/4*(5/4) by norm_num,mul_pow]
      ring

/-- The powers j^m come from applying x d/dx to monomials. -/
theorem julia_euler_moments :
    ∃ B A : ℝ, 0 ≤ B ∧ 1 ≤ A ∧ ∀ (n m : ℕ) (x : ℝ), 0 < x → x < 1 →
      |∑ j ∈ (univ : Finset (Fin n)).filter (fun j => 0 < j.val),
        (weights n j:ℝ) * (j.val:ℝ)^m * x^j.val| ≤ B * A^m * (m.factorial:ℝ) := by
  obtain ⟨C,A,hC,hA,h⟩ := prefix_rows
  have hA0 := zero_lt_one.trans_le hA
  refine ⟨C*16,A*8,by positivity,by linarith,fun n m x hx hx1 => ?_⟩
  apply (euler_reduction m (fun s e => euler_frozen s e m hx hx1)).trans
  let f (j : Fin n) := (15/16:ℝ)^j.val
  have hf : ∑ j ∈ (univ : Finset (Fin n)).filter (fun j => 0 < j.val), f j ≤ 16 := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => by unfold f; positivity)).trans
    unfold f
    rw [Fin.sum_univ_eq_sum_range (fun j => (15/16:ℝ)^j)]
    apply ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num)).sum_le_tsum
      (range n) (fun _ _ => by positivity)).trans
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num)]
    norm_num
  let D := C * A^m * (8^m * (m.factorial:ℝ))
  have hD : 0 ≤ D := by unfold D; positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left hf hD).trans_eq
    (show D * 16 = C*16*(A*8)^m*(m.factorial:ℝ) by unfold D; rw [mul_pow]; ring))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  apply (mul_le_mul_of_nonneg_right (h n m j (mem_filter.mp hj).2) (by positivity)).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (moment_power j.val m) (by positivity : 0 ≤ C*A^m)).trans_eq
  unfold D f
  ring

end
end FiniteJulia
