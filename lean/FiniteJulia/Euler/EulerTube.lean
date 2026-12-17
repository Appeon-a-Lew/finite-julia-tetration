import FiniteJulia.Germs.UniformEnvelope

open Filter Finset Topology
open scoped BigOperators

namespace FiniteJulia

/-- Factorial bounds on the Euler moments control complex exponential rescaling. -/
theorem exponential_strip {n : ℕ} {c : Fin n → ℝ} {B A x : ℝ}
    (hB : 0 ≤ B) (hA : 1 ≤ A)
    (h : ∀ m : ℕ, |∑ j : Fin n, c j * (j.val : ℝ) ^ m * x ^ j.val| ≤
      B * A ^ m * (m.factorial : ℝ)) {t : ℂ} (ht : ‖t‖ ≤ 1 / (2 * A)) :
    ‖∑ j : Fin n, (c j : ℂ) * ((x : ℂ) * Complex.exp t) ^ j.val‖ ≤ 2 * B := by
  let M (m : ℕ) : ℝ := ∑ j : Fin n, c j * (j.val : ℝ) ^ m * x ^ j.val
  let f (m : ℕ) : ℂ := (M m : ℂ) * t ^ m / (m.factorial : ℂ)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hsmall : A * ‖t‖ ≤ 1 / 2 := by
    calc
      _ ≤ A * (1 / (2 * A)) := mul_le_mul_of_nonneg_left ht hA₀.le
      _ = _ := by field_simp
  have hexp (j : Fin n) :
      HasSum (fun m : ℕ => (c j : ℂ) * (j.val : ℂ) ^ m * (x : ℂ) ^ j.val * t ^ m /
        (m.factorial : ℂ))
        ((c j : ℂ) * ((x : ℂ) * Complex.exp t) ^ j.val) := by
    rw [mul_pow, ← Complex.exp_nat_mul, Complex.exp_eq_exp_ℂ, ← mul_assoc]
    convert ((NormedSpace.expSeries_div_hasSum_exp ℂ ((j.val : ℂ) * t)).mul_left
      ((c j : ℂ) * (x : ℂ) ^ j.val)) using 1
    funext m
    rw [mul_pow]
    ring
  have hsum : HasSum f (∑ j : Fin n, (c j : ℂ) * ((x : ℂ) * Complex.exp t) ^ j.val) := by
    convert hasSum_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hexp j) using 1
    funext m
    dsimp [f, M]
    push_cast
    rw [Finset.sum_mul, Finset.sum_div]
  have hterm (m : ℕ) : ‖f m‖ ≤ B * (1 / 2 : ℝ) ^ m := by
    dsimp [f]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    calc
      _ ≤ (B * A ^ m * (m.factorial : ℝ)) * ‖t‖ ^ m / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (h m) (pow_nonneg (norm_nonneg _) _)) (by positivity)
      _ = B * (A * ‖t‖) ^ m := by
        rw [mul_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hA₀.le (norm_nonneg _)) hsmall _) hB
  apply le_of_tendsto' hsum.tendsto_sum_nat.norm
  intro N
  calc
    _ ≤ ∑ m ∈ range N, ‖f m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ range N, B * (1 / 2 : ℝ) ^ m := Finset.sum_le_sum fun m _ => hterm m
    _ = B * ∑ m ∈ range N, (1 / 2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) hB
    _ = _ := mul_comm _ _

end FiniteJulia
