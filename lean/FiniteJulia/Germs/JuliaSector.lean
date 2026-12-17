import FiniteJulia.Euler.EulerSector
import FiniteJulia.Euler.StableReduction
import FiniteJulia.Euler.StableFrozen
import FiniteJulia.Germs.LogSectorDisk
import FiniteJulia.Germs.UniformEnvelope

/-! Uniform bounds for the actual finite Julia polynomials on a family
of explicit regions reaching from the origin to 1. -/

namespace FiniteJulia
open Finset Complex
open scoped Real
noncomputable section

/-- Each entire test with bounded spaced Euler products acts boundedly
on the positive-index weights, with a constant independent of degree. -/
theorem julia_euler_test :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {B : ℝ} {f : ℂ → ℂ}, 0 ≤ B →
      Differentiable ℂ f →
      (∀ E : List ℕ, EulerSpaced (32/33) E → ∀ x : ℝ, 0 < x →
        |eulerApply E (fun y : ℝ => (f y).re) x| ≤ B) →
      |∑ j ∈ univ.filter (fun j : Fin n => 0 < j.val),
        (weights n j:ℝ) * (f (j.val:ℂ)).re| ≤ C * B := by
  obtain ⟨C,hC,h⟩ := stable_reduction
  refine ⟨C,hC,?_⟩
  intro n B f hB hf hb
  have ha : AnalyticOnNhd ℝ (fun y : ℝ => (f y).re) (Set.Ioi 0) :=
    fun x _ => analytic_real_of_entire hf x
  simpa only [Complex.ofReal_natCast] using
    h (n := n) _ hB (stable_frozen ha hB hb)

private theorem positive_sum_sector {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < π / 66) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (t : ℂ), |t.arg| ≤ θ →
      ‖∑ j ∈ univ.filter (fun j : Fin n => 0 < j.val),
        (weights n j : ℂ) * exp (-t) ^ j.val‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := julia_euler_test
  let a : ℝ := 32/33
  have ha : 0 < a := by unfold a; norm_num
  have hθa : θ + a * (π / 2) < π / 2 := by unfold a; linarith
  have hc := Real.cos_pos_of_mem_Ioo (x := θ + a * (π / 2)) ⟨by
    linarith [Real.pi_pos,mul_pos ha Real.pi_pos], hθa⟩
  let B := 32 * (1 + a / Real.cos (θ + a * (π / 2)))
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨C * B,by positivity,?_⟩
  intro n t ht
  let U := univ.filter (fun j : Fin n => 0 < j.val)
  let z := ∑ j ∈ U, (weights n j : ℂ) * exp (-t) ^ j.val
  let d := exp (-((z.arg:ℂ)*I))
  have hd : ‖d‖ ≤ 1 := by simp [d,norm_exp]
  have hz : (d*z).re = ‖z‖ := by
    have he : d * z = (‖z‖:ℂ) := by
      unfold d
      have he := (norm_mul_exp_arg_mul_I z).symm
      rw [exp_neg, show (exp ((z.arg:ℂ)*I))⁻¹ * z = _ from congrArg ((exp ((z.arg:ℂ)*I))⁻¹ * ·) he]
      dsimp only
      rw [mul_left_comm, inv_mul_cancel₀ (exp_ne_zero _), mul_one]
    rw [he, ofReal_re]
  have hs : (d*z).re = ∑ j ∈ U, (weights n j:ℝ) * (laplaceTest d t (j.val:ℂ)).re := by
    unfold z
    rw [mul_sum, re_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm d, ← exp_nat_mul, show (j.val:ℂ) * (-t) = -(t*j.val) by ring]
    rw [← ofReal_ratCast, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rfl
  have hh := h (n := n) hB (laplaceTest_diff d t) (fun _ he _ hx =>
    eulerApply_laplace ha hθ hθa ht hd he hx)
  rw [← show (d*z).re = _ from hs, hz, abs_of_nonneg (norm_nonneg _)] at hh
  exact hh

/-- A uniform bound on every closed subsector of |arg t| < π/66 in
the variable z = exp(-t), including t = 0. -/
theorem julia_uniform_sector {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < π / 66) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (t : ℂ), |t.arg| ≤ θ → ‖juliaEval n (exp (-t))‖ ≤ C := by
  obtain ⟨B,hB,h⟩ := positive_sum_sector hθ hθ'
  obtain ⟨D,hD,hsmall⟩ := julia_weight_uniform_small
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  refine ⟨1 + (B + D),by linarith,?_⟩
  intro n t ht
  let z := exp (-t)
  have htre : 0 ≤ t.re := by
    rw [← norm_mul_cos_arg]
    exact mul_nonneg (norm_nonneg _) (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [(abs_le.mp ht).1, Real.pi_pos],by linarith [(abs_le.mp ht).2, Real.pi_pos]⟩)
  have hz : ‖z‖ ≤ 1 := by rw [norm_exp,neg_re,Real.exp_le_one_iff]; exact neg_nonpos.mpr htre
  let P : Finset (Fin n) := Finset.univ.filter (fun j => 0 < j.val)
  let Z : Finset (Fin n) := Finset.univ.filter (fun j => ¬ 0 < j.val)
  have hstrip := h n t ht
  have hZ (j : Fin n) (hj : j ∈ Z) : j.val = 0 :=
    Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hj).2
  have hZcard : Z.card ≤ 1 := Finset.card_le_one.mpr
    (fun j hj k hk => Fin.ext ((hZ j hj).trans (hZ k hk).symm))
  have hzero : ‖∑ j ∈ Z, (weights n j : ℂ) * z ^ j.val‖ ≤ D := by
    calc
      _ ≤ ∑ j ∈ Z, ‖(weights n j : ℂ) * z ^ j.val‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Z, D := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj₀ := hZ j hj
        rw [hj₀, pow_zero, mul_one, Complex.norm_ratCast]
        exact hsmall n j (by omega)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_of_le_one_left hD₀ (by exact_mod_cast hZcard)
  have hsum : ‖∑ j : Fin n, (weights n j : ℂ) * z ^ j.val‖ ≤ B + D := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => 0 < j.val)
      (fun j => (weights n j : ℂ) * z ^ j.val)]
    change ‖(∑ j ∈ P, (weights n j : ℂ) * z ^ j.val) +
      (∑ j ∈ Z, (weights n j : ℂ) * z ^ j.val)‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add hstrip hzero)
  have heval : juliaEval n z = 1 + z * ∑ j : Fin n, (weights n j : ℂ) * z ^ j.val := by
    rw [juliaEval, juliaPoly, fromTail_eval, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]
    ring
  change ‖juliaEval n z‖ ≤ _
  rw [heval]
  apply (norm_add_le _ _).trans
  rw [norm_one, norm_mul]
  simpa only [one_mul] using add_le_add_left (mul_le_mul hz hsum (norm_nonneg _) zero_le_one) 1

/-- In particular, every disk of radius strictly below exp(-66) admits
a degree-independent bound. -/
theorem julia_uniform_explicit_disk {c : ℝ} (hc : 66 < c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ Real.exp (-c) → ‖juliaEval n z‖ ≤ C := by
  have hp : 0 < c := by linarith
  obtain ⟨C,hC,h⟩ := julia_uniform_sector (θ := π/c) (by positivity)
    (div_lt_div_of_pos_left Real.pi_pos (by norm_num) hc)
  refine ⟨C,hC,?_⟩
  intro n z hz
  by_cases hz0 : z = 0
  · rw [hz0,juliaEval,(juliaPoly_system n).2.1,norm_one]
    exact hC
  simpa only [neg_neg,exp_log hz0] using h n _ (log_arg_le hz0 hp hz)

end
end FiniteJulia
