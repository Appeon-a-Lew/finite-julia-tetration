import FiniteJulia.Estimates.Contours
import FiniteJulia.Systems.JuliaJets
import FiniteJulia.Estimates.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Data.Real.Sqrt

open Filter Function Polynomial Set
open scoped Asymptotics Topology

namespace FiniteJulia

noncomputable section

/-- Compact-uniform convergence of polynomials on a ball implies convergence
of every fixed Taylor coefficient at its center. -/
theorem coeff_tendsto_of_uniformOn_compacts {q : ℕ → Polynomial ℂ} {P : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R)
    (h : ∀ S : Set ℂ, IsCompact S → S ⊆ Metric.ball 0 R →
      TendstoUniformlyOn (fun n => (q n).eval) P atTop S)
    (j : ℕ) :
    Tendsto (fun n => (q n).coeff j) atTop (𝓝 (iteratedDeriv j P 0 / (j.factorial : ℂ))) := by
  have hderiv (k : ℕ) : TendstoLocallyUniformlyOn (fun n => (derivative^[k] (q n)).eval)
      (iteratedDeriv k P) atTop (Metric.ball 0 R) := by
    induction k with
    | zero =>
      simpa only [Function.iterate_zero_apply, iteratedDeriv_zero] using
        (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mpr
          (fun S hsub hcompact => h S hcompact hsub)
    | succ k ih =>
      have hd : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (derivative^[k] (q n)).eval
          (Metric.ball 0 R) :=
        Eventually.of_forall fun n => (derivative^[k] (q n)).differentiable.differentiableOn
      have heq (p : Polynomial ℂ) : deriv p.eval = p.derivative.eval := by
        funext x
        exact p.deriv
      simpa only [Function.comp_def, Function.iterate_succ_apply', heq, iteratedDeriv_succ] using
        ih.deriv hd Metric.isOpen_ball
  have heval (p : Polynomial ℂ) : (derivative^[j] p).eval 0 / (j.factorial : ℂ) = p.coeff j := by
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, Nat.zero_add, Nat.descFactorial_self,
      nsmul_eq_mul]
    have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    exact (div_eq_iff hf).mpr (mul_comm _ _)
  simpa only [heval] using ((hderiv j).tendsto_at (Metric.mem_ball_self hR)).div_const (j.factorial : ℂ)

theorem circleMax_nonneg (p : Polynomial ℂ) (R : ℝ) : 0 ≤ circleMax p R := by
  apply Real.sSup_nonneg
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg _

/-- On the circle of radius `R`, the norm of each monomial is its coefficient
norm times the corresponding power of `R`. -/
theorem circleMax_le_weighted_coeff_sum {p : Polynomial ℂ} {n : ℕ} {R : ℝ}
    (hd : p.natDegree ≤ n) (hR : 0 ≤ R) :
    circleMax p R ≤ ∑ j ∈ Finset.range (n + 1), ‖p.coeff j‖ * R ^ j := by
  apply Real.sSup_le
  · rintro _ ⟨z, hz, rfl⟩
    change ‖p.eval z‖ ≤ _
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    simpa [norm_mul, norm_pow, mem_sphere_zero_iff_norm.mp hz] using
      norm_sum_le (Finset.range (n + 1)) (fun j => p.coeff j * z ^ j)
  · exact Finset.sum_nonneg fun _ _ => by positivity

/-- The weighted sum-of-squares estimate follows from Cauchy–Schwarz. -/
theorem circleMax_le_weighted_coeff_l2 {p : Polynomial ℂ} {n : ℕ} {R : ℝ}
    (hd : p.natDegree ≤ n) (hR : 0 ≤ R) :
    circleMax p R ≤ Real.sqrt (n + 1) *
      Real.sqrt (∑ j ∈ Finset.range (n + 1), (‖p.coeff j‖ * R ^ j) ^ 2) := by
  apply (circleMax_le_weighted_coeff_sum hd hR).trans
  simpa using Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (n + 1))
    (fun _ => 1) (fun j => ‖p.coeff j‖ * R ^ j)

private theorem eventually_circleMax_le_linear {q : ℕ → Polynomial ℂ} {R C : ℝ}
    (hR : 0 ≤ R) (hd : ∀ n, (q n).natDegree ≤ n)
    (h : ∀ᶠ n in atTop, ∀ j ≤ n, ‖(q n).coeff j‖ * R ^ j ≤ C) :
    ∀ᶠ n : ℕ in atTop, circleMax (q n) R ≤ (2 * C) * n := by
  filter_upwards [h, eventually_ge_atTop 1] with n hcoeff hn
  have hC : 0 ≤ C := (by positivity : 0 ≤ ‖(q n).coeff 0‖ * R ^ 0).trans
    (hcoeff 0 (Nat.zero_le n))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    circleMax (q n) R ≤ ∑ j ∈ Finset.range (n + 1), ‖(q n).coeff j‖ * R ^ j :=
      circleMax_le_weighted_coeff_sum (hd n) hR
    _ ≤ ∑ _j ∈ Finset.range (n + 1), C :=
      Finset.sum_le_sum fun j hj => hcoeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (↑n + 1) * C := by simp
    _ ≤ (2 * C) * n := by nlinarith

/-- A uniform bound on the weighted coefficients gives linear growth of the
circle maxima. -/
theorem circleMax_isBigO_of_weighted_coeff_bound {q : ℕ → Polynomial ℂ} {R C : ℝ}
    (hR : 0 ≤ R) (hd : ∀ n, (q n).natDegree ≤ n)
    (h : ∀ᶠ n in atTop, ∀ j ≤ n, ‖(q n).coeff j‖ * R ^ j ≤ C) :
    (fun n => circleMax (q n) R) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨2 * C, (eventually_circleMax_le_linear hR hd h).mono (fun n hn => ?_)⟩
  simpa only [Real.norm_of_nonneg (circleMax_nonneg _ _), Real.norm_of_nonneg (Nat.cast_nonneg n)]
    using hn

/-- Weighted coefficient bounds suffice for the growth hypothesis of the
contour convergence theorem whenever the exponent exceeds one. -/
theorem circleMax_growth_of_weighted_coeff_bound {q : ℕ → Polynomial ℂ} {R C r : ℝ}
    (hr : 1 < r) (hR : 0 ≤ R) (hd : ∀ n, (q n).natDegree ≤ n)
    (h : ∀ᶠ n in atTop, ∀ j ≤ n, ‖(q n).coeff j‖ * R ^ j ≤ C) :
    Tendsto (fun n : ℕ => circleMax (q n) R / (n : ℝ) ^ r) atTop (𝓝 0) :=
  linear_growth hr (fun n => circleMax_nonneg (q n) R) (2 * C)
    (eventually_circleMax_le_linear hR hd h)

/-- An eventual bound on the weighted rational entries gives the contour
growth hypothesis for the normalized Julia polynomials. -/
theorem juliaPoly_circleMax_growth_of_weighted_bound {R C r : ℝ}
    (hr : 1 < r) (hR : 0 ≤ R)
    (h : ∀ᶠ n in atTop, ∀ j : Fin n, |(weights n j : ℝ)| * R ^ (j.val + 1) ≤ C) :
    Tendsto (fun n : ℕ => circleMax (juliaPoly n) R / (n : ℝ) ^ r) atTop (𝓝 0) := by
  apply circleMax_growth_of_weighted_coeff_bound (C := max 1 C) hr hR
  · exact fun _ => fromTail_degree _
  · filter_upwards [h] with n hweight j hj
    cases j with
    | zero =>
      have hcoeff : (juliaPoly n).coeff 0 = 1 := by
        simp [juliaPoly, coeff_zero_eq_eval_zero]
      simp [hcoeff]
    | succ j =>
      let i : Fin n := ⟨j, by omega⟩
      have hcoeff : (juliaPoly n).coeff (j + 1) = (weights n i : ℂ) := fromTail_coeff _ i
      simpa [Nat.succ_eq_add_one, hcoeff, Complex.norm_ratCast, i] using
        (hweight i).trans (le_max_right 1 C)

end

end FiniteJulia
