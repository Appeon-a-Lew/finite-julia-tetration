import FiniteJulia.Coefficients.ExponentialEnvelope
import FiniteJulia.Germs.JuliaSector
import FiniteJulia.Estimates.MaxSchwarz

open Filter Metric Set Topology

namespace FiniteJulia

/-- An explicit order-of-vanishing bound for the Julia residual on a disk. -/
theorem residual_ball_bound {t : ℝ} (ht : 0 < t) (n : ℕ) {z : ℂ} (hz : ‖z‖ < t) :
    ‖residual (juliaEval n) z‖ ≤ 2 * (1 + Real.exp t) * ((1 + 2 * Real.exp t) * ‖z‖ / t)^n := by
  let D := ball (0 : ℂ) t
  let φ (w : ℂ) := w / (t : ℂ)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hφder (w : ℂ) : HasDerivAt φ (1 / (t : ℂ)) w :=
    (hasDerivAt_id w).div_const _
  have hφdiff : Differentiable ℂ φ := fun w => (hφder w).differentiableAt
  have hφ : DiffContOnCl ℂ φ D := hφdiff.diffContOnCl
  have hφ₀ : φ 0 = 0 := zero_div _
  have hφ₁ : deriv φ 0 ≠ 0 := by rw [(hφder 0).deriv]; exact one_div_ne_zero htC
  have hφne (w : ℂ) (_ : w ∈ D) (hw : w ≠ 0) : φ w ≠ 0 := div_ne_zero hw htC
  have hφnorm (w : ℂ) : ‖φ w‖ = ‖w‖ / t := by
    rw [show φ w = w / (t : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
  have hsphere (w : ℂ) (hw : w ∈ frontier D) : ‖w‖ = t :=
    mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw)
  have hφboundary (w : ℂ) (hw : w ∈ frontier D) : ‖φ w‖ = 1 := by
    rw [hφnorm, hsphere w hw, div_self ht.ne']
  obtain ⟨_, _, g, hg, hfactor⟩ := juliaPoly_system n
  have hd : Differentiable ℂ (residual (juliaEval n)) := by
    change Differentiable ℂ (residual (juliaPoly n).eval)
    unfold residual
    fun_prop
  have hbound (w : ℂ) (hw : w ∈ frontier D) :
      ‖residual (juliaEval n) w‖ ≤ 2 * (1 + Real.exp t) * (1 + 2 * Real.exp t)^n := by
    have hr₁ : 1 ≤ Real.exp t := Real.one_le_exp ht.le
    have hnorm (x : ℂ) (hx : ‖x‖ ≤ Real.exp t) :
        ‖juliaEval n x‖ ≤ 2 * (1 + 2 * Real.exp t)^n :=
      (norm_julia_binomial n hr₁ hx).trans (sub_le_self _ zero_le_one)
    have he : ‖Complex.exp w‖ ≤ Real.exp t := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans (hsphere w hw).le)
    have hen : ‖Complex.exp (-w)‖ ≤ Real.exp t := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm (-w)).trans
        (by rw [norm_neg, hsphere w hw]))
    have hw' : ‖w‖ ≤ Real.exp t := by rw [hsphere w hw]; linarith [Real.add_one_le_exp t]
    rw [residual]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    calc
      _ ≤ Real.exp t * (2 * (1 + 2 * Real.exp t)^n) + 2 * (1 + 2 * Real.exp t)^n :=
        add_le_add (mul_le_mul hen (hnorm _ he) (norm_nonneg _) (Real.exp_nonneg _))
          (hnorm _ hw')
      _ = _ := by ring
  have h := norm_le_mul_norm_pow_of_boundary (D := D) isOpen_ball Metric.isBounded_ball
    (mem_ball_self ht) hd.diffContOnCl hφ hφ₀ hφ₁ hφne hφboundary hg.differentiableAt
    hfactor hbound (mem_ball_zero_iff.mpr hz)
  rw [hφnorm] at h
  simpa only [mul_assoc, ← mul_pow, mul_div_assoc] using h

/-- The positive-sector bound transfers through the Julia residual to a
negative sector of explicit radius. -/
theorem julia_uniform_negative_sector {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 66) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ z : ℂ, ‖z‖ ≤ 1 / (1 + 2 * Real.exp 1) →
      |(-z).arg| ≤ θ → ‖juliaEval n z‖ ≤ C := by
  obtain ⟨C, hC, hsector⟩ := julia_uniform_sector hθ hθ'
  refine ⟨Real.exp 1 * C + 2 * (1 + Real.exp 1), ?_, ?_⟩
  · have h := Real.exp_nonneg 1
    nlinarith [mul_nonneg h (sub_nonneg.mpr hC)]
  intro n z hz ha
  have hG : 0 < 1 + 2 * Real.exp 1 := by positivity
  have hz1 : ‖z‖ < 1 := hz.trans_lt (by
    apply (div_lt_one hG).mpr
    linarith [Real.exp_pos 1])
  have hbase : (1 + 2 * Real.exp 1) * ‖z‖ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hG).mp hz
  have hres := residual_ball_bound zero_lt_one n hz1
  rw [div_one] at hres
  have hres' : ‖residual (juliaEval n) z‖ ≤ 2 * (1 + Real.exp 1) :=
    hres.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) hbase))
  have heval : ‖juliaEval n (Complex.exp z)‖ ≤ C := by
    simpa only [neg_neg] using hsector n (-z) ha
  have hexp : ‖Complex.exp (-z)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm (-z)).trans (by rw [norm_neg]; exact hz1.le))
  calc
    _ = ‖Complex.exp (-z) * juliaEval n (Complex.exp z) - residual (juliaEval n) z‖ := by
      rw [residual, sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans (by
      rw [norm_mul]
      exact add_le_add (mul_le_mul hexp heval (norm_nonneg _) (Real.exp_nonneg _)) hres')

end FiniteJulia
