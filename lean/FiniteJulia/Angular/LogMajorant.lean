import FiniteJulia.Strip.DiskDirichlet
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open Metric Polynomial Real Set

namespace FiniteJulia

/-- The positive logarithm of the polynomial norm on a smaller disk is
bounded by a multiple of its average on the larger circle. -/
theorem polynomial_log_majorant {r t : ℝ} (hr : 0 < r) (ht : r < t) (p : Polynomial ℂ)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    Real.log (max 1 ‖p.eval z‖) ≤ ((t + r) / (t - r)) *
      Real.circleAverage (fun w => Real.log (max 1 ‖p.eval w‖)) 0 t := by
  let f (w : ℂ) := Real.log (max 1 ‖p.eval w‖)
  have hpos (w : ℂ) : 0 < max 1 ‖p.eval w‖ := zero_lt_one.trans_le (le_max_left _ _)
  have hpC : Continuous p.eval := p.differentiable.continuous
  have hf : Continuous f := (continuous_const.max hpC.norm).log fun w => (hpos w).ne'
  have ht₀ : 0 < t := hr.trans ht
  obtain ⟨u, F, hu, huv, hF, hre, hnonneg, hmajor⟩ := disk_dirichlet_nonneg_bound
    (p := (0 : ℂ)) ht₀ hf.continuousOn (fun w _ => Real.log_nonneg (le_max_left _ _))
  let H (w : ℂ) := ‖p.eval w‖ * Real.exp (-u w)
  let Q (w : ℂ) := p.eval w * Complex.exp (-F w)
  have hHc : ContinuousOn H (closedBall (0 : ℂ) t) :=
    hpC.norm.continuousOn.mul (Real.continuous_exp.comp_continuousOn hu.neg)
  have hQa : DifferentiableOn ℂ Q (ball (0 : ℂ) t) :=
    p.differentiable.differentiableOn.mul (Complex.differentiable_exp.comp_differentiableOn
      hF.differentiableOn.neg)
  have hNorm (w : ℂ) (hw : w ∈ ball (0 : ℂ) t) : ‖Q w‖ = H w := by
    simp only [Q, H, norm_mul, Complex.norm_exp, Complex.neg_re, hre hw]
  have hBoundary (w : ℂ) (hw : w ∈ sphere (0 : ℂ) t) : H w ≤ 1 := by
    have hEq : u w = f w := huv hw
    change ‖p.eval w‖ * Real.exp (-u w) ≤ 1
    rw [hEq, show f w = Real.log (max 1 ‖p.eval w‖) from rfl, Real.exp_neg, Real.exp_log (hpos w)]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (hpos w).le)).trans_eq
      (mul_inv_cancel₀ (hpos w).ne')
  have hzCB : z ∈ closedBall (0 : ℂ) t := mem_closedBall_zero_iff.mpr (hz.trans ht.le)
  obtain ⟨m, hm, hmax⟩ := (isCompact_closedBall (0 : ℂ) t).exists_isMaxOn ⟨z, hzCB⟩ hHc
  have hmLe : H m ≤ 1 := by
    rcases (mem_closedBall.mp hm).eq_or_lt with hmSphere | hmBall
    · exact hBoundary m (mem_sphere.mpr hmSphere)
    · have hmOpen := mem_ball.mpr hmBall
      have hQmax : IsMaxOn (norm ∘ Q) (ball (0 : ℂ) t) m := by
        intro w hw
        change ‖Q w‖ ≤ ‖Q m‖
        rw [hNorm w hw, hNorm m hmOpen]
        exact hmax (ball_subset_closedBall hw)
      have hNormEq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
        (convex_ball (0 : ℂ) t).isPreconnected isOpen_ball hQa hmOpen hQmax
      have hEq : EqOn H (fun _ => H m) (ball (0 : ℂ) t) := by
        intro w hw
        simpa only [Function.comp_apply, Function.const_apply, hNorm w hw, hNorm m hmOpen] using
          hNormEq hw
      have hcl : closure (ball (0 : ℂ) t) = closedBall 0 t := closure_ball _ ht₀.ne'
      have hEqCl := hEq.of_subset_closure (hcl.symm ▸ hHc) continuousOn_const subset_closure Subset.rfl
      have htS : (t : ℂ) ∈ sphere (0 : ℂ) t := by
        rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]
      have htCl : (t : ℂ) ∈ closure (ball (0 : ℂ) t) := hcl ▸ sphere_subset_closedBall htS
      exact (hEqCl htCl).symm.trans_le (hBoundary _ htS)
  have hHz := (hmax hzCB).trans hmLe
  have hpLe : ‖p.eval z‖ ≤ Real.exp (u z) := by
    change ‖p.eval z‖ * Real.exp (-u z) ≤ 1 at hHz
    rw [Real.exp_neg] at hHz
    simpa only [one_mul] using (mul_inv_le_iff₀ (Real.exp_pos (u z))).mp hHz
  have hzBall : z ∈ ball (0 : ℂ) t := mem_ball_zero_iff.mpr (hz.trans_lt ht)
  have hLog : f z ≤ u z :=
    (Real.log_le_iff_le_exp (hpos z)).mpr (max_le (Real.one_le_exp (hnonneg z hzBall)) hpLe)
  exact hLog.trans (hmajor ht z (mem_closedBall_zero_iff.mpr hz))

end FiniteJulia
