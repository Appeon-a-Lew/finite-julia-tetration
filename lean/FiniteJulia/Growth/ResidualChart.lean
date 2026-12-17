import FiniteJulia.Estimates.DiskEstimate
import FiniteJulia.Estimates.MaxSchwarz

open Filter Metric Set
open scoped Topology

namespace FiniteJulia

/-- A chart fixing the origin retains the vanishing order of the Julia residual.
A bound on the unit circle therefore gives power decay inside the chart disk. -/
theorem residual_chart_bound {X : ℂ → ℂ} (hx : DiffContOnCl ℂ X (ball 0 1))
    (hx0 : X 0 = 0) {n : ℕ} {B : ℝ}
    (hb : ∀ w ∈ sphere (0 : ℂ) 1, ‖residual (juliaEval n) (X w)‖ ≤ B)
    {w : ℂ} (hw : ‖w‖ < 1) :
    ‖residual (juliaEval n) (X w)‖ ≤ B * ‖w‖ ^ n := by
  obtain ⟨_, _, g, hg, hfactor⟩ := juliaPoly_system n
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hN := isOpen_ball.mem_nhds h0
  have hdX := hx.differentiableAt isOpen_ball h0
  have hdSlope : DifferentiableAt ℂ (dslope X 0) 0 :=
    ((Complex.differentiableOn_dslope hN).mpr hx.differentiableOn).differentiableAt hN
  have hdg : DifferentiableAt ℂ (fun v => g (X v)) 0 :=
    (hx0 ▸ hg.differentiableAt).comp 0 hdX
  have hcomp : Differentiable ℂ (residual (juliaEval n)) := by
    unfold juliaEval residual
    fun_prop
  have hnorm (v : ℂ) (hv : v ∈ frontier (ball (0 : ℂ) 1)) : ‖id v‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hv)
  refine norm_le_mul_norm_pow_of_boundary (φ := id) isOpen_ball isBounded_ball h0
    (hcomp.comp_diffContOnCl hx) differentiable_id.diffContOnCl rfl
    (by simp) (fun _ _ hv => hv) hnorm ((hdSlope.pow n).mul hdg) ?_
    (fun v hv => hb v (frontier_ball_subset_sphere hv)) (mem_ball_zero_iff.mpr hw)
  have ht : Tendsto X (𝓝 0) (𝓝 0) := by simpa only [hx0] using hdX.continuousAt.tendsto
  filter_upwards [ht.eventually hfactor] with v hv
  have he : v * dslope X 0 v = X v := by
    simpa only [sub_zero, smul_eq_mul, hx0] using sub_smul_dslope X 0 v
  change residual (juliaPoly n).eval (X v) = v ^ n * (dslope X 0 v ^ n * g (X v))
  rw [hv, ← mul_assoc, ← mul_pow, he]

end FiniteJulia
