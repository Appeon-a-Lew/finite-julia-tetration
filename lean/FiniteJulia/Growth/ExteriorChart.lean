import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Pow

open Finset Metric Polynomial Set

namespace FiniteJulia

/-- The restriction of a chart to the closed exterior disk, normalized by
inversion so that its possible pole at infinity is at most simple. -/
def ExteriorChart (Y : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (ball 0 1) ∧ ∀ w : ℂ, 1 ≤ ‖w‖ → Y w = w * g w⁻¹

private theorem inv_mem_closed_unit_ball {w : ℂ} (hw : 1 ≤ ‖w‖) :
    w⁻¹ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_inv]
  exact inv_le_one_of_one_le₀ hw

/-- An exterior chart is continuous up to the unit circle. -/
theorem ExteriorChart.continuousOn {Y : ℂ → ℂ} (hY : ExteriorChart Y) :
    ContinuousOn Y {w | 1 ≤ ‖w‖} := by
  obtain ⟨g, hg, he⟩ := hY
  have hi : ContinuousOn (fun w : ℂ => w⁻¹) {w | 1 ≤ ‖w‖} :=
    continuous_id.continuousOn.inv₀ fun w hw =>
      norm_ne_zero_iff.mp (zero_lt_one.trans_le hw).ne'
  have hc : ContinuousOn (fun w : ℂ => g w⁻¹) {w | 1 ≤ ‖w‖} :=
    hg.continuousOn_ball.comp hi (fun _ hw => inv_mem_closed_unit_ball hw)
  exact (continuous_id.continuousOn.mul hc).congr fun w hw => he w hw

/-- A polynomial on an exterior chart grows away from the unit circle by at
most the radial factor given by its degree. -/
theorem ExteriorChart.bound {Y : ℂ → ℂ} (hY : ExteriorChart Y)
    {p : Polynomial ℂ} {n : ℕ} (hp : p.natDegree ≤ n) {C : ℝ}
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, ‖p.eval (Y z)‖ ≤ C) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖p.eval (Y w)‖ ≤ ‖w‖^n * C := by
  obtain ⟨g, hg, he⟩ := hY
  let F (v : ℂ) := ∑ k ∈ range (n + 1), p.coeff k * v^(n - k) * g v^k
  have hF : DiffContOnCl ℂ F (ball 0 1) := by
    apply DiffContOnCl.mk_ball
    · apply DifferentiableOn.fun_sum
      intro k _
      have hc : DifferentiableOn ℂ (fun _ : ℂ => p.coeff k) (ball 0 1) := differentiableOn_const _
      exact (hc.mul (differentiableOn_id.pow _)).mul
        (hg.differentiableOn.pow _)
    · apply continuousOn_finset_sum
      intro k _
      exact (continuousOn_const.mul (continuous_id.continuousOn.pow _)).mul
        (hg.continuousOn_ball.pow _)
  have hFeq {v : ℂ} (hv : v ≠ 0) (hvinv : 1 ≤ ‖v⁻¹‖) :
      F v = v^n * p.eval (Y v⁻¹) := by
    rw [he _ hvinv, inv_inv, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hpow : v^n * v⁻¹^k = v^(n - k) := by
      calc
        _ = (v^(n - k) * v^k) * v⁻¹^k := by rw [← pow_add, Nat.sub_add_cancel hkn]
        _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, mul_one]
    change p.coeff k * v^(n - k) * g v^k = _
    calc
      _ = (v^n * v⁻¹^k) * (p.coeff k * g v^k) := by rw [hpow]; ring
      _ = _ := by rw [mul_pow]; ring
  have hmax : ‖F w⁻¹‖ ≤ C := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hF
    · intro v hv
      have hvnorm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hv)
      have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (hvnorm.trans_ne one_ne_zero)
      have hvinv : ‖v⁻¹‖ = 1 := by rw [norm_inv, hvnorm, inv_one]
      rw [hFeq hv₀ hvinv.ge, norm_mul, norm_pow, hvnorm, one_pow, one_mul]
      exact hb _ (mem_sphere_zero_iff_norm.mpr hvinv)
    · rw [closure_ball _ one_ne_zero]
      exact inv_mem_closed_unit_ball hw
  have hwpos := zero_lt_one.trans_le hw
  have hw₀ : w ≠ 0 := norm_ne_zero_iff.mp hwpos.ne'
  rw [hFeq (inv_ne_zero hw₀) (by rwa [inv_inv]), inv_inv, norm_mul, norm_pow, norm_inv, inv_pow]
    at hmax
  calc
    ‖p.eval (Y w)‖ = ‖w‖^n * ((‖w‖^n)⁻¹ * ‖p.eval (Y w)‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hwpos _).ne', one_mul]
    _ ≤ ‖w‖^n * C := mul_le_mul_of_nonneg_left hmax (pow_nonneg hwpos.le _)

end FiniteJulia
