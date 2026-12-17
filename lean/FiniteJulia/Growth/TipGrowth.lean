import FiniteJulia.Growth.ResidualSpread
import FiniteJulia.Growth.TipObstruction

/-! Disk convergence would force exponentially high values in each
exterior arc surrounding L. This restricts the possible generalizations
of estimates on the real interval. -/

namespace FiniteJulia
open Filter Metric Set Topology
noncomputable section

theorem JuliaLimit.not_subexponential_at_tip (h : JuliaLimit upperFixedPoint kneser)
    {r : ℝ} (hr : 0 < r) : ¬ SubexponentialOn juliaEval (closedBall upperFixedPoint r) := by
  intro hb
  obtain ⟨d,hd,hres⟩ := residual_near_tip_of_subexponential
    (subexponential_closed_disk_of_limit h) hr hb
  exact h.no_residual_near_fixed hd hres

theorem SubexponentialOn.union {f : ℕ → ℂ → ℂ} {D E : Set ℂ}
    (hd : SubexponentialOn f D) (he : SubexponentialOn f E) :
    SubexponentialOn f (D ∪ E) := by
  intro s hs
  obtain ⟨C,hC,hc⟩ := hd s hs
  obtain ⟨B,hB,hb⟩ := he s hs
  have hp := zero_lt_one.trans hs
  refine ⟨C+B, by positivity, fun n z hz => ?_⟩
  rw [add_mul]
  rcases hz with hz|hz
  · exact (hc n z hz).trans (le_add_of_nonneg_right (by positivity))
  · exact (hb n z hz).trans (le_add_of_nonneg_left (by positivity))

theorem subexponential_of_sphere {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : SubexponentialOn juliaEval (sphere x r)) :
    SubexponentialOn juliaEval (closedBall x r) := by
  intro s hs
  obtain ⟨C,hC,hc⟩ := hb s hs
  refine ⟨C,hC, fun n z hz => ?_⟩
  have hf : Differentiable ℂ (juliaEval n) := (juliaPoly n).differentiable
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hf.diffContOnCl _ (show z ∈ closure (ball x r) by rwa [closure_ball x hr.ne'])
  rw [frontier_ball x hr.ne']
  exact hc n

/-- The arc of every circle centered at L that lies outside the original
disk cannot have subexponential growth if full disk convergence holds. -/
theorem JuliaLimit.not_subexponential_exterior_arc (h : JuliaLimit upperFixedPoint kneser)
    {r : ℝ} (hr : 0 < r) :
    ¬ SubexponentialOn juliaEval (sphere upperFixedPoint r \ closedBall (0:ℂ) R) := by
  intro hb
  apply h.not_subexponential_at_tip hr
  apply subexponential_of_sphere hr
  apply (hb.union (subexponential_closed_disk_of_limit h)).mono
  intro z hz
  by_cases hz' : z ∈ closedBall (0:ℂ) R
  · exact Or.inr hz'
  exact Or.inl ⟨hz,hz'⟩

/-- For every distance from the fixed point a single exponential base
is exceeded at arbitrarily large degrees, somewhere on the exterior arc. -/
theorem JuliaLimit.exponential_peaks (h : JuliaLimit upperFixedPoint kneser)
    {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 1 < s ∧ ∃ᶠ n : ℕ in atTop, ∃ z : ℂ,
      ‖z - upperFixedPoint‖ = r ∧ R < ‖z‖ ∧ s^n < ‖juliaEval n z‖ := by
  by_contra! hno
  apply h.not_subexponential_exterior_arc hr
  intro s hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp (hno s hs))
  let B := 2 * (1 + 2 * (1 + R + r)) ^ N
  have hp : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  have hB : 1 ≤ B := by
    apply one_le_mul_of_one_le_of_one_le (by norm_num)
    exact one_le_pow₀ (by linarith)
  refine ⟨B,zero_lt_one.trans_le hB,?_⟩
  rintro n z ⟨hz,hz'⟩
  rw [mem_sphere,dist_eq_norm] at hz
  rw [mem_closedBall_zero_iff,not_le] at hz'
  by_cases hn : N ≤ n
  · exact (le_of_not_gt fun hgt => hN n hn ⟨z,hz,hz',hgt⟩).trans (le_mul_of_one_le_left (by positivity) hB)
  apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans hB) (one_le_pow₀ hs.le))
  have hzu : ‖z‖ ≤ 1 + R + r := by
    have h' := norm_le_norm_sub_add z upperFixedPoint
    rw [hz] at h'
    change ‖z‖ ≤ r + R at h'
    linarith
  apply (norm_julia_binomial n (by linarith : 1 ≤ 1 + R + r) hzu).trans
  apply (sub_le_self _ zero_le_one).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (le_of_not_ge hn)) (by norm_num)

end
end FiniteJulia
