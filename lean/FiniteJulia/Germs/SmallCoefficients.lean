import FiniteJulia.Coefficients.OriginEstimate
import FiniteJulia.Coefficients.TiltedMoment
import FiniteJulia.Germs.RescaledDisk

/-! Subquadratic growth of the first two nonconstant coefficients. The
final uniform limit here is on disks shrinking towards zero. -/
open Filter Topology Metric

namespace FiniteJulia
noncomputable section

theorem first_two_bound {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ 2) :
    ‖(juliaPoly n).coeff k‖ ≤ 1 + (n:ℝ)^2 * shiftAverage n := by
  let j : Fin n := ⟨k-1,by omega⟩
  have hj : j.val + 1 = k := by dsimp [j]; omega
  have he : (juliaPoly n).coeff k = (weights n j : ℂ) := by
    rw [← hj]
    exact fromTail_coeff _ j
  rw [he,Complex.norm_ratCast]
  exact small_weight_average hn j (by omega)

/-- A little-o estimate for both low coefficients, independent of any
growth assumptions on the Julia polynomials. -/
theorem first_two_little_o {r : ℝ} (hr : 1.97 < r) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2) :
    Tendsto (fun n : ℕ => ‖(juliaPoly n).coeff k‖ / (n:ℝ)^r) atTop (𝓝 0) := by
  apply tendsto_of_moment hr shiftAverage_nonneg shiftAverage_moment (fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact first_two_bound hn hk hk'

theorem first_two_at_rate {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2) :
    Tendsto (fun n : ℕ => ‖(juliaPoly n).coeff k‖ / (n:ℝ)^ρ) atTop (𝓝 0) :=
  first_two_little_o rate_lower hk hk'

/-- Uniform convergence of the rescaled sequence to the normalization
constant. The points sampled in the original variable approach zero. -/
theorem julia_at_shrinking_scale (B : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) => juliaEval n (z / ((n:ℝ)^ρ : ℝ)))
      (fun _ => 1) atTop (closedBall 0 B) :=
  tendsto_rescaled_of_linear upperFixedPoint_spec.rate_gt_one
    (first_two_at_rate (k := 1) le_rfl (by decide)) B

end
end FiniteJulia
