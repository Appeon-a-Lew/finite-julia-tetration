import FiniteJulia.Growth.ResidualChart
import FiniteJulia.Growth.ExteriorChart
import FiniteJulia.Growth.ExponentialNormalization

/-! Combining the order of the Julia residual with the degree of the polynomial.
At an arc where the two boundary parametrizations match, the same normalizing
power controls the residual on both sides. -/

namespace FiniteJulia

open Metric Set Filter Topology
noncomputable section

/-- Conditions on two parametrizations at a point outside the critical disk.
One argument of the Julia residual follows the exterior parametrization while
the other is strictly inside the test domain. -/
def ChartContact (U : Set ℂ) (X Y : ℂ → ℂ) (b : ℂ) : Prop :=
  AnalyticAt ℂ X b ∧
    (((∀ᶠ w in 𝓝 b, 1 ≤ ‖w‖ → Y w = X w) ∧ Complex.exp (X b) ∈ U) ∨
     ((∀ᶠ w in 𝓝 b, 1 ≤ ‖w‖ → Y w = Complex.exp (X w)) ∧ X b ∈ U))

/-- A pair of charts and a domain on which to test the maximum of each
polynomial. Only the part of the frontier beyond the critical radius
requires the matching property. -/
structure JuliaWelding (U : Set ℂ) (X Y : ℂ → ℂ) : Prop where
  op : IsOpen U
  conn : IsPreconnected U
  bounded : Bornology.IsBounded U
  zero : (0 : ℂ) ∈ U
  around : ∃ r : ℝ, 0 < r ∧ closedBall upperFixedPoint r ⊆ closure U
  inside : DiffContOnCl ℂ X (ball 0 1)
  origin : X 0 = 0
  tip : ∃ p : ℂ, ‖p‖ = 1 ∧ X p = upperFixedPoint
  outside : ExteriorChart Y
  traces : ∀ b ∈ sphere (0 : ℂ) 1, X b ∈ closure U ∧
    Complex.exp (X b) ∈ closure U ∧ Y b ∈ closure U
  covers : ∀ z ∈ frontier U, R < ‖z‖ → ∃ b ∈ sphere (0 : ℂ) 1, Y b = z
  contact : ∀ b : ℂ, ‖b‖ = 1 → R < ‖Y b‖ → ChartContact U X Y b

/-- The quotient is only used away from zero. -/
def chartQuotient (X : ℂ → ℂ) (n : ℕ) (M : ℝ) (w : ℂ) : ℂ :=
  residual (juliaEval n) (X w) / ((M : ℂ) * w ^ n)

theorem chartQuotient_differentiableAt {X : ℂ → ℂ} {n : ℕ} {M : ℝ} {w : ℂ}
    (hx : DifferentiableAt ℂ X w) (hw : w ≠ 0) (hM : 0 < M) :
    DifferentiableAt ℂ (chartQuotient X n M) w := by
  have hd : Differentiable ℂ (residual (juliaEval n)) := by
    unfold residual juliaEval
    fun_prop
  exact ((hd (X w)).comp w hx).fun_div
    ((differentiableAt_const _).mul (differentiableAt_id.pow _))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne') (pow_ne_zero _ hw))

theorem norm_chartQuotient_le {X : ℂ → ℂ} {n : ℕ} {M B : ℝ} {w : ℂ}
    (hw : w ≠ 0) (hM : 0 < M)
    (hb : ‖residual (juliaEval n) (X w)‖ ≤ B * M * ‖w‖ ^ n) :
    ‖chartQuotient X n M w‖ ≤ B := by
  rw [chartQuotient, norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hM.le]
  exact (div_le_iff₀ (mul_pos hM (pow_pos (norm_pos_iff.mpr hw) _))).mpr
    (by rwa [← mul_assoc])

private theorem residual_estimate {n : ℕ} {z : ℂ} {B T : ℝ}
    (hz : ‖Complex.exp (-z)‖ ≤ B) (hx : ‖juliaEval n z‖ ≤ T)
    (he : ‖juliaEval n (Complex.exp z)‖ ≤ T) :
    ‖residual (juliaEval n) z‖ ≤ (B + 1) * T := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul, add_mul, one_mul]
  exact add_le_add (mul_le_mul hz he (norm_nonneg _) ((norm_nonneg _).trans hz)) hx

namespace JuliaWelding
variable {U : Set ℂ} {X Y : ℂ → ℂ} (h : JuliaWelding U X Y)
include h

theorem interior_bound : ∃ B : ℝ, ∀ (n : ℕ) (M : ℝ), 0 < M →
    (∀ z ∈ closure U, ‖juliaEval n z‖ ≤ M) →
    ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → ‖chartQuotient X n M w‖ ≤ B := by
  obtain ⟨C, _, hC⟩ := h.bounded.closure.exists_pos_norm_le
  refine ⟨Real.exp C + 1, fun n M hM hmax w hw hi => ?_⟩
  apply norm_chartQuotient_le hw hM
  apply residual_chart_bound h.inside h.origin _ hi
  intro u hu
  obtain ⟨hx, he, _⟩ := h.traces u hu
  apply residual_estimate _ (hmax _ hx) (hmax _ he)
  apply (Complex.norm_exp_le_exp_norm _).trans
  rw [norm_neg]
  exact Real.exp_le_exp.mpr (hC _ hx)

theorem exterior_bound {b : ℂ} (hb : ChartContact U X Y b) :
    ∃ B : ℝ, ∀ᶠ w in 𝓝 b, 1 ≤ ‖w‖ → ∀ (n : ℕ) (M : ℝ), 0 < M →
      (∀ z ∈ closure U, ‖juliaEval n z‖ ≤ M) → ‖chartQuotient X n M w‖ ≤ B := by
  have hx := hb.1.continuousAt.tendsto
  have hpair : ∀ᶠ w in 𝓝 b, 1 ≤ ‖w‖ →
      (Y w = X w ∧ Complex.exp (X w) ∈ U) ∨ (Y w = Complex.exp (X w) ∧ X w ∈ U) := by
    rcases hb.2 with ⟨ht,he⟩ | ⟨ht,hi⟩
    · filter_upwards [ht, hx.cexp.eventually_mem (h.op.mem_nhds he)] with w hw hmem
      exact fun h1 => Or.inl ⟨hw h1,hmem⟩
    · filter_upwards [ht, hx.eventually_mem (h.op.mem_nhds hi)] with w hw hmem
      exact fun h1 => Or.inr ⟨hw h1,hmem⟩
  let A := ‖Complex.exp (-X b)‖ + 1
  have hA : ∀ᶠ w in 𝓝 b, ‖Complex.exp (-X w)‖ < A :=
    hx.neg.cexp.norm.eventually_lt_const (lt_add_one _)
  refine ⟨A + 1, ?_⟩
  filter_upwards [hpair, hA] with w hmatch hExp
  intro h1 n M hM hmax
  apply norm_chartQuotient_le (norm_pos_iff.mp (zero_lt_one.trans_le h1)) hM
  have hY : ‖juliaEval n (Y w)‖ ≤ ‖w‖ ^ n * M :=
    h.outside.bound (juliaPoly_system n).1 (fun u hu => hmax _ (h.traces u hu).2.2) h1
  have hU (z : ℂ) (hz : z ∈ U) : ‖juliaEval n z‖ ≤ ‖w‖ ^ n * M :=
    (hmax z (subset_closure hz)).trans (le_mul_of_one_le_left hM.le (one_le_pow₀ h1))
  rw [mul_assoc, mul_comm M]
  rcases hmatch h1 with ⟨he,hi⟩ | ⟨he,hi⟩
  · rw [he] at hY
    exact residual_estimate hExp.le hY (hU _ hi)
  · rw [he] at hY
    exact residual_estimate hExp.le (hU _ hi) hY

end JuliaWelding
end
end FiniteJulia
