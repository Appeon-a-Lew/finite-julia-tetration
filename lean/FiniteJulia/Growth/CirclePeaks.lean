import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A persistent positive circle average forces recurring pointwise peaks
on a set of angles of positive measure. -/

namespace FiniteJulia

open Filter MeasureTheory Metric Set Topology

theorem recurring_circle_peaks {t B c : ℝ} (ht : 0 < t) (hc : 0 < c)
    {f : ℕ → ℂ → ℝ} (hf : ∀ n, ContinuousOn (f n) (sphere 0 t))
    (hb : ∀ n, ∀ w ∈ sphere (0 : ℂ) t, 0 ≤ f n w ∧ f n w ≤ B)
    (ha : ∀ᶠ n in atTop, c ≤ Real.circleAverage (f n) 0 t) :
     0 < volume {θ : ℝ | θ ∈ Ioc 0 (2 * Real.pi) ∧
       ∃ᶠ n in atTop, c / 2 < f n (circleMap 0 t θ)} := by
  let length := 2 * Real.pi
  have hlength : 0 < length := mul_pos zero_lt_two Real.pi_pos
  let angles := Ioc 0 length
  let μ := volume.restrict angles
  let values (n : ℕ) (θ : ℝ) := f n (circleMap 0 t θ)
  let excess (n : ℕ) (θ : ℝ) := max (values n θ - c / 2) 0
  have hmem (θ : ℝ) : circleMap 0 t θ ∈ sphere (0 : ℂ) t :=
    circleMap_mem_sphere 0 ht.le θ
  have hB : 0 ≤ B := (hb 0 _ (hmem 0)).1.trans (hb 0 _ (hmem 0)).2
  have hvalues (n : ℕ) : Continuous (values n) :=
    (hf n).comp_continuous (continuous_circleMap 0 t) hmem
  have hexcess (n : ℕ) : Continuous (excess n) :=
    ((hvalues n).sub continuous_const).max continuous_const
  by_contra! hpos
  have hnull : volume {θ : ℝ | θ ∈ angles ∧ ∃ᶠ n in atTop, c / 2 < values n θ} = 0 :=
    le_antisymm hpos bot_le
  have hsmall : ∀ᵐ θ ∂μ, ∀ᶠ n in atTop, values n θ ≤ c / 2 := by
    apply (ae_restrict_iff' (show MeasurableSet angles from measurableSet_Ioc)).mpr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with θ hθ hangle
    have hnf : ¬ ∃ᶠ n in atTop, c / 2 < values n θ := fun hh => hθ ⟨hangle, hh⟩
    simpa only [not_frequently, not_lt] using hnf
  have hlim : ∀ᵐ θ ∂μ, Tendsto (fun n => excess n θ) atTop (𝓝 0) := by
    filter_upwards [hsmall] with θ hθ
    apply tendsto_const_nhds.congr'
    filter_upwards [hθ] with n hn
    exact (max_eq_right (sub_nonpos.mpr hn)).symm
  have hbound (n : ℕ) (θ : ℝ) : ‖excess n θ‖ ≤ B := by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(hb n _ (hmem θ)).2]) hB
  have hconv : Tendsto (fun n => ∫ θ, excess n θ ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (f := fun _ => 0) (fun _ => B)
      (Eventually.of_forall fun n => (hexcess n).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all μ (hbound n))
      (integrable_const B) hlim
  have hconst : (∫ _θ, c / 2 ∂μ) = length * (c / 2) := by
    rw [← intervalIntegral.integral_of_le hlength.le, intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hlarge : ∀ᶠ n in atTop, length * (c / 2) ≤ ∫ θ, excess n θ ∂μ := by
    filter_upwards [ha] with n hn
    change c ≤ length⁻¹ * (∫ θ in 0..length, values n θ) at hn
    rw [intervalIntegral.integral_of_le hlength.le] at hn
    have hn' := mul_le_mul_of_nonneg_left hn hlength.le
    rw [← mul_assoc, mul_inv_cancel₀ hlength.ne', one_mul] at hn'
    have hvi : Integrable (values n) μ := ((hvalues n).intervalIntegrable 0 length).1
    have hei : Integrable (excess n) μ := ((hexcess n).intervalIntegrable 0 length).1
    have hcmp := integral_mono hvi (hei.add (integrable_const (c / 2))) (fun θ => by
      have h := le_max_left (values n θ - c / 2) 0
      change values n θ ≤ excess n θ + c / 2
      dsimp only [excess]
      linarith)
    change (∫ θ, values n θ ∂μ) ≤ ∫ θ, excess n θ + c / 2 ∂μ at hcmp
    rw [integral_add hei (integrable_const (c / 2)), hconst] at hcmp
    change length * c ≤ ∫ θ, values n θ ∂μ at hn'
    linarith
  exact (not_le_of_gt (mul_pos hlength (half_pos hc))) (ge_of_tendsto hconv hlarge)

end FiniteJulia
