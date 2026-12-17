import FiniteJulia.Angular.NormalizedPeak
import FiniteJulia.Angular.AngularLimsup
import FiniteJulia.Angular.JuliaAngles

/-! The midpoint argument for the finite Julia polynomials, with the
intermediate Poisson estimate and limsup inequality made explicit. -/

namespace FiniteJulia
open Filter Metric Set Topology MeasureTheory

def peakAngles (r b : ℝ) (n : ℕ) : Set ℝ :=
  {θ : ℝ | b^n ≤ ‖juliaEval n (circleMap 0 r θ)‖}

theorem peakAngles_measurable (r b : ℝ) (n : ℕ) : MeasurableSet (peakAngles r b n) :=
  (isClosed_le continuous_const ((juliaPoly n).continuous.comp (continuous_circleMap 0 r)).norm).measurableSet

private theorem midpoint_rearrange {a m : ℝ} (ha : 0 < a) (ha' : a < 1)
    (h : (1+a)/2 ≤ a + (1-a)*((1+(1+a)/2)/(1-(1+a)/2))*m) :
    (1-(1+a)/2) / (2*(1+(1+a)/2)) ≤ m := by
  have hd : 0 < 1 - (1+a)/2 := by linarith
  rw [div_le_iff₀ (by positivity : 0 < 2 * (1 + (1+a)/2))]
  have hfactor : (1-a)*((1+(1+a)/2)/(1-(1+a)/2)) = 2*(1+(1+a)/2) := by
    rw [show 1-a = 2*(1-(1+a)/2) by ring,mul_assoc,mul_div_cancel₀ _ hd.ne']
  rw [hfactor] at h
  linarith only [h]

/-- The exact normalized-root estimate, followed by the angular measure
bound on each degree and the inequality for the measure of a set limsup. -/
theorem julia_poisson_limsup {s r b : ℝ} (hs : 1 < s)
    (hM : ∀ᶠ n : ℕ in atTop, s^n < M n) (hr : R/s < r) (hr' : r ≤ R)
    (hb : 1 < b) (hb' : b < s*r/R) :
    let q := s*r/R
    let t := (1+b/q)/2
    let E := peakAngles r b
    (∀ᶠ n in atTop, t ≤ b/q + (1-b/q) * ((1+t)/(1-t)) * angularMeasure (E n) ∧
      (1-t)/(2*(1+t)) ≤ angularMeasure (E n)) ∧
    0 < (1-t)/(2*(1+t)) ∧
    (1-t)/(2*(1+t)) ≤ limsup (fun n => angularMeasure (E n)) atTop ∧
    limsup (fun n => angularMeasure (E n)) atTop ≤
      angularMeasure {θ : ℝ | ∃ᶠ n in atTop, θ ∈ E n} := by
  let q := s*r/R
  let t := (1+b/q)/2
  let E := peakAngles r b
  have hR : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  have hr₀ := (div_pos hR (zero_lt_one.trans hs)).trans hr
  have hb₀ := zero_lt_one.trans hb
  have hq : 0 < q := hb₀.trans hb'
  have ha := div_pos hb₀ hq
  have ha' := (div_lt_one hq).mpr hb'
  have ht : 0 < t := half_pos (add_pos zero_lt_one ha)
  have ht' : t < 1 := by unfold t; linarith
  have he : ∀ᶠ n in atTop, t ≤ b/q + (1-b/q) * ((1+t)/(1-t)) * angularMeasure (E n) ∧
      (1-t)/(2*(1+t)) ≤ angularMeasure (E n) := by
    filter_upwards [hM,eventually_gt_atTop (0:ℕ)] with n hn hn'
    have hm := circleMax_inward (juliaPoly_system n).1 hr₀ hr' hn
    have hp := polynomial_poisson_peak (juliaPoly_system n).1 hn' hr₀ hb₀ hb' ht ht' hm
    exact ⟨hp,midpoint_rearrange ha ha' hp⟩
  refine ⟨he,div_pos (sub_pos.mpr ht') (by positivity),?_,
    angularMeasure_limsup (peakAngles_measurable _ _)⟩
  exact le_limsup_of_frequently_le (he.mono fun _ h => h.2).frequently
    (isBoundedUnder_of_eventually_le (a := angularMeasure univ)
      (Eventually.of_forall fun n : ℕ => angularMeasure_mono (subset_univ (E n))))

end FiniteJulia
