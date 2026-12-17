import FiniteJulia.Angular.AngularGrowth

/-! Fixed points of exponential divergence. The same measure bound works
for every strictly increasing sequence of degrees. The set of angles may
depend on that sequence, on the radius and on the chosen threshold. -/

namespace FiniteJulia
open Filter Metric Set Topology MeasureTheory

/-- Both a separate estimate at every sufficiently large degree and the
resulting lower bound for the points recurring along each subsequence. -/
def JuliaAngleBound (r b t : ℝ) : Prop :=
  0 < (1-t) / (2*(1+t)) ∧
  (∀ᶠ n : ℕ in atTop, (1-t) / (2*(1+t)) <
    angularMeasure {θ : ℝ | b^n ≤ ‖juliaEval n (circleMap 0 r θ)‖}) ∧
  ∀ v : ℕ → ℕ, StrictMono v → (1-t) / (2*(1+t)) ≤
    angularMeasure {θ : ℝ | ∃ᶠ k in atTop, b^(v k) ≤ ‖juliaEval (v k) (circleMap 0 r θ)‖}

theorem julia_angles_of_circle_growth {r b q t : ℝ} (hr : 0 < r)
    (hb : 0 < b) (ht : 0 < t) (ht' : t < 1) (hbt : b ≤ t^2 * q)
    (h : ∀ᶠ n : ℕ in atTop, q^n < circleMax (juliaPoly n) r) : JuliaAngleBound r b t := by
  have he : ∀ᶠ n : ℕ in atTop, (1-t) / (2*(1+t)) <
      angularMeasure {θ : ℝ | b^n ≤ ‖juliaEval n (circleMap 0 r θ)‖} :=
    h.mono fun n hn => polynomial_exponential_peak_measure hr ht ht' hb hbt
      (juliaPoly_system n).1 hn
  refine ⟨div_pos (sub_pos.mpr ht') (by positivity),he,fun v hv => ?_⟩
  apply angularMeasure_recurring (E := fun k =>
    {θ : ℝ | b^(v k) ≤ ‖juliaEval (v k) (circleMap 0 r θ)‖})
  · intro k
    exact (isClosed_le continuous_const ((juliaPoly (v k)).continuous.comp
      (continuous_circleMap 0 r)).norm).measurableSet
  · exact hv.tendsto_atTop.eventually (he.mono fun _ hn => hn.le)

/-- The midpoint choice in the proposed angular estimate. -/
theorem julia_midpoint_angles {s r b : ℝ} (hs : 1 < s)
    (hM : ∀ᶠ n : ℕ in atTop, s^n < M n) (hr : R / s < r) (hr' : r ≤ R)
    (hb : 1 < b) (hb' : b < s*r/R) :
    JuliaAngleBound r b ((1 + b / (s*r/R)) / 2) := by
  have hR : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  have hr₀ := (div_pos hR (zero_lt_one.trans hs)).trans hr
  have hb₀ := zero_lt_one.trans hb
  have hq := hb₀.trans hb'
  apply julia_angles_of_circle_growth (q := s*r/R) hr₀ hb₀
  · exact half_pos (add_pos zero_lt_one (div_pos hb₀ hq))
  · linarith only [(div_lt_one hq).mpr hb']
  · apply (div_le_iff₀ hq).mp
    nlinarith only [sq_nonneg (1 - b / (s*r/R))]
  · exact hM.mono fun n hn => circleMax_inward (juliaPoly_system n).1 hr₀ hr' hn

/-- A square-root choice is available using the logarithmic majorant.
This is smaller than the arithmetic midpoint for every b < q. -/
theorem julia_sqrt_angles {s r b : ℝ} (hs : 1 < s)
    (hM : ∀ᶠ n : ℕ in atTop, s^n < M n) (hr : R / s < r) (hr' : r ≤ R)
    (hb : 1 < b) (hb' : b < s*r/R) :
    JuliaAngleBound r b (Real.sqrt (b / (s*r/R))) := by
  have hR : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  have hr₀ := (div_pos hR (zero_lt_one.trans hs)).trans hr
  have hb₀ := zero_lt_one.trans hb
  have hq := hb₀.trans hb'
  have hfrac := div_pos hb₀ hq
  apply julia_angles_of_circle_growth (q := s*r/R) hr₀ hb₀ (Real.sqrt_pos.mpr hfrac)
  · exact (Real.sqrt_lt hfrac.le zero_le_one).mpr (by simpa using (div_lt_one hq).mpr hb')
  · rw [Real.sq_sqrt hfrac.le,div_mul_cancel₀ _ hq.ne']
  · exact hM.mono fun n hn => circleMax_inward (juliaPoly_system n).1 hr₀ hr' hn

/-- The square-root choice gives a strictly larger certified proportion. -/
theorem sqrt_angular_improvement {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    (1-(1+x)/2) / (2*(1+(1+x)/2)) < (1-Real.sqrt x) / (2*(1+Real.sqrt x)) := by
  have hs : Real.sqrt x < (1+x)/2 :=
    (Real.sqrt_lt hx.le (by positivity)).mpr (by nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hx'.ne)])
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hs]

/-- Unconditional, simultaneous in all qualifying radii and thresholds. -/
theorem julia_angular_obstruction :
    ∃ s : ℝ, 1 < s ∧ (∀ᶠ n : ℕ in atTop, s^n < M n) ∧
      ∀ r : ℝ, R/s < r → r ≤ R → ∀ b : ℝ, 1 < b → b < s*r/R →
        JuliaAngleBound r b (Real.sqrt (b / (s*r/R))) ∧
        JuliaAngleBound r b ((1 + b / (s*r/R)) / 2) := by
  obtain ⟨s,hs,hM⟩ := julia_critical_exponential
  exact ⟨s,hs,hM,fun _ hr hr' _ hb hb' =>
    ⟨julia_sqrt_angles hs hM hr hr' hb hb',julia_midpoint_angles hs hM hr hr' hb hb'⟩⟩

/-- Exponential recurrence rules out every finite pointwise limit. -/
theorem JuliaAngleBound.divergence {r b t : ℝ} (h : JuliaAngleBound r b t) (hb : 1 < b)
    {v : ℕ → ℕ} (hv : StrictMono v) :
    (1-t) / (2*(1+t)) ≤ angularMeasure {θ : ℝ | ∀ L : ℂ,
      ¬ Tendsto (fun k => juliaEval (v k) (circleMap 0 r θ)) atTop (𝓝 L)} := by
  apply (h.2.2 v hv).trans
  apply angularMeasure_mono
  intro θ hθ L hL
  change ∃ᶠ k in atTop, b^(v k) ≤ ‖juliaEval (v k) (circleMap 0 r θ)‖ at hθ
  have hp := hv.tendsto_atTop.eventually
    ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually (eventually_ge_atTop (‖L‖+1)))
  obtain ⟨k,hbig,hk,hsmall⟩ := (hθ.and_eventually
    (hp.and (hL.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖))))).exists
  exact (not_lt_of_ge (hk.trans hbig)) hsmall

/-- No subsequence converges even pointwise everywhere in the open disk. -/
theorem julia_no_pointwise_subsequence {v : ℕ → ℕ} (hv : StrictMono v) (F : ℂ → ℂ) :
    ¬ ∀ z ∈ ball (0:ℂ) R, Tendsto (fun k => juliaEval (v k) z) atTop (𝓝 (F z)) := by
  intro h
  obtain ⟨s,hs,_,hall⟩ := julia_angular_obstruction
  have hR : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  obtain ⟨r,hr,hr'⟩ := exists_between (div_lt_self hR hs)
  have hr₀ := (div_pos hR (zero_lt_one.trans hs)).trans hr
  have hq : 1 < s*r/R := by
    rw [lt_div_iff₀ hR,one_mul,mul_comm]
    exact (div_lt_iff₀ (zero_lt_one.trans hs)).mp hr
  obtain ⟨b,hb,hb'⟩ := exists_between hq
  have hm := (hall r hr hr'.le b hb hb').1
  have hd := hm.1.trans_le (hm.divergence hb hv)
  have he : {θ : ℝ | ∀ L : ℂ, ¬ Tendsto (fun k => juliaEval (v k) (circleMap 0 r θ))
      atTop (𝓝 L)} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro θ hθ
    exact hθ _ (h _ (mem_ball_zero_iff.mpr
      ((mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 hr₀.le θ)).trans_lt hr')))
  rw [he,angularMeasure,inter_empty,measureReal_empty,zero_div] at hd
  exact lt_irrefl _ hd

end FiniteJulia
