import FiniteJulia.Angular.CriticalRate
import FiniteJulia.Angular.JuliaPoisson
import Mathlib.MeasureTheory.Function.EssSup

/-! The maximal exponential rate is exactly the essential supremum
of the pointwise upper rates. This also identifies the sharp threshold
for recurrence up to the possible endpoint. -/

namespace FiniteJulia
open Filter Metric Set Topology MeasureTheory
noncomputable section

/-- Upper growth rate at a fixed angle along the sequence of degrees v. -/
def angleRate (v : ℕ → ℕ) (r θ : ℝ) : ℝ :=
  limsup (fun k => ‖juliaEval (v k) (circleMap 0 r θ)‖ ^ ((v k : ℝ)⁻¹)) atTop

private theorem angleRoot_le {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (n : ℕ) :
    ‖juliaEval n (circleMap 0 r θ)‖ ^ ((n:ℝ)⁻¹) ≤ juliaRoot r n :=
  Real.rpow_le_rpow (norm_nonneg _)
    (norm_eval_le_circleMax _ (mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 hr θ)).le)
    (by positivity)

theorem angleRate_bounds {r : ℝ} (hr : 0 ≤ r) (v : ℕ → ℕ) (θ : ℝ) :
    0 ≤ angleRate v r θ ∧ angleRate v r θ ≤ limsup (juliaRoot r ∘ v) atTop := by
  have hu := (juliaRoot_bounded hr v).1
  have hle : (fun k => ‖juliaEval (v k) (circleMap 0 r θ)‖ ^ ((v k : ℝ)⁻¹)) ≤ᶠ[atTop]
      juliaRoot r ∘ v := Eventually.of_forall fun _ => angleRoot_le hr θ _
  have h₀ : ∀ᶠ k in atTop, 0 ≤ ‖juliaEval (v k) (circleMap 0 r θ)‖ ^ ((v k : ℝ)⁻¹) :=
    Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
  exact ⟨le_limsup_of_frequently_le h₀.frequently (hu.mono_le hle),
    limsup_le_limsup hle (isBoundedUnder_of_eventually_ge h₀).isCobounded_flip hu⟩

private theorem angular_lower_below_rate {v : ℕ → ℕ} (hv : StrictMono v) {r b q : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hbq : b < q) (hq : q < limsup (juliaRoot r ∘ v) atTop) :
    (1 - Real.sqrt (b/q)) / (2*(1+Real.sqrt (b/q))) ≤
      angularMeasure {θ : ℝ | ∃ᶠ k in atTop, θ ∈ peakAngles r b (v k)} := by
  have hfreq := frequently_lt_of_lt_limsup (juliaRoot_bounded hr.le v).2.isCobounded_flip hq
  obtain ⟨u,hu,hgu⟩ := extraction_of_frequently_atTop
    (hfreq.and_eventually (hv.tendsto_atTop.eventually_gt_atTop 0))
  let t := Real.sqrt (b/q)
  have hq₀ := hb.trans hbq
  have hx := div_pos hb hq₀
  have ht : 0 < t := Real.sqrt_pos.mpr hx
  have ht' : t < 1 := (Real.sqrt_lt hx.le zero_le_one).mpr
    (by simpa using (div_lt_one hq₀).mpr hbq)
  have he : ∀ k, (1-t) / (2*(1+t)) ≤ angularMeasure (peakAngles r b (v (u k))) := by
    intro k
    obtain ⟨hg,hk⟩ := hgu k
    have hpow : q^(v (u k)) < circleMax (juliaPoly (v (u k))) r := by
      have h := pow_lt_pow_left₀ hg hq₀.le hk.ne'
      simpa only [Function.comp_apply,juliaRoot,
        Real.rpow_inv_natCast_pow (circleMax_nonneg _ _) hk.ne'] using h
    have hbt : b ≤ t^2*q := by rw [show t = _ from rfl,Real.sq_sqrt hx.le,div_mul_cancel₀ _ hq₀.ne']
    exact (polynomial_exponential_peak_measure hr ht ht' hb hbt
      (juliaPoly_system (v (u k))).1 hpow).le
  apply (angularMeasure_recurring (E := fun k => peakAngles r b (v (u k)))
    (fun _ => peakAngles_measurable _ _ _) (Eventually.of_forall he)).trans
  exact angularMeasure_mono fun _ hθ => hu.tendsto_atTop.frequently hθ

/-- For every threshold below the actual upper rate, the lower bound
holds with that rate in place of any chosen strict lower estimate. -/
theorem peakAngles_of_lt_limsup {v : ℕ → ℕ} (hv : StrictMono v) {r b : ℝ}
    (hr : 0 < r) (hb : 0 < b) (h : b < limsup (juliaRoot r ∘ v) atTop) :
    let G := limsup (juliaRoot r ∘ v) atTop
    let t := Real.sqrt (b/G)
    0 < (1-t)/(2*(1+t)) ∧ (1-t)/(2*(1+t)) ≤
      angularMeasure {θ : ℝ | ∃ᶠ k in atTop, θ ∈ peakAngles r b (v k)} := by
  let G := limsup (juliaRoot r ∘ v) atTop
  have hG : 0 < G := hb.trans h
  have hx := div_pos hb hG
  have ht : Real.sqrt (b/G) < 1 := (Real.sqrt_lt hx.le zero_le_one).mpr
    (by simpa using (div_lt_one hG).mpr h)
  refine ⟨div_pos (sub_pos.mpr ht) (by positivity),?_⟩
  have hq : ContinuousAt (fun q : ℝ => Real.sqrt (b/q)) G :=
    (continuousAt_const.div continuousAt_id hG.ne').sqrt
  have hcont : ContinuousAt
      (fun q : ℝ => (1 - Real.sqrt (b/q)) / (2*(1+Real.sqrt (b/q)))) G :=
    (continuousAt_const.sub hq).div (continuousAt_const.mul (continuousAt_const.add hq))
      (by dsimp; positivity)
  apply le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio G)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with q hq₁ hq₂
  exact angular_lower_below_rate hv hr hb hq₂ hq₁

/-- Above the upper root rate, the threshold eventually fails at every
angle simultaneously. No assertion at equality is needed. -/
theorem peakAngles_of_gt_limsup {v : ℕ → ℕ} (hv : StrictMono v) {r b : ℝ}
    (hr : 0 < r) (h : limsup (juliaRoot r ∘ v) atTop < b) :
    ∀ᶠ k in atTop, peakAngles r b (v k) = ∅ := by
  have hu := (juliaRoot_bounded hr.le v).1
  filter_upwards [eventually_lt_of_limsup_lt h hu,hv.tendsto_atTop.eventually_gt_atTop 0]
    with k hk hk'
  have hb : 0 ≤ b := (zero_le_one.trans (one_le_juliaRoot hr.le (v k))).trans hk.le
  apply eq_empty_of_forall_notMem
  intro θ hθ
  apply hk.not_ge
  calc
    b = (b^(v k)) ^ ((v k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hb hk'.ne').symm
    _ ≤ ‖juliaEval (v k) (circleMap 0 r θ)‖ ^ ((v k : ℝ)⁻¹) :=
      Real.rpow_le_rpow (pow_nonneg hb _) hθ (by positivity)
    _ ≤ _ := angleRoot_le hr.le _ _

theorem angleRate_peak {v : ℕ → ℕ} (hv : StrictMono v) {r b θ : ℝ} (hr : 0 ≤ r)
    (hb : 0 < b) (hθ : ∃ᶠ k in atTop, θ ∈ peakAngles r b (v k)) : b ≤ angleRate v r θ := by
  have hu := (juliaRoot_bounded hr v).1
  apply le_limsup_of_frequently_le _ (hu.mono_le (Eventually.of_forall fun _ => angleRoot_le hr θ _))
  apply (hθ.and_eventually (hv.tendsto_atTop.eventually_gt_atTop 0)).mono
  rintro k ⟨hk,hk'⟩
  rw [← Real.pow_rpow_inv_natCast hb.le hk'.ne']
  exact Real.rpow_le_rpow (pow_nonneg hb.le _) hk (by positivity)

/-- The moving maxima and the essential supremum of the growth rates at
fixed angles have exactly the same upper exponential rate. -/
theorem juliaRoot_essSup_angleRate {v : ℕ → ℕ} (hv : StrictMono v) {r : ℝ} (hr : 0 < r) :
    essSup (angleRate v r) (volume.restrict (Ioc 0 (2 * Real.pi))) =
      limsup (juliaRoot r ∘ v) atTop := by
  let I := Ioc 0 (2 * Real.pi)
  let μ := volume.restrict I
  let G := limsup (juliaRoot r ∘ v) atTop
  have hμ : μ ≠ 0 := by
    rw [show μ = _ from rfl,Ne,Measure.restrict_eq_zero,Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (by rw [sub_zero]; positivity)).ne'
  haveI : (ae μ).NeBot := ae_neBot.mpr hμ
  have h₀ : ∀ᵐ θ ∂μ, 0 ≤ angleRate v r θ :=
    Eventually.of_forall fun θ => (angleRate_bounds hr.le v θ).1
  have hu : ∀ᵐ θ ∂μ, angleRate v r θ ≤ G :=
    Eventually.of_forall fun θ => (angleRate_bounds hr.le v θ).2
  have hb := isBoundedUnder_of_eventually_le hu
  refine le_antisymm (limsup_le_of_le (isBoundedUnder_of_eventually_ge h₀).isCobounded_flip hu)
    (le_of_not_gt fun hlt => ?_)
  obtain ⟨b,hb₁,hb₂⟩ := exists_between hlt
  have hb₀ : 0 < b := (le_limsup_of_frequently_le h₀.frequently hb).trans_lt hb₁
  obtain ⟨hpos,hpeak⟩ := peakAngles_of_lt_limsup hv hr hb₀ hb₂
  have hzero : μ {θ : ℝ | ∃ᶠ k in atTop, θ ∈ peakAngles r b (v k)} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_le_essSup hb] with θ hθ hrec
    exact hb₁.not_ge ((angleRate_peak hv hr.le hb₀ hrec).trans hθ)
  rw [show μ = _ from rfl,Measure.restrict_apply' measurableSet_Ioc,inter_comm] at hzero
  rw [angularMeasure,measureReal_def,hzero,ENNReal.toReal_zero,zero_div] at hpeak
  exact hpos.not_ge hpeak

end
end FiniteJulia
