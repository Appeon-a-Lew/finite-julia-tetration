import FiniteJulia.Selection.WeldingUpperGeometry
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The real diameter of the interior chart is mapped in increasing order. -/

namespace FiniteJulia

open Complex Filter Metric Set Topology

namespace LiftedCharts

theorem real_im_zero {δ : ℝ} {Z X Y : ℂ → ℂ} (hc : LiftedCharts δ Z X Y)
    {x : ℝ} (hx : x ∈ Icc (-1) 1) : (X (x : ℂ)).im = 0 := by
  have hn : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hx
  rw [hc.xu _ (by simp) hn]
  exact hc.lift.upper_real (by simp) hn

private theorem cast_real_mem_ball {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (x : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact hx

private theorem cast_real_mem_closedBall {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (x : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact hx

private theorem upper_small_vertical {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ atHeight x t ∈ ball (0 : ℂ) 1 := by
  have hc : Continuous (atHeight x) := continuous_const.add (continuous_ofReal.mul continuous_const)
  have h₀ : atHeight x 0 ∈ ball (0 : ℂ) 1 := by
    simpa only [atHeight, ofReal_zero, zero_mul, add_zero] using cast_real_mem_ball hx
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (hc.continuousAt.eventually_mem (isOpen_ball.mem_nhds h₀))] with t ht hball
  exact ⟨ht, hball⟩

private theorem chart_real_deriv_nonneg {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 ≤ deriv (fun x : ℝ => (X (x : ℂ)).re) x := by
  have hb := cast_real_mem_ball hx
  have hX := (hc.inside.differentiableOn _ hb).differentiableAt (isOpen_ball.mem_nhds hb)
  rw [hX.hasDerivAt.real_of_complex.deriv]
  let V (t : ℝ) := (X (atHeight x t)).im
  have hshift : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I 0 := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℂ)).mul_const I).const_add (x : ℂ)
  have hX' : HasDerivAt X (deriv X x) ((x : ℂ) + (0 : ℂ) * I) := by simpa using hX.hasDerivAt
  have hV : HasDerivAt V (deriv X x).re 0 := by
    have hi := imCLM.hasFDerivAt.comp_hasDerivAt 0 (hX'.comp 0 hshift).comp_ofReal
    simpa only [V, atHeight, Function.comp_apply, imCLM_apply, mul_I_im, ofReal_zero] using hi
  have hV₀ : V 0 = 0 := by
    simpa only [V, atHeight, ofReal_zero, zero_mul, add_zero] using
      hc.real_im_zero (Ioo_subset_Icc_self hx)
  have hpunct : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun t ht => (show 0 < t from ht).ne')
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hV).mono_left hpunct)
  filter_upwards [upper_small_vertical hx] with t ⟨ht, hbt⟩
  have hnorm := mem_ball_zero_iff.mp hbt
  have hne : atHeight x t ≠ weldingUnit (stripLiftAngle upperFixedPoint F) := by
    intro he
    rw [he, weldingUnit_norm] at hnorm
    exact (lt_irrefl _ hnorm)
  have hi := (hc.upper_geometry h (by simpa only [atHeight_im] using ht) hnorm.le hne).1
  rw [slope_def_module, smul_eq_mul, sub_zero, hV₀, sub_zero]
  exact mul_nonneg (inv_nonneg.mpr ht.le) hi.le

theorem real_strictMono {F X Y : ℂ → ℂ} (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y) :
    StrictMonoOn (fun x : ℝ => (X (x : ℂ)).re) (Icc (-1) 1) := by
  let r (x : ℝ) := (X (x : ℂ)).re
  have hXc : ContinuousOn X (closedBall (0 : ℂ) 1) := hc.inside.continuousOn_ball
  have hcont : ContinuousOn r (Icc (-1) 1) :=
    continuous_re.comp_continuousOn (hXc.comp continuous_ofReal.continuousOn
      (fun _ hx => cast_real_mem_closedBall hx))
  have hd (x : ℝ) (hx : x ∈ Ioo (-1) 1) : DifferentiableAt ℝ r x := by
    have hb := cast_real_mem_ball hx
    exact ((hc.inside.differentiableOn _ hb).differentiableAt
      (isOpen_ball.mem_nhds hb)).hasDerivAt.real_of_complex.differentiableAt
  have hmono : MonotoneOn r (Icc (-1) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hcont
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => hc.chart_real_deriv_nonneg h hx
  intro a ha b hb hab
  change r a < r b
  refine (hmono ha hb hab.le).lt_of_ne ?_
  intro hEq
  let x := (a + b) / 2
  have hx : x ∈ Ioo a b := ⟨by dsimp [x]; linarith only [hab],
    by dsimp [x]; linarith only [hab]⟩
  have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨ha.1.trans_lt hx.1, hx.2.trans_le hb.2⟩
  have hconst (t : ℝ) (ht : t ∈ Ioo a b) : X (t : ℂ) = (r a : ℂ) := by
    have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨ha.1.trans ht.1.le, ht.2.le.trans hb.2⟩
    apply Complex.ext
    · rw [ofReal_re]
      exact ((hmono ht' hb ht.2.le).trans_eq hEq.symm).antisymm (hmono ha ht' ht.1.le)
    · rw [ofReal_im]
      exact hc.real_im_zero ht'
  have hXa : AnalyticAt ℂ X (x : ℂ) :=
    hc.inside.differentiableOn.analyticOnNhd isOpen_ball _ (cast_real_mem_ball hx')
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨continuous_ofReal.continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun h => (show t ≠ x from ht) (ofReal_injective h)
  have hfreq : ∃ᶠ w in 𝓝[≠] (x : ℂ), X w = (r a : ℂ) := by
    apply ht.frequently
    have hh : ∀ᶠ t in 𝓝[≠] x, t ∈ Ioo a b :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)
    exact (hh.mono hconst).frequently
  have hE := (hXa.frequently_eq_iff_eventually_eq analyticAt_const).mp hfreq
  have htv : Tendsto (atHeight x) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    have hc' : Continuous (atHeight x) := continuous_const.add (continuous_ofReal.mul continuous_const)
    have he : Tendsto (atHeight x) (𝓝[>] (0 : ℝ)) (𝓝 (atHeight x 0)) :=
      hc'.continuousAt.continuousWithinAt
    simpa only [atHeight, ofReal_zero, zero_mul, add_zero] using he
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, False := by
    filter_upwards [upper_small_vertical hx', htv.eventually hE] with t ⟨ht₀, htb⟩ htE
    have hnorm := mem_ball_zero_iff.mp htb
    have hne : atHeight x t ≠ weldingUnit (stripLiftAngle upperFixedPoint F) := by
      intro he
      rw [he, weldingUnit_norm] at hnorm
      exact (lt_irrefl _ hnorm)
    have hi := (hc.upper_geometry h (by simpa only [atHeight_im] using ht₀) hnorm.le hne).1
    change X (atHeight x t) = (r a : ℂ) at htE
    rw [htE, ofReal_im] at hi
    exact (lt_irrefl _ hi)
  exact hh.exists.choose_spec

end LiftedCharts
end FiniteJulia
