import FiniteJulia.Selection.WeldingTipDeriv
import FiniteJulia.Selection.WeldingPoleDeriv

/-! Regularity of the constructed welding charts at finite points and at infinity. -/

namespace FiniteJulia
open Complex Filter Set Topology
open scoped ComplexConjugate

theorem LiftedCharts.regular {F X Y : ℂ → ℂ}
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    (h : StripMap upperFixedPoint F) : RegularLift (stripLiftAngle upperFixedPoint F) X Y := by
  let δ := stripLiftAngle upperFixedPoint F
  let p := weldingUnit δ
  let S (q : ℂ) := {w : ℂ | ‖w‖ ≤ 1 ∧ w ≠ q}
  let E := {w : ℂ | 1 < ‖w‖}
  have hp : 0 < p.im := by
    rw [weldingUnit_im]
    exact Real.sin_pos_of_pos_of_lt_pi hc.lift.pos hc.lift.lt
  have hpc : conj p ≠ p := by
    intro he
    have hi := congrArg Complex.im he
    rw [conj_im] at hi
    linarith
  obtain ⟨htX,htY⟩ := hc.upper_tip_inverse_derivs h
  refine ⟨fun w hw h₀ h₁ => ⟨hc.inner_analyticAt hw h₀ h₁, hc.inner_deriv_ne h hw h₀ h₁⟩,
    fun w hw => ⟨hc.outside.analyticAt hw, hc.exterior_deriv_ne h hw⟩,
    hc.lift.exterior_deriv_limit hc.outside hc.yu, ?_, ?_⟩
  · intro q hq
    rcases (show q = p ∨ q = conj p by simpa only [mem_insert_iff, mem_singleton_iff] using hq)
      with rfl | rfl
    · exact htX
    change Tendsto _ (𝓝[S (conj p)] (conj p)) _
    have hconj : Tendsto (conj : ℂ → ℂ) (𝓝[S (conj p)] (conj p)) (𝓝[S p] p) := by
      apply tendsto_nhdsWithin_iff.mpr
      have ht := (continuous_conj.continuousAt (x := conj p)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := S (conj p)))
      refine ⟨by simpa only [conj_conj] using ht, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin (s := S (conj p))] with w hw
      exact ⟨by simpa only [norm_conj] using hw.1, fun h => hw.2 (by rw [← h, conj_conj])⟩
    have htr := continuous_conj.continuousAt.tendsto.comp (htX.comp hconj)
    simp only [map_zero] at htr
    apply htr.congr'
    have hnear : ∀ᶠ w in 𝓝 (conj p), w ≠ p := isOpen_ne.mem_nhds hpc
    filter_upwards [eventually_mem_nhdsWithin (s := S (conj p)),
      hnear.filter_mono nhdsWithin_le_nhds] with w hw hwp
    have hwc₀ : conj w ≠ p := fun he => hw.2 (by rw [← he, conj_conj])
    have hwc₁ : conj w ≠ conj p := fun he => hwp ((starRingEnd ℂ).injective he)
    have hXw := hc.inner_analyticAt hw.1 hwp hw.2
    have hXc := hc.inner_analyticAt (by simpa only [norm_conj] using hw.1) hwc₀ hwc₁
    simp only [Function.comp_apply, deriv_conj_closedDisk hXw hXc hw.1 hc.xs, ← map_inv₀, conj_conj]
  · intro q hq
    rcases (show q = p ∨ q = conj p by simpa only [mem_insert_iff, mem_singleton_iff] using hq)
      with rfl | rfl
    · exact htY
    change Tendsto _ (𝓝[E] (conj p)) _
    have hconj : Tendsto (conj : ℂ → ℂ) (𝓝[E] (conj p)) (𝓝[E] p) := by
      apply tendsto_nhdsWithin_iff.mpr
      have ht := (continuous_conj.continuousAt (x := conj p)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := E))
      refine ⟨by simpa only [conj_conj] using ht, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin (s := E)] with w hw
      simpa only [E, mem_setOf_eq, norm_conj] using hw
    have htr := continuous_conj.continuousAt.tendsto.comp (htY.comp hconj)
    simp only [map_zero] at htr
    apply htr.congr'
    filter_upwards [eventually_mem_nhdsWithin (s := E)] with w hw
    have hYw := hc.outside.analyticAt (show 1 < ‖w‖ from hw)
    simp only [Function.comp_apply, deriv_conj_exterior hYw hw hc.ys, ← map_inv₀, conj_conj]

end FiniteJulia
