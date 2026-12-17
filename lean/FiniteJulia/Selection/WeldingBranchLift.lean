import FiniteJulia.Selection.StripBranchReal
import FiniteJulia.Selection.WeldField

/-! Analytic extension of the logarithm obtained from the strip
representatives across the regular boundary of the upper half disk. -/

namespace FiniteJulia

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

noncomputable section

def rawWeldDisplacementLog (L : ℂ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  stripLiftLog L F (weldingLogUpper (stripLiftAngle L F) w w)

theorem welding_upper_log_data {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ}
    (hw : w ∈ weldClosed) (hne : w ≠ weldingUnit δ) :
    let q := weldingLogUpper δ w w
    q ∈ leftBand ∧ 0 ≤ q.im ∧ exp q = weldingMobius δ w := by
  let q := weldingLogUpper δ w w
  have he := (weldingMobius_logs hδ hπ hw.1 hne).2.2.self_of_nhds
  have hQ : exp q = weldingMobius δ w := he.1
  obtain ⟨h₀, h₁⟩ := he.2.2.1 hw.2
  have hn : ‖weldingMobius δ w‖ ≤ 1 := by
    rcases hw.1.eq_or_lt with hwi | hwi
    · exact (weldingMobius_norm_eq_one hδ hπ hwi.symm).le
    · exact (weldingMobius_norm_lt_one hδ hπ hwi).le
  rw [← hQ, norm_exp] at hn
  exact ⟨⟨Real.exp_le_one_iff.mp hn, by linarith only [h₀, Real.pi_pos], h₁⟩, h₀, hQ⟩

namespace LiftedCharts

variable {F X Y : ℂ → ℂ}
variable (h : StripMap upperFixedPoint F)
variable (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
include h hc

theorem raw_displacement_germ {w : ℂ}
    (hw : w ∈ weldClosed \ {weldingUnit (stripLiftAngle upperFixedPoint F)}) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f w ∧ ∀ᶠ v in 𝓝 w, v ∈ weldClosed →
      rawWeldDisplacementLog upperFixedPoint F v = f v := by
  have hne : w ≠ weldingUnit (stripLiftAngle upperFixedPoint F) := hw.2
  let Q := weldingLogUpper (stripLiftAngle upperFixedPoint F) w
  obtain ⟨hq, hy, _⟩ := welding_upper_log_data hc.lift.pos hc.lift.lt hw.1 hne
  obtain ⟨g, hg, he⟩ := h.lift_log_germ upperFixedPoint_spec hq hy
  have hQ : AnalyticAt ℂ Q w := (weldingMobius_logs hc.lift.pos hc.lift.lt hw.1.1 hne).1
  refine ⟨g ∘ Q, hg.comp (f := Q) hQ, ?_⟩
  filter_upwards [hQ.continuousAt.tendsto.eventually he,
    weldingLogs_diagonal hc.lift.pos hc.lift.lt hw.1.1 hne] with v hv hvd hvS
  have hd := (hvd.2 hvS.1).1 hvS.2
  obtain ⟨hb, _, _⟩ := welding_upper_log_data hc.lift.pos hc.lift.lt hvS hvd.1
  change stripLiftLog upperFixedPoint F (weldingLogUpper (stripLiftAngle upperFixedPoint F) v v)
    = g (Q v)
  rw [hd]
  rw [hd] at hb
  exact hv hb.1

private theorem raw_displacement_exp {w : ℂ}
    (hw : w ∈ weldRegular (weldingUnit (stripLiftAngle upperFixedPoint F))) :
    exp (rawWeldDisplacementLog upperFixedPoint F w) = X w - upperFixedPoint := by
  have hne : w ≠ weldingUnit (stripLiftAngle upperFixedPoint F) := hw.2
  obtain ⟨hq, hy, _⟩ := welding_upper_log_data hc.lift.pos hc.lift.lt hw.1 hne
  rw [rawWeldDisplacementLog, h.lift_log_exp upperFixedPoint_spec hq hy,
    hc.xu w hw.1.1 hw.1.2, liftUpper, if_neg hne]

private theorem raw_displacement_real {w : ℂ} (hw : w ∈ weldClosed) (hi : w.im = 0) :
    rawWeldDisplacementLog upperFixedPoint F w = log (X w - upperFixedPoint) := by
  have hne : w ≠ weldingUnit (stripLiftAngle upperFixedPoint F) := (hc.real_regular hw hi).2
  obtain ⟨hq, hy, he⟩ := welding_upper_log_data hc.lift.pos hc.lift.lt hw hne
  have hre : (weldingLogUpper (stripLiftAngle upperFixedPoint F) w w).re = 0 := by
    apply Real.exp_injective
    rw [Real.exp_zero, ← norm_exp, he, weldingMobius_norm_eq_one hc.lift.pos hc.lift.lt hi]
  rw [rawWeldDisplacementLog, h.lift_log_real upperFixedPoint_spec hq hy hre,
    hc.xu w hw.1 hw.2, liftUpper, if_neg hne]

/-- The upper-band displacement branch extends analytically across the
regular boundary and agrees with the principal logarithm on the diameter. -/
theorem exists_weldDisplacement_extension :
    ∃ r : ℂ → ℂ, AnalyticOnNhd ℂ r (weldClosed \ {weldingUnit (stripLiftAngle upperFixedPoint F)}) ∧
      EqOn r (rawWeldDisplacementLog upperFixedPoint F)
        (weldClosed \ {weldingUnit (stripLiftAngle upperFixedPoint F)}) ∧
      (∀ w ∈ weldClosed \ {weldingUnit (stripLiftAngle upperFixedPoint F)},
        exp (r w) = X w - upperFixedPoint) ∧
      ∀ w ∈ weldClosed, w.im = 0 → r w = log (X w - upperFixedPoint) := by
  let S := weldRegular (weldingUnit (stripLiftAngle upperFixedPoint F))
  have hsub : weldInterior ⊆ S := (interior_weldTop (weldingUnit_norm _)).trans weldTop_regular
  have hcl : S ⊆ closure weldInterior := fun _ hw => weldClosed_closure hw.1
  have hp (w : ℂ) (hw : w ∈ S) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧
      ∀ᶠ v in 𝓝[weldInterior] w, g v = rawWeldDisplacementLog upperFixedPoint F v := by
    obtain ⟨g, hg, he⟩ := hc.raw_displacement_germ h hw
    refine ⟨g, hg, ?_⟩
    filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with v hv hv'
    exact (hv (hsub hv').1).symm
  obtain ⟨r, hr, he⟩ := analytic_extension_on_convex weldInterior_open
    (weldRegular_convex (weldingUnit_norm _)) hsub hcl hp
  have hEq : EqOn r (rawWeldDisplacementLog upperFixedPoint F) S := by
    intro w hw
    obtain ⟨g, hg, hgE⟩ := hc.raw_displacement_germ h hw
    haveI : NeBot (𝓝[weldInterior] w) := mem_closure_iff_nhdsWithin_neBot.mp (hcl hw)
    have ht : Tendsto r (𝓝[weldInterior] w) (𝓝 (g w)) := by
      apply hg.continuousAt.continuousWithinAt.congr'
      filter_upwards [nhdsWithin_le_nhds hgE, self_mem_nhdsWithin] with v hv hv'
      exact ((he hv').trans (hv (hsub hv').1)).symm
    exact (tendsto_nhds_unique (hr _ hw).continuousAt.continuousWithinAt ht).trans
      (hgE.self_of_nhds hw.1).symm
  refine ⟨r, hr, hEq, ?_, ?_⟩
  · intro w hw
    rw [hEq hw]
    exact hc.raw_displacement_exp h hw
  · intro w hw hi
    rw [hEq (hc.real_regular hw hi)]
    exact hc.raw_displacement_real h hw hi

end LiftedCharts
end
end FiniteJulia
