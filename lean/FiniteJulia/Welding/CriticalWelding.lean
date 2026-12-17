import FiniteJulia.Welding.WeldingContact
import FiniteJulia.Welding.WeldingExtension
import FiniteJulia.Welding.WeldingInfinity
import FiniteJulia.Welding.WeldingMirror
import FiniteJulia.Strip.StripExistence
import FiniteJulia.Welding.StripLiftEnd

/-! Construction of the pair of charts for the actual principal fixed
point of the exponential. No assumption about the polynomials enters. -/

namespace FiniteJulia
open Complex Metric Set Filter Topology
open scoped ComplexConjugate

theorem WeldingLift.charts {δ : ℝ} {Z : ℂ → ℂ} (h : WeldingLift upperFixedPoint δ Z) :
    ∃ X Y : ℂ → ℂ, LiftedCharts δ Z X Y := by
  let u := weldingUnit δ
  have hi : 0 < u.im := by
    rw [show u = weldingUnit δ from rfl,weldingUnit_im]
    exact Real.sin_pos_of_pos_of_lt_pi h.pos h.lt
  have hu : ‖u‖ = 1 := weldingUnit_norm _
  have hv : ‖conj u‖ = 1 := by rw [norm_conj,hu]
  obtain ⟨hxs,hxc,hxg⟩ := mirrored_extension (Q := fun w => ‖w‖ ≤ 1)
    (A := liftUpper δ Z upperFixedPoint) hi (Or.inl rfl) h.upper_real h.upper_tip h.upper_germ
  obtain ⟨X,hX,hxe,hXa⟩ := disk_chart_extension hu hv hxc hxg
  obtain ⟨hys,hyc,hyg⟩ := mirrored_extension (Q := fun w => 1 ≤ ‖w‖)
    (A := liftLower δ Z upperFixedPoint) hi (Or.inr rfl) h.lower_real h.lower_tip h.lower_germ
  let Y := mirrored (liftLower δ Z upperFixedPoint)
  have hYa (w : ℂ) (hw : 1 < ‖w‖) : AnalyticAt ℂ Y w := by
    obtain ⟨g,hg,he⟩ := hyg w hw.le (by rintro rfl; exact hw.ne hu.symm)
      (by rintro rfl; exact hw.ne hv.symm)
    apply hg.congr
    filter_upwards [he,continuous_norm.continuousAt.eventually (lt_mem_nhds hw)] with z hz hn
    exact (hz (le_of_lt hn)).symm
  have hye : ∀ w : ℂ, 0 ≤ w.im → 1 ≤ ‖w‖ → Y w = liftLower δ Z upperFixedPoint w :=
    fun _ hw _ => mirrored_of_nonneg hw
  refine ⟨X,Y,h,hX,h.exterior_chart hye hys hYa hyc,?_,hye,?_,hys,hXa,fun w hw => hyg w hw.ge⟩
  · intro w hi' hw
    exact (hxe w hw).trans (mirrored_of_nonneg hi')
  · intro w hw
    rw [hxe _ (by rwa [norm_conj]),hxe _ hw,hxs _ hw]

/-- Existence of a bounded test domain with the required two analytic
parametrizations, including their common trace at the principal tip. -/
theorem critical_welding : ∃ U : Set ℂ, ∃ X Y : ℂ → ℂ, JuliaWelding U X Y := by
  obtain ⟨F,hF⟩ := upperFixedPoint_spec.exists_stripMap
  obtain ⟨X,Y,hc⟩ := (hF.welding_lift upperFixedPoint_spec).charts
  obtain ⟨U,hu⟩ := hF.welding hc
  exact ⟨U,X,Y,hu⟩

end FiniteJulia
