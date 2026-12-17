import FiniteJulia.Welding.WeldingTrace
import FiniteJulia.Welding.WeldingIdentity
import FiniteJulia.Welding.StripTurnCover
import FiniteJulia.Welding.StripAuxiliary

/-! Turning agreement on the circle into agreement on analytic germs,
and filling a whole neighborhood of the principal exponential fixed point. -/

namespace FiniteJulia
open Complex Metric Set Filter Topology
open scoped ComplexConjugate

namespace LiftedCharts
variable {δ : ℝ} {Z X Y : ℂ → ℂ} (h : LiftedCharts δ Z X Y)
include h

private theorem continue_arc {p : ℂ} (hp : ‖p‖ = 1)
    (hu : p ≠ weldingUnit δ) (hv : p ≠ conj (weldingUnit δ)) {H : ℂ → Prop}
    (ha : ArcContact X Y p H)
    (hId : ∀ {f g : ℂ → ℂ}, AnalyticAt ℂ f p → AnalyticAt ℂ g p →
      (∀ᶠ w in 𝓝 p, H w → ‖w‖ = 1 → f w = g w) → f =ᶠ[𝓝 p] g) :
    ChartContact (weldingCore X) X Y p := by
  have hx := h.xg _ hp hu hv
  obtain ⟨f,hf,he⟩ := h.yg _ hp hu hv
  have htrans (g : ℂ → ℂ) (hg : AnalyticAt ℂ g p)
      (hY : ∀ᶠ w in 𝓝 p, H w → ‖w‖ = 1 → Y w = g w) :
      ∀ᶠ w in 𝓝 p, 1 ≤ ‖w‖ → Y w = g w := by
    have heq : f =ᶠ[𝓝 p] g := by
      apply hId hf hg
      filter_upwards [he,hY] with w hw hy hH hn
      exact (hw hn.ge).symm.trans (hy hH hn)
    filter_upwards [he,heq] with w hw hew hn
    exact (hw hn).trans hew
  refine ⟨hx,?_⟩
  rcases ha with ⟨hy,hb⟩ | ⟨hy,hb⟩
  · exact Or.inl ⟨htrans X hx hy,hb⟩
  · exact Or.inr ⟨htrans (exp ∘ X) (analyticAt_cexp.comp hx) hy,hb⟩

theorem match_circle
    (h₀ : ∀ x : ℝ, x ≤ 0 → exp (Z x) ∈ ball 0 R ∪ Z '' openUpperBand)
    (hπ : ∀ x : ℝ, x ≤ 0 → Z ((x:ℂ) + Real.pi * I) ∈
      ball 0 R ∪ (exp ∘ Z) '' openUpperBand)
    (p : ℂ) (hp : ‖p‖ = 1) :
    ChartContact (weldingCore X) X Y p ∨
      (Y p = X p ∧ Y p = exp (X p) ∧ ‖Y p‖ ≤ R) := by
  rcases eq_or_ne p (weldingUnit δ) with rfl | hu
  · right
    rw [h.tip.1,h.tip.2,upperFixedPoint_spec.fixed]
    exact ⟨rfl,rfl,le_rfl⟩
  rcases eq_or_ne p (conj (weldingUnit δ)) with rfl | hv
  · right
    rw [h.tip'.1,h.tip'.2,exp_conj,upperFixedPoint_spec.fixed,norm_conj]
    exact ⟨rfl,rfl,le_rfl⟩
  left
  rcases le_total 0 p.im with hi | hi
  · exact h.continue_arc hp hu hv (h.arc_upper h₀ hπ hp hi hu) (upper_arc_identity hp hi)
  · have hu' : conj p ≠ weldingUnit δ := by
      intro he
      exact hv (by rw [← he,conj_conj])
    have ha := h.arc_upper h₀ hπ (by rwa [norm_conj]) (by simpa using hi) hu'
    exact h.continue_arc hp hu hv (h.arc_lower hp ha) (lower_arc_identity hp hi)

end LiftedCharts

namespace StripMap
variable {F X Y : ℂ → ℂ} (h : StripMap upperFixedPoint F)
  (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
include h hc

theorem chart_around :
    ∃ r > 0, sphere upperFixedPoint r ⊆ closure (weldingCore X) := by
  obtain ⟨r,hr,hcover⟩ := h.sphere_turn_cover upperFixedPoint_spec
  refine ⟨r,hr,fun z hz => ?_⟩
  rcases le_or_gt ‖z‖ R with hle | hgt
  · have hball : z ∈ closure (ball (0:ℂ) R) := by
      rw [closure_ball _ (zero_lt_one.trans upperFixedPoint_spec.one_lt).ne']
      exact mem_closedBall_zero_iff.mpr hle
    exact closure_mono (subset_union_left.trans subset_union_left) hball
  obtain ⟨n,u,hu,hr',⟨ht,ht'⟩,he⟩ := hcover z hz hgt
  have hm := hc.image (h.lift_image upperFixedPoint_spec hu hr' ht ht')
  apply subset_closure
  rcases he with rfl | rfl
  · exact Or.inl (Or.inr hm)
  · right
    rw [Function.iterate_succ_apply',image_comp]
    exact mem_image_of_mem _ hm

theorem welding : ∃ U : Set ℂ, JuliaWelding U X Y :=
  exists_juliaWelding hc.inside hc.zero ⟨_,weldingUnit_norm _,hc.tip.1⟩ hc.outside
    (h.chart_around hc) (hc.match_circle (h.exp_stripLift_lower_edge upperFixedPoint_spec)
      (h.stripLift_upper_edge upperFixedPoint_spec))

end StripMap
end FiniteJulia
