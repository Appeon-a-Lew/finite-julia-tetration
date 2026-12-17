import FiniteJulia.Selection.WeldingInterior
import FiniteJulia.Welding.WeldingIdentity
import FiniteJulia.Tip.LiveCore

/-! Analytic contact across the welding arcs in the union of the two
interior-chart images. -/

namespace FiniteJulia

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace LiftedCharts

private theorem liveCore_conj {δ : ℝ} {Z X Y : ℂ → ℂ} (hc : LiftedCharts δ Z X Y)
    {z : ℂ} (hz : z ∈ liveCore X) : conj z ∈ liveCore X := by
  have hconj {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : conj w ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_conj, ← mem_ball_zero_iff]
  rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · exact Or.inl ⟨conj w, hconj hw, hc.xs w (mem_ball_zero_iff.mp hw).le⟩
  · refine Or.inr ⟨conj w, hconj hw, ?_⟩
    rw [Function.comp_apply, hc.xs w (mem_ball_zero_iff.mp hw).le, exp_conj, Function.comp_apply]

private def LiveArcContact (X Y : ℂ → ℂ) (p : ℂ) (H : ℂ → Prop) : Prop :=
  ((∀ᶠ w in 𝓝 p, H w → ‖w‖ = 1 → Y w = X w) ∧ exp (X p) ∈ liveCore X) ∨
    ((∀ᶠ w in 𝓝 p, H w → ‖w‖ = 1 → Y w = exp (X w)) ∧ X p ∈ liveCore X)

private theorem live_arc_upper {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    {p : ℂ} (hp : ‖p‖ = 1) (hi : 0 ≤ p.im)
    (hne : p ≠ weldingUnit (stripLiftAngle upperFixedPoint F)) :
    LiveArcContact X Y p (fun w => 0 ≤ w.im) := by
  rcases hc.lift.seam_eventually hi hne hp with he | he
  · left
    refine ⟨?_, ?_⟩
    · filter_upwards [he] with w hw hwi hwn
      rw [hc.xu _ hwi hwn.le, hc.yu _ hwi hwn.ge]
      exact (hw hwi hwn).choose_spec.2.2
    · obtain ⟨x, hx, hX, _⟩ := he.self_of_nhds hi hp
      rw [hc.xu _ hi hp.le, hX]
      exact Or.inl (hc.strict_companion_contact h x hx).1
  · right
    refine ⟨?_, ?_⟩
    · filter_upwards [he] with w hw hwi hwn
      rw [hc.xu _ hwi hwn.le, hc.yu _ hwi hwn.ge]
      exact (hw hwi hwn).choose_spec.2.2
    · obtain ⟨x, hx, hX, _⟩ := he.self_of_nhds hi hp
      rw [hc.xu _ hi hp.le, hX]
      exact Or.inr (hc.strict_companion_contact h x hx).2

private theorem live_arc_lower {δ : ℝ} {Z X Y : ℂ → ℂ} (hc : LiftedCharts δ Z X Y)
    {p : ℂ} (hp : ‖p‖ = 1) (he : LiveArcContact X Y (conj p) (fun w => 0 ≤ w.im)) :
    LiveArcContact X Y p (fun w => w.im ≤ 0) := by
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 p) (𝓝 (conj p)) := continuous_conj.continuousAt
  rcases he with ⟨he, hX⟩ | ⟨he, hX⟩
  · left
    refine ⟨?_, ?_⟩
    · filter_upwards [ht.eventually he] with w hw hwi hwn
      have hh := hw (by simpa using hwi) (by rwa [norm_conj])
      rw [hc.xs _ hwn.le, hc.ys _ hwn.ge] at hh
      exact (starRingEnd ℂ).injective hh
    · have hh := hc.liveCore_conj hX
      rwa [hc.xs _ hp.le, exp_conj, conj_conj] at hh
  · right
    refine ⟨?_, ?_⟩
    · filter_upwards [ht.eventually he] with w hw hwi hwn
      have hh := hw (by simpa using hwi) (by rwa [norm_conj])
      rw [hc.xs _ hwn.le, hc.ys _ hwn.ge, exp_conj] at hh
      exact (starRingEnd ℂ).injective hh
    · have hh := hc.liveCore_conj hX
      rwa [hc.xs _ hp.le, conj_conj] at hh

private theorem live_continue_arc {δ : ℝ} {Z X Y : ℂ → ℂ} (hc : LiftedCharts δ Z X Y)
    {p : ℂ} (hp : ‖p‖ = 1) (hu : p ≠ weldingUnit δ) (hv : p ≠ conj (weldingUnit δ))
    {H : ℂ → Prop} (ha : LiveArcContact X Y p H)
    (hId : ∀ {f g : ℂ → ℂ}, AnalyticAt ℂ f p → AnalyticAt ℂ g p →
      (∀ᶠ w in 𝓝 p, H w → ‖w‖ = 1 → f w = g w) → f =ᶠ[𝓝 p] g) :
    ChartContact (liveCore X) X Y p := by
  have hx := hc.xg _ hp hu hv
  obtain ⟨f, hf, he⟩ := hc.yg _ hp hu hv
  have htrans (g : ℂ → ℂ) (hg : AnalyticAt ℂ g p)
      (hY : ∀ᶠ w in 𝓝 p, H w → ‖w‖ = 1 → Y w = g w) :
      ∀ᶠ w in 𝓝 p, 1 ≤ ‖w‖ → Y w = g w := by
    have heq : f =ᶠ[𝓝 p] g := by
      apply hId hf hg
      filter_upwards [he, hY] with w hw hy hH hn
      exact (hw hn.ge).symm.trans (hy hH hn)
    filter_upwards [he, heq] with w hw hew hn
    exact (hw hn).trans hew
  refine ⟨hx, ?_⟩
  rcases ha with ⟨hy, hb⟩ | ⟨hy, hb⟩
  · exact Or.inl ⟨htrans X hx hy, hb⟩
  · exact Or.inr ⟨htrans (exp ∘ X) (analyticAt_cexp.comp hx) hy, hb⟩

theorem strict_match_circle {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    (w : ℂ) (hw : ‖w‖ = 1) (hu : w ≠ weldingUnit (stripLiftAngle upperFixedPoint F))
    (hv : w ≠ conj (weldingUnit (stripLiftAngle upperFixedPoint F))) :
    ChartContact (liveCore X) X Y w := by
  rcases le_total 0 w.im with hi | hi
  · exact hc.live_continue_arc hw hu hv (hc.live_arc_upper h hw hi hu) (upper_arc_identity hw hi)
  · have hu' : conj w ≠ weldingUnit (stripLiftAngle upperFixedPoint F) := by
      intro he
      exact hv (by rw [← he, conj_conj])
    have ha := hc.live_arc_upper h (by rwa [norm_conj]) (by simpa using hi) hu'
    exact hc.live_continue_arc hw hu hv (hc.live_arc_lower hw ha) (lower_arc_identity hw hi)

end LiftedCharts
end FiniteJulia
