import FiniteJulia.Welding.WeldingDomain
import FiniteJulia.Welding.WeldingHalf

/-! The two arcs of the welding. At every regular point one component
follows the exterior trace, and the other lies in the open core. -/

namespace FiniteJulia
open Complex Metric Set Filter Topology
open scoped ComplexConjugate

/-- Interior and exterior analytic charts obtained from the same band. -/
structure LiftedCharts (δ : ℝ) (Z X Y : ℂ → ℂ) : Prop where
  lift : WeldingLift upperFixedPoint δ Z
  inside : DiffContOnCl ℂ X (ball 0 1)
  outside : ExteriorChart Y
  xu : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ 1 → X w = liftUpper δ Z upperFixedPoint w
  yu : ∀ w : ℂ, 0 ≤ w.im → 1 ≤ ‖w‖ → Y w = liftLower δ Z upperFixedPoint w
  xs : ∀ w : ℂ, ‖w‖ ≤ 1 → X (conj w) = conj (X w)
  ys : ∀ w : ℂ, 1 ≤ ‖w‖ → Y (conj w) = conj (Y w)
  xg : ∀ w : ℂ, ‖w‖ = 1 → w ≠ weldingUnit δ → w ≠ conj (weldingUnit δ) →
    AnalyticAt ℂ X w
  yg : ∀ w : ℂ, ‖w‖ = 1 → w ≠ weldingUnit δ → w ≠ conj (weldingUnit δ) →
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f w ∧ ∀ᶠ z in 𝓝 w, 1 ≤ ‖z‖ → Y z = f z

/-- Contact on one half of the circle, before analytic continuation. -/
def ArcContact (X Y : ℂ → ℂ) (p : ℂ) (H : ℂ → Prop) : Prop :=
  ((∀ᶠ w in 𝓝 p, H w → ‖w‖ = 1 → Y w = X w) ∧ exp (X p) ∈ weldingCore X) ∨
  ((∀ᶠ w in 𝓝 p, H w → ‖w‖ = 1 → Y w = exp (X w)) ∧ X p ∈ weldingCore X)

namespace LiftedCharts
variable {δ : ℝ} {Z X Y : ℂ → ℂ} (h : LiftedCharts δ Z X Y)
include h

theorem zero : X 0 = 0 := (h.xu _ le_rfl (by simp)).trans h.lift.upper_zero

theorem tip : X (weldingUnit δ) = upperFixedPoint ∧ Y (weldingUnit δ) = upperFixedPoint := by
  have hi : 0 ≤ (weldingUnit δ).im := by
    rw [weldingUnit_im]
    exact (Real.sin_pos_of_pos_of_lt_pi h.lift.pos h.lift.lt).le
  rw [h.xu _ hi (weldingUnit_norm δ).le,h.yu _ hi (weldingUnit_norm δ).ge]
  simp [liftUpper,liftLower]

theorem tip' : X (conj (weldingUnit δ)) = conj upperFixedPoint ∧
    Y (conj (weldingUnit δ)) = conj upperFixedPoint := by
  rw [h.xs _ (weldingUnit_norm δ).le,h.ys _ (weldingUnit_norm δ).ge,h.tip.1,h.tip.2]
  exact ⟨rfl,rfl⟩

theorem image : Z '' openUpperBand ⊆ X '' ball 0 1 := by
  rw [← h.lift.upper_image]
  rintro _ ⟨w,⟨hi,hn⟩,rfl⟩
  exact ⟨w,mem_ball_zero_iff.mpr hn,h.xu _ hi.le hn.le⟩

theorem core_conj {z : ℂ} (hz : z ∈ weldingCore X) : conj z ∈ weldingCore X := by
  have hc {w : ℂ} {r : ℝ} (hw : w ∈ ball 0 r) : conj w ∈ ball 0 r := by
    rwa [mem_ball_zero_iff,norm_conj,← mem_ball_zero_iff]
  rcases hz with (hz | ⟨w,hw,rfl⟩) | ⟨w,hw,rfl⟩
  · exact Or.inl (Or.inl (hc hz))
  · exact Or.inl (Or.inr ⟨_,hc hw,h.xs w (mem_ball_zero_iff.mp hw).le⟩)
  · refine Or.inr ⟨_,hc hw,?_⟩
    rw [Function.comp_apply,h.xs _ (mem_ball_zero_iff.mp hw).le,exp_conj,Function.comp_apply]

theorem arc_upper
    (h₀ : ∀ x : ℝ, x ≤ 0 → exp (Z x) ∈ ball 0 R ∪ Z '' openUpperBand)
    (hπ : ∀ x : ℝ, x ≤ 0 → Z ((x:ℂ) + Real.pi * I) ∈
      ball 0 R ∪ (exp ∘ Z) '' openUpperBand)
    {p : ℂ} (hp : ‖p‖ = 1) (hi : 0 ≤ p.im) (hne : p ≠ weldingUnit δ) :
    ArcContact X Y p (fun w => 0 ≤ w.im) := by
  rcases h.lift.seam_eventually hi hne hp with he | he
  · left
    refine ⟨?_,?_⟩
    · filter_upwards [he] with w hw hw₀ hwn
      rw [h.xu _ hw₀ hwn.le,h.yu _ hw₀ hwn.ge]
      exact (hw hw₀ hwn).choose_spec.2.2
    · obtain ⟨x,hx,hX,_⟩ := he.self_of_nhds hi hp
      rw [h.xu _ hi hp.le,hX]
      exact Or.inl ((h₀ x hx).imp_right fun hZ => h.image hZ)
  · right
    refine ⟨?_,?_⟩
    · filter_upwards [he] with w hw hw₀ hwn
      rw [h.xu _ hw₀ hwn.le,h.yu _ hw₀ hwn.ge]
      exact (hw hw₀ hwn).choose_spec.2.2
    · obtain ⟨x,hx,hX,_⟩ := he.self_of_nhds hi hp
      rw [h.xu _ hi hp.le,hX]
      rcases hπ x hx with hb | hb
      · exact Or.inl (Or.inl hb)
      · right
        rw [image_comp] at hb ⊢
        exact image_mono h.image hb

theorem arc_lower {p : ℂ} (hp : ‖p‖ = 1)
    (hu : ArcContact X Y (conj p) (fun w => 0 ≤ w.im)) :
    ArcContact X Y p (fun w => w.im ≤ 0) := by
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 p) (𝓝 (conj p)) := continuous_conj.continuousAt
  rcases hu with ⟨he,hX⟩ | ⟨he,hX⟩
  · left
    refine ⟨?_,?_⟩
    · filter_upwards [ht.eventually he] with w hw hw₀ hwn
      have hh := hw (by simpa using hw₀) (by rwa [norm_conj])
      rw [h.xs _ hwn.le,h.ys _ hwn.ge] at hh
      exact (starRingEnd ℂ).injective hh
    · have hc := h.core_conj hX
      rwa [h.xs _ hp.le,exp_conj,conj_conj] at hc
  · right
    refine ⟨?_,?_⟩
    · filter_upwards [ht.eventually he] with w hw hw₀ hwn
      have hh := hw (by simpa using hw₀) (by rwa [norm_conj])
      rw [h.xs _ hwn.le,h.ys _ hwn.ge,exp_conj] at hh
      exact (starRingEnd ℂ).injective hh
    · have hc := h.core_conj hX
      rwa [h.xs _ hp.le,conj_conj] at hc

end LiftedCharts
end FiniteJulia
