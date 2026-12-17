import FiniteJulia.Germs.VitaliPatch
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Filter Metric Set Topology

namespace FiniteJulia

private theorem isPreconnected_punctured_unit_disk :
    IsPreconnected {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1} := by
  have heq : Complex.exp '' {z : ℂ | z.re < 0} = {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Complex.exp_ne_zero z, by
        rw [Complex.norm_exp]
        exact Real.exp_lt_one_iff.mpr hz⟩
    · intro hw
      rcases hw with ⟨hw₀, hw₁⟩
      refine ⟨Complex.log w, ?_, Complex.exp_log hw₀⟩
      change (Complex.log w).re < 0
      rw [Complex.log_re]
      exact Real.log_neg (norm_pos_iff.mpr hw₀) hw₁
  rw [← heq]
  exact (convex_halfSpace_re_lt 0).isPreconnected.image _
    Complex.continuous_exp.continuousOn

private theorem mem_closure_punctured_unit_disk {z : ℂ} (hz : ‖z‖ = 1) :
    z ∈ closure {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1} := by
  have hz₀ : z ≠ 0 := by
    intro he
    simp [he] at hz
  have hc : z ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hz]
  have hnear : ∀ᶠ w : ℂ in 𝓝 z, w ≠ 0 := isOpen_ne.mem_nhds hz₀
  exact mem_closure_iff_frequently.mpr
    (((mem_closure_iff_frequently.mp hc).and_eventually hnear).mono fun w hw =>
      ⟨hw.2, mem_ball_zero_iff.mp hw.1⟩)

/-- Interior convergence seeded near one boundary point propagates across
any boundary point with uniform local bounds and holomorphic extension. -/
theorem chart_vitali {F : ℕ → ℂ → ℂ} {B : ℝ}
    (hd : ∀ n, DifferentiableOn ℂ (F n) {w | w ≠ 0 ∧ ‖w‖ < 1})
    (hb : ∀ n, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → ‖F n w‖ ≤ B)
    {p : ℂ} (hp : ‖p‖ = 1)
    (hseed : ∀ᶠ w in 𝓝 p, ‖w‖ < 1 → Tendsto (fun k => F k w) atTop (𝓝 0))
    {b : ℂ} (hbn : ‖b‖ = 1) {C : ℝ}
    (hd' : ∀ᶠ w in 𝓝 b, ∀ n, DifferentiableAt ℂ (F n) w ∧ ‖F n w‖ ≤ C) :
    ∃ V ∈ 𝓝 b, TendstoLocallyUniformlyOn F (fun _ => 0) atTop V := by
  let D : Set ℂ := {w | w ≠ 0 ∧ ‖w‖ < 1}
  have hDo : IsOpen D := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hd'
  let V := ball b r
  have hV : V ∈ 𝓝 b := ball_mem_nhds _ hr
  let U := D ∪ V
  have hUo : IsOpen U := hDo.union isOpen_ball
  obtain ⟨u, huV, huD⟩ :=
    (mem_closure_iff_nhds.mp (mem_closure_punctured_unit_disk hbn)) V hV
  have hUc : IsPreconnected U :=
    IsPreconnected.union u huD huV isPreconnected_punctured_unit_disk
      (convex_ball b r).isPreconnected
  have hdiff (n : ℕ) : DifferentiableOn ℂ (F n) U := by
    rintro x (hx | hx)
    · exact ((hd n).differentiableAt (hDo.mem_nhds hx)).differentiableWithinAt
    · exact (hnear (mem_ball.mp hx) n).1.differentiableWithinAt
  have hbound (x : ℂ) (hx : x ∈ U) :
      ∃ S ∈ 𝓝 x, ∃ M : ℝ, ∀ n, ∀ z ∈ S, ‖F n z‖ ≤ M := by
    rcases hx with hx | hx
    · exact ⟨D, hDo.mem_nhds hx, B, fun n z hz => hb n z hz.1 hz.2⟩
    · exact ⟨V, isOpen_ball.mem_nhds hx, C, fun n _ hz => (hnear (mem_ball.mp hz) n).2⟩
  obtain ⟨s, hs, hseedBall⟩ := Metric.eventually_nhds_iff.mp hseed
  obtain ⟨z₀, hz₀s, hz₀D⟩ := (mem_closure_iff_nhds.mp (mem_closure_punctured_unit_disk hp))
    (ball p s) (ball_mem_nhds _ hs)
  have hseedNear : ∀ᶠ w in 𝓝[≠] z₀, w ∈ ball p s ∩ D :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_ball.inter hDo).mem_nhds ⟨hz₀s, hz₀D⟩)
  have hconv : ∃ᶠ w in 𝓝[≠] z₀, Tendsto (fun k => F k w) atTop (𝓝 0) :=
    (hseedNear.mono fun _ hw => hseedBall (mem_ball.mp hw.1) hw.2.2).frequently
  have hlim := vitali_patch hUo hUc hdiff hbound
    (differentiableOn_const (0 : ℂ)) (Or.inl hz₀D) hconv
  exact ⟨V, hV, hlim.mono subset_union_right⟩

end FiniteJulia
