import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! A bounded holomorphic germ along an ultrafilter has an analytic limit. -/

open Filter Metric Set Topology

namespace FiniteJulia

/-- The functions indexed by an ultrafilter are eventually holomorphic and
uniformly bounded on one fixed neighborhood of the point. -/
def GermBound {ι : Type*} (l : Ultrafilter ι) (f : ι → ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ i in (l : Filter ι),
    DifferentiableOn ℂ (f i) (ball x r) ∧ ∀ z ∈ ball x r, ‖f i z‖ ≤ C

/-- The pointwise ultrafilter limit of a family of functions. -/
noncomputable def germLim {ι : Type*} (l : Ultrafilter ι) (f : ι → ℂ → ℂ) (x : ℂ) : ℂ :=
  limUnder (l : Filter ι) (fun i => f i x)

namespace GermBound

variable {ι : Type*} {l : Ultrafilter ι} {f : ι → ℂ → ℂ} {x : ℂ}

private theorem tendsto_of_norm_le {C : ℝ}
    (h : ∀ᶠ i in (l : Filter ι), ‖f i x‖ ≤ C) :
    Tendsto (fun i => f i x) (l : Filter ι) (𝓝 (germLim l f x)) := by
  change Tendsto (fun i => f i x) (l : Filter ι) (𝓝 (limUnder (l : Filter ι) (fun i => f i x)))
  apply tendsto_nhds_limUnder
  let v := l.map (fun i => f i x)
  have hv : closedBall (0 : ℂ) C ∈ v := by
    apply Ultrafilter.mem_map.mpr
    exact h.mono (fun _ hi => mem_closedBall_zero_iff.mpr hi)
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds' v hv
  exact ⟨a, ha⟩

theorem tendsto_const (h : GermBound l f x) :
    Tendsto (fun i => f i x) (l : Filter ι) (𝓝 (germLim l f x)) := by
  obtain ⟨r, hr, C, hC⟩ := h
  exact tendsto_of_norm_le (hC.mono (fun _ hi => hi.2 x (mem_ball_self hr)))

theorem eventually (h : GermBound l f x) : ∀ᶠ y in 𝓝 x, GermBound l f y := by
  obtain ⟨r, hr, C, hC⟩ := h
  filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
  have hsub : ball y (r / 2) ⊆ ball x r :=
    ball_subset_ball' (by linarith [mem_ball.mp hy])
  exact ⟨r / 2, half_pos hr, C, hC.mono (fun _ hi =>
    ⟨hi.1.mono hsub, fun z hz => hi.2 z (hsub hz)⟩)⟩

private theorem exists_lipschitz_control (h : GermBound l f x) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧
      (∀ z ∈ ball x r, Tendsto (fun i => f i z) (l : Filter ι) (𝓝 (germLim l f z))) ∧
      ∀ᶠ i in (l : Filter ι), DifferentiableOn ℂ (f i) (ball x r) ∧
        ∀ z ∈ ball x r, ∀ w ∈ ball x r, dist (f i z) (f i w) ≤ K * dist z w := by
  obtain ⟨r, hr, C, hC⟩ := h
  let s := r / 2
  have hs : 0 < s := half_pos hr
  have hsub : ball x s ⊆ ball x r := ball_subset_ball (half_le_self hr.le)
  let K := max C 1 / s
  have hK : 0 < K := div_pos (zero_lt_one.trans_le (le_max_right _ _)) hs
  refine ⟨s, hs, K, hK, ?_, ?_⟩
  · exact fun z hz => tendsto_of_norm_le (hC.mono (fun _ hi => hi.2 z (hsub hz)))
  filter_upwards [hC] with i hi
  have hderiv (z : ℂ) (hz : z ∈ ball x s) : ‖deriv (f i) z‖ ≤ K := by
    have hzcb : closedBall z s ⊆ ball x r := by
      apply closedBall_subset_ball'
      dsimp only [s] at hz ⊢
      linarith [mem_ball.mp hz]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs (hi.1.diffContOnCl_ball hzcb)
    intro w hw
    exact (hi.2 w (hzcb (sphere_subset_closedBall hw))).trans (le_max_left _ _)
  refine ⟨hi.1.mono hsub, fun z hz w hw => ?_⟩
  have hLip := (convex_ball x s).norm_image_sub_le_of_norm_deriv_le
    (fun a ha => hi.1.differentiableAt (isOpen_ball.mem_nhds (hsub ha))) hderiv hw hz
  simpa only [dist_eq_norm] using hLip

private theorem exists_locally_uniform (h : GermBound l f x) :
    ∃ r : ℝ, 0 < r ∧
      TendstoLocallyUniformlyOn f (germLim l f) (l : Filter ι) (ball x r) ∧
      ∀ᶠ i in (l : Filter ι), DifferentiableOn ℂ (f i) (ball x r) := by
  obtain ⟨r, hr, K, hK, hpoint, hctl⟩ := h.exists_lipschitz_control
  refine ⟨r, hr, Metric.tendstoLocallyUniformlyOn_iff.mpr ?_, hctl.mono (fun _ hi => hi.1)⟩
  have hLip (z : ℂ) (hz : z ∈ ball x r) (w : ℂ) (hw : w ∈ ball x r) :
      dist (germLim l f z) (germLim l f w) ≤ K * dist z w :=
    le_of_tendsto ((hpoint z hz).dist (hpoint w hw))
      (hctl.mono (fun _ hi => hi.2 z hz w hw))
  intro ε hε y hy
  let δ := ε / (3 * K)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hKδ : K * δ = ε / 3 := by dsimp [δ]; field_simp
  refine ⟨ball y δ ∩ ball x r, inter_mem (nhdsWithin_le_nhds (ball_mem_nhds y hδ))
    self_mem_nhdsWithin, ?_⟩
  filter_upwards [hctl, Metric.tendsto_nhds.mp (hpoint y hy) (ε / 3) (by positivity)]
    with i hi hiy z hz
  have hp : K * dist z y < ε / 3 :=
    (mul_lt_mul_of_pos_left (mem_ball.mp hz.1) hK).trans_eq hKδ
  have h₁ := hLip z hz.2 y hy
  have h₂ := hi.2 z hz.2 y hy
  have h₃ := dist_triangle (germLim l f z) (germLim l f y) (f i z)
  have h₄ := dist_triangle (germLim l f y) (f i y) (f i z)
  rw [dist_comm (germLim l f y) (f i y), dist_comm (f i y) (f i z)] at h₄
  linarith only [hp, hiy, h₁, h₂, h₃, h₄]

theorem analyticAt (h : GermBound l f x) : AnalyticAt ℂ (germLim l f) x := by
  obtain ⟨r, hr, hconv, hh⟩ := h.exists_locally_uniform
  exact ((hconv.differentiableOn hh isOpen_ball).analyticOnNhd isOpen_ball) x (mem_ball_self hr)

/-- Moving the evaluation point along the same ultrafilter does not change
the limit at its limiting point. -/
theorem tendsto (h : GermBound l f x) {z : ι → ℂ} (hz : Tendsto z (l : Filter ι) (𝓝 x)) :
    Tendsto (fun i => f i (z i)) (l : Filter ι) (𝓝 (germLim l f x)) := by
  obtain ⟨r, hr, K, hK, hpoint, hctl⟩ := h.exists_lipschitz_control
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min r (ε / (2 * K))
  have hδ : 0 < δ := lt_min hr (div_pos hε (by positivity))
  filter_upwards [hz.eventually (ball_mem_nhds x hδ), hctl,
    Metric.tendsto_nhds.mp (hpoint x (mem_ball_self hr)) (ε / 2) (by positivity)] with i hi hi' hi''
  have hsub : ball x δ ⊆ ball x r := ball_subset_ball (min_le_left _ _)
  have hb := hi'.2 (z i) (hsub hi) x (mem_ball_self hr)
  have hdist : K * dist (z i) x < ε / 2 := calc
    _ < K * (ε / (2 * K)) :=
      mul_lt_mul_of_pos_left ((mem_ball.mp hi).trans_le (min_le_right _ _)) hK
    _ = _ := by field_simp
  have htriangle := dist_triangle (f i (z i)) (f i x) (germLim l f x)
  linarith only [hb, hdist, htriangle, hi'']

end GermBound
end FiniteJulia
