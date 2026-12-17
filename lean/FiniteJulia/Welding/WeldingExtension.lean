import FiniteJulia.Strip.StripExtension

open Filter Metric Set Topology

namespace FiniteJulia

/-- Local analytic extensions at the regular points of the closed disk can
be chosen to agree with its boundary values and extend across every regular
boundary point. The two exceptional points retain their continuous values. -/
theorem disk_chart_extension {A : ℂ → ℂ} {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hc : ContinuousOn A {w : ℂ | ‖w‖ ≤ 1})
    (hg : ∀ p : ℂ, ‖p‖ ≤ 1 → p ≠ u → p ≠ v →
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f p ∧ ∀ᶠ w in 𝓝 p, ‖w‖ ≤ 1 → A w = f w) :
    ∃ X : ℂ → ℂ, DiffContOnCl ℂ X (ball 0 1) ∧
      (∀ w : ℂ, ‖w‖ ≤ 1 → X w = A w) ∧
      ∀ w : ℂ, ‖w‖ = 1 → w ≠ u → w ≠ v → AnalyticAt ℂ X w := by
  let D := ball (0 : ℂ) 1
  let T := closedBall (0 : ℂ) 1
  let S := T ∩ {w | w ≠ u ∧ w ≠ v}
  have hT : T = {w : ℂ | ‖w‖ ≤ 1} := by
    ext z
    exact mem_closedBall_zero_iff
  have hCA : ContinuousOn A T := by rwa [hT]
  have hsub : D ⊆ S := by
    intro z hz
    have hn := mem_ball_zero_iff.mp hz
    exact ⟨ball_subset_closedBall hz, fun he => hn.ne (he ▸ hu), fun he => hn.ne (he ▸ hv)⟩
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using hy
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa only [hb0, ha1, zero_smul, one_smul, add_zero] using hx
    by_cases hxy : x = y
    · subst y
      simpa only [← add_smul, hab, one_smul] using hx
    exact hsub (combo_mem_ball_of_ne hx.1 hy.1 hxy (lt_of_le_of_ne ha (Ne.symm ha0))
      (lt_of_le_of_ne hb (Ne.symm hb0)) hab)
  have hcl : S ⊆ closure D := by
    change S ⊆ closure (ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero]
    exact inter_subset_left
  have hloc (p : ℂ) (hp : p ∈ S) : ∃ f : ℂ → ℂ, AnalyticAt ℂ f p ∧ f =ᶠ[𝓝[D] p] A := by
    obtain ⟨f, hf, he⟩ := hg p (mem_closedBall_zero_iff.mp hp.1) hp.2.1 hp.2.2
    refine ⟨f, hf, ?_⟩
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with z hz hzD
    exact (hz (mem_ball_zero_iff.mp hzD).le).symm
  obtain ⟨G, hG, hGA⟩ := analytic_extension_on_convex isOpen_ball hconv hsub hcl hloc
  have hAgree (p : ℂ) (hp : p ∈ S) : G p = A p := by
    haveI : NeBot (𝓝[D] p) := mem_closure_iff_nhdsWithin_neBot.mp (hcl hp)
    have hlimG : Tendsto G (𝓝[D] p) (𝓝 (G p)) :=
      (hG p hp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlimA : Tendsto A (𝓝[D] p) (𝓝 (A p)) :=
      (hCA p hp.1).mono ball_subset_closedBall
    have hEq : G =ᶠ[𝓝[D] p] A := eventually_mem_nhdsWithin.mono fun _ hz => hGA hz
    exact tendsto_nhds_unique hlimG (hlimA.congr' hEq.symm)
  let X (w : ℂ) := if w = u ∨ w = v then A w else G w
  have hXA (w : ℂ) (hw : w ∈ T) : X w = A w := by
    by_cases he : w = u ∨ w = v
    · simp only [X, if_pos he]
    · change (if w = u ∨ w = v then A w else G w) = A w
      rw [if_neg he]
      exact hAgree w ⟨hw, not_or.mp he⟩
  have hX : AnalyticOnNhd ℂ X S := by
    intro w hw
    have hu' : ∀ᶠ z in 𝓝 w, z ≠ u := isOpen_ne.mem_nhds hw.2.1
    have hv' : ∀ᶠ z in 𝓝 w, z ≠ v := isOpen_ne.mem_nhds hw.2.2
    exact (hG w hw).congr ((hu'.and hv').mono fun _ hz => (if_neg (not_or.mpr hz)).symm)
  refine ⟨X, DiffContOnCl.mk_ball (fun w hw => (hX w (hsub hw)).differentiableAt.differentiableWithinAt)
    (hCA.congr hXA), fun w hw => hXA w (mem_closedBall_zero_iff.mpr hw), ?_⟩
  intro w hw hwu hwv
  exact hX w ⟨mem_closedBall_zero_iff.mpr hw.le, hwu, hwv⟩

end FiniteJulia
