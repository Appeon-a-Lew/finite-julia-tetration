import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

open Filter Metric Set Topology
open scoped Topology UniformConvergence

namespace FiniteJulia

private theorem holomorphic_equicontinuous {D : Set ℂ} (hD : IsOpen D)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) D)
    (hbound : ∀ x ∈ D, ∃ S ∈ 𝓝 x, ∃ M : ℝ, ∀ n, ∀ z ∈ S, ‖f n z‖ ≤ M) :
    Equicontinuous (fun n (z : D) => f n z) := by
  intro x
  obtain ⟨S, hS, M, hM⟩ := hbound x x.property
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds x.property) hS)
  let d := r / 2
  have hd : 0 < d := half_pos hr
  have hsub : ball (x : ℂ) d ⊆ D :=
    (ball_subset_ball (half_le_self hr.le)).trans (hball.trans inter_subset_left)
  have hderiv (n : ℕ) (w : ℂ) (hw : w ∈ ball (x : ℂ) d) : ‖deriv (f n) w‖ ≤ M / d := by
    have hcb : closedBall w d ⊆ D ∩ S := by
      apply (closedBall_subset_ball' ?_).trans hball
      dsimp only [d] at hw ⊢
      linarith [mem_ball.mp hw]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
      ((hf n).diffContOnCl_ball (hcb.trans inter_subset_left))
      (fun z hz => hM n z (hcb (sphere_subset_closedBall hz)).2)
  have hmod : Continuous (fun y : D => (M / d) * dist y x) :=
    continuous_const.mul (continuous_id.dist continuous_const)
  apply Metric.equicontinuousAt_of_continuity_modulus (fun y : D => (M / d) * dist y x)
    (by simpa only [dist_self, mul_zero] using (hmod.continuousAt (x := x)).tendsto)
  filter_upwards [ball_mem_nhds x hd] with y hy n
  have hy' : (y : ℂ) ∈ ball (x : ℂ) d := hy
  have h := (convex_ball (x : ℂ) d).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hf n).differentiableAt (hD.mem_nhds (hsub hz))) (hderiv n) hy' (mem_ball_self hd)
  change dist (f n x) (f n y) ≤ (M / d) * dist (y : ℂ) (x : ℂ)
  rw [dist_comm (y : ℂ) (x : ℂ), dist_eq_norm, dist_eq_norm]
  exact h

/-- A locally uniformly bounded sequence of holomorphic functions on an open set has a locally
uniformly convergent subsequence with a holomorphic limit. -/
theorem montel_subsequence_of_locally_bounded {D : Set ℂ} (hD : IsOpen D)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) D)
    (hbound : ∀ x ∈ D, ∃ S ∈ 𝓝 x, ∃ M : ℝ, ∀ n, ∀ z ∈ S, ‖f n z‖ ≤ M) :
    ∃ (u : ℕ → ℕ) (F : ℂ → ℂ), StrictMono u ∧
      TendstoLocallyUniformlyOn (f ∘ u) F atTop D ∧ DifferentiableOn ℂ F D := by
  classical
  letI : LocallyCompactSpace D := hD.locallyCompactSpace
  let g (n : ℕ) : C(D, ℂ) := ⟨fun z => f n z, (hf n).continuousOn.restrict⟩
  let S := range g
  have hEq : Equicontinuous (fun n (x : D) => g n x) := holomorphic_equicontinuous hD hf hbound
  have hIndex (k : S) : ∃ n, g n = k.1 := k.property
  choose n hn using hIndex
  have hEqS : Equicontinuous (fun k : S => (k.1 : D → ℂ)) := by
    have heq : (fun k : S => (k.1 : D → ℂ)) = (fun n (x : D) => g n x) ∘ n := by
      funext k x
      exact congrArg (fun h : C(D, ℂ) => h x) (hn k).symm
    rw [heq]
    exact hEq.comp n
  let 𝔖 : Set (Set D) := {K | IsCompact K}
  letI : T2Space (D →ᵤ[𝔖] ℂ) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hEmb : IsClosedEmbedding (UniformOnFun.ofFun 𝔖 ∘ fun k : C(D, ℂ) => (k : D → ℂ)) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hCompact : IsCompact (closure S) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun _ hK => hK) hEmb
      (fun K _ => hEqS.equicontinuousOn K) (by
        intro K _ x _
        obtain ⟨V, hV, M, hM⟩ := hbound x x.property
        refine ⟨closedBall 0 M, isCompact_closedBall _ _, ?_⟩
        rintro _ ⟨j, rfl⟩
        exact mem_closedBall_zero_iff.mpr (hM j x (mem_of_mem_nhds hV)))
  obtain ⟨G, _, u, hu, hG⟩ := hCompact.isSeqCompact (fun j => subset_closure (mem_range_self j))
  let F (z : ℂ) : ℂ := if hz : z ∈ D then G ⟨z, hz⟩ else 0
  have hconv : TendstoLocallyUniformlyOn (f ∘ u) F atTop D := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have h := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hG
    convert h using 1
    ext z
    simp [F, z.property]
  exact ⟨u, F, hu, hconv, hconv.differentiableOn (Eventually.of_forall (fun j => hf (u j))) hD⟩

/-- In Montel's theorem, a uniform bound on the entire domain passes to the limit. -/
theorem montel_subsequence {D : Set ℂ} (hD : IsOpen D)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) D) {M : ℝ}
    (hM : ∀ n, ∀ z ∈ D, ‖f n z‖ ≤ M) :
    ∃ (u : ℕ → ℕ) (F : ℂ → ℂ), StrictMono u ∧
      TendstoLocallyUniformlyOn (f ∘ u) F atTop D ∧ DifferentiableOn ℂ F D ∧
      (∀ z ∈ D, ‖F z‖ ≤ M) := by
  obtain ⟨u, F, hu, hconv, hF⟩ := montel_subsequence_of_locally_bounded hD hf
    (fun x hx => ⟨D, hD.mem_nhds hx, M, hM⟩)
  refine ⟨u, F, hu, hconv, hF, ?_⟩
  intro z hz
  exact mem_closedBall_zero_iff.mp (isClosed_closedBall.mem_of_tendsto (hconv.tendsto_at hz)
    (Eventually.of_forall (fun j => mem_closedBall_zero_iff.mpr (hM (u j) z hz))))

end FiniteJulia
