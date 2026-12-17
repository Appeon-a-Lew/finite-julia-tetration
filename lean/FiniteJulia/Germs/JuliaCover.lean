import FiniteJulia.Estimates.Main
import FiniteJulia.Germs.VitaliPatch
import FiniteJulia.Germs.IntervalIdentity

open Filter Metric Set Topology

namespace FiniteJulia

private theorem julia_local_bound_of_cover {ι : Type*} {D : ι → Set ℂ}
    (hcover : ball (0 : ℂ) R ⊆ ⋃ i, D i) (ho : ∀ i, IsOpen (D i))
    (hb : ∀ i, ∃ M : ℝ, ∀ n, ∀ z ∈ D i, ‖juliaEval n z‖ ≤ M) :
    ∀ z ∈ ball (0 : ℂ) R, ∃ S ∈ 𝓝 z, ∃ M : ℝ, ∀ n, ∀ w ∈ S, ‖juliaEval n w‖ ≤ M := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
  obtain ⟨M, hM⟩ := hb i
  exact ⟨D i, (ho i).mem_nhds hi, M, hM⟩

/-- Degree-uniform bounds on an open cover of the disk give compactness of every
subsequence, with analyticity, normalization, and the Julia equation for its limit. -/
theorem julia_disk_subsequence_of_cover {ι : Type*} {D : ι → Set ℂ}
    (hcover : ball (0 : ℂ) R ⊆ ⋃ i, D i) (ho : ∀ i, IsOpen (D i))
    (hb : ∀ i, ∃ M : ℝ, ∀ n, ∀ z ∈ D i, ‖juliaEval n z‖ ≤ M)
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ (u : ℕ → ℕ) (F : ℂ → ℂ), StrictMono u ∧
      TendstoLocallyUniformlyOn (juliaEval ∘ v ∘ u) F atTop (ball 0 R) ∧
      DifferentiableOn ℂ F (ball 0 R) ∧ F 0 = 1 ∧ F 1 = 1 ∧
      ∀ z ∈ leftDomain upperFixedPoint, F (Complex.exp z) = Complex.exp z * F z := by
  obtain ⟨u, F, hu, hlim, hF⟩ := montel_subsequence_of_locally_bounded isOpen_ball
    (f := juliaEval ∘ v) (fun n => (juliaPoly (v n)).differentiable.differentiableOn)
    (by
      intro z hz
      obtain ⟨S, hS, M, hM⟩ := julia_local_bound_of_cover hcover ho hb z hz
      exact ⟨S, hS, M, fun n => hM (v n)⟩)
  have hR : 1 < R := upperFixedPoint_spec.one_lt
  have hzero : (0 : ℂ) ∈ ball 0 R := mem_ball_self (zero_lt_one.trans hR)
  have hone : (1 : ℂ) ∈ ball 0 R := by simpa only [mem_ball_zero_iff, norm_one] using hR
  have hnorm₀ : F 0 = 1 := by
    have h := hlim.tendsto_at hzero
    have hpoly (n : ℕ) : juliaEval n 0 = 1 := (juliaPoly_system n).2.1
    simp only [Function.comp_apply, hpoly] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hnorm₁ : F 1 = 1 := by
    have h := hlim.tendsto_at hone
    simp only [Function.comp_apply, juliaEval, juliaPoly_eval_one] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  refine ⟨u, F, hu, hlim, hF, hnorm₀, hnorm₁, ?_⟩
  let V := leftDomain upperFixedPoint
  have hV : IsOpen V :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hV0 : (0 : ℂ) ∈ V :=
    ⟨mem_ball_zero_iff.mp hzero, upperFixedPoint_spec.re_pos⟩
  have hVpre : IsPreconnected V :=
    ((disk_convex _).inter (convex_halfSpace_lt
      ⟨Complex.add_re, Complex.smul_re⟩ upperFixedPoint.re)).isPreconnected
  have hsub {z : ℂ} (hz : z ∈ V) : z ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr hz.1
  have hexp {z : ℂ} (hz : z ∈ V) : Complex.exp z ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr (upperFixedPoint_spec.exp_norm_lt hz)
  have hFa := hF.analyticOnNhd isOpen_ball
  have hleft : AnalyticOnNhd ℂ (fun z => F (Complex.exp z)) V :=
    fun _ hz => (hFa _ (hexp hz)).comp' analyticAt_cexp
  have hright : AnalyticOnNhd ℂ (fun z => Complex.exp z * F z) V :=
    fun _ hz => analyticAt_cexp.fun_mul (hFa _ (hsub hz))
  obtain ⟨r, hr, hres⟩ := unconditional_residual_disk
  have hlocal : (fun z => F (Complex.exp z)) =ᶠ[𝓝 0] fun z => Complex.exp z * F z := by
    filter_upwards [hV.eventually_mem hV0, closedBall_mem_nhds (0 : ℂ) hr] with z hz hzr
    have h₀ := hlim.tendsto_at (hsub hz)
    have h₁ := hlim.tendsto_at (hexp hz)
    have hd := (hres.tendsto_at hzr).comp (hv.comp hu).tendsto_atTop
    have he := (hd.add h₀).const_mul (Complex.exp z)
    rw [zero_add] at he
    apply tendsto_nhds_unique h₁
    apply he.congr'
    refine Eventually.of_forall fun n => ?_
    change Complex.exp z *
      (residual (juliaEval (v (u n))) z + juliaEval (v (u n)) z) =
      juliaEval (v (u n)) (Complex.exp z)
    rw [residual, sub_add_cancel, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, one_mul]
  exact hleft.eqOn_of_preconnected_of_eventuallyEq hright hVpre hV0 hlocal

/-- With degree-uniform bounds on an open cover, convergence to the Kneser
target at points accumulating inside the disk implies the full Julia limit. -/
theorem julia_limit_of_cover {ι : Type*} {D : ι → Set ℂ}
    (hcover : ball (0 : ℂ) R ⊆ ⋃ i, D i) (ho : ∀ i, IsOpen (D i))
    (hb : ∀ i, ∃ M : ℝ, ∀ n, ∀ z ∈ D i, ‖juliaEval n z‖ ≤ M)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) R)
    (hconv : ∃ᶠ z in 𝓝[≠] z₀, Tendsto (fun n => juliaEval n z) atTop (𝓝 (P z))) :
    JuliaLimit upperFixedPoint kneser := by
  have hlim := vitali_patch isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (f := juliaEval) (fun n => (juliaPoly n).differentiable.differentiableOn)
    (julia_local_bound_of_cover hcover ho hb) P_analytic.differentiableOn hz₀ hconv
  exact JuliaLimit.of_compact upperFixedPoint_spec fun K hK hKD =>
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hlim K hKD hK

end FiniteJulia
