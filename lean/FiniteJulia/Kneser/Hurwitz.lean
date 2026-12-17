import FiniteJulia.Kneser.Montel
import Mathlib.Analysis.Complex.AbsMax

open Filter Metric Set
open scoped Topology

namespace FiniteJulia

private theorem not_isolated_zero_of_locally_uniform_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {D : Set ℂ} (hD : IsOpen D) {f : ι → ℂ → ℂ} {F : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn f F l D)
    (hhol : ∀ᶠ i in l, DifferentiableOn ℂ (f i) D) (hne : ∀ᶠ i in l, ∀ w ∈ D, f i w ≠ 0)
    {z : ℂ} (hz : z ∈ D) (hzero : F z = 0) (hiso : ∀ᶠ w in 𝓝[≠] z, F w ≠ 0) : False := by
  have hnhds : {w | w ∈ D ∧ (w ≠ z → F w ≠ 0)} ∈ 𝓝 z := by
    filter_upwards [hD.mem_nhds hz, eventually_nhdsWithin_iff.mp hiso] with w hw hF
    exact ⟨hw, hF⟩
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  have hcb : closedBall z r ⊆ D := fun w hw => (hball hw).1
  have hS : sphere z r ⊆ D := sphere_subset_closedBall.trans hcb
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere z r).exists_isMinOn (NormedSpace.sphere_nonempty.mpr hr.le)
    ((hconv.differentiableOn hhol hD).continuousOn.mono hS).norm
  have hwF : 0 < ‖F w‖ := norm_pos_iff.mpr
    ((hball (sphere_subset_closedBall hw)).2 (ne_of_mem_sphere hw hr.ne'))
  let ε := ‖F w‖ / 2
  have hε : 0 < ε := half_pos hwF
  have hin := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp hconv _ hS (isCompact_sphere z r)
  have hlower : ∀ᶠ i in l, ε ≤ ‖f i z‖ := by
    filter_upwards [hhol, hne, Metric.tendstoUniformlyOn_iff.mp hin ε hε] with i hi hni huni
    have hbound (y : ℂ) (hy : y ∈ sphere z r) : ε ≤ ‖f i y‖ := by
      have h := huni y hy
      rw [dist_eq_norm] at h
      have htri : ‖F y‖ ≤ ‖F y - f i y‖ + ‖f i y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (F y - f i y) (f i y)
      have hwy : ‖F w‖ ≤ ‖F y‖ := hmin hy
      linarith [show 2 * ε = ‖F w‖ by dsimp [ε]; ring]
    have hRec : DiffContOnCl ℂ (fun y => (f i y)⁻¹) (ball z r) := by
      apply (hi.diffContOnCl_ball hcb).inv
      intro y hy
      exact hni y (hcb (closure_ball_subset_closedBall hy))
    have hinv : ‖(f i z)⁻¹‖ ≤ ε⁻¹ := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hRec ?_
        (subset_closure (mem_ball_self hr))
      rw [frontier_ball _ hr.ne']
      intro y hy
      rw [norm_inv]
      exact inv_anti₀ hε (hbound y hy)
    rw [norm_inv] at hinv
    exact (inv_le_inv₀ (norm_pos_iff.mpr (hni z hz)) hε).mp hinv
  have h := ge_of_tendsto (hconv.tendsto_at hz).norm hlower
  rw [hzero, norm_zero] at h
  exact hε.not_ge h

/-- Hurwitz's theorem for a locally uniform limit of holomorphic functions that are eventually
nowhere zero on a preconnected open set. -/
theorem hurwitz_zero_or_nonvanishing {ι : Type*} {l : Filter ι} [l.NeBot]
    {D : Set ℂ} (hD : IsOpen D) (hpre : IsPreconnected D) {f : ι → ℂ → ℂ} {F : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn f F l D)
    (hhol : ∀ᶠ i in l, DifferentiableOn ℂ (f i) D) (hne : ∀ᶠ i in l, ∀ z ∈ D, f i z ≠ 0) :
    EqOn F 0 D ∨ ∀ z ∈ D, F z ≠ 0 := by
  by_cases h : ∀ z ∈ D, F z ≠ 0
  · exact Or.inr h
  push_neg at h
  obtain ⟨z, hz, hzero⟩ := h
  have hF := (hconv.differentiableOn hhol hD).analyticOnNhd hD
  rcases (hF z hz).eventually_eq_zero_or_eventually_ne_zero with hloc | hiso
  · exact Or.inl (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hz hloc)
  · exact (not_isolated_zero_of_locally_uniform_limit hD hconv hhol hne hz hzero hiso).elim

theorem tendstoLocallyUniformlyOn_sub_value {ι : Type*} {l : Filter ι} {D : Set ℂ}
    {f : ι → ℂ → ℂ} {F : ℂ → ℂ} (h : TendstoLocallyUniformlyOn f F l D) {x : ℂ} (hx : x ∈ D) :
    TendstoLocallyUniformlyOn (fun i w => f i w - f i x) (fun w => F w - F x) l D := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε z hz
  obtain ⟨S, hS, hnear⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp h (ε / 2) (half_pos hε) z hz
  refine ⟨S, hS, ?_⟩
  filter_upwards [hnear, Metric.tendsto_nhds.mp (h.tendsto_at hx) (ε / 2) (half_pos hε)]
    with i hi hix y hy
  have hiy := hi y hy
  rw [dist_eq_norm] at hix hiy ⊢
  calc
    _ = ‖(F y - f i y) + (f i x - F x)‖ := by congr 1; ring
    _ ≤ ‖F y - f i y‖ + ‖f i x - F x‖ := norm_add_le _ _
    _ < ε := by linarith

/-- A locally uniform limit of injective holomorphic functions on a preconnected open set is
injective or constant. -/
theorem hurwitz_injOn_or_const {ι : Type*} {l : Filter ι} [l.NeBot]
    {D : Set ℂ} (hD : IsOpen D) (hpre : IsPreconnected D) {f : ι → ℂ → ℂ} {F : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn f F l D)
    (hhol : ∀ᶠ i in l, DifferentiableOn ℂ (f i) D) (hinj : ∀ᶠ i in l, InjOn (f i) D) :
    InjOn F D ∨ ∃ c : ℂ, EqOn F (fun _ => c) D := by
  by_cases hconst : ∃ c : ℂ, EqOn F (fun _ => c) D
  · exact Or.inr hconst
  left
  intro x hx y hy hxy
  by_contra hne
  let U := D \ {x}
  have hU : IsOpen U := hD.sdiff isClosed_singleton
  have hyU : y ∈ U := ⟨hy, fun he => hne (mem_singleton_iff.mp he).symm⟩
  have hG : AnalyticOnNhd ℂ (fun w => F w - F x) D :=
    ((hconv.differentiableOn hhol hD).sub_const (F x)).analyticOnNhd hD
  rcases (hG y hy).eventually_eq_zero_or_eventually_ne_zero with heq | hiso
  · have ha := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hy heq
    exact hconst ⟨F x, fun z hz => sub_eq_zero.mp (ha hz)⟩
  have hg := (tendstoLocallyUniformlyOn_sub_value hconv hx).mono (show U ⊆ D from diff_subset)
  have hgHol : ∀ᶠ i in l, DifferentiableOn ℂ (fun w => f i w - f i x) U :=
    hhol.mono fun i hi => (hi.sub_const (f i x)).mono diff_subset
  have hgNe : ∀ᶠ i in l, ∀ z ∈ U, f i z - f i x ≠ 0 := by
    filter_upwards [hinj] with i hi z hz
    exact sub_ne_zero.mpr (fun he => hz.2 (mem_singleton_iff.mpr (hi hz.1 hx he)))
  exact not_isolated_zero_of_locally_uniform_limit hU hg hgHol hgNe hyU (sub_eq_zero.mpr hxy.symm) hiso

/-- An analytic function that is injective on a neighborhood has nonzero derivative at its center. -/
theorem deriv_ne_zero_of_analyticAt_injOn_nhds {F : ℂ → ℂ} {z : ℂ} {s : Set ℂ}
    (hF : AnalyticAt ℂ F z) (hs : s ∈ 𝓝 z) (hinj : InjOn F s) : deriv F z ≠ 0 := by
  let M := ‖deriv F z‖ + 1
  have hM : {w : ℂ | w ∈ s ∧ AnalyticAt ℂ F w ∧ ‖deriv F w‖ < M} ∈ 𝓝 z := by
    filter_upwards [hs, hF.eventually_analyticAt,
      hF.deriv.continuousAt.norm.tendsto.eventually (Iio_mem_nhds (lt_add_one ‖deriv F z‖))]
      with w hw ha hd
    exact ⟨hw, ha, hd⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hM
  let d := r / 2
  have hd : 0 < d := half_pos hr
  let U := ball z d
  have hsub : U ⊆ ball z r := ball_subset_ball (half_le_self hr.le)
  have hAt (w : ℂ) (hw : w ∈ ball z r) : DifferentiableAt ℂ F w := (hball hw).2.1.differentiableAt
  have hderiv (w : ℂ) (hw : w ∈ ball z r) : ‖deriv F w‖ ≤ M := (hball hw).2.2.le
  let t (j : ℕ) : ℝ := d / ((j : ℝ) + 1)
  have htpos (j : ℕ) : 0 < t j := div_pos hd (by positivity)
  have htne (j : ℕ) : (t j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (htpos j).ne'
  have htNorm (j : ℕ) : ‖(t j : ℂ)‖ = t j := Complex.norm_of_nonneg (htpos j).le
  have htd (j : ℕ) : t j ≤ d := div_le_self hd.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hshift (j : ℕ) {w : ℂ} (hw : w ∈ U) : w + (t j : ℂ) ∈ ball z r := by
    have hwd : ‖w - z‖ < d := by simpa only [mem_ball, dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm]
    calc
      ‖w + (t j : ℂ) - z‖ = ‖(w - z) + (t j : ℂ)‖ := by congr 1; ring
      _ ≤ ‖w - z‖ + t j := by simpa only [htNorm] using norm_add_le (w - z) (t j : ℂ)
      _ < r := by linarith [htd j, show d = r / 2 from rfl]
  let Q (j : ℕ) (w : ℂ) : ℂ := (F (w + (t j : ℂ)) - F w) / (t j : ℂ)
  have hQ (j : ℕ) : DifferentiableOn ℂ (Q j) U := by
    intro w hw
    have hshift' : DifferentiableAt ℂ (fun y => F (y + (t j : ℂ))) w :=
      (hAt _ (hshift j hw)).comp w (differentiableAt_id.add_const _)
    exact ((hshift'.sub (hAt w (hsub hw))).div_const _).differentiableWithinAt
  have hQne (j : ℕ) (w : ℂ) (hw : w ∈ U) : Q j w ≠ 0 := by
    apply div_ne_zero _ (htne j)
    apply sub_ne_zero.mpr
    intro he
    have hh := hinj (hball (hshift j hw)).1 (hball (hsub hw)).1 he
    exact htne j (add_left_cancel (by simpa only [add_zero] using hh))
  have hQbound (j : ℕ) (w : ℂ) (hw : w ∈ U) : ‖Q j w‖ ≤ M := by
    change ‖(F (w + (t j : ℂ)) - F w) / (t j : ℂ)‖ ≤ M
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (htne j))]
    have h := (convex_ball z r).norm_image_sub_le_of_norm_deriv_le hAt hderiv (hsub hw) (hshift j hw)
    simpa only [add_sub_cancel_left] using h
  obtain ⟨u, G, hu, hconv, _, _⟩ := montel_subsequence isOpen_ball hQ hQbound
  have htend : Tendsto (fun j : ℕ => (t j : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    have htReal : Tendsto t atTop (𝓝 0) := by
      simpa only [t, ← mul_div_assoc, mul_one, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul d
    have htCast : Tendsto Complex.ofReal (𝓝 0) (𝓝 (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htCast.comp htReal)
      (Eventually.of_forall htne)
  have hG (w : ℂ) (hw : w ∈ U) : G w = deriv F w := by
    apply tendsto_nhds_unique (hconv.tendsto_at hw)
    have h := ((hAt w (hsub hw)).hasDerivAt.tendsto_slope_zero.comp htend).comp hu.tendsto_atTop
    simpa only [Function.comp_apply, Q, div_eq_mul_inv, smul_eq_mul, mul_comm] using h
  have hz : z ∈ U := mem_ball_self hd
  intro hzero
  rcases hurwitz_zero_or_nonvanishing isOpen_ball (convex_ball z d).isPreconnected hconv
      (Eventually.of_forall fun j => hQ (u j)) (Eventually.of_forall fun j => hQne (u j)) with heq | hne
  · obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (x := z) (r := d / 2)).mpr (half_pos hd).le
    have hyU : y ∈ U := mem_ball.mpr ((mem_sphere.mp hy).trans_lt (half_lt_self hd))
    have hderiv₀ (w : ℂ) (hw : w ∈ U) : ‖deriv F w‖ ≤ 0 := by
      rw [← hG w hw, heq hw, Pi.zero_apply, norm_zero]
    have h := (convex_ball z d).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => hAt w (hsub hw)) hderiv₀ hz hyU
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    exact ne_of_mem_sphere hy (half_pos hd).ne' (hinj (hball (hsub hyU)).1 (hball (hsub hz)).1 h)
  · exact hne z hz ((hG z hz).trans hzero)

end FiniteJulia
