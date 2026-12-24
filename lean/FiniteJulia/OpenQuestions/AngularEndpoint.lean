import FiniteJulia.Angular.AngularRate
import FiniteJulia.Interval
import FiniteJulia.Kneser.Uniqueness
import Mathlib.Analysis.Complex.AbsMax

/-! Resolution of the open endpoint question for `AngularRate.lean`:
whether the peak-angle sets `peakAngles r (G_v(r)) (v k)` recur with
positive angular measure or are eventually empty at the critical threshold
`b = G_v(r) = limsup (juliaRoot r ∘ v) atTop`.

We prove a sharp dichotomy:
1. On every sufficiently small circle `0 < r ≤ r₀ < R`, where `juliaEval`
   converges uniformly to `P`, we have `G_v(r) = 1` for every strictly
   increasing `v`, the pointwise rate satisfies `angleRate v r θ = 1`
   whenever `P (circleMap 0 r θ) ≠ 0`, and the recurring endpoint set
   `{θ | ∃ᶠ k, θ ∈ peakAngles r (G_v(r)) (v k)}` has strictly positive
   `angularMeasure` (witnessed by `{θ | 1 < ‖P (circleMap 0 r θ)‖}`).
2. Conversely, whenever `circleMax (juliaPoly n) r / G ^ n → 0` with
   `G = G_v(r) > 0`, the endpoint peak-angle sets `peakAngles r G (v k)`
   are eventually empty (hence have recurring angular measure `0`).
-/

namespace FiniteJulia
open Filter Metric Set Topology MeasureTheory
noncomputable section

private theorem tendsto_rpow_inv_natCast_one {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ => C ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hu : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hcu := Real.continuous_exp.continuousAt.tendsto.comp (hu.const_mul (Real.log C))
  simpa only [Real.rpow_def_of_pos hC, Function.comp_apply, mul_zero, Real.exp_zero] using hcu

/-! ### 1. Convergence rate equals `1` on circles of uniform convergence -/

/-- If `juliaEval` converges uniformly to `P` on the circle of radius `r > 0`,
then the root circle maxima `juliaRoot r n` converge to `1`. -/
theorem tendsto_juliaRoot_one_of_tendstoUniformlyOn {r : ℝ} (hr : 0 < r)
    (hu : TendstoUniformlyOn juliaEval P atTop (sphere (0 : ℂ) r)) :
    Tendsto (juliaRoot r) atTop (𝓝 1) := by
  have h1 := Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one
  obtain ⟨m, hm⟩ := h1.exists
  let C : ℝ := circleMax (juliaPoly m) r + 2
  have hC : 0 < C := by
    have := circleMax_nonneg (juliaPoly m) r
    linarith
  have hupper : ∀ᶠ n : ℕ in atTop, juliaRoot r n ≤ C ^ ((n : ℝ)⁻¹) := by
    filter_upwards [h1] with n hn
    have hM : circleMax (juliaPoly n) r ≤ C := by
      apply Real.sSup_le _ hC.le
      rintro _ ⟨z, hz, rfl⟩
      have hd : dist (juliaEval n z) (juliaEval m z) < 2 := by
        have htri := dist_triangle (juliaEval n z) (P z) (juliaEval m z)
        have h1' : dist (juliaEval n z) (P z) < 1 := (dist_comm _ _).trans_lt (hn z hz)
        have h2' : dist (P z) (juliaEval m z) < 1 := hm z hz
        linarith
      have hnorm_m : ‖juliaEval m z‖ ≤ circleMax (juliaPoly m) r :=
        norm_eval_le_circleMax _ (mem_sphere_zero_iff_norm.mp hz).le
      have htri0 := dist_triangle (juliaEval n z) (juliaEval m z) 0
      rw [dist_zero_right, dist_zero_right] at htri0
      change ‖juliaEval n z‖ ≤ circleMax (juliaPoly m) r + 2
      linarith
    exact Real.rpow_le_rpow (circleMax_nonneg _ _) hM (by positivity)
  have hlower : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ juliaRoot r n :=
    Eventually.of_forall fun n => one_le_juliaRoot hr.le n
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_inv_natCast_one hC) hlower hupper

theorem liminf_juliaRoot_eq_one_of_tendstoUniformlyOn {r : ℝ} (hr : 0 < r)
    (hu : TendstoUniformlyOn juliaEval P atTop (sphere (0 : ℂ) r))
    {v : ℕ → ℕ} (hv : StrictMono v) :
    liminf (juliaRoot r ∘ v) atTop = 1 :=
  ((tendsto_juliaRoot_one_of_tendstoUniformlyOn hr hu).comp hv.tendsto_atTop).liminf_eq

theorem limsup_juliaRoot_eq_one_of_tendstoUniformlyOn {r : ℝ} (hr : 0 < r)
    (hu : TendstoUniformlyOn juliaEval P atTop (sphere (0 : ℂ) r))
    {v : ℕ → ℕ} (hv : StrictMono v) :
    limsup (juliaRoot r ∘ v) atTop = 1 :=
  ((tendsto_juliaRoot_one_of_tendstoUniformlyOn hr hu).comp hv.tendsto_atTop).limsup_eq

/-! ### 2. Positive angular measure of `{θ | 1 < ‖P (circleMap 0 r θ)‖}` -/

private theorem P_not_eventuallyEq_const : ¬ (P =ᶠ[𝓝 (0 : ℂ)] fun _ => P 0) := by
  intro he
  have hR : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  have heq : EqOn P (fun _ => P 0) (ball (0 : ℂ) R) :=
    P_analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR) he
  have hlog : 0 < Real.log R := Real.log_pos upperFixedPoint_spec.one_lt
  have hre : 0 < upperFixedPoint.re := upperFixedPoint_spec.re_pos
  let t : ℝ := min upperFixedPoint.re (Real.log R) / 2
  have ht_pos : 0 < t := half_pos (lt_min hre hlog)
  have ht_re : t < upperFixedPoint.re :=
    (half_lt_self (lt_min hre hlog)).trans_le (min_le_left _ _)
  have ht_log : t < Real.log R :=
    (half_lt_self (lt_min hre hlog)).trans_le (min_le_right _ _)
  have ht_norm : ‖(t : ℂ)‖ < R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact ht_re.trans_le (Complex.re_le_norm upperFixedPoint)
  have ht_left : (t : ℂ) ∈ leftDomain upperFixedPoint :=
    ⟨ht_norm, by simpa using ht_re⟩
  have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr ht_norm
  have hexp_ball : Complex.exp (t : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_exp, Complex.ofReal_re]
    exact (Real.exp_lt_exp.mpr ht_log).trans_eq (Real.exp_log hR)
  have hres : residual P (t : ℂ) = 0 := P_julia ht_left
  unfold residual at hres
  rw [heq hexp_ball, heq ht_ball, P_zero, mul_one, sub_eq_zero] at hres
  have hnorm_exp : ‖Complex.exp (-(t : ℂ))‖ = 1 := by
    rw [hres, norm_one]
  rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_eq_one_iff] at hnorm_exp
  linarith

/-- On every circle `sphere 0 r` with `0 < r < R`, the analytic limit `P`
attains modulus strictly greater than `1`. -/
theorem exists_sphere_one_lt_norm_P {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ z ∈ sphere (0 : ℂ) r, 1 < ‖P z‖ := by
  have hR : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have ho : 𝓝 (P 0) ≤ map P (𝓝 (0 : ℂ)) :=
    (P_analytic 0 h0).eventually_constant_or_nhds_le_map_nhds.resolve_left
      P_not_eventuallyEq_const
  have him : P '' ball (0 : ℂ) r ∈ 𝓝 (P 0) :=
    ho (image_mem_map (ball_mem_nhds (0 : ℂ) hr))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp him
  have hin : (1 : ℂ) + ((δ / 2 : ℝ) : ℂ) ∈ ball (P 0) δ := by
    rw [P_zero, mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  obtain ⟨w, hw, hPw⟩ := hball hin
  have hPw_gt : 1 < ‖P w‖ := by
    rw [hPw, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  by_contra! hle
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) R := closedBall_subset_ball hrR
  have hdiff : DiffContOnCl ℂ P (ball (0 : ℂ) r) := by
    refine ⟨P_analytic.differentiableOn.mono (ball_subset_ball hrR.le), ?_⟩
    rw [closure_ball (0 : ℂ) hr.ne']
    exact P_analytic.continuousOn.mono hsub
  have hfront : ∀ z ∈ frontier (ball (0 : ℂ) r), ‖P z‖ ≤ 1 := by
    intro z hz
    exact hle z (frontier_ball_subset_sphere hz)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfront
    (subset_closure hw)
  linarith

/-- On every circle `sphere 0 r` with `0 < r < R`, there is an angle
`θ ∈ (0, 2π]` at which `1 < ‖P (circleMap 0 r θ)‖`. -/
theorem exists_angle_one_lt_norm_P {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ θ ∈ Ioc 0 (2 * Real.pi), 1 < ‖P (circleMap 0 r θ)‖ := by
  obtain ⟨z, hz, hPz⟩ := exists_sphere_one_lt_norm_P hr hrR
  have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
  have harg : circleMap 0 r (Complex.arg z) = z := by
    rw [circleMap, zero_add, ← hzn]
    exact Complex.norm_mul_exp_arg_mul_I z
  by_cases hpos : 0 < Complex.arg z
  · refine ⟨Complex.arg z, ⟨hpos, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩, ?_⟩
    rwa [harg]
  · refine ⟨Complex.arg z + 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
    · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
    · linarith [not_lt.mp hpos]
    · rw [periodic_circleMap 0 r (Complex.arg z), harg]
      exact hPz

/-- On every circle `sphere 0 r` with `0 < r < R`, the set of angles where
`1 < ‖P (circleMap 0 r θ)‖` has strictly positive normalized angular measure. -/
theorem angularMeasure_one_lt_norm_P_pos {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    0 < angularMeasure {θ : ℝ | 1 < ‖P (circleMap 0 r θ)‖} := by
  obtain ⟨θ₀, ⟨hθ₀_pos, hθ₀_le⟩, hPθ₀⟩ := exists_angle_one_lt_norm_P hr hrR
  have hcont : Continuous (fun θ : ℝ => ‖P (circleMap 0 r θ)‖) := by
    refine (P_analytic.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => ?_).norm
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]
    exact hrR
  have hev : ∀ᶠ θ in 𝓝 θ₀, 1 < ‖P (circleMap 0 r θ)‖ :=
    hcont.continuousAt.eventually (Ioi_mem_nhds hPθ₀)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hev
  let a : ℝ := max 0 (θ₀ - δ)
  have hab : a < θ₀ := max_lt hθ₀_pos (sub_lt_self θ₀ hδ)
  have hsub : Ioo a θ₀ ⊆ Ioc 0 (2 * Real.pi) ∩ {θ : ℝ | 1 < ‖P (circleMap 0 r θ)‖} := by
    intro θ ⟨haθ, hθb⟩
    refine ⟨⟨(le_max_left 0 (θ₀ - δ)).trans_lt haθ, hθb.le.trans hθ₀_le⟩, ?_⟩
    apply hδ_prop
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hθb)]
    have h1 : θ₀ - δ < θ := (le_max_right 0 (θ₀ - δ)).trans_lt haθ
    linarith
  have hfin : volume (Ioc 0 (2 * Real.pi) ∩ {θ : ℝ | 1 < ‖P (circleMap 0 r θ)‖}) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hvol_pos : 0 < volume.real (Ioo a θ₀) := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    exact sub_pos.mpr hab
  have hmono : volume.real (Ioo a θ₀) ≤
      volume.real (Ioc 0 (2 * Real.pi) ∩ {θ : ℝ | 1 < ‖P (circleMap 0 r θ)‖}) :=
    measureReal_mono hsub hfin
  rw [angularMeasure]
  exact div_pos (hvol_pos.trans_le hmono) (by positivity)

/-! ### 3. Pointwise `angleRate` on small circles -/

/-- Whenever `juliaEval n (circleMap 0 r θ) → P (circleMap 0 r θ) ≠ 0`,
the pointwise exponential growth rate along any subsequence `v` equals `1`. -/
theorem angleRate_eq_one_of_tendsto {v : ℕ → ℕ} (hv : StrictMono v) {r θ : ℝ}
    (ht : Tendsto (fun n => juliaEval n (circleMap 0 r θ)) atTop (𝓝 (P (circleMap 0 r θ))))
    (hP : P (circleMap 0 r θ) ≠ 0) :
    angleRate v r θ = 1 := by
  let c : ℝ := ‖P (circleMap 0 r θ)‖
  have hc : 0 < c := norm_pos_iff.mpr hP
  have hnorm : Tendsto (fun k => ‖juliaEval (v k) (circleMap 0 r θ)‖) atTop (𝓝 c) :=
    (ht.norm).comp hv.tendsto_atTop
  have hlo : ∀ᶠ k in atTop, (c / 2) ^ ((v k : ℝ)⁻¹) ≤
      ‖juliaEval (v k) (circleMap 0 r θ)‖ ^ ((v k : ℝ)⁻¹) := by
    filter_upwards [hnorm.eventually (Ioi_mem_nhds (half_lt_self hc))] with k hk
    exact Real.rpow_le_rpow (half_pos hc).le hk.le (by positivity)
  have hhi : ∀ᶠ k in atTop, ‖juliaEval (v k) (circleMap 0 r θ)‖ ^ ((v k : ℝ)⁻¹) ≤
      (2 * c) ^ ((v k : ℝ)⁻¹) := by
    filter_upwards [hnorm.eventually (Iio_mem_nhds (lt_two_mul_self hc))] with k hk
    exact Real.rpow_le_rpow (norm_nonneg _) hk.le (by positivity)
  have hlo_t : Tendsto (fun k => (c / 2) ^ ((v k : ℝ)⁻¹)) atTop (𝓝 1) :=
    (tendsto_rpow_inv_natCast_one (half_pos hc)).comp hv.tendsto_atTop
  have hhi_t : Tendsto (fun k => (2 * c) ^ ((v k : ℝ)⁻¹)) atTop (𝓝 1) :=
    (tendsto_rpow_inv_natCast_one (by positivity)).comp hv.tendsto_atTop
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t hlo hhi).limsup_eq

theorem angleRate_eq_one_of_tendstoUniformlyOn {v : ℕ → ℕ} (hv : StrictMono v) {r : ℝ}
    (hr : 0 < r) (hu : TendstoUniformlyOn juliaEval P atTop (sphere (0 : ℂ) r))
    {θ : ℝ} (hP : P (circleMap 0 r θ) ≠ 0) :
    angleRate v r θ = 1 :=
  angleRate_eq_one_of_tendsto hv
    (hu.tendsto_at (circleMap_mem_sphere 0 hr.le θ)) hP

/-! ### 4. Main Theorem 1: Small-radius endpoint has strictly positive recurring measure -/

theorem angular_endpoint_pos_of_tendstoUniformlyOn {r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hu : TendstoUniformlyOn juliaEval P atTop (sphere (0 : ℂ) r))
    {v : ℕ → ℕ} (hv : StrictMono v) :
    limsup (juliaRoot r ∘ v) atTop = 1 ∧
    0 < angularMeasure {θ : ℝ | ∃ᶠ k in atTop,
      θ ∈ peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k)} := by
  have hlim : limsup (juliaRoot r ∘ v) atTop = 1 :=
    limsup_juliaRoot_eq_one_of_tendstoUniformlyOn hr hu hv
  refine ⟨hlim, ?_⟩
  rw [hlim]
  have hsub : {θ : ℝ | 1 < ‖P (circleMap 0 r θ)‖} ⊆
      {θ : ℝ | ∃ᶠ k in atTop, θ ∈ peakAngles r 1 (v k)} := by
    intro θ hθ
    have ht : Tendsto (fun k => ‖juliaEval (v k) (circleMap 0 r θ)‖) atTop
        (𝓝 ‖P (circleMap 0 r θ)‖) :=
      ((hu.tendsto_at (circleMap_mem_sphere 0 hr.le θ)).norm).comp hv.tendsto_atTop
    have hev : ∀ᶠ k in atTop, θ ∈ peakAngles r 1 (v k) := by
      filter_upwards [ht.eventually (Ioi_mem_nhds hθ)] with k hk
      change (1 : ℝ) ^ (v k) ≤ ‖juliaEval (v k) (circleMap 0 r θ)‖
      rw [one_pow]
      exact hk.le
    exact hev.frequently
  exact (angularMeasure_one_lt_norm_P_pos hr hrR).trans_le (angularMeasure_mono hsub)

private theorem exists_small_uniform_radius :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      TendstoUniformlyOn juliaEval P atTop (sphere (0 : ℂ) r) := by
  obtain ⟨U, hUo, _, hUI, hUR, hU⟩ := julia_kneser_limits.1
  have h0U : (0 : ℂ) ∈ U := by
    simpa using hUI 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  let r₀ : ℝ := ε / 2
  have hr₀_pos : 0 < r₀ := half_pos hε
  have hcb_U : closedBall (0 : ℂ) r₀ ⊆ U :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hr₀_lt_R : r₀ < R := by
    have hmem : (r₀ : ℂ) ∈ ball (0 : ℂ) R :=
      hUR (hcb_U (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr₀_pos]))
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos] at hmem
    exact hmem
  refine ⟨r₀, hr₀_pos, hr₀_lt_R, fun r _ hrr₀ => ?_⟩
  have hsphere_U : sphere (0 : ℂ) r ⊆ U :=
    (sphere_subset_closedBall.trans (closedBall_subset_closedBall hrr₀)).trans hcb_U
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).mp hU _ hsphere_U
    (isCompact_sphere (0 : ℂ) r)

/-- **Main Theorem 1 (Small-Radius Endpoint Positive Measure).**
Unconditionally, there exists `0 < r₀ < R` such that on every circle of radius
`0 < r ≤ r₀` and along every strictly increasing degree sequence `v`, the upper
exponential rate is `G_v(r) = 1` and the endpoint recurring set
`{θ | ∃ᶠ k, θ ∈ peakAngles r (G_v(r)) (v k)}` has strictly positive angular measure. -/
theorem angular_endpoint_pos_small_radius :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ v : ℕ → ℕ, StrictMono v →
        limsup (juliaRoot r ∘ v) atTop = 1 ∧
        0 < angularMeasure {θ : ℝ | ∃ᶠ k in atTop,
          θ ∈ peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k)} := by
  obtain ⟨r₀, hr₀_pos, hr₀_lt_R, hu⟩ := exists_small_uniform_radius
  exact ⟨r₀, hr₀_pos, hr₀_lt_R, fun r hr hrr₀ v hv =>
    angular_endpoint_pos_of_tendstoUniformlyOn hr (hrr₀.trans_lt hr₀_lt_R) (hu r hr hrr₀) hv⟩

/-- On the same small circles `0 < r ≤ r₀`, the pointwise rate `angleRate v r θ`
equals `G_v(r) = 1` at every non-zero of `P`, so the set of angles attaining the
essential supremum `G_v(r)` also has strictly positive angular measure. -/
theorem angleRate_small_radius :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ v : ℕ → ℕ, StrictMono v →
        (∀ θ : ℝ, P (circleMap 0 r θ) ≠ 0 → angleRate v r θ = 1) ∧
        0 < angularMeasure {θ : ℝ | angleRate v r θ = limsup (juliaRoot r ∘ v) atTop} := by
  obtain ⟨r₀, hr₀_pos, hr₀_lt_R, hu⟩ := exists_small_uniform_radius
  refine ⟨r₀, hr₀_pos, hr₀_lt_R, fun r hr hrr₀ v hv => ?_⟩
  have hur := hu r hr hrr₀
  have hlim : limsup (juliaRoot r ∘ v) atTop = 1 :=
    limsup_juliaRoot_eq_one_of_tendstoUniformlyOn hr hur hv
  have hpt : ∀ θ : ℝ, P (circleMap 0 r θ) ≠ 0 → angleRate v r θ = 1 :=
    fun θ hP => angleRate_eq_one_of_tendstoUniformlyOn hv hr hur hP
  refine ⟨hpt, ?_⟩
  rw [hlim]
  have hsub : {θ : ℝ | 1 < ‖P (circleMap 0 r θ)‖} ⊆ {θ : ℝ | angleRate v r θ = 1} :=
    fun θ hθ => hpt θ (norm_pos_iff.mp (zero_lt_one.trans hθ))
  exact (angularMeasure_one_lt_norm_P_pos hr (hrr₀.trans_lt hr₀_lt_R)).trans_le
    (angularMeasure_mono hsub)

/-! ### 5. Main Theorem 2: Sub-exponential-quotient endpoint is eventually empty -/

private theorem nonneg_radius_of_pos_limsup {v : ℕ → ℕ} (hv : StrictMono v) {r G : ℝ}
    (hG : 0 < G) (hlim : limsup (juliaRoot r ∘ v) atTop = G) : 0 ≤ r := by
  by_contra hlt
  push_neg at hlt
  have hzero : ∀ᶠ k in atTop, (juliaRoot r ∘ v) k = 0 := by
    filter_upwards [hv.tendsto_atTop.eventually_gt_atTop 0] with k hk
    have hemp : sphere (0 : ℂ) r = ∅ := by
      ext z
      simp only [mem_sphere_zero_iff_norm, mem_empty_iff_false, iff_false]
      exact (hlt.trans_le (norm_nonneg z)).ne'
    change (sSup ((fun z => ‖(juliaPoly (v k)).eval z‖) '' sphere (0 : ℂ) r)) ^ ((v k : ℝ)⁻¹) = 0
    rw [hemp, image_empty, Real.sSup_empty]
    exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne'))
  have hlim0 : limsup (juliaRoot r ∘ v) atTop = 0 :=
    (limsup_congr hzero).trans (limsup_const (0 : ℝ))
  linarith

/-- Subsequence form of the endpoint-emptiness theorem: if the circle maxima along `v`
are `o(G ^ (v k))` with `G = limsup (juliaRoot r ∘ v) > 0`, then the endpoint peak sets
are eventually empty. -/
theorem angular_endpoint_empty_of_subseq_littleO {v : ℕ → ℕ} (hv : StrictMono v) {r G : ℝ}
    (hG : 0 < G)
    (ho : Tendsto (fun k : ℕ => circleMax (juliaPoly (v k)) r / G ^ (v k)) atTop (𝓝 0))
    (hlim : limsup (juliaRoot r ∘ v) atTop = G) :
    ∀ᶠ k in atTop, peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k) = ∅ := by
  have hr : 0 ≤ r := nonneg_radius_of_pos_limsup hv hG hlim
  rw [hlim]
  filter_upwards [ho.eventually (Iio_mem_nhds zero_lt_one)] with k hk
  have hlt : circleMax (juliaPoly (v k)) r < G ^ (v k) :=
    (div_lt_one (pow_pos hG (v k))).mp hk
  apply eq_empty_of_forall_notMem
  intro θ hθ
  have hle : ‖juliaEval (v k) (circleMap 0 r θ)‖ ≤ circleMax (juliaPoly (v k)) r :=
    norm_eval_le_circleMax _ (mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 hr θ)).le
  exact hlt.not_ge (hθ.trans hle)

/-- **Main Theorem 2 (Sub-Exponential-Quotient Endpoint Emptiness).**
Whenever `circleMax (juliaPoly n) r / G ^ n → 0` at the upper rate `G = G_v(r) > 0`,
the endpoint peak-angle sets `peakAngles r (G_v(r)) (v k)` are eventually empty. -/
theorem angular_endpoint_empty_of_littleO {v : ℕ → ℕ} (hv : StrictMono v) {r G : ℝ}
    (hG : 0 < G)
    (ho : Tendsto (fun n : ℕ => circleMax (juliaPoly n) r / G ^ n) atTop (𝓝 0))
    (hlim : limsup (juliaRoot r ∘ v) atTop = G) :
    ∀ᶠ k in atTop, peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k) = ∅ :=
  angular_endpoint_empty_of_subseq_littleO hv hG (ho.comp hv.tendsto_atTop) hlim

/-- Corollary: under the little-o hypothesis of `angular_endpoint_empty_of_littleO`,
the recurring endpoint angular measure is `0`. -/
theorem angularMeasure_endpoint_zero_of_littleO {v : ℕ → ℕ} (hv : StrictMono v) {r G : ℝ}
    (hG : 0 < G)
    (ho : Tendsto (fun n : ℕ => circleMax (juliaPoly n) r / G ^ n) atTop (𝓝 0))
    (hlim : limsup (juliaRoot r ∘ v) atTop = G) :
    angularMeasure {θ : ℝ | ∃ᶠ k in atTop,
      θ ∈ peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k)} = 0 := by
  have hempty := angular_endpoint_empty_of_littleO hv hG ho hlim
  have hset : {θ : ℝ | ∃ᶠ k in atTop,
      θ ∈ peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k)} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro θ hθ
    obtain ⟨k, hk_mem, hk_empty⟩ := (hθ.and_eventually hempty).exists
    rw [hk_empty] at hk_mem
    exact hk_mem
  rw [hset, angularMeasure, inter_empty, measureReal_empty, zero_div]

end
end FiniteJulia
