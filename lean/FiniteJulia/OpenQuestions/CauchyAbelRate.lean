import FiniteJulia.Preprint.Geometry
import FiniteJulia.Preprint.Tetration
import FiniteJulia.Selection.UpperTip
import FiniteJulia.Selection.WeldRatio
import FiniteJulia.Selection.WeldRatioReal
import FiniteJulia.Selection.WeldRatioTip
import FiniteJulia.Winding.StripExponent
import FiniteJulia.Estimates.Wedge
import FiniteJulia.Estimates.JetRate
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Unconditional Polynomial Convergence Rate & Harmonic Mode Decay via Cauchy–Abel Integral

This file proves unconditional quantitative polynomial convergence rates for the
unaccelerated finite Julia polynomials `juliaPoly n`, their Kneser harmonic error
coefficients `harmonicError k n`, their fixed Taylor coefficients, and the
reconstructed Kneser real tetration `Reconstruction.Tn n` on compact subsets of
`(-2, ∞)`.

Key exponent:
* For every `k ≥ 1`, the `k`-th Kneser harmonic error decays at rate
  `harmonicRate k = k * (beta upperFixedPoint - 1) - tipLambda.re - 1 / 2`,
  growing linearly in `k` with exact slope `beta upperFixedPoint - 1 ≈ 3.44695`.
* For `k = 1`, `cauchyAbelRate = harmonicRate 1 > 2.15`, which gives the unconditional
  polynomial convergence rate `O(n^(-cauchyAbelRate))` for `p_n - P` on a connected open
  complex neighborhood of `[0, 1]`, for every fixed Taylor coefficient `[z^j] p_n`,
  and for `Tn n - T` uniformly on every compact subset of `(-2, ∞)`.
-/

namespace FiniteJulia
open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real Interval
noncomputable section

/-! ## Section 1: Rate Constants and Exponential–Gamma Integrals -/

/-- Exact polynomial decay exponent for the `k`-th Kneser harmonic error mode. -/
def harmonicRate (k : ℕ) : ℝ :=
  (k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re - 1 / 2

/-- Unconditional polynomial convergence exponent (`k = 1`). -/
def cauchyAbelRate : ℝ := harmonicRate 1

theorem cauchyAbelRate_eq :
    cauchyAbelRate = beta upperFixedPoint - 1 - tipLambda.re - 1 / 2 := by
  simp [cauchyAbelRate, harmonicRate]

theorem tipLambda_re_pos : 0 < tipLambda.re := by
  rw [tipLambda, stripGamma_inv_re]
  have hL := upperFixedPoint_spec.precise_bounds
  have hdiv : upperFixedPoint.im / (2 * Real.pi) < 1 := by
    rw [div_lt_one Real.two_pi_pos]
    linarith [hL.2.2.2, Real.pi_gt_three]
  linarith

theorem tipLambda_re_lt : tipLambda.re < 0.788 := by
  rw [tipLambda, stripGamma_inv_re]
  have hL := upperFixedPoint_spec.precise_bounds
  have hdiv : (0.212 : ℝ) < upperFixedPoint.im / (2 * Real.pi) := by
    rw [lt_div_iff₀ Real.two_pi_pos]
    linarith [hL.2.2.1, Real.pi_lt_d6]
  linarith

theorem beta_upperFixedPoint_gt : (4.446 : ℝ) < beta upperFixedPoint := by
  have hL := upperFixedPoint_spec.precise_bounds
  rw [beta]
  have hsq : ‖upperFixedPoint‖ ^ 2 < 1.8895 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hr : upperFixedPoint.re ^ 2 < 0.1013 := by nlinarith [hL.1, hL.2.1]
    have hi : upperFixedPoint.im ^ 2 < 1.7882 := by nlinarith [hL.2.2.1, hL.2.2.2]
    linarith
  have hpos : 0 < ‖upperFixedPoint‖ ^ 2 := sq_pos_of_pos (zero_lt_one.trans upperFixedPoint_spec.one_lt)
  rw [lt_div_iff₀ hpos]
  have hnum : (8.401 : ℝ) < 2 * Real.pi * upperFixedPoint.im := by
    have h1 := mul_lt_mul_of_pos_right Real.pi_gt_d6 (by linarith [hL.2.2.1] : (0 : ℝ) < 2 * upperFixedPoint.im)
    nlinarith [hL.2.2.1]
  nlinarith

theorem cauchyAbelRate_gt : (2.15 : ℝ) < cauchyAbelRate := by
  rw [cauchyAbelRate_eq]
  have hβ := beta_upperFixedPoint_gt
  have hα := tipLambda_re_lt
  linarith

theorem harmonicRate_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    harmonicRate k₁ ≤ harmonicRate k₂ := by
  unfold harmonicRate
  have hβ : 0 ≤ beta upperFixedPoint - 1 := by
    linarith [upperFixedPoint_spec.beta_gt_four]
  have hk : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast h
  nlinarith

theorem harmonicRate_pos {k : ℕ} (hk : 1 ≤ k) : 0 < harmonicRate k :=
  (by linarith [cauchyAbelRate_gt] : (0 : ℝ) < cauchyAbelRate).trans_le (harmonicRate_mono hk)

/-- Elementary exponential–Gamma integral bound:
`∫_{t₀}^∞ exp (-η t) exp (-c n exp (-t)) dt ≤ c^(-η) Γ(η) n^(-η)`. -/
theorem integral_exp_neg_mul_exp_neg_exp_le {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    {n : ℕ} (hn : 0 < n) (t₀ : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-η * t) * Real.exp (-c * (n : ℝ) * Real.exp (-t)))
      (Ioi t₀) ∧
    (∫ t in Ioi t₀, Real.exp (-η * t) * Real.exp (-c * (n : ℝ) * Real.exp (-t))) ≤
      (c ^ (-η) * Real.Gamma η) * (n : ℝ) ^ (-η) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let a : ℝ := c * (n : ℝ)
  have ha : 0 < a := mul_pos hc hn'
  let f : ℝ → ℝ := fun t => a * Real.exp (-t)
  have hfinj : InjOn f (Ioi t₀) := by
    intro x _ y _ hxy
    have h1 : Real.exp (-x) = Real.exp (-y) := mul_left_cancel₀ ha.ne' hxy
    linarith [Real.exp_injective h1]
  have hfderiv : ∀ x ∈ Ioi t₀, HasDerivWithinAt f (-f x) (Ioi t₀) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h2 : HasDerivAt f (a * -Real.exp (-x)) x := h1.const_mul a
    convert h2.hasDerivWithinAt using 1
    dsimp [f]; ring
  have hfimg : f '' Ioi t₀ = Ioo 0 (a * Real.exp (-t₀)) := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mul_pos ha (Real.exp_pos _),
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg ht)) ha⟩
    · rintro ⟨hu₀, hu₁⟩
      refine ⟨-Real.log (u / a), ?_, ?_⟩
      · change t₀ < -Real.log (u / a)
        rw [lt_neg, Real.log_lt_iff_lt_exp (div_pos hu₀ ha), div_lt_iff₀ ha, mul_comm]
        exact hu₁
      · dsimp [f]
        rw [neg_neg, Real.exp_log (div_pos hu₀ ha), mul_div_cancel₀ _ ha.ne']
  let g : ℝ → ℝ := fun u => Real.exp (-u) * u ^ (η - 1)
  have hgInt : IntegrableOn g (Ioi (0 : ℝ)) := by
    have h := Real.Gamma_eq_integral hη
    by_contra hnot
    rw [integral_undef hnot] at h
    exact (Real.Gamma_pos_of_pos hη).ne' h
  have hgSub : IntegrableOn g (Ioo 0 (a * Real.exp (-t₀))) :=
    hgInt.mono_set Ioo_subset_Ioi_self
  have hrew : ∀ t ∈ Ioi t₀,
      Real.exp (-η * t) * Real.exp (-c * (n : ℝ) * Real.exp (-t)) =
        a ^ (-η) * (|-f t| • g (f t)) := by
    intro t _
    have hft : 0 < f t := mul_pos ha (Real.exp_pos _)
    rw [abs_neg, abs_of_pos hft, smul_eq_mul]
    dsimp only [g, f, a]
    have hpow : (c * (n : ℝ) * Real.exp (-t)) ^ (η - 1) =
        (c * (n : ℝ)) ^ (η - 1) * Real.exp (-t) ^ (η - 1) :=
      Real.mul_rpow ha.le (Real.exp_pos _).le
    rw [hpow, ← Real.exp_mul, Real.rpow_sub ha, Real.rpow_one, Real.rpow_neg ha.le]
    have h1 : Real.exp (-t) * Real.exp (-t * (η - 1)) = Real.exp (-η * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have ha0 : (c * (n : ℝ)) ^ η ≠ 0 := (Real.rpow_pos_of_pos ha η).ne'
    have h2 : -c * (n : ℝ) * Real.exp (-t) = -(c * (n : ℝ) * Real.exp (-t)) := by ring
    rw [h2]
    calc
      Real.exp (-η * t) * Real.exp (-(c * ↑n * Real.exp (-t)))
          = (Real.exp (-t) * Real.exp (-t * (η - 1))) *
              Real.exp (-(c * ↑n * Real.exp (-t))) := by rw [h1]
      _ = ((c * ↑n) ^ η)⁻¹ *
            (c * ↑n * Real.exp (-t) *
              (Real.exp (-(c * ↑n * Real.exp (-t))) *
                ((c * ↑n) ^ η / (c * ↑n) * Real.exp (-t * (η - 1))))) := by
            field_simp [ha.ne', ha0]
  have hcompInt : IntegrableOn (fun t => |-f t| • g (f t)) (Ioi t₀) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hfderiv hfinj g).mp
      (hfimg.symm ▸ hgSub)
  have hInt : IntegrableOn
      (fun t : ℝ => Real.exp (-η * t) * Real.exp (-c * (n : ℝ) * Real.exp (-t))) (Ioi t₀) :=
    IntegrableOn.congr_fun (hcompInt.const_mul (a ^ (-η))) (fun t ht => (hrew t ht).symm)
      measurableSet_Ioi
  refine ⟨hInt, ?_⟩
  have heq : (∫ t in Ioi t₀, Real.exp (-η * t) * Real.exp (-c * (n : ℝ) * Real.exp (-t))) =
      a ^ (-η) * ∫ u in Ioo 0 (a * Real.exp (-t₀)), g u := by
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul, ← hfimg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hfderiv hfinj g]
  rw [heq]
  have hle : (∫ u in Ioo 0 (a * Real.exp (-t₀)), g u) ≤ Real.Gamma η := by
    rw [Real.Gamma_eq_integral hη]
    apply setIntegral_mono_set hgInt _ Ioo_subset_Ioi_self.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _)
  calc
    a ^ (-η) * (∫ u in Ioo 0 (a * Real.exp (-t₀)), g u)
        ≤ a ^ (-η) * Real.Gamma η :=
      mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ha.le _)
    _ = (c ^ (-η) * Real.Gamma η) * (n : ℝ) ^ (-η) := by
      dsimp only [a]
      rw [Real.mul_rpow hc.le hn'.le]
      ring

theorem exp_decay_le_rpow {c η : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n → Real.exp (-c * (n : ℝ)) ≤ A * (n : ℝ) ^ (-η) := by
  obtain ⟨A, hA⟩ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    η c hc).comp tendsto_natCast_atTop_atTop).bddAbove_range
  refine ⟨max 1 A, by positivity, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ η * Real.exp (-c * (n : ℝ)) ≤ max 1 A :=
    (hA ⟨n, rfl⟩).trans (le_max_right _ _)
  rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn' η), mul_comm]
  exact h1

theorem geom_decay_le_rpow {r η : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n → r ^ n ≤ A * (n : ℝ) ^ (-η) := by
  rcases hr₀.eq_or_lt with rfl | hrpos
  · refine ⟨1, zero_lt_one, fun n hn => ?_⟩
    rw [zero_pow hn.ne']
    positivity
  · have hc : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hrpos hr₁)
    obtain ⟨A, hA, hle⟩ := exp_decay_le_rpow (η := η) hc
    refine ⟨A, hA, fun n hn => ?_⟩
    have heq : r ^ n = Real.exp (-(-Real.log r) * (n : ℝ)) := by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hrpos]
    rw [heq]
    exact hle n hn

/-! ## Section 2: Uniform Residual Edge Bound and Explicit Tip Ray -/

/-- Unconditional uniform edge-weighted bound for the finite Julia residual on the
entire open welding unit disk `ball 0 1` (no `M_n` factor). -/
theorem residual_uniform_edge_bound (s : WeldSystem) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ w ∈ ball (0 : ℂ) 1,
      ‖residual (juliaEval n) (s.X w)‖ ≤ C * ‖w‖ ^ n / Real.sqrt ‖edgePoly s.δ w‖ := by
  obtain ⟨B, hB, hbound⟩ := s.charts.uniform_edge_bound s.strip
  obtain ⟨C₀, hC₀, hres⟩ := edge_residual_bound (δ := s.δ) s.charts.inside s.charts.zero
  refine ⟨B * Real.sqrt C₀, mul_pos hB (Real.sqrt_pos.mpr hC₀), fun n hn w hw => ?_⟩
  have hwn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hwu : w ≠ s.u := fun he => hwn.ne (he ▸ s.unit)
  have hwuc : w ≠ conj s.u := fun he => hwn.ne (he ▸ (norm_conj _).trans s.unit)
  have hep_pos : 0 < ‖edgePoly s.δ w‖ := norm_pos_iff.mpr (edgePoly_ne_zero hwu hwuc)
  have hsqrt_pos : 0 < Real.sqrt ‖edgePoly s.δ w‖ := Real.sqrt_pos.mpr hep_pos
  rcases eq_or_ne w 0 with rfl | hw0
  · obtain ⟨_, _, g, _, hg⟩ := juliaPoly_system n
    have h0 : residual (juliaEval n) (s.X 0) = 0 := by
      rw [s.charts.zero]
      simpa [juliaEval, zero_pow (Nat.one_le_iff_ne_zero.mp hn)] using hg.self_of_nhds
    rw [h0, norm_zero]
    positivity
  · have hstep := hres n B (hbound n) w hwn.le
    rw [edgeResidual_eq hw0] at hstep
    have hlin : residual (fun z => juliaEval n z / (B : ℂ)) (s.X w) =
        residual (juliaEval n) (s.X w) / (B : ℂ) := by
      rw [residual, residual, sub_div, mul_div_assoc]
    rw [hlin, norm_div, norm_div, norm_pow, Complex.norm_of_nonneg hB.le] at hstep
    have hsq : (‖residual (juliaEval n) (s.X w)‖ * Real.sqrt ‖edgePoly s.δ w‖) ^ 2 ≤
        (B * Real.sqrt C₀ * ‖w‖ ^ n) ^ 2 := by
      have hwpow : 0 < ‖w‖ ^ n := pow_pos (norm_pos_iff.mpr hw0) n
      have hden : 0 < B ^ 2 * (‖w‖ ^ n) ^ 2 := mul_pos (sq_pos_of_pos hB) (sq_pos_of_pos hwpow)
      rw [mul_pow, Real.sq_sqrt hep_pos.le, mul_pow, mul_pow, Real.sq_sqrt hC₀.le]
      rw [div_pow, div_pow, div_div, mul_div_assoc', div_le_iff₀ hden] at hstep
      linarith
    have hle := le_of_sq_le_sq hsq (by positivity)
    exact (le_div_iff₀ hsqrt_pos).mpr hle

/-- The explicit horizontal ray inside `openUpperBand` at height `1/2`, mapped into
the upper unit disk `weldInterior` via `weldingMobius`. -/
def tipRay (δ : ℝ) (t : ℝ) : ℂ :=
  weldingMobius δ (exp (-(t : ℂ) + (1 / 2 : ℂ) * I))

theorem tipRay_properties (s : WeldSystem) :
    ∃ T₀ c₀ C_r : ℝ, 1 ≤ T₀ ∧ 0 < c₀ ∧ 0 < C_r ∧
      (∀ t : ℝ, T₀ ≤ t →
        TipWindow s.δ (exp (-(t : ℂ) + (1 / 2 : ℂ) * I)) ∧
        tipRay s.δ t ∈ weldInterior ∧
        ‖tipRay s.δ t‖ ≤ Real.exp (-c₀ * Real.exp (-t)) ∧
        Real.exp (-t) * tipSep s.δ ^ 2 ≤ ‖edgePoly s.δ (tipRay s.δ t)‖ ∧
        ∀ n : ℕ, 1 ≤ n →
          ‖residual (juliaEval n) (s.X (tipRay s.δ t))‖ ≤
            C_r * Real.exp (t / 2) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t))) := by
  obtain ⟨C, hC, hres⟩ := residual_uniform_edge_bound s
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hsin : 0 < Real.sin s.δ := Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hsinhalf : 0 < Real.sin (1 / 2 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  obtain ⟨r, hr, hwin⟩ := Metric.mem_nhds_iff.mp (tipWindow_nhds hδ hπ)
  let T₀ : ℝ := max 1 (-Real.log r + 1)
  let c₀ : ℝ := tipSep s.δ ^ 2 / (2 * Real.sin s.δ) * Real.sin (1 / 2 : ℝ)
  have hc₀ : 0 < c₀ := by
    have hsep := tipSep_pos hδ hπ
    dsimp only [c₀]; positivity
  refine ⟨T₀, c₀, C / tipSep s.δ, le_max_left _ _, hc₀, div_pos hC (tipSep_pos hδ hπ), ?_⟩
  intro t ht
  let q : ℂ := -(t : ℂ) + (1 / 2 : ℂ) * I
  have hqre : q.re = -t := by simp [q]
  have hqim : q.im = 1 / 2 := by simp [q]
  have hnorm_exp : ‖exp q‖ = Real.exp (-t) := by rw [norm_exp, hqre]
  have hlt_r : ‖exp q‖ < r := by
    rw [hnorm_exp]
    have h1 : -Real.log r < t := by linarith [le_max_right (1 : ℝ) (-Real.log r + 1)]
    have h2 : -t < Real.log r := by linarith
    exact (Real.lt_log_iff_exp_lt hr).mp h2
  have htw : TipWindow s.δ (exp q) := hwin (mem_ball_zero_iff.mpr hlt_r)
  have him_pos : 0 < (exp q).im := by
    rw [exp_im, hqre, hqim]
    exact mul_pos (Real.exp_pos _) hsinhalf
  have hsmall : ‖tipRay s.δ t‖ ≤ Real.exp (-c₀ * Real.exp (-t)) := by
    have hsf := htw.small_factor him_pos.le
    rw [exp_im, hqre, hqim] at hsf
    convert hsf using 2
    dsimp only [c₀]; ring
  have hlt1 : ‖tipRay s.δ t‖ < 1 :=
    hsmall.trans_lt (Real.exp_lt_one_iff.mpr (by nlinarith [Real.exp_pos (-t)]))
  have hmem : tipRay s.δ t ∈ weldInterior := ⟨htw.upper, hlt1⟩
  have hedge : Real.exp (-t) * tipSep s.δ ^ 2 ≤ ‖edgePoly s.δ (tipRay s.δ t)‖ := by
    simpa only [tipRay, hnorm_exp] using htw.sep_weight
  refine ⟨htw, hmem, hsmall, hedge, fun n hn => ?_⟩
  have h1 := hres n hn (tipRay s.δ t) (mem_ball_zero_iff.mpr hlt1)
  have hpow : ‖tipRay s.δ t‖ ^ n ≤ Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hsmall n
    rw [← Real.exp_nat_mul] at hp
    convert hp using 2
    ring
  have hsqrt : Real.exp (-t / 2) * tipSep s.δ ≤ Real.sqrt ‖edgePoly s.δ (tipRay s.δ t)‖ := by
    have hsq : (Real.exp (-t / 2) * tipSep s.δ) ^ 2 = Real.exp (-t) * tipSep s.δ ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [← Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (tipSep_pos hδ hπ).le), hsq]
    exact Real.sqrt_le_sqrt hedge
  have hsqrt_pos : 0 < Real.exp (-t / 2) * tipSep s.δ :=
    mul_pos (Real.exp_pos _) (tipSep_pos hδ hπ)
  calc
    ‖residual (juliaEval n) (s.X (tipRay s.δ t))‖
        ≤ C * ‖tipRay s.δ t‖ ^ n / Real.sqrt ‖edgePoly s.δ (tipRay s.δ t)‖ := h1
    _ ≤ C * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) / (Real.exp (-t / 2) * tipSep s.δ) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow hC.le) hsqrt_pos hsqrt
    _ = C / tipSep s.δ * Real.exp (t / 2) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by
      have hexp_inv : (Real.exp (-t / 2))⁻¹ = Real.exp (t / 2) := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [div_mul_eq_div_div, div_eq_mul_inv (C * _), hexp_inv]
      ring

/-! ## Section 3: Global Kneser Tetration on the Upper/Lower Half-Planes and near `[-1, 0]` -/

private lemma log_iterate_upperPlane {z : ℂ} (hz : z ∈ upperPlane) (k : ℕ) :
    log^[k] z ∈ upperPlane := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [iterate_succ_apply']
    exact log_mapsTo_upperPlane ih

private lemma upperPlane_ne_zero {z : ℂ} (hz : z ∈ upperPlane) : z ≠ 0 := by
  intro h
  have hpos : 0 < z.im := hz
  rw [h, zero_im] at hpos
  exact lt_irrefl 0 hpos

private lemma exp_log_iterate_upperPlane {z : ℂ} (hz : z ∈ upperPlane) (k : ℕ) :
    exp (log^[k + 1] z) = log^[k] z := by
  rw [iterate_succ_apply']
  exact exp_log (upperPlane_ne_zero (log_iterate_upperPlane hz k))

private lemma analyticAt_log_iterate_upperPlane {z : ℂ} (hz : z ∈ upperPlane) (k : ℕ) :
    AnalyticAt ℂ (log^[k]) z := by
  induction k with
  | zero => exact analyticAt_id
  | succ k ih =>
    rw [iterate_succ']
    have hmem : 0 < (log^[k] z).im := log_iterate_upperPlane hz k
    exact (analyticAt_clog (mem_slitPlane_iff.mpr (Or.inr hmem.ne'))).comp ih

private lemma upperCap_exists_unique {τ : ℂ} (hτ : τ ∈ upperPlane) :
    ∃ z₀ ∈ upperCap upperFixedPoint, cylinder kneser z₀ = exp (fullTurn * τ) := by
  have hnorm : ‖exp (fullTurn * τ)‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff]
    have hre : (fullTurn * τ).re = -(2 * Real.pi * τ.im) := by
      rw [fullTurn, mul_re]
      simp [mul_re, mul_im]
    rw [hre]
    have hpos : 0 < τ.im := hτ
    nlinarith [Real.pi_pos]
  obtain ⟨z, hz, he⟩ := kneser_chart.punctured.onto _ hnorm (exp_ne_zero _)
  obtain ⟨z₀, hz₀, hEq⟩ := kneser_chart.punctured.toUpperMap.representative hz
  exact ⟨z₀, hz₀, hEq.trans he⟩

private lemma exists_int_kneser_add {τ z₀ : ℂ}
    (he : cylinder kneser z₀ = exp (fullTurn * τ)) :
    ∃ m : ℤ, τ = kneser z₀ + (m : ℂ) := by
  have h1 : exp (fullTurn * τ) = exp (fullTurn * kneser z₀) := he.symm
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
  refine ⟨m, ?_⟩
  apply mul_left_cancel₀ (two_pi_I_ne_zero : fullTurn ≠ 0)
  rw [mul_add]
  change fullTurn * τ = fullTurn * kneser z₀ + fullTurn * (m : ℂ)
  rw [hm]
  dsimp [fullTurn]
  ring

private lemma upperDisk_orbit_to_cap {z : ℂ} (hz : z ∈ upperDisk upperFixedPoint) :
    ∃ k : ℕ, exp^[k] z ∈ upperCap upperFixedPoint ∧
      kneser (exp^[k] z) = kneser z + (k : ℂ) ∧
      log^[k] (exp^[k] z) = z := by
  have hL := upperFixedPoint_spec
  obtain ⟨n, hn, hr, hpath⟩ := finiteOrbit hL.fixed hL.re_pos
    (fixedPoint_bounds hL.fixed hL.pos hL.lt).2.1 hL.pos hL.radius_lt hz.1
  have step (j : ℕ) (hj : j ≤ n) :
      exp^[j] z ∈ upperPlane ∧ kneser (exp^[j] z) = kneser z + (j : ℂ) ∧
        log^[j] (exp^[j] z) = z := by
    induction j with
    | zero => simpa using hz.2
    | succ j ih =>
      have hjn : j < n := Nat.lt_of_succ_le hj
      obtain ⟨hu, hA, hlog⟩ := ih hjn.le
      have hleft : exp^[j] z ∈ upperLeft upperFixedPoint := ⟨hpath j hjn, hu⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [iterate_succ_apply']
        exact (hL.exp_upperDisk hleft).2
      · rw [iterate_succ_apply', kneser_chart.translate _ hleft.1, hA]
        push_cast; ring
      · rw [iterate_succ_apply' exp, iterate_succ_apply log, hL.log_exp_disk hleft.1.1]
        exact hlog
  obtain ⟨hu, hA, hlog⟩ := step n le_rfl
  exact ⟨n, ⟨⟨hn, hu⟩, hr⟩, hA, hlog⟩

/-- Global Kneser tetration on the open upper half-plane `upperPlane`. -/
def tetrationUpper (τ : ℂ) : ℂ :=
  if hτ : 0 < τ.im then
    let z₀ := (upperCap_exists_unique hτ).choose
    let m := (exists_int_kneser_add (upperCap_exists_unique hτ).choose_spec.2).choose
    if 0 ≤ m then exp^[m.toNat] z₀ else log^[(-m).toNat] z₀
  else 0

theorem tetrationUpper_spec {τ z₀ : ℂ} {m : ℤ} (hτ : τ ∈ upperPlane)
    (hz₀ : z₀ ∈ upperCap upperFixedPoint) (hm : τ = kneser z₀ + (m : ℂ)) :
    tetrationUpper τ = if 0 ≤ m then exp^[m.toNat] z₀ else log^[(-m).toNat] z₀ := by
  have hτ' : 0 < τ.im := hτ
  rw [tetrationUpper, dif_pos hτ']
  set z₁ := (upperCap_exists_unique hτ').choose
  have hz₁ : z₁ ∈ upperCap upperFixedPoint := (upperCap_exists_unique hτ').choose_spec.1
  have he₁ : cylinder kneser z₁ = exp (fullTurn * τ) :=
    (upperCap_exists_unique hτ').choose_spec.2
  have he₀ : cylinder kneser z₀ = exp (fullTurn * τ) := by
    rw [hm, cylinder, fullTurn, mul_add, exp_add]
    have hper : exp (2 * (Real.pi : ℂ) * I * (m : ℂ)) = 1 := by
      rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hper, mul_one]
  have hz_eq : z₁ = z₀ := kneser_chart.punctured.single hz₁ hz₀ (he₁.trans he₀.symm)
  set m₁ := (exists_int_kneser_add he₁).choose
  have hm₁ : τ = kneser z₁ + (m₁ : ℂ) := (exists_int_kneser_add he₁).choose_spec
  have hm_eq : m₁ = m := by
    rw [hz_eq] at hm₁
    have hcast : (m₁ : ℂ) = (m : ℂ) := add_left_cancel (hm₁.symm.trans hm)
    exact_mod_cast hcast
  change (if 0 ≤ m₁ then exp^[m₁.toNat] z₁ else log^[(-m₁).toNat] z₁) = _
  rw [hz_eq, hm_eq]

theorem tetrationUpper_kneser {z : ℂ} (hz : z ∈ upperDisk upperFixedPoint) :
    tetrationUpper (kneser z) = z := by
  obtain ⟨k, hcap, hA, hlog⟩ := upperDisk_orbit_to_cap hz
  have hτ : kneser z ∈ upperPlane := by
    have hbound := kneser_chart.punctured.bound z hz
    rw [cylinder, norm_exp] at hbound
    have hre : (2 * (Real.pi : ℂ) * I * kneser z).re = -2 * Real.pi * (kneser z).im := by
      simp [mul_re]
    rw [hre, Real.exp_lt_one_iff] at hbound
    change 0 < (kneser z).im
    nlinarith [Real.pi_pos]
  let m : ℤ := -(k : ℤ)
  have hm : kneser z = kneser (exp^[k] z) + (m : ℂ) := by
    rw [hA]; dsimp [m]; push_cast; ring
  rw [tetrationUpper_spec hτ hcap hm]
  cases k with
  | zero => simp [m]
  | succ k =>
    have hneg : ¬ (0 : ℤ) ≤ m := by dsimp [m]; omega
    rw [if_neg hneg]
    simpa [m] using hlog

theorem tetrationUpper_step {τ : ℂ} (hτ : τ ∈ upperPlane) :
    tetrationUpper (τ + 1) = exp (tetrationUpper τ) := by
  have hτ1 : τ + 1 ∈ upperPlane := by simpa [upperPlane] using hτ
  obtain ⟨z₀, hz₀, he₀⟩ := upperCap_exists_unique hτ
  obtain ⟨m, hm⟩ := exists_int_kneser_add he₀
  have hm1 : τ + 1 = kneser z₀ + ((m + 1 : ℤ) : ℂ) := by rw [hm]; push_cast; ring
  rw [tetrationUpper_spec hτ hz₀ hm, tetrationUpper_spec hτ1 hz₀ hm1]
  by_cases h0 : 0 ≤ m
  · have h1 : 0 ≤ m + 1 := by omega
    rw [if_pos h0, if_pos h1, show (m + 1).toNat = m.toNat + 1 by omega, iterate_succ_apply']
  · by_cases hm1' : m = -1
    · subst hm1'
      simp only [show ¬(0 : ℤ) ≤ -1 by omega, ↓reduceIte, neg_neg, Int.toNat_one, iterate_one,
        neg_add_cancel, le_refl, Int.toNat_zero, iterate_zero, id_eq]
      exact (exp_log (upperPlane_ne_zero hz₀.1.2)).symm
    · have h1 : ¬ 0 ≤ m + 1 := by omega
      rw [if_neg h0, if_neg h1, show (-m).toNat = (-(m + 1)).toNat + 1 by omega]
      exact (exp_log_iterate_upperPlane hz₀.1.2 (-(m + 1)).toNat).symm

theorem tetrationUpper_analytic : AnalyticOnNhd ℂ tetrationUpper upperPlane := by
  intro τ hτ
  obtain ⟨z₀, hz₀, he₀⟩ := upperCap_exists_unique hτ
  obtain ⟨m, hm⟩ := exists_int_kneser_add he₀
  have hA := kneser_chart.holo z₀ hz₀.1.1
  have hd := kneser_chart.conformal z₀ hz₀.1.1
  obtain ⟨g, hg, hgz, _, hR⟩ := analytic_local_inverse_of_deriv_ne hA hd
  have hshift : AnalyticAt ℂ (fun u : ℂ => u - (m : ℂ)) τ :=
    analyticAt_id.fun_sub analyticAt_const
  have heq : τ - (m : ℂ) = kneser z₀ := by rw [hm]; ring
  have hgtau : AnalyticAt ℂ (fun u => g (u - (m : ℂ))) τ :=
    hg.comp_of_eq hshift heq
  have hgnear : ∀ᶠ u in 𝓝 τ, g (u - (m : ℂ)) ∈ upperDisk upperFixedPoint ∧
      kneser (g (u - (m : ℂ))) = u - (m : ℂ) := by
    have ht : Tendsto (fun u : ℂ => u - (m : ℂ)) (𝓝 τ) (𝓝 (kneser z₀)) := by
      simpa only [heq] using hshift.continuousAt.tendsto
    have hgt : Tendsto (fun u : ℂ => g (u - (m : ℂ))) (𝓝 τ) (𝓝 z₀) := by
      simpa only [hgz] using hg.continuousAt.tendsto.comp ht
    exact (hgt.eventually ((upperDisk_open upperFixedPoint).mem_nhds hz₀.1)).and (ht.eventually hR)
  by_cases h0 : 0 ≤ m
  · have hana : AnalyticAt ℂ (fun u => exp^[m.toNat] (g (u - (m : ℂ)))) τ :=
      (analyticAt_iterate_exp m.toNat _).comp hgtau
    apply hana.congr
    filter_upwards [hgnear, isOpen_upperPlane.mem_nhds hτ] with u ⟨hgu, hku⟩ hu
    have hstep : ∀ k : ℕ, ∀ v ∈ upperPlane,
        tetrationUpper (v + (k : ℂ)) = exp^[k] (tetrationUpper v) := by
      intro k
      induction k with
      | zero => intro v _; simp
      | succ k ih =>
        intro v hv
        have hvk : v + (k : ℂ) ∈ upperPlane := by simpa [upperPlane] using hv
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, tetrationUpper_step hvk, ih v hv,
          iterate_succ_apply']
    have hv : u - (m : ℂ) ∈ upperPlane := by simpa [upperPlane] using hu
    have h1 : u = (u - (m : ℂ)) + ((m.toNat : ℕ) : ℂ) := by
      have hm' : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast Int.toNat_of_nonneg h0
      rw [hm']; ring
    conv_rhs => rw [h1]
    rw [hstep m.toNat _ hv, ← hku, tetrationUpper_kneser hgu, hku]
  · have hana : AnalyticAt ℂ (fun u => log^[(-m).toNat] (g (u - (m : ℂ)))) τ :=
      (analyticAt_log_iterate_upperPlane (by rw [heq, hgz]; exact hz₀.1.2)
        (-m).toNat).comp hgtau
    apply hana.congr
    filter_upwards [hgnear, isOpen_upperPlane.mem_nhds hτ] with u ⟨hgu, hku⟩ hu
    obtain ⟨j, hcap, hAj, hlogj⟩ := upperDisk_orbit_to_cap hgu
    let k := (-m).toNat
    let m' : ℤ := -((k + j : ℕ) : ℤ)
    have hmk : (m : ℂ) = -((k : ℕ) : ℂ) := by
      have : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have : m = -(k : ℤ) := by omega
      exact_mod_cast this
    have hu_eq : u = kneser (exp^[j] (g (u - (m : ℂ)))) + (m' : ℂ) := by
      rw [hAj, hku, hmk]; dsimp [m']; push_cast; ring
    rw [tetrationUpper_spec hu hcap hu_eq]
    have hneg : ¬ (0 : ℤ) ≤ m' := by dsimp [m']; omega
    rw [if_neg hneg, show (-m').toNat = k + j by dsimp [m']; omega,
      Function.iterate_add_apply, hlogj]

theorem tetrationUpper_deriv_ne {τ : ℂ} (hτ : τ ∈ upperPlane) :
    deriv tetrationUpper τ ≠ 0 := by
  obtain ⟨z₀, hz₀, he₀⟩ := upperCap_exists_unique hτ
  obtain ⟨m, hm⟩ := exists_int_kneser_add he₀
  have hA := kneser_chart.holo z₀ hz₀.1.1
  have hd := kneser_chart.conformal z₀ hz₀.1.1
  obtain ⟨g, hg, hgz, _, hR⟩ := analytic_local_inverse_of_deriv_ne hA hd
  have hdg : deriv g (kneser z₀) ≠ 0 := by
    have hA' : HasDerivAt kneser (deriv kneser z₀) (g (kneser z₀)) := by
      rw [hgz]; exact hA.differentiableAt.hasDerivAt
    have h1 := ((hA'.comp (kneser z₀) hg.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (hR.mono fun u hu => hu.symm)).deriv
    rw [deriv_id''] at h1
    intro h0
    rw [h0, mul_zero] at h1
    exact one_ne_zero (h1.symm : (0 : ℂ) = 1).symm
  have hstep_deriv : ∀ n : ℕ, ∀ z : ℂ, deriv (exp^[n]) z ≠ 0 := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [iterate_succ', ((Complex.hasDerivAt_exp _).comp z
        (analyticAt_iterate_exp n z).differentiableAt.hasDerivAt).deriv]
      exact mul_ne_zero (exp_ne_zero _) (ih z)
  have hlog_deriv : ∀ n : ℕ, ∀ z ∈ upperPlane, deriv (log^[n]) z ≠ 0 := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      have hm' := log_iterate_upperPlane hz n
      have hpos : 0 < (log^[n] z).im := hm'
      rw [iterate_succ', ((Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inr hpos.ne'))).comp z
        (analyticAt_log_iterate_upperPlane hz n).differentiableAt.hasDerivAt).deriv]
      exact mul_ne_zero (inv_ne_zero (upperPlane_ne_zero hm')) (ih z hz)
  have hshift : HasDerivAt (fun u : ℂ => u - (m : ℂ)) 1 τ := by
    simpa using (hasDerivAt_id' τ).sub_const (m : ℂ)
  have heq : τ - (m : ℂ) = kneser z₀ := by rw [hm]; ring
  have hgnear : ∀ᶠ u in 𝓝 τ, g (u - (m : ℂ)) ∈ upperDisk upperFixedPoint ∧
      kneser (g (u - (m : ℂ))) = u - (m : ℂ) := by
    have ht : Tendsto (fun u : ℂ => u - (m : ℂ)) (𝓝 τ) (𝓝 (kneser z₀)) := by
      simpa only [heq] using hshift.continuousAt.tendsto
    have hgt : Tendsto (fun u : ℂ => g (u - (m : ℂ))) (𝓝 τ) (𝓝 z₀) := by
      simpa only [hgz] using hg.continuousAt.tendsto.comp ht
    exact (hgt.eventually ((upperDisk_open upperFixedPoint).mem_nhds hz₀.1)).and (ht.eventually hR)
  have hgd : HasDerivAt (fun u => g (u - (m : ℂ))) (deriv g (kneser z₀)) τ := by
    have h1 := (heq ▸ hg.differentiableAt.hasDerivAt).comp τ hshift
    simpa only [heq, mul_one] using h1
  by_cases h0 : 0 ≤ m
  · have hloc : tetrationUpper =ᶠ[𝓝 τ] fun u => exp^[m.toNat] (g (u - (m : ℂ))) := by
      filter_upwards [hgnear, isOpen_upperPlane.mem_nhds hτ] with u ⟨hgu, hku⟩ hu
      have hstep : ∀ k : ℕ, ∀ v ∈ upperPlane,
          tetrationUpper (v + (k : ℂ)) = exp^[k] (tetrationUpper v) := by
        intro k; induction k with
        | zero => intro v _; simp
        | succ k ih =>
          intro v hv
          have hvk : v + (k : ℂ) ∈ upperPlane := by simpa [upperPlane] using hv
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc, tetrationUpper_step hvk, ih v hv,
            iterate_succ_apply']
      have hv : u - (m : ℂ) ∈ upperPlane := by simpa [upperPlane] using hu
      have h1 : u = (u - (m : ℂ)) + ((m.toNat : ℕ) : ℂ) := by
        have hm' : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast Int.toNat_of_nonneg h0
        rw [hm']; ring
      conv_lhs => rw [h1]
      rw [hstep m.toNat _ hv, ← hku, tetrationUpper_kneser hgu, hku]
    have hcomp := (analyticAt_iterate_exp m.toNat _).differentiableAt.hasDerivAt.comp τ hgd
    rw [hloc.deriv_eq, show deriv (fun u => exp^[m.toNat] (g (u - (m : ℂ)))) τ = _ from hcomp.deriv]
    exact mul_ne_zero (hstep_deriv m.toNat _) hdg
  · have hloc : tetrationUpper =ᶠ[𝓝 τ] fun u => log^[(-m).toNat] (g (u - (m : ℂ))) := by
      filter_upwards [hgnear, isOpen_upperPlane.mem_nhds hτ] with u ⟨hgu, hku⟩ hu
      obtain ⟨j, hcap, hAj, hlogj⟩ := upperDisk_orbit_to_cap hgu
      let k := (-m).toNat
      let m' : ℤ := -((k + j : ℕ) : ℤ)
      have hmk : (m : ℂ) = -((k : ℕ) : ℂ) := by
        have : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        have : m = -(k : ℤ) := by omega
        exact_mod_cast this
      have hu_eq : u = kneser (exp^[j] (g (u - (m : ℂ)))) + (m' : ℂ) := by
        rw [hAj, hku, hmk]; dsimp [m']; push_cast; ring
      rw [tetrationUpper_spec hu hcap hu_eq]
      have hneg : ¬ (0 : ℤ) ≤ m' := by dsimp [m']; omega
      rw [if_neg hneg, show (-m').toNat = k + j by dsimp [m']; omega,
        Function.iterate_add_apply, hlogj]
    have hgu0 : g (τ - (m : ℂ)) ∈ upperPlane := by rw [heq, hgz]; exact hz₀.1.2
    have hcomp := (analyticAt_log_iterate_upperPlane hgu0 (-m).toNat).differentiableAt.hasDerivAt.comp τ hgd
    rw [hloc.deriv_eq, show deriv (fun u => log^[(-m).toNat] (g (u - (m : ℂ)))) τ = _ from hcomp.deriv]
    exact mul_ne_zero (hlog_deriv (-m).toNat _ hgu0) hdg

/-- Extended Kneser tetration on `upperPlane ∪ lowerPlane ∪ {real interval}` via
Schwarz reflection across the real axis. -/
def tetration (τ : ℂ) : ℂ :=
  if 0 < τ.im then tetrationUpper τ
  else if τ.im < 0 then conj (tetrationUpper (conj τ))
  else ((invFunOn (fun x : ℝ => (kneser (x : ℂ)).re) (Ioo (-R) R) τ.re : ℝ) : ℂ)

theorem tetration_eq_upper {τ : ℂ} (hτ : τ ∈ upperPlane) :
    tetration τ = tetrationUpper τ := by
  have hτ' : 0 < τ.im := hτ
  rw [tetration, if_pos hτ']

theorem tetration_conj_of_im_ne {τ : ℂ} (hτ : τ.im ≠ 0) :
    tetration (conj τ) = conj (tetration τ) := by
  rcases hτ.lt_or_gt with hlt | hgt
  · have hpos : 0 < (conj τ).im := by rw [conj_im]; linarith
    rw [tetration, if_pos hpos, tetration, if_neg hlt.not_gt, if_pos hlt, conj_conj]
  · have hneg : (conj τ).im < 0 := by rw [conj_im]; linarith
    rw [tetration, if_neg hneg.not_gt, if_pos hneg, conj_conj, tetration, if_pos hgt]

theorem kneser_real_deriv_pos {x : ℝ} (hx : x ∈ Ioo (-R) R) :
    0 < (deriv kneser (x : ℂ)).re := by
  have hmem (t : ℝ) (ht : t ∈ Ioo (-R) R) : (t : ℂ) ∈ disk upperFixedPoint := by
    change ‖(t : ℂ)‖ < R
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ht
  have hd (t : ℝ) (ht : t ∈ Ioo (-R) R) :
      HasDerivAt (fun s : ℝ => (kneser (s : ℂ)).re) (deriv kneser (t : ℂ)).re t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t
      (kneser_chart.holo _ (hmem t ht)).differentiableAt.hasDerivAt.comp_ofReal
  have hd_im (t : ℝ) (ht : t ∈ Ioo (-R) R) : (deriv kneser (t : ℂ)).im = 0 := by
    have h1 := (kneser_chart.holo _ (hmem t ht)).differentiableAt.hasDerivAt.conj_conj
    rw [conj_ofReal] at h1
    have he : kneser =ᶠ[𝓝 (t : ℂ)] conj ∘ kneser ∘ conj := by
      filter_upwards [(disk_open upperFixedPoint).eventually_mem (hmem t ht)] with w hw
      simp [Function.comp_def, kneser_chart.conj_eq w hw]
    exact conj_eq_iff_im.mp (h1.congr_of_eventuallyEq he).deriv.symm
  have hd_ne (t : ℝ) (ht : t ∈ Ioo (-R) R) : (deriv kneser (t : ℂ)).re ≠ 0 := by
    intro h0
    apply kneser_chart.conformal (t : ℂ) (hmem t ht)
    exact Complex.ext h0 (hd_im t ht)
  have hd_cont : ContinuousOn (fun t : ℝ => (deriv kneser (t : ℂ)).re) (Ioo (-R) R) := by
    intro t ht
    exact (continuous_re.continuousAt.comp
      ((kneser_chart.holo _ (hmem t ht)).deriv.continuousAt.comp
        continuous_ofReal.continuousAt)).continuousWithinAt
  have hd1_pos : 0 < (deriv kneser (1 : ℂ)).re := by
    have h11 : (1 : ℝ) ∈ Ioo (-R) R := ⟨by linarith [upperFixedPoint_spec.one_lt],
      upperFixedPoint_spec.one_lt⟩
    have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-R) R := fun t ht =>
      ⟨by linarith [ht.1, upperFixedPoint_spec.one_lt], ht.2.trans_lt upperFixedPoint_spec.one_lt⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => (kneser (t : ℂ)).re)
      (fun t => (deriv kneser (t : ℂ)).re) zero_lt_one
      (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (hsub (Ioo_subset_Icc_self ht)))
    have hval : (deriv kneser (c : ℂ)).re = 1 := by
      rw [hslope, ofReal_one, ofReal_zero, kneser_chart.normal, kneser_zero]
      norm_num
    by_contra! hle
    have hlt : (deriv kneser (1 : ℂ)).re < 0 := hle.lt_of_ne (hd_ne 1 h11)
    have hsub' : Icc c 1 ⊆ Ioo (-R) R := fun t ht =>
      ⟨by linarith [hc.1, ht.1, upperFixedPoint_spec.one_lt], ht.2.trans_lt upperFixedPoint_spec.one_lt⟩
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' hc.2.le (hd_cont.mono hsub')
      (show (0 : ℝ) ∈ Icc (deriv kneser (1 : ℂ)).re (deriv kneser (c : ℂ)).re by
        rw [hval]; exact ⟨hlt.le, zero_le_one⟩)
    exact hd_ne t (hsub' ht) htz
  by_contra! hle
  have hlt : (deriv kneser (x : ℂ)).re < 0 := hle.lt_of_ne (hd_ne x hx)
  rcases le_total x 1 with hx1 | hx1
  · have hsub : Icc x 1 ⊆ Ioo (-R) R := fun t ht =>
      ⟨hx.1.trans_le ht.1, ht.2.trans_lt upperFixedPoint_spec.one_lt⟩
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hx1 (hd_cont.mono hsub)
      (show (0 : ℝ) ∈ Icc (deriv kneser (x : ℂ)).re (deriv kneser (1 : ℂ)).re from
        ⟨hlt.le, hd1_pos.le⟩)
    exact hd_ne t (hsub ht) htz
  · have hsub : Icc 1 x ⊆ Ioo (-R) R := fun t ht =>
      ⟨(by linarith [upperFixedPoint_spec.one_lt] : -R < 1).trans_le ht.1, ht.2.trans_lt hx.2⟩
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' hx1 (hd_cont.mono hsub)
      (show (0 : ℝ) ∈ Icc (deriv kneser (x : ℂ)).re (deriv kneser (1 : ℂ)).re from
        ⟨hlt.le, hd1_pos.le⟩)
    exact hd_ne t (hsub ht) htz

theorem kneser_real_strictMono :
    StrictMonoOn (fun x : ℝ => (kneser (x : ℂ)).re) (Ioo (-R) R) := by
  have hd (x : ℝ) (hx : x ∈ Ioo (-R) R) :
      HasDerivAt (fun t : ℝ => (kneser (t : ℂ)).re) (deriv kneser (x : ℂ)).re x := by
    have hmem : (x : ℂ) ∈ disk upperFixedPoint := by
      change ‖(x : ℂ)‖ < R
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
    exact reCLM.hasFDerivAt.comp_hasDerivAt x
      (kneser_chart.holo _ hmem).differentiableAt.hasDerivAt.comp_ofReal
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-R) R)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioo] at hx
  rw [(hd x hx).deriv]
  exact kneser_real_deriv_pos hx

theorem tetration_analyticAt_real {x : ℝ} (hx : x ∈ Ioo (-R) R) :
    AnalyticAt ℂ tetration (kneser (x : ℂ)) ∧
      tetration (kneser (x : ℂ)) = (x : ℂ) ∧
      deriv tetration (kneser (x : ℂ)) ≠ 0 := by
  have hxD : (x : ℂ) ∈ disk upperFixedPoint := by
    change ‖(x : ℂ)‖ < R
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hx
  have hA := kneser_chart.holo (x : ℂ) hxD
  have hd := kneser_chart.conformal (x : ℂ) hxD
  have hAx_im : (kneser (x : ℂ)).im = 0 := by
    have hc := kneser_chart.conj_eq (x : ℂ) hxD
    rw [conj_ofReal] at hc
    exact conj_eq_iff_im.mp hc.symm
  have hd_pos : 0 < (deriv kneser (x : ℂ)).re := kneser_real_deriv_pos hx
  obtain ⟨g, hg, hgx, hL, hR⟩ := analytic_local_inverse_of_deriv_ne hA hd
  have hdg : deriv g (kneser (x : ℂ)) = (deriv kneser (x : ℂ))⁻¹ := by
    have hA' : HasDerivAt kneser (deriv kneser (x : ℂ)) (g (kneser (x : ℂ))) := by
      rw [hgx]; exact hA.differentiableAt.hasDerivAt
    have h1 := ((hA'.comp (kneser (x : ℂ)) hg.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (hR.mono fun u hu => hu.symm)).deriv
    rw [deriv_id''] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm
  have hdg_pos : 0 < (deriv g (kneser (x : ℂ))).re := by
    rw [hdg, inv_re]
    exact div_pos hd_pos (normSq_pos.mpr hd)
  have hconj : ∀ᶠ u in 𝓝 (kneser (x : ℂ)), g (conj u) = conj (g u) := by
    have hgt : Tendsto g (𝓝 (kneser (x : ℂ))) (𝓝 (x : ℂ)) := by
      simpa only [hgx] using hg.continuousAt.tendsto
    have hgt' : Tendsto (fun u => conj (g u)) (𝓝 (kneser (x : ℂ))) (𝓝 (x : ℂ)) := by
      simpa only [conj_ofReal] using continuous_conj.continuousAt.tendsto.comp hgt
    filter_upwards [hgt.eventually ((disk_open upperFixedPoint).mem_nhds hxD),
      hR, hgt'.eventually hL] with u hgu hRu hLu
    have hk : kneser (conj (g u)) = conj u := by
      rw [kneser_chart.conj_eq _ hgu, hRu]
    rw [← hk, hLu]
  have hdg_cont : ∀ᶠ u in 𝓝 (kneser (x : ℂ)), 0 < (deriv g u).re :=
    hg.deriv.continuousAt.eventually
      ((isOpen_lt continuous_const continuous_re).mem_nhds hdg_pos)
  have hgt : Tendsto g (𝓝 (kneser (x : ℂ))) (𝓝 (x : ℂ)) := by
    simpa only [hgx] using hg.continuousAt.tendsto
  obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp
    (hg.eventually_analyticAt.and (hdg_cont.and
      (hconj.and (hR.and (hgt.eventually ((disk_open upperFixedPoint).mem_nhds hxD))))))
  have hseg_mem {u : ℂ} (hu : u ∈ ball (kneser (x : ℂ)) r) {t : ℝ}
      (ht₀ : 0 ≤ t) (ht₁ : t ≤ u.im) :
      (u.re : ℂ) + (t : ℂ) * I ∈ ball (kneser (x : ℂ)) r := by
    rw [mem_ball, dist_eq_norm] at hu ⊢
    have hsq : ‖(u.re : ℂ) + (t : ℂ) * I - kneser (x : ℂ)‖ ^ 2 ≤ ‖u - kneser (x : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
        sub_im, add_im, mul_I_im, zero_add, hAx_im, sub_zero]
      nlinarith
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans_lt hu
  have hupper {u : ℂ} (hu : u ∈ ball (kneser (x : ℂ)) r) (hu_im : 0 < u.im) :
      0 < (g u).im := by
    let v : ℝ → ℂ := fun t => (u.re : ℂ) + (t : ℂ) * I
    have hv_diff (t : ℝ) (ht : t ∈ Icc 0 u.im) :
        HasDerivAt (fun s : ℝ => (g (v s)).im) (deriv g (v t)).re t := by
      have hvm := hseg_mem hu ht.1 ht.2
      have hga := (hbr hvm).1.differentiableAt.hasDerivAt
      have hvd : HasDerivAt (fun w : ℂ => (u.re : ℂ) + w * I) I (t : ℂ) := by
        simpa only [one_mul] using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (u.re : ℂ)
      have hcomp := imCLM.hasFDerivAt.comp_hasDerivAt t (hga.comp (t : ℂ) hvd).comp_ofReal
      simpa only [v, Function.comp_apply, imCLM_apply, mul_I_im] using hcomp
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => (g (v s)).im)
      (fun s => (deriv g (v s)).re) hu_im
      (fun t ht => (hv_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => hv_diff t (Ioo_subset_Icc_self ht))
    have hv0 : (g (v 0)).im = 0 := by
      have h0m := hseg_mem hu le_rfl hu_im.le
      have hc0 := (hbr h0m).2.2.1
      have hreal0 : conj (v 0) = v 0 := by simp [v]
      rw [hreal0] at hc0
      exact conj_eq_iff_im.mp hc0.symm
    have hvu : v u.im = u := by
      apply Complex.ext <;> simp [v]
    have hpos_c : 0 < (deriv g (v c)).re := (hbr (hseg_mem hu hc.1.le hc.2.le)).2.1
    rw [hvu, hv0, sub_zero, sub_zero, eq_div_iff hu_im.ne'] at hslope
    nlinarith
  have heq : tetration =ᶠ[𝓝 (kneser (x : ℂ))] g := by
    filter_upwards [ball_mem_nhds (kneser (x : ℂ)) hr] with u hu
    obtain ⟨_, _, hcu, hRu, hguD⟩ := hbr hu
    rcases lt_trichotomy u.im 0 with hlt | heq0 | hgt'
    · have hcu_mem : conj u ∈ ball (kneser (x : ℂ)) r := by
        rw [mem_ball, dist_eq_norm] at hu ⊢
        have hAx_c : conj (kneser (x : ℂ)) = kneser (x : ℂ) := conj_eq_iff_im.mpr hAx_im
        rw [← hAx_c, ← map_sub, norm_conj]
        exact hu
      have hcu_im : 0 < (conj u).im := by rw [conj_im]; linarith
      have hgcu_im : 0 < (g (conj u)).im := hupper hcu_mem hcu_im
      have hgcu_D : g (conj u) ∈ upperDisk upperFixedPoint := ⟨(hbr hcu_mem).2.2.2.2, hgcu_im⟩
      have hRcu : kneser (g (conj u)) = conj u := (hbr hcu_mem).2.2.2.1
      rw [tetration, if_neg hlt.not_gt, if_pos hlt, ← hRcu, tetrationUpper_kneser hgcu_D,
        hcu, conj_conj]
    · rw [tetration, if_neg (by linarith), if_neg (by linarith)]
      have hconj_u : conj u = u := conj_eq_iff_im.mpr heq0
      rw [hconj_u] at hcu
      have hgu_im : (g u).im = 0 := conj_eq_iff_im.mp hcu.symm
      have hgu_real : ((g u).re : ℂ) = g u := Complex.ext rfl (by rw [ofReal_im, hgu_im])
      have hgu_Ioo : (g u).re ∈ Ioo (-R) R := by
        rw [mem_Ioo, ← abs_lt, ← Real.norm_eq_abs, ← Complex.norm_real, hgu_real]
        exact hguD
      have hkey : (kneser ((g u).re : ℂ)).re = u.re := by rw [hgu_real, hRu]
      have hinv : invFunOn (fun t : ℝ => (kneser (t : ℂ)).re) (Ioo (-R) R) u.re = (g u).re := by
        rw [← hkey]
        exact kneser_real_strictMono.injOn.leftInvOn_invFunOn hgu_Ioo
      rw [hinv, hgu_real]
    · have hgu_im : 0 < (g u).im := hupper hu hgt'
      have hgu_D : g u ∈ upperDisk upperFixedPoint := ⟨hguD, hgu_im⟩
      rw [tetration, if_pos hgt', ← hRu, tetrationUpper_kneser hgu_D, hRu]
  refine ⟨hg.congr heq.symm, (heq.self_of_nhds).trans hgx, ?_⟩
  rw [heq.deriv_eq, hdg]
  exact inv_ne_zero hd

theorem tetration_analytic_upperPlane : AnalyticOnNhd ℂ tetration upperPlane := by
  intro τ hτ
  apply (tetrationUpper_analytic τ hτ).congr
  filter_upwards [isOpen_upperPlane.mem_nhds hτ] with u hu
  exact (tetration_eq_upper hu).symm

theorem tetration_deriv_ne_upperPlane {τ : ℂ} (hτ : τ ∈ upperPlane) :
    deriv tetration τ ≠ 0 := by
  have heq : tetration =ᶠ[𝓝 τ] tetrationUpper := by
    filter_upwards [isOpen_upperPlane.mem_nhds hτ] with u hu
    exact tetration_eq_upper hu
  rw [heq.deriv_eq]
  exact tetrationUpper_deriv_ne hτ

theorem tetration_step_upperPlane {τ : ℂ} (hτ : τ ∈ upperPlane) :
    tetration (τ + 1) = exp (tetration τ) := by
  have hτ1 : τ + 1 ∈ upperPlane := by simpa [upperPlane] using hτ
  rw [tetration_eq_upper hτ, tetration_eq_upper hτ1]
  exact tetrationUpper_step hτ

theorem tetration_deriv_step_upperPlane {τ : ℂ} (hτ : τ ∈ upperPlane) :
    deriv tetration (τ + 1) = exp (tetration τ) * deriv tetration τ := by
  have heq : (fun u => tetration (u + 1)) =ᶠ[𝓝 τ] fun u => exp (tetration u) := by
    filter_upwards [isOpen_upperPlane.mem_nhds hτ] with u hu
    exact tetration_step_upperPlane hu
  have h1 : HasDerivAt (fun u => tetration (u + 1)) (deriv tetration (τ + 1)) τ := by
    have hτ1 : τ + 1 ∈ upperPlane := by simpa [upperPlane] using hτ
    simpa only [mul_one] using
      (tetration_analytic_upperPlane (τ + 1) hτ1).differentiableAt.hasDerivAt.comp τ
        ((hasDerivAt_id' τ).add_const 1)
  have h2 : HasDerivAt (fun u => exp (tetration u)) (exp (tetration τ) * deriv tetration τ) τ :=
    (tetration_analytic_upperPlane τ hτ).differentiableAt.hasDerivAt.cexp
  exact (h1.congr_of_eventuallyEq heq.symm).unique h2

theorem tetration_analytic_lowerPlane :
    AnalyticOnNhd ℂ tetration {τ : ℂ | τ.im < 0} := by
  have hopen : IsOpen {u : ℂ | u.im < 0} := isOpen_lt continuous_im continuous_const
  apply DifferentiableOn.analyticOnNhd _ hopen
  intro τ hτ
  have hτ' : τ.im < 0 := hτ
  have hτc : conj τ ∈ upperPlane := by change 0 < (conj τ).im; rw [conj_im]; linarith
  have hhd := (tetrationUpper_analytic (conj τ) hτc).differentiableAt.hasDerivAt.conj_conj
  rw [conj_conj] at hhd
  have heq : tetration =ᶠ[𝓝 τ] conj ∘ tetrationUpper ∘ conj := by
    filter_upwards [hopen.mem_nhds hτ] with u hu
    have hu' : u.im < 0 := hu
    change tetration u = conj (tetrationUpper (conj u))
    rw [tetration, if_neg hu'.not_gt, if_pos hu']
  exact (hhd.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt

theorem tetration_deriv_ne_lowerPlane {τ : ℂ} (hτ : τ.im < 0) :
    deriv tetration τ ≠ 0 := by
  have hτc : conj τ ∈ upperPlane := by change 0 < (conj τ).im; rw [conj_im]; linarith
  have hopen : IsOpen {u : ℂ | u.im < 0} := isOpen_lt continuous_im continuous_const
  have heq : tetration =ᶠ[𝓝 τ] conj ∘ tetrationUpper ∘ conj := by
    filter_upwards [hopen.mem_nhds hτ] with u hu
    have hu' : u.im < 0 := hu
    change tetration u = conj (tetrationUpper (conj u))
    rw [tetration, if_neg hu'.not_gt, if_pos hu']
  have hhd := (tetrationUpper_analytic (conj τ) hτc).differentiableAt.hasDerivAt.conj_conj
  rw [conj_conj] at hhd
  rw [heq.deriv_eq, hhd.deriv]
  exact (map_ne_zero (starRingEnd ℂ)).mpr (tetrationUpper_deriv_ne hτc)

theorem tetration_step_lowerPlane {τ : ℂ} (hτ : τ.im < 0) :
    tetration (τ + 1) = exp (tetration τ) := by
  have hτ1 : (τ + 1).im < 0 := by simpa using hτ
  have hτc : conj τ ∈ upperPlane := by change 0 < (conj τ).im; rw [conj_im]; linarith
  rw [tetration, if_neg hτ1.not_gt, if_pos hτ1, tetration, if_neg hτ.not_gt, if_pos hτ,
    map_add, map_one, tetrationUpper_step hτc, exp_conj]

theorem tetration_deriv_step_lowerPlane {τ : ℂ} (hτ : τ.im < 0) :
    deriv tetration (τ + 1) = exp (tetration τ) * deriv tetration τ := by
  have hopen : IsOpen {u : ℂ | u.im < 0} := isOpen_lt continuous_im continuous_const
  have hτ1 : (τ + 1).im < 0 := by simpa using hτ
  have heq : (fun u => tetration (u + 1)) =ᶠ[𝓝 τ] fun u => exp (tetration u) := by
    filter_upwards [hopen.mem_nhds hτ] with u hu
    exact tetration_step_lowerPlane hu
  have h1 : HasDerivAt (fun u => tetration (u + 1)) (deriv tetration (τ + 1)) τ := by
    simpa only [mul_one] using
      (tetration_analytic_lowerPlane (τ + 1) hτ1).differentiableAt.hasDerivAt.comp τ
        ((hasDerivAt_id' τ).add_const 1)
  have h2 : HasDerivAt (fun u => exp (tetration u)) (exp (tetration τ) * deriv tetration τ) τ :=
    (tetration_analytic_lowerPlane τ hτ).differentiableAt.hasDerivAt.cexp
  exact (h1.congr_of_eventuallyEq heq.symm).unique h2

theorem tetration_deriv_kneser_real {x : ℝ} (hx : x ∈ Ioo (-R) R) :
    deriv tetration (kneser (x : ℂ)) = (deriv kneser (x : ℂ))⁻¹ := by
  have hxD : (x : ℂ) ∈ disk upperFixedPoint := by
    change ‖(x : ℂ)‖ < R
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
  obtain ⟨hT, hTx, _⟩ := tetration_analyticAt_real hx
  have hA := kneser_chart.holo (x : ℂ) hxD
  have hd := kneser_chart.conformal (x : ℂ) hxD
  have hloc : (fun w => tetration (kneser w)) =ᶠ[𝓝 (x : ℂ)] id := by
    have ht : Tendsto kneser (𝓝 (x : ℂ)) (𝓝 (kneser (x : ℂ))) := hA.continuousAt.tendsto
    have hcomp : AnalyticAt ℂ (fun w => tetration (kneser w)) (x : ℂ) := hT.comp hA
    apply analytic_germs_agree_of_within (upperDisk_open upperFixedPoint)
      (by
        have hcont : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) := by fun_prop
        have hc : Tendsto (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
          simpa only [ofReal_zero, zero_mul, add_zero] using
            (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        apply mem_closure_of_tendsto hc
        filter_upwards [self_mem_nhdsWithin,
          (hc.eventually ((disk_open upperFixedPoint).mem_nhds hxD))] with t ht htd
        exact ⟨htd, by change 0 < ((x : ℂ) + (t : ℂ) * I).im; simpa using ht⟩)
      hcomp analyticAt_id
    filter_upwards [eventually_mem_nhdsWithin] with w hw
    have hkw : kneser w ∈ upperPlane := by
      have hb := kneser_chart.punctured.bound w hw
      rw [cylinder, norm_exp] at hb
      have hre : (2 * (Real.pi : ℂ) * I * kneser w).re = -2 * Real.pi * (kneser w).im := by
        simp [mul_re]
      rw [hre, Real.exp_lt_one_iff] at hb
      change 0 < (kneser w).im; nlinarith [Real.pi_pos]
    exact (tetration_eq_upper hkw).trans (tetrationUpper_kneser hw)
  have h1 := ((hT.differentiableAt.hasDerivAt.comp (x : ℂ) hA.differentiableAt.hasDerivAt).congr_of_eventuallyEq
    hloc.symm).deriv
  rw [deriv_id] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

theorem kneser_real_image_covers_Icc :
    Icc (-1 : ℝ) 0 ⊆ (fun x : ℝ => (kneser (x : ℂ)).re) '' Ioo (-R) R := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Ioo (-R) R :=
    ⟨neg_lt_zero.mpr (zero_lt_one.trans upperFixedPoint_spec.one_lt),
      zero_lt_one.trans upperFixedPoint_spec.one_lt⟩
  have h1 : (1 : ℝ) ∈ Ioo (-R) R :=
    ⟨by linarith [upperFixedPoint_spec.one_lt], upperFixedPoint_spec.one_lt⟩
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-R) R := fun x hx =>
    ⟨by linarith [hx.1, upperFixedPoint_spec.one_lt], hx.2.trans_lt upperFixedPoint_spec.one_lt⟩
  have hcont : ContinuousOn (fun x : ℝ => (kneser (x : ℂ)).re) (Icc 0 1) := by
    intro x hx
    have hxD : (x : ℂ) ∈ disk upperFixedPoint := by
      change ‖(x : ℂ)‖ < R; rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hsub hx
    exact (continuous_re.continuousAt.comp
      ((kneser_chart.holo _ hxD).continuousAt.comp continuous_ofReal.continuousAt)).continuousWithinAt
  have h0v : (kneser ((0 : ℝ) : ℂ)).re = -1 := by simp [kneser_zero]
  have h1v : (kneser ((1 : ℝ) : ℂ)).re = 0 := by simp [kneser_chart.normal]
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc zero_le_one hcont
    (by rw [h0v, h1v]; exact ht)
  exact ⟨x, hsub hx, hxe⟩

/-! ## Section 4: Shifted Primitives, Lifted Abel Coordinate `weldTau`, and Tip Asymptotics -/

/-- Shifted horizontal primitive for half-planes and `weldInterior`. -/
def halfPlanePrimitive (a y₀ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  horizontalPrimitive a (fun w => f (w + (y₀ : ℂ) * I)) (z - (y₀ : ℂ) * I)

theorem hasDerivAt_upperHalfPlanePrimitive {c a y₀ : ℝ} (hy₀ : c < y₀)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {w : ℂ | c < w.im})
    {z : ℂ} (hz : c < z.im) :
    HasDerivAt (halfPlanePrimitive a y₀ f) (f z) z := by
  let g : ℂ → ℂ := fun w => f (w + (y₀ : ℂ) * I)
  have hg : AnalyticOnNhd ℂ g {w : ℂ | c - y₀ < w.im} := by
    intro w hw
    have hw' : c < (w + (y₀ : ℂ) * I).im := by simp only [add_im, mul_I_im, ofReal_re]; linarith [show c - y₀ < w.im from hw]
    exact (hf _ hw').comp' (f := fun u : ℂ => u + (y₀ : ℂ) * I) (analyticAt_id.fun_add analyticAt_const)
  have hv : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume 0 (z - (y₀ : ℂ) * I).im := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    have hy' : c - y₀ < ((a : ℂ) + (y : ℂ) * I).im := by
      simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
      have hmin := (mem_uIcc.mp hy)
      have hz' : c - y₀ < (z - (y₀ : ℂ) * I).im := by simp only [sub_im, mul_I_im, ofReal_re]; linarith
      rcases hmin with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hline : Continuous (fun s : ℝ => (a : ℂ) + (s : ℂ) * I) := by fun_prop
    exact ((hg _ hy').continuousAt.comp (f := fun s : ℝ => (a : ℂ) + (s : ℂ) * I) (x := y)
      hline.continuousAt).continuousWithinAt
  have hh : ∀ x ∈ [[a, (z - (y₀ : ℂ) * I).re]], AnalyticAt ℂ g ((x : ℂ) + (z - (y₀ : ℂ) * I).im * I) := by
    intro x _
    apply hg
    change c - y₀ < ((x : ℂ) + (z - (y₀ : ℂ) * I).im * I).im
    simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, sub_im]
    linarith
  have hd := hasDerivAt_horizontalPrimitive hv hh
  have hcomp := hd.comp z ((hasDerivAt_id' z).sub_const ((y₀ : ℂ) * I))
  simpa only [halfPlanePrimitive, g, sub_add_cancel, mul_one, Function.comp_def] using hcomp

theorem hasDerivAt_lowerHalfPlanePrimitive {c a y₀ : ℝ} (hy₀ : y₀ < c)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {w : ℂ | w.im < c})
    {z : ℂ} (hz : z.im < c) :
    HasDerivAt (halfPlanePrimitive a y₀ f) (f z) z := by
  let g : ℂ → ℂ := fun w => f (w + (y₀ : ℂ) * I)
  have hg : AnalyticOnNhd ℂ g {w : ℂ | w.im < c - y₀} := by
    intro w hw
    have hw' : (w + (y₀ : ℂ) * I).im < c := by simp only [add_im, mul_I_im, ofReal_re]; linarith [show w.im < c - y₀ from hw]
    exact (hf _ hw').comp' (f := fun u : ℂ => u + (y₀ : ℂ) * I) (analyticAt_id.fun_add analyticAt_const)
  have hv : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume 0 (z - (y₀ : ℂ) * I).im := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    have hy' : ((a : ℂ) + (y : ℂ) * I).im < c - y₀ := by
      simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
      have hz' : (z - (y₀ : ℂ) * I).im < c - y₀ := by simp only [sub_im, mul_I_im, ofReal_re]; linarith
      rcases mem_uIcc.mp hy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    have hline : Continuous (fun s : ℝ => (a : ℂ) + (s : ℂ) * I) := by fun_prop
    exact ((hg _ hy').continuousAt.comp (f := fun s : ℝ => (a : ℂ) + (s : ℂ) * I) (x := y)
      hline.continuousAt).continuousWithinAt
  have hh : ∀ x ∈ [[a, (z - (y₀ : ℂ) * I).re]], AnalyticAt ℂ g ((x : ℂ) + (z - (y₀ : ℂ) * I).im * I) := by
    intro x _
    apply hg
    change ((x : ℂ) + (z - (y₀ : ℂ) * I).im * I).im < c - y₀
    simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, sub_im]
    linarith
  have hd := hasDerivAt_horizontalPrimitive hv hh
  have hcomp := hd.comp z ((hasDerivAt_id' z).sub_const ((y₀ : ℂ) * I))
  simpa only [halfPlanePrimitive, g, sub_add_cancel, mul_one, Function.comp_def] using hcomp

theorem hasDerivAt_weldInteriorPrimitive {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f weldInterior)
    {z : ℂ} (hz : z ∈ weldInterior) :
    HasDerivAt (halfPlanePrimitive 0 (1 / 2) f) (f z) z := by
  let g : ℂ → ℂ := fun w => f (w + ((1 / 2 : ℝ) : ℂ) * I)
  have hzim_lt : z.im < 1 := (im_le_norm z).trans_lt hz.2
  have hv : IntervalIntegrable (fun y : ℝ => g ((0 : ℂ) + (y : ℂ) * I)) volume 0 (z - ((1 / 2 : ℝ) : ℂ) * I).im := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    have hpt : (0 : ℂ) + (y : ℂ) * I + ((1 / 2 : ℝ) : ℂ) * I ∈ weldInterior := by
      have him : ((0 : ℂ) + (y : ℂ) * I + ((1 / 2 : ℝ) : ℂ) * I).im = y + 1 / 2 := by simp
      have hre : ((0 : ℂ) + (y : ℂ) * I + ((1 / 2 : ℝ) : ℂ) * I).re = 0 := by simp
      have hbounds : 0 < y + 1 / 2 ∧ y + 1 / 2 < 1 := by
        have hzim : (z - ((1 / 2 : ℝ) : ℂ) * I).im = z.im - 1 / 2 := by simp
        rw [hzim] at hy
        rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith [hz.1], by linarith⟩
      refine ⟨by rw [him]; exact hbounds.1, ?_⟩
      have hnorm : ‖(0 : ℂ) + (y : ℂ) * I + ((1 / 2 : ℝ) : ℂ) * I‖ = |y + 1 / 2| := by
        rw [zero_add, ← add_mul, ← ofReal_add, norm_mul, norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm, abs_of_pos hbounds.1]
      exact hbounds.2
    have hga : AnalyticAt ℂ g ((0 : ℂ) + (y : ℂ) * I) :=
      (hf _ hpt).comp' (f := fun u : ℂ => u + ((1 / 2 : ℝ) : ℂ) * I) (analyticAt_id.fun_add analyticAt_const)
    have hline : Continuous (fun s : ℝ => (0 : ℂ) + (s : ℂ) * I) := by fun_prop
    exact (hga.continuousAt.comp (f := fun s : ℝ => (0 : ℂ) + (s : ℂ) * I) (x := y)
      hline.continuousAt).continuousWithinAt
  have hh : ∀ x ∈ [[(0 : ℝ), (z - ((1 / 2 : ℝ) : ℂ) * I).re]],
      AnalyticAt ℂ g ((x : ℂ) + (z - ((1 / 2 : ℝ) : ℂ) * I).im * I) := by
    intro x hx
    have hpt : (x : ℂ) + (z - ((1 / 2 : ℝ) : ℂ) * I).im * I + ((1 / 2 : ℝ) : ℂ) * I ∈ weldInterior := by
      have hre : ((x : ℂ) + (z - ((1 / 2 : ℝ) : ℂ) * I).im * I + ((1 / 2 : ℝ) : ℂ) * I).re = x := by simp
      have him : ((x : ℂ) + (z - ((1 / 2 : ℝ) : ℂ) * I).im * I + ((1 / 2 : ℝ) : ℂ) * I).im = z.im := by simp
      have hxsq : x ^ 2 ≤ z.re ^ 2 := by
        have hzre : (z - ((1 / 2 : ℝ) : ℂ) * I).re = z.re := by simp
        rw [hzre] at hx
        rcases mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
      refine ⟨by rw [him]; exact hz.1, ?_⟩
      have hsq : ‖(x : ℂ) + (z - ((1 / 2 : ℝ) : ℂ) * I).im * I + ((1 / 2 : ℝ) : ℂ) * I‖ ^ 2 < 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        have hzsq : z.re * z.re + z.im * z.im < 1 := by
          have := pow_lt_pow_left₀ hz.2 (norm_nonneg z) (by decide : (2 : ℕ) ≠ 0)
          rwa [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
    exact (hf _ hpt).comp' (f := fun u : ℂ => u + ((1 / 2 : ℝ) : ℂ) * I) (analyticAt_id.fun_add analyticAt_const)
  have hd := hasDerivAt_horizontalPrimitive hv hh
  have hcomp := hd.comp z ((hasDerivAt_id' z).sub_const (((1 / 2 : ℝ) : ℂ) * I))
  simpa only [halfPlanePrimitive, g, sub_add_cancel, mul_one, Function.comp_def] using hcomp

namespace WeldSystem
variable (s : WeldSystem)

/-- Existence of a small positive radius around `0` where `s.X` maps into `disk L`
and `s.Λ` agrees with `cylinder kneser ∘ s.X` on `ball 0 r ∩ weldInterior`. -/
theorem exists_real_ball :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ w ∈ ball (0 : ℂ) r, s.X w ∈ disk upperFixedPoint) ∧
      (∀ w ∈ ball (0 : ℂ) r ∩ weldInterior,
        s.X w ∈ upperDisk upperFixedPoint ∧ s.Λ w = cylinder kneser (s.X w)) := by
  have h0 : (0 : ℂ) ∈ weldClosed := by simp [weldClosed]
  obtain ⟨b, hb0, hbd, hnear⟩ := s.real_chart h0 (by simp)
  have hbf : b = false := hb0 rfl
  subst b
  have hXc : ContinuousAt s.X 0 := (s.Xreg (s.charts.real_regular h0 (by simp))).1.continuousAt
  have hXD : ∀ᶠ w in 𝓝 (0 : ℂ), s.X w ∈ disk upperFixedPoint :=
    hXc.eventually ((disk_open upperFixedPoint).mem_nhds hbd)
  have hV := eventually_nhdsWithin_iff.mp hnear
  have hball : ∀ᶠ w : ℂ in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) 1 := ball_mem_nhds (0 : ℂ) zero_lt_one
  obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp (hball.and (hXD.and hV))
  refine ⟨r / 2, half_pos hr, ?_, ?_, ?_⟩
  · have hmem : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have h1 := mem_ball_zero_iff.mp (hbr hmem).1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)] at h1
    exact h1
  · intro w hw
    exact (hbr (ball_subset_ball (half_lt_self hr).le hw)).2.1
  · intro w ⟨hwb, hwi⟩
    have hspec := (hbr (ball_subset_ball (half_lt_self hr).le hwb)).2.2 (s.sub hwi)
    exact ⟨hspec.1, (congrArg s.κ hspec.2).trans (s.transition _ hspec.1)⟩

private def basePoint : ℂ := ((s.exists_real_ball.choose / 2 : ℝ) : ℂ) * I

private lemma basePoint_mem :
    s.basePoint ∈ ball (0 : ℂ) s.exists_real_ball.choose ∩ weldInterior := by
  have hr : 0 < s.exists_real_ball.choose := s.exists_real_ball.choose_spec.1
  have hr1 : s.exists_real_ball.choose < 1 := s.exists_real_ball.choose_spec.2.1
  have hn : ‖s.basePoint‖ = s.exists_real_ball.choose / 2 := by
    rw [basePoint, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
  refine ⟨mem_ball_zero_iff.mpr (by rw [hn]; exact half_lt_self hr), ?_, ?_⟩
  · change 0 < s.basePoint.im
    rw [basePoint, mul_I_im, ofReal_re]
    exact half_pos hr
  · rw [hn]; linarith

/-- The holomorphic logarithmic derivative `Λ' / (2πi Λ)` on `weldInterior`. -/
def logDerivLambda (w : ℂ) : ℂ := deriv s.Λ w / (fullTurn * s.Λ w)

theorem logDerivLambda_analytic : AnalyticOnNhd ℂ s.logDerivLambda weldInterior := by
  intro w hw
  have hwV := s.sub hw
  exact (s.Λ_hol w hwV).deriv.fun_div (analyticAt_const.fun_mul (s.Λ_hol w hwV))
    (mul_ne_zero two_pi_I_ne_zero (s.Λ_ne w hwV))

/-- Single-valued lifted Abel coordinate `τ` on `weldInterior` satisfying
`exp (2πi τ(w)) = s.Λ w` and agreeing with `kneser (s.X w)` near `0`. -/
def weldTau (w : ℂ) : ℂ :=
  halfPlanePrimitive 0 (1 / 2) s.logDerivLambda w -
    halfPlanePrimitive 0 (1 / 2) s.logDerivLambda s.basePoint +
    kneser (s.X s.basePoint)

theorem weldTau_hasDerivAt {w : ℂ} (hw : w ∈ weldInterior) :
    HasDerivAt s.weldTau (s.logDerivLambda w) w := by
  have h1 := hasDerivAt_weldInteriorPrimitive s.logDerivLambda_analytic hw
  simpa only [weldTau] using (h1.sub_const _).add_const _

theorem weldTau_analytic : AnalyticOnNhd ℂ s.weldTau weldInterior :=
  DifferentiableOn.analyticOnNhd
    (fun _ hw => (s.weldTau_hasDerivAt hw).differentiableAt.differentiableWithinAt)
    weldInterior_open

theorem weldTau_base : s.weldTau s.basePoint = kneser (s.X s.basePoint) := by
  simp [weldTau]

theorem exp_fullTurn_weldTau {w : ℂ} (hw : w ∈ weldInterior) :
    exp (fullTurn * s.weldTau w) = s.Λ w := by
  let Q (z : ℂ) := s.Λ z * exp (-(fullTurn * s.weldTau z))
  have hQ_deriv : ∀ z ∈ weldInterior, HasDerivAt Q 0 z := by
    intro z hz
    have hΛ := (s.Λ_hol z (s.sub hz)).differentiableAt.hasDerivAt
    have hτ := s.weldTau_hasDerivAt hz
    have he := ((hτ.const_mul fullTurn).neg).cexp
    have hm := hΛ.mul he
    convert hm using 1
    dsimp only [logDerivLambda]
    have hT : fullTurn ≠ 0 := two_pi_I_ne_zero
    have hL0 : s.Λ z ≠ 0 := s.Λ_ne z (s.sub hz)
    field_simp [hT, hL0]
    ring
  have hconv : Convex ℝ weldInterior := by
    have he : weldInterior = upperPlane ∩ ball (0 : ℂ) 1 := by
      ext z; simp [weldInterior, upperPlane]
    rw [he]
    exact upperPlane_convex.inter (convex_ball 0 1)
  have hconst : Q w = Q s.basePoint :=
    hconv.is_const_of_fderivWithin_eq_zero
      (fun z hz => (hQ_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [(hQ_deriv z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (weldInterior_open.uniqueDiffWithinAt hz)]
        ext; simp)
      hw s.basePoint_mem.2
  have hQbase : Q s.basePoint = 1 := by
    dsimp only [Q]
    rw [s.weldTau_base, (s.exists_real_ball.choose_spec.2.2.2 s.basePoint s.basePoint_mem).2,
      cylinder, ← exp_add]
    have h0 : 2 * (Real.pi : ℂ) * I * kneser (s.X s.basePoint) +
        -(fullTurn * kneser (s.X s.basePoint)) = 0 := by dsimp [fullTurn]; ring
    rw [h0, exp_zero]
  rw [hQbase] at hconst
  dsimp only [Q] at hconst
  calc
    exp (fullTurn * s.weldTau w) =
        (s.Λ w * exp (-(fullTurn * s.weldTau w))) * exp (fullTurn * s.weldTau w) := by
          rw [hconst, one_mul]
    _ = s.Λ w := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

theorem weldTau_im_pos {w : ℂ} (hw : w ∈ weldInterior) : 0 < (s.weldTau w).im := by
  have hnorm : ‖s.Λ w‖ < 1 := mem_ball_zero_iff.mp (s.bij.mapsTo (s.η_mem (s.sub hw)))
  rw [← s.exp_fullTurn_weldTau hw, norm_exp, Real.exp_lt_one_iff] at hnorm
  have hre : (fullTurn * s.weldTau w).re = -(2 * Real.pi * (s.weldTau w).im) := by
    rw [fullTurn, mul_re]; simp [mul_re, mul_im]
  rw [hre] at hnorm
  nlinarith [Real.pi_pos]

theorem weldTau_eq_kneser_on_real_ball {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) s.exists_real_ball.choose ∩ weldInterior) :
    s.weldTau w = kneser (s.X w) := by
  let S := ball (0 : ℂ) s.exists_real_ball.choose ∩ weldInterior
  have hSconv : Convex ℝ S := by
    have he : weldInterior = upperPlane ∩ ball (0 : ℂ) 1 := by
      ext z; simp [weldInterior, upperPlane]
    exact (convex_ball _ _).inter (he ▸ upperPlane_convex.inter (convex_ball 0 1))
  have hSopen : IsOpen S := isOpen_ball.inter weldInterior_open
  let D (z : ℂ) := s.weldTau z - kneser (s.X z)
  have hD_deriv : ∀ z ∈ S, HasDerivAt D 0 z := by
    intro z hz
    have hspec := s.exists_real_ball.choose_spec.2.2.2 z hz
    have hX := (s.Xreg (s.regular (s.sub hz.2))).1.differentiableAt.hasDerivAt
    have hA := (kneser_chart.holo _ hspec.1.1).differentiableAt.hasDerivAt
    have hAX : HasDerivAt (fun u => kneser (s.X u)) (deriv kneser (s.X z) * deriv s.X z) z :=
      hA.comp z hX
    have heq : s.Λ =ᶠ[𝓝 z] fun u => cylinder kneser (s.X u) := by
      filter_upwards [hSopen.mem_nhds hz] with u hu
      exact (s.exists_real_ball.choose_spec.2.2.2 u hu).2
    have hΛd : deriv s.Λ z = fullTurn * s.Λ z * (deriv kneser (s.X z) * deriv s.X z) := by
      rw [heq.deriv_eq, hspec.2]
      have hcyl := ((hAX.const_mul fullTurn).cexp).deriv
      change deriv (fun u => exp (fullTurn * kneser (s.X u))) z = _
      rw [hcyl]
      dsimp only [cylinder, fullTurn]
      ring
    have hsub := (s.weldTau_hasDerivAt hz.2).sub hAX
    convert hsub using 1
    dsimp only [logDerivLambda]
    rw [hΛd]
    have hT : fullTurn ≠ 0 := two_pi_I_ne_zero
    have hL0 : s.Λ z ≠ 0 := s.Λ_ne z (s.sub hz.2)
    field_simp [hT, hL0]
    ring
  have hconst : D w = D s.basePoint :=
    hSconv.is_const_of_fderivWithin_eq_zero
      (fun z hz => (hD_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [(hD_deriv z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (hSopen.uniqueDiffWithinAt hz)]
        ext; simp)
      hw s.basePoint_mem
  have hDbase : D s.basePoint = 0 := by simp [D, s.weldTau_base]
  exact sub_eq_zero.mp (hconst.trans hDbase)

/-- Global identity: Kneser tetration composed with the lifted Abel coordinate
recovers the welding interior chart everywhere on `weldInterior`. -/
theorem tetration_weldTau {w : ℂ} (hw : w ∈ weldInterior) :
    tetration (s.weldTau w) = s.X w := by
  have h1 : AnalyticOnNhd ℂ (fun z => tetration (s.weldTau z)) weldInterior :=
    fun z hz => (tetration_analytic_upperPlane _ (s.weldTau_im_pos hz)).comp (s.weldTau_analytic z hz)
  have h2 : AnalyticOnNhd ℂ s.X weldInterior :=
    fun z hz => (s.Xreg (s.regular (s.sub hz))).1
  have hSopen : IsOpen (ball (0 : ℂ) s.exists_real_ball.choose ∩ weldInterior) :=
    isOpen_ball.inter weldInterior_open
  have heq : (fun z => tetration (s.weldTau z)) =ᶠ[𝓝 s.basePoint] s.X := by
    filter_upwards [hSopen.mem_nhds s.basePoint_mem] with z hz
    rw [s.weldTau_eq_kneser_on_real_ball hz]
    have hspec := s.exists_real_ball.choose_spec.2.2.2 z hz
    have hkw : kneser (s.X z) ∈ upperPlane := by
      rw [← s.weldTau_eq_kneser_on_real_ball hz]; exact s.weldTau_im_pos hz.2
    exact (tetration_eq_upper hkw).trans (tetrationUpper_kneser hspec.1)
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 weldInterior_preconnected s.basePoint_mem.2 heq hw

theorem deriv_tetration_weldTau {w : ℂ} (hw : w ∈ weldInterior) :
    deriv tetration (s.weldTau w) * deriv s.weldTau w = deriv s.X w := by
  have h1 : HasDerivAt (fun z => tetration (s.weldTau z))
      (deriv tetration (s.weldTau w) * deriv s.weldTau w) w :=
    (tetration_analytic_upperPlane _ (s.weldTau_im_pos hw)).differentiableAt.hasDerivAt.comp w
      (s.weldTau_analytic w hw).differentiableAt.hasDerivAt
  have heq : (fun z => tetration (s.weldTau z)) =ᶠ[𝓝 w] s.X := by
    filter_upwards [weldInterior_open.mem_nhds hw] with z hz
    exact s.tetration_weldTau hz
  exact (h1.congr_of_eventuallyEq heq.symm).unique
    (s.Xreg (s.regular (s.sub hw))).1.differentiableAt.hasDerivAt

theorem inv_deriv_tetration_weldTau {w : ℂ} (hw : w ∈ weldInterior) :
    (deriv tetration (s.weldTau w))⁻¹ = s.J (fun _ => 1) w := by
  have h1 := s.deriv_tetration_weldTau hw
  have hdt := tetration_deriv_ne_upperPlane (s.weldTau_im_pos hw)
  have hX := (s.Xreg (s.regular (s.sub hw))).2
  have hτ : deriv s.weldTau w = s.logDerivLambda w := (s.weldTau_hasDerivAt hw).deriv
  rw [J, one_mul, ← div_div, show deriv s.Λ w / (fullTurn * s.Λ w) = s.logDerivLambda w from rfl,
    ← hτ]
  rw [inv_eq_iff_eq_inv, inv_div, ← h1]
  have hτne : deriv s.weldTau w ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact hX h1.symm
  field_simp [hdt, hτne]

/-! ### Tip Asymptotics along the Straightened Flat Coordinates -/

private lemma stripFrequency_tipDifferencePeriod_re :
    (stripFrequency tipDifferencePeriod).re = beta upperFixedPoint - 1 := by
  have hL := upperFixedPoint_spec.ne_zero'
  have hd : tipDifferencePeriod ≠ 0 := fun he => by
    have h := tipDifferencePeriod_bounds.2.1; rw [he, zero_im] at h; norm_num at h
  have h1 : stripFrequency tipDifferencePeriod =
      stripFrequency upperFixedPoint / stripGamma upperFixedPoint := by
    rw [div_eq_mul_inv, ← tipLambda, stripFrequency, stripFrequency, ← tipLambda_differencePeriod]
    field_simp [hd, tipLambda_ne]
  rw [h1, stripFrequency_components hL]
  simp

private lemma eq_constant_of_continuousOn_exp_eq_one_local {S : Set ℂ} (hS : IsPreconnected S)
    {f : ℂ → ℂ} (hf : ContinuousOn f S) (he : ∀ z ∈ S, exp (f z) = 1) :
    ∃ c : ℂ, ∀ z ∈ S, f z = c := by
  let F : S → ℂ := S.restrict f
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hF : Continuous F := hf.restrict
  have hE (z : S) : exp (F z) = 1 := he z z.property
  have hloc : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq F).mpr
    intro z
    have h₀ : (F z - F z).im ∈ Ioo (-Real.pi) Real.pi := by simp [Real.pi_pos]
    have ht : ContinuousAt (fun w : S => (F w - F z).im) z :=
      (continuous_im.comp (hF.sub continuous_const)).continuousAt
    filter_upwards [ht.eventually (isOpen_Ioo.mem_nhds h₀)] with w hw
    have hh := log_exp hw.1 hw.2.le
    rw [exp_sub, hE w, hE z, div_one, log_one] at hh
    exact sub_eq_zero.mp hh.symm
  obtain ⟨c, hc⟩ := hloc.exists_eq_const
  exact ⟨c, fun z hz => congrFun hc ⟨z, hz⟩⟩

/-- Straightened preimage in the welding disk corresponding to `d.flat q`. -/
def flatW (d : TipForm (stripLift upperFixedPoint s.F)) (q : ℂ) : ℂ :=
  weldingMobius s.δ (exp (q + d.back (exp q)))

/-- The horizontal ray at height `1/2` in the straightened flat coordinate. -/
def flatRay (d : TipForm (stripLift upperFixedPoint s.F)) (t : ℝ) : ℂ :=
  s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I)

/-- The top cap at depth `M` joining `flatRay M` to its `tipDifferencePeriod` translate. -/
def flatCap (d : TipForm (stripLift upperFixedPoint s.F)) (M : ℝ) (u : ℝ) : ℂ :=
  s.flatW d (-(M : ℂ) + (1 / 2 : ℂ) * I + (u : ℂ) * tipDifferencePeriod)

/-- Bundled local data on the far-left open strip `S_tip` around the tip ray. -/
private structure TipStrip (s : WeldSystem) (d : TipForm (stripLift upperFixedPoint s.F)) where
  T₁ : ℝ
  c_tip : ℂ
  hT₁ : 2 ≤ T₁
  mem_interior : ∀ q : ℂ, q.re < -T₁ + 3 / 2 → (1 / 5 : ℝ) < q.im → q.im < 2.8 →
    s.flatW d q ∈ weldInterior
  ana_flatW : ∀ q : ℂ, q.re < -T₁ + 3 / 2 → (1 / 5 : ℝ) < q.im → q.im < 2.8 →
    AnalyticAt ℂ (s.flatW d) q
  X_eq : ∀ q : ℂ, q.re < -T₁ + 3 / 2 → (1 / 5 : ℝ) < q.im → q.im < 2.8 →
    s.X (s.flatW d q) = d.flat q
  back_small : ∀ q : ℂ, q.re < -T₁ + 3 / 2 → (1 / 5 : ℝ) < q.im → q.im < 2.8 →
    ‖d.back (exp q)‖ < 1 / 10
  tw : ∀ q : ℂ, q.re < -T₁ + 3 / 2 → (1 / 5 : ℝ) < q.im → q.im < 2.8 →
    TipWindow s.δ (exp (q + d.back (exp q)))
  step_flat : ∀ q : ℂ, q.re < -T₁ + 3 / 2 → (1 / 5 : ℝ) < q.im → q.im < 2.8 →
    d.flat (q + tipDifferencePeriod) = exp (d.flat q)
  ψ_bounds : ∀ q : ℂ, q.re < -T₁ + 3 / 2 → (1 / 5 : ℝ) < q.im → q.im < 2.8 →
    AnalyticAt ℂ d.ψ (d.flatInput q) ∧
    ‖d.ψ (d.flatInput q) - upperFixedPoint‖ ≤ 1 ∧
    ‖deriv d.ψ (d.flatInput q)‖ ≤ ‖deriv d.ψ 0‖ + 1 ∧
    ‖deriv d.ψ 0‖ / 2 ≤ ‖dslope d.ψ 0 (d.flatInput q)‖ ∧
    ‖deriv d.ψ (d.flatInput q) / dslope d.ψ 0 (d.flatInput q) - 1‖ < 1 / 8 ∧
    dslope d.ψ 0 (d.flatInput q) / deriv d.ψ 0 ∈ slitPlane ∧
    ‖log (dslope d.ψ 0 (d.flatInput q) / deriv d.ψ 0)‖ < 1 / 8
  gL_bounds : ∀ q : ℂ, q.re < -T₁ + 3 / 2 → (1 / 5 : ℝ) < q.im → q.im < 2.8 →
    ‖s.g (d.flat q)‖ ≤ ‖s.g upperFixedPoint‖ + 1 ∧
    ‖(d.flat q - upperFixedPoint) * deriv s.g (d.flat q)‖ < 1 / 8 ∧
    ‖logSlope upperFixedPoint (d.flat q) - (-upperFixedPoint)‖ < 1 / 8
  κ_bounds : ∀ q : ℂ, q.re < -T₁ + 3 / 2 → (1 / 5 : ℝ) < q.im → q.im < 2.8 →
    ‖s.κ (s.η (s.flatW d q))‖ ≤ (‖deriv s.κ 0‖ + 1) * ‖s.η (s.flatW d q)‖ ∧
    ‖s.η (s.flatW d q) * deriv s.κ (s.η (s.flatW d q)) / s.κ (s.η (s.flatW d q)) - 1‖ < 1 / 8
  r_eq : ∀ q : ℂ, q.re < -T₁ + 3 / 2 → (1 / 5 : ℝ) < q.im → q.im < 2.8 →
    s.r (s.flatW d q) = tipLambda * q +
      (log (dslope d.ψ 0 (d.flatInput q) / deriv d.ψ 0) + log (d.g 0 * deriv d.ψ 0)) + c_tip

private theorem exists_tipStrip (d : TipForm (stripLift upperFixedPoint s.F)) :
    Nonempty (TipStrip s d) := by
  let L := upperFixedPoint
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hL := upperFixedPoint_spec
  have hback_small : ∀ᶠ t in 𝓝 (0 : ℂ), ‖d.back t‖ < 1 / 10 ∧ AnalyticAt ℂ d.back t :=
    (d.back_hol.continuousAt.norm.eventually
      (gt_mem_nhds (by simp [d.back_zero] : ‖d.back 0‖ < 1 / 10))).and d.back_hol.eventually_analyticAt
  obtain ⟨a_back, ha_back⟩ := exp_left_eventually (hback_small.and d.flat_raw)
  obtain ⟨a_step, ha_step⟩ := d.flat_step
  obtain ⟨r_tw, hr_tw, htw_ball⟩ := Metric.mem_nhds_iff.mp (tipWindow_nhds hδ hπ)
  obtain ⟨r_W, hr_W, hW_ball⟩ := Metric.mem_nhds_iff.mp
    (weldingMobius_analyticAt hδ hπ (w := 0) le_rfl).eventually_analyticAt
  let kψ := ‖deriv d.ψ 0‖ / 2
  let Cψ := ‖deriv d.ψ 0‖ + 1
  have hψ_near : ∀ᶠ t in 𝓝 (0 : ℂ), AnalyticAt ℂ d.ψ t ∧
      ‖d.ψ t - L‖ ≤ 1 ∧ ‖deriv d.ψ t‖ ≤ Cψ ∧ kψ ≤ ‖dslope d.ψ 0 t‖ ∧
      ‖deriv d.ψ t / dslope d.ψ 0 t - 1‖ < 1 / 8 ∧
      dslope d.ψ 0 t / deriv d.ψ 0 ∈ slitPlane ∧
      ‖log (dslope d.ψ 0 t / deriv d.ψ 0)‖ < 1 / 8 := by
    have h1 := d.hol.eventually_analyticAt
    have h2 := (d.hol.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simp [d.base, L] : ‖d.ψ 0 - L‖ < 1))
    have h3 := d.hol.deriv.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
    have h4 := (analyticAt_dslope d.hol 0).continuousAt.norm.eventually
      (lt_mem_nhds (show kψ < ‖dslope d.ψ 0 0‖ by rw [dslope_same]; exact half_lt_self (norm_pos_iff.mpr d.reg)))
    have h5 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖deriv d.ψ t / dslope d.ψ 0 t - 1‖ < 1 / 8 := by
      have hc : ContinuousAt (fun t => deriv d.ψ t / dslope d.ψ 0 t - 1) 0 :=
        (d.hol.deriv.continuousAt.div (analyticAt_dslope d.hol 0).continuousAt
          (by rw [dslope_same]; exact d.reg)).sub continuousAt_const
      exact hc.norm.eventually (gt_mem_nhds (show ‖deriv d.ψ 0 / dslope d.ψ 0 0 - 1‖ < 1 / 8 by
        rw [dslope_same, div_self d.reg, sub_self, norm_zero]; norm_num))
    have h6 : ∀ᶠ t in 𝓝 (0 : ℂ), dslope d.ψ 0 t / deriv d.ψ 0 ∈ slitPlane := by
      have hc : ContinuousAt (fun t => dslope d.ψ 0 t / deriv d.ψ 0) 0 :=
        (analyticAt_dslope d.hol 0).continuousAt.div_const _
      exact hc.eventually (isOpen_slitPlane.mem_nhds (show dslope d.ψ 0 0 / deriv d.ψ 0 ∈ slitPlane by
        rw [dslope_same, div_self d.reg]; exact one_mem_slitPlane))
    have h7 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖log (dslope d.ψ 0 t / deriv d.ψ 0)‖ < 1 / 8 := by
      have hc : ContinuousAt (fun t => log (dslope d.ψ 0 t / deriv d.ψ 0)) 0 :=
        (continuousAt_clog (by rw [dslope_same, div_self d.reg]; exact one_mem_slitPlane)).comp
          ((analyticAt_dslope d.hol 0).continuousAt.div_const _)
      exact hc.norm.eventually (gt_mem_nhds (show ‖log (dslope d.ψ 0 0 / deriv d.ψ 0)‖ < 1 / 8 by
        rw [dslope_same, div_self d.reg, log_one, norm_zero]; norm_num))
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with t a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2.le, a3.le, a4.le, a5, a6, a7⟩
  obtain ⟨a_ψ, ha_ψ⟩ := d.flatInput_left_eventually hψ_near
  have hL_near : ∀ᶠ z in 𝓝 L, ‖s.g z‖ ≤ ‖s.g L‖ + 1 ∧
      ‖(z - L) * deriv s.g z‖ < 1 / 8 ∧ ‖logSlope L z - (-L)‖ < 1 / 8 := by
    have h1 := (s.gh L hL.pos).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
    have h2 : ∀ᶠ z in 𝓝 L, ‖(z - L) * deriv s.g z‖ < 1 / 8 := by
      have hc : ContinuousAt (fun z => (z - L) * deriv s.g z) L :=
        (continuousAt_id.sub continuousAt_const).mul (s.gh L hL.pos).deriv.continuousAt
      exact hc.norm.eventually (gt_mem_nhds (by simp))
    have h3 : ∀ᶠ z in 𝓝 L, ‖logSlope L z - (-L)‖ < 1 / 8 := by
      have hLs : L ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hL.re_pos)
      have hana := hL.logSlope_analyticAt hL.pos.le hLs
      have hinvL : L⁻¹ = exp (-L) := by rw [exp_neg, hL.fixed]
      have hval : logSlope L L = -L := by
        rw [logSlope, dslope_same, (Complex.hasDerivAt_log hLs).deriv, hinvL]
        exact log_exp (by rw [neg_im]; linarith [hL.lt, Real.pi_pos])
          (by rw [neg_im]; linarith [hL.pos, Real.pi_pos])
      exact (hana.continuousAt.sub continuousAt_const).norm.eventually
        (gt_mem_nhds (show ‖logSlope L L - (-L)‖ < 1 / 8 by rw [hval, sub_self, norm_zero]; norm_num))
    filter_upwards [h1, h2, h3] with z a1 a2 a3
    exact ⟨a1.le, a2, a3⟩
  have hψ_L : ∀ᶠ t in 𝓝 (0 : ℂ), ‖s.g (d.ψ t)‖ ≤ ‖s.g L‖ + 1 ∧
      ‖(d.ψ t - L) * deriv s.g (d.ψ t)‖ < 1 / 8 ∧ ‖logSlope L (d.ψ t) - (-L)‖ < 1 / 8 :=
    (show Tendsto d.ψ (𝓝 0) (𝓝 L) by simpa only [d.base] using d.hol.continuousAt.tendsto).eventually hL_near
  obtain ⟨a_gL, ha_gL⟩ := d.flatInput_left_eventually hψ_L
  have hκ_near : ∀ᶠ z in 𝓝 (0 : ℂ),
      ‖s.κ z‖ ≤ (‖deriv s.κ 0‖ + 1) * ‖z‖ ∧
      (z ≠ 0 → ‖z * deriv s.κ z / s.κ z - 1‖ < 1 / 8) := by
    have hκ := s.kh 0 s.zero_mem
    have hD := analyticAt_dslope hκ 0
    have h1 := hD.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖dslope s.κ 0 0‖ < ‖deriv s.κ 0‖ + 1 by rw [dslope_same]; exact lt_add_one _))
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖deriv s.κ z / dslope s.κ 0 z - 1‖ < 1 / 8 := by
      have hc : ContinuousAt (fun z => deriv s.κ z / dslope s.κ 0 z - 1) 0 :=
        (hκ.deriv.continuousAt.div hD.continuousAt (by rw [dslope_same]; exact s.kd 0 s.zero_mem)).sub
          continuousAt_const
      exact hc.norm.eventually (gt_mem_nhds (show ‖deriv s.κ 0 / dslope s.κ 0 0 - 1‖ < 1 / 8 by
        rw [dslope_same, div_self (s.kd 0 s.zero_mem), sub_self, norm_zero]; norm_num))
    filter_upwards [h1, h2] with z h1' h2'
    have hfac : z * dslope s.κ 0 z = s.κ z := by
      simpa only [sub_zero, s.k0, smul_eq_mul] using sub_smul_dslope s.κ 0 z
    refine ⟨?_, fun hz => ?_⟩
    · rw [← hfac, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right h1'.le (norm_nonneg _)
    · have heq : z * deriv s.κ z / s.κ z = deriv s.κ z / dslope s.κ 0 z := by
        rw [← hfac, mul_div_mul_left _ _ hz]
      rw [heq]
      exact h2'
  have hκ_ev : ∀ᶠ w in 𝓝[s.V] s.u,
      ‖s.κ (s.η w)‖ ≤ (‖deriv s.κ 0‖ + 1) * ‖s.η w‖ ∧
      ‖s.η w * deriv s.κ (s.η w) / s.κ (s.η w) - 1‖ < 1 / 8 :=
    (s.η_tip.eventually hκ_near).mono fun w hw => ⟨hw.1, hw.2 (s.η_ne w)⟩
  obtain ⟨r_κ, hr_κ, hκ_ball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hκ_ev)
  have hW_to_u : Tendsto (weldingMobius s.δ) (𝓝 (0 : ℂ)) (𝓝 s.u) := by
    simpa only [weldingMobius_at_zero] using
      (weldingMobius_analyticAt hδ hπ (w := 0) le_rfl).continuousAt.tendsto
  obtain ⟨r_u, hr_u, hu_ball⟩ := Metric.mem_nhds_iff.mp
    (hW_to_u.eventually (ball_mem_nhds s.u hr_κ))
  let r_min := min r_tw (min r_W r_u)
  have hr_min : 0 < r_min := lt_min hr_tw (lt_min hr_W hr_u)
  let T₁ : ℝ := max 2 (max (-a_back + 3) (max (-a_step + 3) (max (-a_ψ + 3)
    (max (-a_gL + 3) (max (-d.A + 3) (-Real.log r_min + 3))))))
  have hT₁_ge : 2 ≤ T₁ := le_max_left _ _
  let S₁ : Set ℂ := {q : ℂ | q.re < -T₁ + 3 / 2 ∧ (1 / 5 : ℝ) < q.im ∧ q.im < 2.8}
  have hS₁_conv : Convex ℝ S₁ :=
    (convex_halfSpace_lt ⟨add_re, smul_re⟩ _).inter
      ((convex_halfSpace_gt ⟨add_im, smul_im⟩ _).inter
        (convex_halfSpace_lt ⟨add_im, smul_im⟩ _))
  have hS₁_q (q : ℂ) (hq : q ∈ S₁) :
      q.re < a_back ∧ q.re < a_step ∧ q.re < a_ψ ∧ q.re < a_gL ∧ q.re < d.A - 1 ∧
        |q.im| ≤ 4 ∧ q.re + 1 / 10 < Real.log r_min := by
    have hqre : q.re < -T₁ + 3 / 2 := hq.1
    have hab : -a_back + 3 ≤ T₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    have has : -a_step + 3 ≤ T₁ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have haψ : -a_ψ + 3 ≤ T₁ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hag : -a_gL + 3 ≤ T₁ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have haA : -d.A + 3 ≤ T₁ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    have har : -Real.log r_min + 3 ≤ T₁ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩, by linarith⟩
  have hS₁_geom (q : ℂ) (hq : q ∈ S₁) :
      ‖d.back (exp q)‖ < 1 / 10 ∧
      TipWindow s.δ (exp (q + d.back (exp q))) ∧
      s.flatW d q ∈ weldInterior ∧ AnalyticAt ℂ (s.flatW d) q ∧
      s.X (s.flatW d q) = d.flat q ∧ s.flatW d q ∈ ball s.u r_κ := by
    obtain ⟨hab, _, _, _, haA, _, har⟩ := hS₁_q q hq
    obtain ⟨⟨hb_norm, hb_ana⟩, hb_flat⟩ := ha_back q hab
    have hre : |(d.back (exp q)).re| < 1 / 10 := (abs_re_le_norm _).trans_lt hb_norm
    have him : |(d.back (exp q)).im| < 1 / 10 := (abs_im_le_norm _).trans_lt hb_norm
    have hv_re : (q + d.back (exp q)).re < q.re + 1 / 10 := by rw [add_re]; linarith [(abs_lt.mp hre).2]
    have hv_im1 : (1 / 10 : ℝ) < (q + d.back (exp q)).im := by
      rw [add_im]; linarith [hq.2.1, (abs_lt.mp him).1]
    have hv_im2 : (q + d.back (exp q)).im < Real.pi := by
      rw [add_im]; linarith [hq.2.2, (abs_lt.mp him).2, Real.pi_gt_three]
    have hv_lt0 : (q + d.back (exp q)).re < 0 := by linarith [hq.1, hT₁_ge]
    have hv_ltA : (q + d.back (exp q)).re < d.A := by linarith
    have hexpv : ‖exp (q + d.back (exp q))‖ < r_min := by
      rw [norm_exp]; exact (Real.lt_log_iff_exp_lt hr_min).mp (by linarith)
    have htw : TipWindow s.δ (exp (q + d.back (exp q))) :=
      htw_ball (mem_ball_zero_iff.mpr (hexpv.trans_le (min_le_left _ _)))
    have hexpv_im : 0 < (exp (q + d.back (exp q))).im := by
      rw [exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) hv_im2)
    have hnorm_lt : ‖s.flatW d q‖ < 1 := by
      have hsf := htw.small_factor hexpv_im.le
      exact hsf.trans_lt (Real.exp_lt_one_iff.mpr (by
        have h1 : 0 < Real.sin s.δ := Real.sin_pos_of_pos_of_lt_pi hδ hπ
        have h2 : 0 < tipSep s.δ := tipSep_pos hδ hπ
        have h3 : 0 < tipSep s.δ ^ 2 / (2 * Real.sin s.δ) := by positivity
        nlinarith))
    have hw_mem : s.flatW d q ∈ weldInterior := ⟨htw.upper, hnorm_lt⟩
    have hw_ana : AnalyticAt ℂ (s.flatW d) q := by
      have hW_a : AnalyticAt ℂ (weldingMobius s.δ) (exp (q + d.back (exp q))) :=
        hW_ball (mem_ball_zero_iff.mpr (hexpv.trans_le
          ((min_le_right _ _).trans (min_le_left _ _))))
      have harg : AnalyticAt ℂ (fun z => z + d.back (exp z)) q :=
        analyticAt_id.add (hb_ana.comp analyticAt_cexp)
      have hexp_arg : AnalyticAt ℂ (fun z => exp (z + d.back (exp z))) q :=
        analyticAt_cexp.comp_of_eq harg rfl
      exact hW_a.comp_of_eq hexp_arg rfl
    have hX_eq : s.X (s.flatW d q) = d.flat q := by
      have hband : q + d.back (exp q) ∈ leftBand := ⟨hv_lt0.le, by linarith [Real.pi_pos], hv_im2.le⟩
      rw [flatW, htw.x_chart s.charts ⟨by linarith, hv_im2.le⟩, d.chart _ hband hv_ltA]
      exact (hb_flat q rfl).symm
    have hw_u : s.flatW d q ∈ ball s.u r_κ :=
      hu_ball (mem_ball_zero_iff.mpr (hexpv.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    exact ⟨hb_norm, htw, hw_mem, hw_ana, hX_eq, hw_u⟩
  let U₀ := d.g 0 * deriv d.ψ 0
  have hU₀ : U₀ ≠ 0 := mul_ne_zero d.unit d.reg
  let A_flat (q : ℂ) := log (dslope d.ψ 0 (d.flatInput q) / deriv d.ψ 0) + log U₀
  let J_off (q : ℂ) := s.r (s.flatW d q) - (tipLambda * q + A_flat q)
  have hJ_cont : ContinuousOn J_off S₁ := by
    intro q hq
    obtain ⟨_, _, haψ, _, _, hqi, _⟩ := hS₁_q q hq
    obtain ⟨_, _, hw_mem, hw_ana, _, _⟩ := hS₁_geom q hq
    have hψq := ha_ψ q haψ hqi
    have hr_c : ContinuousAt (fun z => s.r (s.flatW d z)) q :=
      ((s.branch.hol _ (s.regular (s.sub hw_mem))).comp hw_ana).continuousAt
    have hfi : ContinuousAt d.flatInput q := by unfold TipForm.flatInput; fun_prop
    have hfine : d.flatInput q ≠ 0 := mul_ne_zero (exp_ne_zero _) d.unit
    have hdslope_c : ContinuousAt (dslope d.ψ 0) (d.flatInput q) := by
      have hev : dslope d.ψ 0 =ᶠ[𝓝 (d.flatInput q)] fun z => (d.ψ z - d.ψ 0) / z := by
        filter_upwards [isOpen_ne.mem_nhds hfine] with z hz
        rw [dslope_of_ne _ hz, slope_def_field, sub_zero]
      exact ((hψq.1.continuousAt.sub continuousAt_const).div continuousAt_id hfine).congr hev.symm
    have hA_c : ContinuousAt A_flat q := by
      have h1 : ContinuousAt (fun z => dslope d.ψ 0 (d.flatInput z) / deriv d.ψ 0) q :=
        (hdslope_c.comp hfi).div_const (deriv d.ψ 0)
      have h2 : ContinuousAt (fun z => log (dslope d.ψ 0 (d.flatInput z) / deriv d.ψ 0)) q :=
        (continuousAt_clog hψq.2.2.2.2.2.1).comp_of_eq h1 rfl
      exact h2.add continuousAt_const
    exact (hr_c.sub ((continuousAt_const.mul continuousAt_id).add hA_c)).continuousWithinAt
  have hJ_exp : ∀ q ∈ S₁, exp (J_off q) = 1 := by
    intro q hq
    obtain ⟨_, _, haψ, _, _, hqi, _⟩ := hS₁_q q hq
    obtain ⟨_, _, hw_mem, _, hX_eq, _⟩ := hS₁_geom q hq
    have hψq := ha_ψ q haψ hqi
    have hfac : d.flatInput q * dslope d.ψ 0 (d.flatInput q) = d.flat q - L := by
      simpa only [sub_zero, smul_eq_mul, d.base, TipForm.flat] using
        sub_smul_dslope d.ψ 0 (d.flatInput q)
    have hr_e : exp (s.r (s.flatW d q)) = d.flat q - L := by
      rw [s.branch.lift _ (s.regular (s.sub hw_mem)), hX_eq]
    have hA_e : exp (tipLambda * q + A_flat q) = d.flat q - L := by
      rw [← hfac, exp_add, show A_flat q = _ from rfl, exp_add,
        exp_log (slitPlane_ne_zero hψq.2.2.2.2.2.1), exp_log hU₀]
      dsimp only [TipForm.flatInput, U₀]
      field_simp [d.reg]
    dsimp only [J_off]
    rw [exp_sub, hr_e, hA_e, div_self (by
      intro h0
      exact (s.geometry (s.sub hw_mem)).2.2.1 (hX_eq.trans (sub_eq_zero.mp h0)))]
  obtain ⟨c_tip, hc_tip⟩ := eq_constant_of_continuousOn_exp_eq_one_local hS₁_conv.isPreconnected
    hJ_cont hJ_exp
  exact ⟨⟨T₁, c_tip, hT₁_ge,
    fun q h1 h2 h3 => (hS₁_geom q ⟨h1, h2, h3⟩).2.2.1,
    fun q h1 h2 h3 => (hS₁_geom q ⟨h1, h2, h3⟩).2.2.2.1,
    fun q h1 h2 h3 => (hS₁_geom q ⟨h1, h2, h3⟩).2.2.2.2.1,
    fun q h1 h2 h3 => (hS₁_geom q ⟨h1, h2, h3⟩).1,
    fun q h1 h2 h3 => (hS₁_geom q ⟨h1, h2, h3⟩).2.1,
    fun q h1 h2 h3 => (ha_step q (hS₁_q q ⟨h1, h2, h3⟩).2.1 (hS₁_q q ⟨h1, h2, h3⟩).2.2.2.2.2.1).1,
    fun q h1 h2 h3 => ha_ψ q (hS₁_q q ⟨h1, h2, h3⟩).2.2.1 (hS₁_q q ⟨h1, h2, h3⟩).2.2.2.2.2.1,
    fun q h1 h2 h3 => ha_gL q (hS₁_q q ⟨h1, h2, h3⟩).2.2.2.1 (hS₁_q q ⟨h1, h2, h3⟩).2.2.2.2.2.1,
    fun q h1 h2 h3 => hκ_ball (hS₁_geom q ⟨h1, h2, h3⟩).2.2.2.2.2 (s.sub (hS₁_geom q ⟨h1, h2, h3⟩).2.2.1),
    fun q h1 h2 h3 => sub_eq_iff_eq_add'.mp (hc_tip q ⟨h1, h2, h3⟩)⟩⟩

private theorem TipStrip.deriv_flatW {d : TipForm (stripLift upperFixedPoint s.F)}
    (ts : TipStrip s d) {q : ℂ} (h1 : q.re < -ts.T₁ + 3 / 2) (h2 : (1 / 5 : ℝ) < q.im)
    (h3 : q.im < 2.8) :
    deriv (fun z => s.weldTau (s.flatW d z)) q =
      (deriv tetration (s.weldTau (s.flatW d q)))⁻¹ *
        (deriv d.ψ (d.flatInput q) * (tipLambda * d.flatInput q)) := by
  have hw_mem := ts.mem_interior q h1 h2 h3
  have hw_ana := ts.ana_flatW q h1 h2 h3
  have hψq := ts.ψ_bounds q h1 h2 h3
  let S₁ : Set ℂ := {z : ℂ | z.re < -ts.T₁ + 3 / 2 ∧ (1 / 5 : ℝ) < z.im ∧ z.im < 2.8}
  have hS₁_open : IsOpen S₁ :=
    (isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
  have hX_near : (fun z => s.X (s.flatW d z)) =ᶠ[𝓝 q] d.flat := by
    filter_upwards [hS₁_open.mem_nhds ⟨h1, h2, h3⟩] with z hz
    exact ts.X_eq z hz.1 hz.2.1 hz.2.2
  have hX_comp : HasDerivAt (fun z => s.X (s.flatW d z))
      (deriv s.X (s.flatW d q) * deriv (s.flatW d) q) q :=
    (s.Xreg (s.regular (s.sub hw_mem))).1.differentiableAt.hasDerivAt.comp q
      hw_ana.differentiableAt.hasDerivAt
  have hfi_d : HasDerivAt d.flatInput (tipLambda * d.flatInput q) q := by
    have ha : HasDerivAt (fun z => exp (tipLambda * z)) (exp (tipLambda * q) * tipLambda) q := by
      simpa only [mul_one] using ((hasDerivAt_id' q).const_mul tipLambda).cexp
    convert ha.mul_const (d.g 0) using 1
    dsimp [TipForm.flatInput]; ring
  have hflat_d : HasDerivAt d.flat (deriv d.ψ (d.flatInput q) * (tipLambda * d.flatInput q)) q :=
    hψq.1.differentiableAt.hasDerivAt.comp q hfi_d
  have hX_eq_d : deriv s.X (s.flatW d q) * deriv (s.flatW d) q =
      deriv d.ψ (d.flatInput q) * (tipLambda * d.flatInput q) :=
    (hX_comp.congr_of_eventuallyEq hX_near.symm).unique hflat_d
  have hτ_comp : HasDerivAt (fun z => s.weldTau (s.flatW d z))
      (deriv s.weldTau (s.flatW d q) * deriv (s.flatW d) q) q :=
    (s.weldTau_analytic _ hw_mem).differentiableAt.hasDerivAt.comp q
      hw_ana.differentiableAt.hasDerivAt
  have hchain := s.deriv_tetration_weldTau hw_mem
  have hdt := tetration_deriv_ne_upperPlane (s.weldTau_im_pos hw_mem)
  rw [hτ_comp.deriv, ← hX_eq_d, ← hchain]
  field_simp [hdt]

private theorem TipStrip.period_add_one {d : TipForm (stripLift upperFixedPoint s.F)}
    (ts : TipStrip s d) {t : ℝ} (ht : ts.T₁ ≤ t) :
    s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I + tipDifferencePeriod)) =
      s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I)) + 1 := by
  let L := upperFixedPoint
  let D := tipDifferencePeriod
  have hL := upperFixedPoint_spec
  let q₀ : ℂ := -(t : ℂ) + (1 / 2 : ℂ) * I
  let S₁ : Set ℂ := {z : ℂ | z.re < -ts.T₁ + 3 / 2 ∧ (1 / 5 : ℝ) < z.im ∧ z.im < 2.8}
  have hS₁_conv : Convex ℝ S₁ :=
    (convex_halfSpace_lt ⟨add_re, smul_re⟩ _).inter
      ((convex_halfSpace_gt ⟨add_im, smul_im⟩ _).inter
        (convex_halfSpace_lt ⟨add_im, smul_im⟩ _))
  have hq₀ : q₀ ∈ S₁ := ⟨by simp [q₀]; linarith, by simp [q₀]; norm_num, by simp [q₀]; norm_num⟩
  have hq₁ : q₀ + D ∈ S₁ := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [q₀, add_re, neg_re, ofReal_re, mul_I_re, div_ofNat_im, one_im, zero_div,
        neg_zero, add_zero]
      linarith [tipDifferencePeriod_bounds.1.2]
    · simp only [q₀, add_im, neg_im, ofReal_im, neg_zero, mul_I_im, div_ofNat_re, one_re,
        zero_add]
      linarith [tipDifferencePeriod_bounds.2.1]
    · simp only [q₀, add_im, neg_im, ofReal_im, neg_zero, mul_I_im, div_ofNat_re, one_re,
        zero_add]
      linarith [tipDifferencePeriod_bounds.2.2]
  have hw₀ := ts.mem_interior q₀ hq₀.1 hq₀.2.1 hq₀.2.2
  have hw₁ := ts.mem_interior (q₀ + D) hq₁.1 hq₁.2.1 hq₁.2.2
  have hX₀ := ts.X_eq q₀ hq₀.1 hq₀.2.1 hq₀.2.2
  have hX₁ := ts.X_eq (q₀ + D) hq₁.1 hq₁.2.1 hq₁.2.2
  have hstepX : s.X (s.flatW d (q₀ + D)) = exp (s.X (s.flatW d q₀)) := by
    rw [hX₁, hX₀]; exact ts.step_flat q₀ hq₀.1 hq₀.2.1 hq₀.2.2
  have hr_step : s.r (s.flatW d q₀) =
      s.r (s.flatW d (q₀ + D)) + logSlope L (s.X (s.flatW d (q₀ + D))) := by
    have hgeom₀ := s.geometry (s.sub hw₀)
    have hgeom₁ := s.geometry (s.sub hw₁)
    have hslit : s.X (s.flatW d (q₀ + D)) ∈ slitPlane :=
      mem_slitPlane_iff.mpr (Or.inr hgeom₁.1.ne')
    have hs := hL.exp_logSlope_mul_sub hgeom₁.1.le hslit
    rw [hstepX, log_exp (by linarith [hgeom₀.1, Real.pi_pos]) hgeom₀.2.1.le] at hs
    have hexp_eq : exp (s.r (s.flatW d q₀)) =
        exp (s.r (s.flatW d (q₀ + D)) + logSlope L (s.X (s.flatW d (q₀ + D)))) := by
      rw [exp_add, s.branch.lift _ (s.regular (s.sub hw₀)),
        s.branch.lift _ (s.regular (s.sub hw₁)), mul_comm, hstepX, hs]
    have hr₀ := ts.r_eq q₀ hq₀.1 hq₀.2.1 hq₀.2.2
    have hr₁ := ts.r_eq (q₀ + D) hq₁.1 hq₁.2.1 hq₁.2.2
    have hdiff_eq : s.r (s.flatW d q₀) -
        (s.r (s.flatW d (q₀ + D)) + logSlope L (s.X (s.flatW d (q₀ + D)))) =
        (log (dslope d.ψ 0 (d.flatInput q₀) / deriv d.ψ 0) -
          log (dslope d.ψ 0 (d.flatInput (q₀ + D)) / deriv d.ψ 0)) -
          (logSlope L (s.X (s.flatW d (q₀ + D))) - (-L)) := by
      rw [hr₀, hr₁]
      have hLD : tipLambda * D = L := tipLambda_differencePeriod
      linear_combination -hLD
    have hnorm_diff : ‖s.r (s.flatW d q₀) -
        (s.r (s.flatW d (q₀ + D)) + logSlope L (s.X (s.flatW d (q₀ + D))))‖ < 1 := by
      rw [hdiff_eq]
      have h1 := (ts.ψ_bounds q₀ hq₀.1 hq₀.2.1 hq₀.2.2).2.2.2.2.2.2
      have h2 := (ts.ψ_bounds (q₀ + D) hq₁.1 hq₁.2.1 hq₁.2.2).2.2.2.2.2.2
      have h3 : ‖logSlope L (s.X (s.flatW d (q₀ + D))) - (-L)‖ < 1 / 8 := by
        rw [hX₁]; exact (ts.gL_bounds (q₀ + D) hq₁.1 hq₁.2.1 hq₁.2.2).2.2
      calc
        _ ≤ ‖log (dslope d.ψ 0 (d.flatInput q₀) / deriv d.ψ 0) -
              log (dslope d.ψ 0 (d.flatInput (q₀ + D)) / deriv d.ψ 0)‖ +
            ‖logSlope L (s.X (s.flatW d (q₀ + D))) - (-L)‖ := norm_sub_le _ _
        _ ≤ ‖log (dslope d.ψ 0 (d.flatInput q₀) / deriv d.ψ 0)‖ +
            ‖log (dslope d.ψ 0 (d.flatInput (q₀ + D)) / deriv d.ψ 0)‖ +
            ‖logSlope L (s.X (s.flatW d (q₀ + D))) - (-L)‖ :=
            add_le_add_right (norm_sub_le _ _) _
        _ < 1 := by linarith
    have him_b := abs_lt.mp ((abs_im_le_norm _).trans_lt hnorm_diff)
    rw [sub_im] at him_b
    exact eq_of_exp_eq_of_im_sub_bounds hexp_eq
      (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have hΛ_eq : s.Λ (s.flatW d (q₀ + D)) = s.Λ (s.flatW d q₀) :=
    congrArg s.κ (s.η_step (s.sub hw₀) hstepX hr_step).symm
  have hexp_τ : exp (fullTurn * s.weldTau (s.flatW d (q₀ + D))) =
      exp (fullTurn * s.weldTau (s.flatW d q₀)) := by
    rw [s.exp_fullTurn_weldTau hw₁, s.exp_fullTurn_weldTau hw₀, hΛ_eq]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_τ
  have hτ_int : s.weldTau (s.flatW d (q₀ + D)) - s.weldTau (s.flatW d q₀) = (m : ℂ) := by
    apply mul_left_cancel₀ (two_pi_I_ne_zero : fullTurn ≠ 0)
    dsimp [fullTurn] at hm ⊢
    linear_combination hm
  let γ : ℝ → ℂ := fun u => s.weldTau (s.flatW d (q₀ + (u : ℂ) * D)) - (u : ℂ)
  have hγ_seg (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : q₀ + (u : ℂ) * D ∈ S₁ := by
    have hconv := hS₁_conv hq₀ hq₁ (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
    convert hconv using 1; simp only [Complex.real_smul]; push_cast; ring
  have hγ_deriv (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt γ (deriv (fun z => s.weldTau (s.flatW d z)) (q₀ + (u : ℂ) * D) * D - 1) u ∧
      ‖deriv (fun z => s.weldTau (s.flatW d z)) (q₀ + (u : ℂ) * D) * D - 1‖ ≤ 1 / 2 := by
    have hqu := hγ_seg u hu
    have hwu := ts.mem_interior _ hqu.1 hqu.2.1 hqu.2.2
    have hwanau := ts.ana_flatW _ hqu.1 hqu.2.1 hqu.2.2
    have hXu := ts.X_eq _ hqu.1 hqu.2.1 hqu.2.2
    have hψu := ts.ψ_bounds _ hqu.1 hqu.2.1 hqu.2.2
    have hgLu := ts.gL_bounds _ hqu.1 hqu.2.1 hqu.2.2
    have hκu := ts.κ_bounds _ hqu.1 hqu.2.1 hqu.2.2
    have hline : HasDerivAt (fun r : ℝ => q₀ + (r : ℂ) * D) D u := by
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      simpa only [one_mul] using (h1.mul_const D).const_add q₀
    have hcomp := ((s.weldTau_analytic _ hwu).comp hwanau).differentiableAt.hasDerivAt.comp u hline
    refine ⟨hcomp.sub (Complex.ofRealCLM.hasDerivAt (x := u)), ?_⟩
    let q := q₀ + (u : ℂ) * D
    let a := deriv d.ψ (d.flatInput q) / dslope d.ψ 0 (d.flatInput q)
    let b := (s.X (s.flatW d q) - L) * deriv s.g (s.X (s.flatW d q)) + 1
    let c := s.η (s.flatW d q) * deriv s.κ (s.η (s.flatW d q)) / s.κ (s.η (s.flatW d q))
    have hprod : deriv (fun z => s.weldTau (s.flatW d z)) q * D = a * b * c := by
      change deriv (fun z => s.weldTau (s.flatW d z)) q * D = a * b * c
      rw [TipStrip.deriv_flatW s ts hqu.1 hqu.2.1 hqu.2.2, s.inv_deriv_tetration_weldTau hwu,
        s.J_eq (s.sub hwu)]
      have hfac : d.flatInput q * dslope d.ψ 0 (d.flatInput q) = s.X (s.flatW d q) - L := by
        rw [hXu, TipForm.flat]
        simpa only [sub_zero, smul_eq_mul, d.base] using sub_smul_dslope d.ψ 0 (d.flatInput q)
      have hdsne : dslope d.ψ 0 (d.flatInput q) ≠ 0 :=
        norm_pos_iff.mp ((half_pos (norm_pos_iff.mpr d.reg)).trans_le hψu.2.2.2.1)
      have hfine : d.flatInput q ≠ 0 := mul_ne_zero (exp_ne_zero _) d.unit
      have hLD : tipLambda * D = L := tipLambda_differencePeriod
      have hJL : (1 / (s.X (s.flatW d q) - L) * b * c / L) *
          (deriv d.ψ (d.flatInput q) * (tipLambda * d.flatInput q)) * D = a * b * c := by
        rw [← hfac]
        have hLne : L ≠ 0 := hL.ne_zero'
        dsimp only [a]
        calc
          (1 / (d.flatInput q * dslope d.ψ 0 (d.flatInput q)) * b * c / L) *
              (deriv d.ψ (d.flatInput q) * (tipLambda * d.flatInput q)) * D
              = (deriv d.ψ (d.flatInput q) / dslope d.ψ 0 (d.flatInput q)) * b * c *
                  (d.flatInput q / d.flatInput q) * ((tipLambda * D) / L) := by ring
          _ = (deriv d.ψ (d.flatInput q) / dslope d.ψ 0 (d.flatInput q)) * b * c := by
                rw [div_self hfine, hLD, div_self hLne, mul_one, mul_one]
      simpa only [b, c] using hJL
    rw [hprod]
    have ha1 : ‖a - 1‖ < 1 / 8 := hψu.2.2.2.2.1
    have hb1 : ‖b - 1‖ < 1 / 8 := by dsimp only [b]; rw [add_sub_cancel_right, hXu]; exact hgLu.2.1
    have hc1 : ‖c - 1‖ < 1 / 8 := hκu.2
    have hb_le : ‖b‖ ≤ 9 / 8 := by linarith [norm_le_norm_sub_add b 1, norm_one (α := ℂ)]
    have hc_le : ‖c‖ ≤ 9 / 8 := by linarith [norm_le_norm_sub_add c 1, norm_one (α := ℂ)]
    have hdecomp : a * b * c - 1 = (a - 1) * b * c + (b - 1) * c + (c - 1) := by ring
    rw [hdecomp]
    calc
      ‖(a - 1) * b * c + (b - 1) * c + (c - 1)‖
          ≤ ‖(a - 1) * b * c‖ + ‖(b - 1) * c‖ + ‖c - 1‖ :=
            (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ = ‖a - 1‖ * ‖b‖ * ‖c‖ + ‖b - 1‖ * ‖c‖ + ‖c - 1‖ := by simp only [norm_mul]
      _ ≤ (1 / 8) * (9 / 8) * (9 / 8) + (1 / 8) * (9 / 8) + (1 / 8) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have hγ_norm : ‖γ 1 - γ 0‖ ≤ 1 / 2 := by
    have hle := norm_increment_le zero_le_one
      (fun u hu => (hγ_deriv u hu).1.continuousAt.continuousWithinAt)
      (integrableOn_const (C := (1 / 2 : ℝ)) measure_Ioo_lt_top.ne)
      (fun u hu => ⟨(hγ_deriv u (Ioo_subset_Icc_self hu)).1.differentiableAt, by
        rw [(hγ_deriv u (Ioo_subset_Icc_self hu)).1.deriv]
        exact (hγ_deriv u (Ioo_subset_Icc_self hu)).2⟩)
    simpa [MeasureTheory.setIntegral_const, Real.volume_Ioo] using hle
  have hγ_eq : γ 1 - γ 0 = ((m - 1 : ℤ) : ℂ) := by
    simp only [γ, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, sub_zero]
    push_cast
    linear_combination hτ_int
  rw [hγ_eq, Complex.norm_intCast] at hγ_norm
  have hm1 : m = 1 := by
    have h1 : |(m : ℝ) - 1| ≤ 1 / 2 := by exact_mod_cast hγ_norm
    have h2 := abs_le.mp h1
    have hlt1 : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
    have hlt2 : m < 2 := by exact_mod_cast (by linarith : (m : ℝ) < 2)
    omega
  rw [hm1, Int.cast_one] at hτ_int
  linear_combination hτ_int

/-- Bundled tip asymptotics for `flatW`, `flatRay`, and `flatCap` on the half-strip
`q.re ≤ -T_tip + 1, 1/4 ≤ q.im ≤ 2.7`. -/
theorem tip_asymptotics (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ T_tip c₀ C_r C_Λ C_J C_v R_x : ℝ,
      2 ≤ T_tip ∧ 0 < c₀ ∧ 0 < C_r ∧ 0 < C_Λ ∧ 0 < C_J ∧ 0 < C_v ∧ 0 < R_x ∧
      (∀ q : ℂ, q.re ≤ -T_tip + 1 → (1 / 4 : ℝ) ≤ q.im → q.im ≤ 2.7 →
        s.flatW d q ∈ weldInterior ∧
        AnalyticAt ℂ (s.flatW d) q ∧
        s.X (s.flatW d q) = d.flat q ∧
        ‖s.X (s.flatW d q)‖ ≤ R_x ∧
        ‖s.Λ (s.flatW d q)‖ ≤ C_Λ * Real.exp ((beta upperFixedPoint - 1) * q.re) ∧
        ‖(deriv tetration (s.weldTau (s.flatW d q)))⁻¹‖ ≤
          C_J * Real.exp (-tipLambda.re * q.re) ∧
        ‖deriv (fun z => s.weldTau (s.flatW d z)) q‖ ≤ C_v) ∧
      (∀ t : ℝ, T_tip ≤ t →
        s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I + tipDifferencePeriod)) =
          s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I)) + 1) ∧
      (∀ t : ℝ, T_tip ≤ t → ∀ n : ℕ, 1 ≤ n →
        ‖residual (juliaEval n) (s.X (s.flatRay d t))‖ ≤
          C_r * Real.exp (t / 2) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t))) := by
  obtain ⟨ts⟩ := s.exists_tipStrip d
  obtain ⟨C_res, hC_res, hres⟩ := residual_uniform_edge_bound s
  let L := upperFixedPoint
  let D := tipDifferencePeriod
  let ν := stripFrequency L
  let νD := stripFrequency D
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hsinδ : 0 < Real.sin s.δ := Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hsep : 0 < tipSep s.δ := tipSep_pos hδ hπ
  have hL := upperFixedPoint_spec
  let kψ := ‖deriv d.ψ 0‖ / 2
  let Cψ := ‖deriv d.ψ 0‖ + 1
  have hkψ : 0 < kψ := half_pos (norm_pos_iff.mpr d.reg)
  have hs110 : 0 < Real.sin (1 / 10 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  let c₀ := tipSep s.δ ^ 2 / (2 * Real.sin s.δ) * Real.sin (1 / 10 : ℝ) * Real.exp (-1 / 10)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let U₀ := d.g 0 * deriv d.ψ 0
  let M_exp := Real.exp (|νD.im| * 4 + ‖ν‖ * (‖s.g L‖ + 1 + (1 / 8 : ℝ) + ‖log U₀‖ + ‖ts.c_tip‖))
  let C_Λ := (‖deriv s.κ 0‖ + 1) * M_exp
  have hC_Λ : 0 < C_Λ := by dsimp [C_Λ, M_exp]; positivity
  let C_J := (2 / (‖d.g 0‖ * kψ)) * Real.exp (|tipLambda.im| * 4) * (9 / 8) * (9 / 8) / ‖L‖
  have hC_J : 0 < C_J := by
    have h1 : 0 < ‖d.g 0‖ := norm_pos_iff.mpr d.unit
    have h2 : 0 < ‖L‖ := zero_lt_one.trans hL.one_lt
    dsimp [C_J]; positivity
  let C_v := C_J * Cψ * ‖tipLambda‖ * ‖d.g 0‖ * Real.exp (|tipLambda.im| * 4)
  have hC_v : 0 < C_v := by
    have h1 : 0 < ‖tipLambda‖ := norm_pos_iff.mpr tipLambda_ne
    have h2 : 0 < ‖d.g 0‖ := norm_pos_iff.mpr d.unit
    dsimp [C_v, Cψ]; positivity
  let R_x := ‖L‖ + 1
  have hR_x : 0 < R_x := by dsimp [R_x]; positivity
  let C_r := C_res * Real.exp (1 / 20) / tipSep s.δ
  have hC_r : 0 < C_r := by dsimp [C_r]; positivity
  refine ⟨ts.T₁, c₀, C_r, C_Λ, C_J, C_v, R_x, ts.hT₁, hc₀_pos, hC_r, hC_Λ, hC_J, hC_v, hR_x,
    ?_, fun _ ht => TipStrip.period_add_one s ts ht, ?_⟩
  · intro q hqre hqim1 hqim2
    have h1 : q.re < -ts.T₁ + 3 / 2 := by linarith
    have h2 : (1 / 5 : ℝ) < q.im := by linarith
    have h3 : q.im < 2.8 := by linarith
    have hqi : |q.im| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hw_mem := ts.mem_interior q h1 h2 h3
    have hw_ana := ts.ana_flatW q h1 h2 h3
    have hX_eq := ts.X_eq q h1 h2 h3
    have hψq := ts.ψ_bounds q h1 h2 h3
    have hgLq := ts.gL_bounds q h1 h2 h3
    have hκq := ts.κ_bounds q h1 h2 h3
    have hr_eq := ts.r_eq q h1 h2 h3
    have hfi_norm_lo : ‖d.g 0‖ * Real.exp (tipLambda.re * q.re - |tipLambda.im| * 4) ≤ ‖d.flatInput q‖ := by
      rw [TipForm.flatInput, norm_mul, norm_exp, mul_comm (Real.exp _)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      rw [mul_re]
      have ha : tipLambda.im * q.im ≤ |tipLambda.im| * 4 :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hqi (abs_nonneg _))
      linarith
    have hfi_norm_hi : ‖d.flatInput q‖ ≤ ‖d.g 0‖ * Real.exp (tipLambda.re * q.re + |tipLambda.im| * 4) := by
      rw [TipForm.flatInput, norm_mul, norm_exp, mul_comm (Real.exp _)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      rw [mul_re]
      have ha : -(tipLambda.im * q.im) ≤ |tipLambda.im| * 4 :=
        (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hqi (abs_nonneg _))
      linarith
    have hX_norm : ‖s.X (s.flatW d q)‖ ≤ R_x := by
      rw [hX_eq, TipForm.flat]
      have hsub := hψq.2.1
      dsimp only [TipForm.flatInput, R_x, L] at hsub ⊢
      linarith [hsub, norm_le_norm_sub_add (d.ψ (exp (tipLambda * q) * d.g 0)) upperFixedPoint]
    have hΛ_bound : ‖s.Λ (s.flatW d q)‖ ≤ C_Λ * Real.exp ((beta upperFixedPoint - 1) * q.re) := by
      let A_q := log (dslope d.ψ 0 (d.flatInput q) / deriv d.ψ 0) + log U₀
      have hη_eq : s.η (s.flatW d q) =
          exp (νD * q) * exp (ν * (s.g (s.X (s.flatW d q)) + A_q + ts.c_tip)) := by
        rw [WeldSystem.η, liftedCylinder, stripExp, ← exp_add]
        congr 1; rw [hr_eq]
        have hfreq : ν * tipLambda = νD := by
          have hd : D ≠ 0 := fun he => by
            have h := tipDifferencePeriod_bounds.2.1
            change tipDifferencePeriod = 0 at he
            rw [he, zero_im] at h; norm_num at h
          dsimp only [ν, νD, D, L, stripFrequency]
          rw [← tipLambda_differencePeriod]; field_simp [hd, tipLambda_ne]
        dsimp only [A_q, U₀]; linear_combination q * hfreq
      have hη_norm : ‖s.η (s.flatW d q)‖ ≤ M_exp * Real.exp ((beta upperFixedPoint - 1) * q.re) := by
        rw [hη_eq, norm_mul, norm_exp, norm_exp, ← Real.exp_add]
        dsimp only [M_exp]
        rw [← Real.exp_add]
        have hb1 : (νD * q).re ≤ (beta upperFixedPoint - 1) * q.re + |νD.im| * 4 := by
          rw [mul_re, stripFrequency_tipDifferencePeriod_re]
          have ha : -(νD.im * q.im) ≤ |νD.im| * 4 :=
            (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hqi (abs_nonneg _))
          linarith
        have hb2 : (ν * (s.g (s.X (s.flatW d q)) + A_q + ts.c_tip)).re ≤
            ‖ν‖ * (‖s.g L‖ + 1 + (1 / 8 : ℝ) + ‖log U₀‖ + ‖ts.c_tip‖) := by
          apply (re_le_norm _).trans
          rw [norm_mul]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have hA_b : ‖A_q‖ ≤ (1 / 8 : ℝ) + ‖log U₀‖ :=
            (norm_add_le _ _).trans (add_le_add_right hψq.2.2.2.2.2.2.le _)
          have hg_b : ‖s.g (s.X (s.flatW d q))‖ ≤ ‖s.g L‖ + 1 := by rw [hX_eq]; exact hgLq.1
          calc
            ‖s.g (s.X (s.flatW d q)) + A_q + ts.c_tip‖
                ≤ ‖s.g (s.X (s.flatW d q))‖ + ‖A_q‖ + ‖ts.c_tip‖ :=
                  (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
            _ ≤ _ := by linarith
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        ‖s.Λ (s.flatW d q)‖ ≤ (‖deriv s.κ 0‖ + 1) * ‖s.η (s.flatW d q)‖ := hκq.1
        _ ≤ (‖deriv s.κ 0‖ + 1) * (M_exp * Real.exp ((beta upperFixedPoint - 1) * q.re)) :=
          mul_le_mul_of_nonneg_left hη_norm (by positivity)
        _ = C_Λ * Real.exp ((beta upperFixedPoint - 1) * q.re) := by dsimp only [C_Λ]; ring
    have hfac_sub : ‖d.flatInput q‖ * kψ ≤ ‖s.X (s.flatW d q) - L‖ := by
      have hfac : d.flatInput q * dslope d.ψ 0 (d.flatInput q) = s.X (s.flatW d q) - L := by
        rw [hX_eq, TipForm.flat]
        simpa only [sub_zero, smul_eq_mul, d.base] using sub_smul_dslope d.ψ 0 (d.flatInput q)
      rw [← hfac, norm_mul]
      exact mul_le_mul_of_nonneg_left hψq.2.2.2.1 (norm_nonneg _)
    have hJ_bound : ‖(deriv tetration (s.weldTau (s.flatW d q)))⁻¹‖ ≤
        C_J * Real.exp (-tipLambda.re * q.re) := by
      rw [s.inv_deriv_tetration_weldTau hw_mem, s.J_eq (s.sub hw_mem)]
      rw [norm_div, norm_mul, norm_mul, norm_div, norm_one]
      have h1' : 1 / ‖s.X (s.flatW d q) - L‖ ≤
          (2 / (‖d.g 0‖ * kψ)) * Real.exp (|tipLambda.im| * 4) * Real.exp (-tipLambda.re * q.re) := by
        have hlo : 0 < ‖d.g 0‖ * kψ * Real.exp (tipLambda.re * q.re - |tipLambda.im| * 4) := by
          have : 0 < ‖d.g 0‖ := norm_pos_iff.mpr d.unit; positivity
        have hle : ‖d.g 0‖ * kψ * Real.exp (tipLambda.re * q.re - |tipLambda.im| * 4) ≤
            ‖s.X (s.flatW d q) - L‖ := by
          calc
            _ = (‖d.g 0‖ * Real.exp (tipLambda.re * q.re - |tipLambda.im| * 4)) * kψ := by ring
            _ ≤ ‖d.flatInput q‖ * kψ := mul_le_mul_of_nonneg_right hfi_norm_lo hkψ.le
            _ ≤ _ := hfac_sub
        calc
          1 / ‖s.X (s.flatW d q) - L‖
              ≤ 1 / (‖d.g 0‖ * kψ * Real.exp (tipLambda.re * q.re - |tipLambda.im| * 4)) :=
                one_div_le_one_div_of_le hlo hle
          _ ≤ 2 / (‖d.g 0‖ * kψ * Real.exp (tipLambda.re * q.re - |tipLambda.im| * 4)) :=
                div_le_div_of_nonneg_right (by norm_num) hlo.le
          _ = (2 / (‖d.g 0‖ * kψ)) * Real.exp (|tipLambda.im| * 4) * Real.exp (-tipLambda.re * q.re) := by
                rw [Real.exp_sub, div_mul_eq_div_div, div_div_eq_mul_div,
                  show -tipLambda.re * q.re = -(tipLambda.re * q.re) by ring, Real.exp_neg]; ring
      have h2' : ‖(s.X (s.flatW d q) - L) * deriv s.g (s.X (s.flatW d q)) + 1‖ ≤ 9 / 8 := by
        rw [hX_eq]; exact (norm_add_le _ _).trans (by rw [norm_one]; linarith [hgLq.2.1])
      have h3' : ‖s.η (s.flatW d q) * deriv s.κ (s.η (s.flatW d q)) / s.κ (s.η (s.flatW d q))‖ ≤ 9 / 8 := by
        have htri := norm_le_norm_sub_add
          (s.η (s.flatW d q) * deriv s.κ (s.η (s.flatW d q)) / s.κ (s.η (s.flatW d q))) 1
        rw [norm_one] at htri
        linarith [hκq.2]
      have hLpos : 0 < ‖L‖ := zero_lt_one.trans hL.one_lt
      calc
        1 / ‖s.X (s.flatW d q) - L‖ *
            ‖(s.X (s.flatW d q) - L) * deriv s.g (s.X (s.flatW d q)) + 1‖ *
            ‖s.η (s.flatW d q) * deriv s.κ (s.η (s.flatW d q)) / s.κ (s.η (s.flatW d q))‖ / ‖L‖
            ≤ ((2 / (‖d.g 0‖ * kψ)) * Real.exp (|tipLambda.im| * 4) * Real.exp (-tipLambda.re * q.re)) *
                (9 / 8) * (9 / 8) / ‖L‖ := by
              apply div_le_div_of_nonneg_right _ hLpos.le
              exact mul_le_mul (mul_le_mul h1' h2' (norm_nonneg _) (by positivity)) h3'
                (norm_nonneg _) (by positivity)
        _ = C_J * Real.exp (-tipLambda.re * q.re) := by dsimp only [C_J]; ring
    have hv_bound : ‖deriv (fun z => s.weldTau (s.flatW d z)) q‖ ≤ C_v := by
      rw [TipStrip.deriv_flatW s ts h1 h2 h3, norm_mul, norm_mul, norm_mul]
      have h2' : ‖deriv d.ψ (d.flatInput q)‖ * (‖tipLambda‖ * ‖d.flatInput q‖) ≤
          Cψ * ‖tipLambda‖ * ‖d.g 0‖ * Real.exp (tipLambda.re * q.re + |tipLambda.im| * 4) := by
        calc
          _ ≤ Cψ * (‖tipLambda‖ * (‖d.g 0‖ * Real.exp (tipLambda.re * q.re + |tipLambda.im| * 4))) :=
                mul_le_mul hψq.2.2.1 (mul_le_mul_of_nonneg_left hfi_norm_hi (norm_nonneg _))
                  (by positivity) (by dsimp [Cψ]; positivity)
          _ = _ := by ring
      calc
        _ ≤ (C_J * Real.exp (-tipLambda.re * q.re)) *
              (Cψ * ‖tipLambda‖ * ‖d.g 0‖ * Real.exp (tipLambda.re * q.re + |tipLambda.im| * 4)) :=
            mul_le_mul hJ_bound h2' (by positivity) (by positivity)
        _ = C_v := by
            rw [Real.exp_add]
            have hcancel : Real.exp (-tipLambda.re * q.re) * Real.exp (tipLambda.re * q.re) = 1 := by
              rw [← Real.exp_add]; simp
            calc
              _ = C_J * Cψ * ‖tipLambda‖ * ‖d.g 0‖ * Real.exp (|tipLambda.im| * 4) *
                    (Real.exp (-tipLambda.re * q.re) * Real.exp (tipLambda.re * q.re)) := by ring
              _ = C_v := by rw [hcancel, mul_one]
    exact ⟨hw_mem, hw_ana, hX_eq, hX_norm, hΛ_bound, hJ_bound, hv_bound⟩
  · intro t ht n hn
    let q : ℂ := -(t : ℂ) + (1 / 2 : ℂ) * I
    have h1 : q.re < -ts.T₁ + 3 / 2 := by simp [q]; linarith
    have h2 : (1 / 5 : ℝ) < q.im := by simp [q]; norm_num
    have h3 : q.im < 2.8 := by simp [q]; norm_num
    have hb_norm := ts.back_small q h1 h2 h3
    have htw := ts.tw q h1 h2 h3
    have hw_mem := ts.mem_interior q h1 h2 h3
    let v := q + d.back (exp q)
    have hre_abs : |(d.back (exp q)).re| < 1 / 10 := (abs_re_le_norm _).trans_lt hb_norm
    have him_abs : |(d.back (exp q)).im| < 1 / 10 := (abs_im_le_norm _).trans_lt hb_norm
    have hv_re1 : -t - 1 / 10 < v.re := by
      dsimp only [v, q]; rw [add_re, add_re]; simp; linarith [(abs_lt.mp hre_abs).1]
    have hv_im1 : (1 / 10 : ℝ) < v.im := by
      dsimp only [v, q]; rw [add_im, add_im]; simp; linarith [(abs_lt.mp him_abs).1]
    have hv_im2 : v.im < 3 / 5 := by
      dsimp only [v, q]; rw [add_im, add_im]; simp; linarith [(abs_lt.mp him_abs).2]
    have hsin_lo : Real.sin (1 / 10 : ℝ) ≤ Real.sin v.im :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        hv_im1.le
    have hexp_im : Real.exp (-t) * Real.exp (-1 / 10) * Real.sin (1 / 10 : ℝ) ≤ (exp v).im := by
      rw [exp_im]
      have ha : Real.exp (-t) * Real.exp (-1 / 10) ≤ Real.exp v.re := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul ha hsin_lo hs110.le (Real.exp_pos _).le
    have hsmall : ‖s.flatRay d t‖ ≤ Real.exp (-c₀ * Real.exp (-t)) := by
      have hsf := htw.small_factor (le_trans (by positivity) hexp_im)
      change ‖weldingMobius s.δ (exp v)‖ ≤ _
      apply hsf.trans (Real.exp_le_exp.mpr _)
      have hcoef : 0 ≤ tipSep s.δ ^ 2 / (2 * Real.sin s.δ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hexp_im hcoef
      dsimp only [c₀]; linarith
    have hpow : ‖s.flatRay d t‖ ^ n ≤ Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hsmall n
      rw [← Real.exp_nat_mul] at hp
      convert hp using 2; ring
    have hedge : Real.exp (-t - 1 / 10) * tipSep s.δ ^ 2 ≤ ‖edgePoly s.δ (s.flatRay d t)‖ := by
      have hw := htw.sep_weight
      rw [norm_exp] at hw
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv_re1.le) (sq_nonneg _)).trans hw
    have hsqrt : Real.exp (-t / 2 - 1 / 20) * tipSep s.δ ≤ Real.sqrt ‖edgePoly s.δ (s.flatRay d t)‖ := by
      have hsq : (Real.exp (-t / 2 - 1 / 20) * tipSep s.δ) ^ 2 =
          Real.exp (-t - 1 / 10) * tipSep s.δ ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      rw [← Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le hsep.le), hsq]
      exact Real.sqrt_le_sqrt hedge
    have hres_pt := hres n hn (s.flatRay d t) (mem_ball_zero_iff.mpr hw_mem.2)
    have hsqrt_pos : 0 < Real.exp (-t / 2 - 1 / 20) * tipSep s.δ := mul_pos (Real.exp_pos _) hsep
    calc
      ‖residual (juliaEval n) (s.X (s.flatRay d t))‖
          ≤ C_res * ‖s.flatRay d t‖ ^ n / Real.sqrt ‖edgePoly s.δ (s.flatRay d t)‖ := hres_pt
      _ ≤ C_res * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) /
            (Real.exp (-t / 2 - 1 / 20) * tipSep s.δ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow hC_res.le) hsqrt_pos hsqrt
      _ = C_r * Real.exp (t / 2) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by
          have hexp_inv : (Real.exp (-t / 2 - 1 / 20))⁻¹ = Real.exp (t / 2) * Real.exp (1 / 20) := by
            rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          dsimp only [C_r]
          rw [div_mul_eq_div_div, div_eq_mul_inv (C_res * _), hexp_inv]; ring

end WeldSystem

/-! ## Section 5: Master Cauchy–Abel Bound & Harmonic Mode Decay -/

/-- Unconditional existence of a `WeldSystem` for the base-`e` upper fixed point. -/
private theorem exists_weldSystem : Nonempty WeldSystem := by
  obtain ⟨F, h⟩ := upperFixedPoint_spec.exists_stripMap
  obtain ⟨X, Y, hc⟩ := (h.welding_lift upperFixedPoint_spec).charts
  obtain ⟨r, hr⟩ := WeldingBranch.exists h hc
  obtain ⟨χ, g, hχ, hg⟩ := upperFixedPoint_spec.exists_angularLift
  obtain ⟨κ, ho, hb, hh, hd, h0, he⟩ := hχ.firstCylinder_transition hg
  exact ⟨⟨F, X, Y, r, χ, g, κ, h, hc, hr, hχ, hg, ho, hb, hh, hd, h0, he⟩⟩

/-- The finite Julia polynomial in the global Abel coordinate:
`juliaAbel n τ = p_n(T(τ)) / T'(τ)`. -/
def juliaAbel (n : ℕ) (τ : ℂ) : ℂ :=
  juliaEval n (tetration τ) / deriv tetration τ

theorem juliaEval_analyticAt (n : ℕ) (z : ℂ) : AnalyticAt ℂ (juliaEval n) z :=
  (juliaPoly n).differentiable.analyticAt (z := z)

theorem juliaEval_conj (n : ℕ) (z : ℂ) : juliaEval n (conj z) = conj (juliaEval n z) := by
  simp only [juliaEval]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1), map_sum]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨q, hq⟩ := juliaPoly_rational n k
  simp only [hq, map_mul, map_pow, map_ratCast]

theorem deriv_kneser_zero_eq_one : deriv kneser 0 = deriv kneser 1 := by
  have h0D : (0 : ℂ) ∈ disk upperFixedPoint := by
    change ‖(0 : ℂ)‖ < R; rw [norm_zero]; exact zero_lt_one.trans upperFixedPoint_spec.one_lt
  have h1D : (1 : ℂ) ∈ disk upperFixedPoint := by
    change ‖(1 : ℂ)‖ < R; rw [norm_one]; exact upperFixedPoint_spec.one_lt
  have htr : (fun z => kneser (exp z)) =ᶠ[𝓝 (0 : ℂ)] fun z => kneser z + 1 := by
    have hre0 : (0 : ℂ).re < upperFixedPoint.re := by
      simp only [zero_re]; linarith [upperFixedPoint_spec.precise_bounds.1]
    filter_upwards [(disk_open upperFixedPoint).mem_nhds h0D,
      (isOpen_lt continuous_re continuous_const).mem_nhds hre0] with z hz hzr
    exact kneser_chart.translate z ⟨hz, hzr⟩
  have h1 : HasDerivAt (fun z => kneser (exp z)) (deriv kneser 1) 0 := by
    have ha : HasDerivAt kneser (deriv kneser 1) (exp 0) := by
      rw [exp_zero]; exact (kneser_chart.holo 1 h1D).differentiableAt.hasDerivAt
    have he := hasDerivAt_exp (0 : ℂ)
    simpa only [exp_zero, mul_one] using ha.comp (0 : ℂ) he
  have h2 : HasDerivAt (fun z => kneser z + 1) (deriv kneser 0) 0 :=
    (kneser_chart.holo 0 h0D).differentiableAt.hasDerivAt.add_const 1
  exact ((h1.congr_of_eventuallyEq htr.symm).unique h2).symm

theorem kneser_real_im_zero {x : ℝ} (hx : x ∈ Ioo (-R) R) : (kneser (x : ℂ)).im = 0 := by
  have hxD : (x : ℂ) ∈ disk upperFixedPoint := by
    change ‖(x : ℂ)‖ < R; rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
  have hc := kneser_chart.conj_eq (x : ℂ) hxD
  rw [Complex.conj_ofReal] at hc
  exact Complex.conj_eq_iff_im.mp hc.symm

theorem kneser_real_deriv_im_zero {x : ℝ} (hx : x ∈ Ioo (-R) R) : (deriv kneser (x : ℂ)).im = 0 := by
  have hxD : (x : ℂ) ∈ disk upperFixedPoint := by
    change ‖(x : ℂ)‖ < R; rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
  have h1 := (kneser_chart.holo _ hxD).differentiableAt.hasDerivAt.conj_conj
  rw [conj_ofReal] at h1
  have he : kneser =ᶠ[𝓝 (x : ℂ)] conj ∘ kneser ∘ conj := by
    filter_upwards [(disk_open upperFixedPoint).eventually_mem hxD] with w hw
    simp [Function.comp_def, kneser_chart.conj_eq w hw]
  exact conj_eq_iff_im.mp (h1.congr_of_eventuallyEq he).deriv.symm

theorem juliaAbel_analytic_upperPlane (n : ℕ) {τ : ℂ} (hτ : τ ∈ upperPlane) :
    AnalyticAt ℂ (juliaAbel n) τ :=
  ((juliaEval_analyticAt n _).comp (tetration_analytic_upperPlane τ hτ)).div
    (tetration_analytic_upperPlane τ hτ).deriv (tetration_deriv_ne_upperPlane hτ)

theorem juliaAbel_analytic_lowerPlane (n : ℕ) {τ : ℂ} (hτ : τ.im < 0) :
    AnalyticAt ℂ (juliaAbel n) τ :=
  ((juliaEval_analyticAt n _).comp (tetration_analytic_lowerPlane τ hτ)).div
    (tetration_analytic_lowerPlane τ hτ).deriv (tetration_deriv_ne_lowerPlane hτ)

theorem juliaAbel_analyticAt_real (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-R) R) :
    AnalyticAt ℂ (juliaAbel n) (kneser (x : ℂ)) := by
  have hxD : (x : ℂ) ∈ disk upperFixedPoint := by
    change ‖(x : ℂ)‖ < R; rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
  have hT := (tetration_analyticAt_real hx).1
  have hdt : deriv tetration (kneser (x : ℂ)) ≠ 0 := by
    rw [tetration_deriv_kneser_real hx]
    exact inv_ne_zero (kneser_chart.conformal (x : ℂ) hxD)
  exact ((juliaEval_analyticAt n _).comp hT).div hT.deriv hdt

theorem juliaAbel_step_upperPlane (n : ℕ) {τ : ℂ} (hτ : τ ∈ upperPlane) :
    juliaAbel n (τ + 1) - juliaAbel n τ =
      residual (juliaEval n) (tetration τ) / deriv tetration τ := by
  unfold juliaAbel residual
  rw [tetration_step_upperPlane hτ, tetration_deriv_step_upperPlane hτ]
  have hdt := tetration_deriv_ne_upperPlane hτ
  have hex := exp_ne_zero (tetration τ)
  rw [exp_neg]
  field_simp [hdt, hex]

theorem juliaAbel_conj (n : ℕ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    juliaAbel n (conj τ) = conj (juliaAbel n τ) := by
  have hT_ana : AnalyticAt ℂ tetration τ := by
    rcases lt_or_gt_of_ne hτ with hlt | hgt
    · exact tetration_analytic_lowerPlane τ hlt
    · exact tetration_analytic_upperPlane τ hgt
  have hTc : deriv tetration (conj τ) = conj (deriv tetration τ) := by
    have hd := hT_ana.differentiableAt.hasDerivAt.conj_conj
    have heq : (fun w => conj (tetration (conj w))) =ᶠ[𝓝 (conj τ)] tetration := by
      have hne : (conj τ).im ≠ 0 := by simpa using hτ
      filter_upwards [(isOpen_ne.preimage continuous_im).mem_nhds hne] with w hw
      have hw' : w.im ≠ 0 := hw
      have hcw : (conj w).im ≠ 0 := by simpa using hw'
      rw [tetration_conj_of_im_ne hw', Complex.conj_conj]
    exact (hd.congr_of_eventuallyEq heq.symm).deriv
  unfold juliaAbel
  rw [tetration_conj_of_im_ne hτ, juliaEval_conj, hTc, map_div₀]

theorem juliaAbel_eq_real (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-R) R) :
    juliaAbel n (kneser (x : ℂ)) = juliaEval n (x : ℂ) * deriv kneser (x : ℂ) := by
  unfold juliaAbel
  rw [(tetration_analyticAt_real hx).2.1, tetration_deriv_kneser_real hx, div_inv_eq_mul]

theorem juliaAbel_neg_one (n : ℕ) : juliaAbel n (-1) = deriv kneser 1 := by
  have h0 : (0 : ℝ) ∈ Ioo (-R) R :=
    ⟨neg_lt_zero.mpr (zero_lt_one.trans upperFixedPoint_spec.one_lt),
      zero_lt_one.trans upperFixedPoint_spec.one_lt⟩
  have heq := juliaAbel_eq_real n h0
  rw [ofReal_zero, kneser_zero, juliaEval, (juliaPoly_system n).2.1, one_mul,
    deriv_kneser_zero_eq_one] at heq
  exact heq

theorem juliaAbel_zero {n : ℕ} (hn : 1 ≤ n) : juliaAbel n 0 = deriv kneser 1 := by
  have h1 : (1 : ℝ) ∈ Ioo (-R) R :=
    ⟨by linarith [upperFixedPoint_spec.one_lt], upperFixedPoint_spec.one_lt⟩
  have heq := juliaAbel_eq_real n h1
  rw [ofReal_one, kneser_chart.normal, juliaEval,
    normalized (by omega : 0 < n) (juliaPoly_system n), one_mul] at heq
  exact heq

/-- Any compact real interval inside `kneser '' (-R, R)` admits a horizontal open strip
where `tetration` is analytic, conformal, and maps into `ball 0 R`. -/
theorem exists_tetration_strip {a b : ℝ}
    (hcov : ∀ t ∈ Icc a b, ∃ x : ℝ, x ∈ Ioo (-R) R ∧ (kneser (x : ℂ)).re = t) :
    ∃ δ_s : ℝ, 0 < δ_s ∧
      ∀ τ : ℂ, τ.re ∈ Icc a b → |τ.im| ≤ δ_s →
        AnalyticAt ℂ tetration τ ∧ deriv tetration τ ≠ 0 ∧ tetration τ ∈ ball (0 : ℂ) R := by
  let U : Set ℂ := {τ : ℂ | AnalyticAt ℂ tetration τ ∧ deriv tetration τ ≠ 0 ∧ tetration τ ∈ ball (0 : ℂ) R}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro τ hτ
    have h1 : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ tetration w := hτ.1.eventually_analyticAt
    have h2 : ∀ᶠ w in 𝓝 τ, deriv tetration w ≠ 0 :=
      hτ.1.deriv.continuousAt.eventually_ne hτ.2.1
    have h3 : ∀ᶠ w in 𝓝 τ, tetration w ∈ ball (0 : ℂ) R :=
      hτ.1.continuousAt.eventually (isOpen_ball.mem_nhds hτ.2.2)
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3 using ⟨hw1, hw2, hw3⟩
  let K : Set ℂ := ((↑) : ℝ → ℂ) '' Icc a b
  have hK_comp : IsCompact K := isCompact_Icc.image continuous_ofReal
  have hKU : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hcov t ht
    have hkt : kneser (x : ℂ) = (t : ℂ) := Complex.ext hxe (kneser_real_im_zero hx)
    have hxD : (x : ℂ) ∈ disk upperFixedPoint := by
      change ‖(x : ℂ)‖ < R; rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
    have hT := tetration_analyticAt_real hx
    rw [hkt] at hT
    refine ⟨hT.1, ?_, ?_⟩
    · rw [← hkt, tetration_deriv_kneser_real hx]
      exact inv_ne_zero (kneser_chart.conformal (x : ℂ) hxD)
    · rw [hT.2.1]; exact mem_ball_zero_iff.mpr hxD
  obtain ⟨δ, hδ, hthick⟩ := hK_comp.exists_thickening_subset_open hU_open hKU
  refine ⟨δ / 2, half_pos hδ, fun τ hre him => hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨(τ.re : ℂ), ⟨τ.re, hre, rfl⟩, ?_⟩
  have hd : dist τ (τ.re : ℂ) = |τ.im| := by
    rw [Complex.dist_eq]
    have hsub : τ - (τ.re : ℂ) = (τ.im : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [hsub, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hd]; linarith

/-- Near any real point where `tetration` is analytic at `τ` and `τ + 1`, the step equation
`tetration (τ + 1) = exp (tetration τ)` holds on an open neighborhood (including the real axis). -/
theorem tetration_step_of_analytic {τ₀ : ℂ}
    (h1 : AnalyticAt ℂ tetration τ₀) (h2 : AnalyticAt ℂ tetration (τ₀ + 1)) :
    ∀ᶠ τ in 𝓝 τ₀, tetration (τ + 1) = exp (tetration τ) ∧
      deriv tetration (τ + 1) = exp (tetration τ) * deriv tetration τ := by
  have h1' : ∀ᶠ τ in 𝓝 τ₀, AnalyticAt ℂ tetration τ := h1.eventually_analyticAt
  have h2' : ∀ᶠ τ in 𝓝 τ₀, AnalyticAt ℂ tetration (τ + 1) :=
    (continuousAt_id.add continuousAt_const).eventually h2.eventually_analyticAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (h1'.and h2')
  have hF : AnalyticOnNhd ℂ (fun τ => tetration (τ + 1)) (ball τ₀ r) :=
    fun τ hτ => (hball hτ).2.comp_of_eq (analyticAt_id.add analyticAt_const) rfl
  have hG : AnalyticOnNhd ℂ (fun τ => exp (tetration τ)) (ball τ₀ r) :=
    fun τ hτ => analyticAt_cexp.comp_of_eq (hball hτ).1 rfl
  let τ₁ : ℂ := τ₀ + ((r / 2 : ℝ) : ℂ) * I
  have hτ₁_ball : τ₁ ∈ ball τ₀ r := by
    rw [mem_ball, Complex.dist_eq]
    simp only [τ₁, add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  -- Pick a point in `ball τ₀ r ∩ upperPlane`
  let y_pick : ℝ := max (τ₀.im + r / 2) 0
  have heq_on : EqOn (fun τ => tetration (τ + 1)) (fun τ => exp (tetration τ)) (ball τ₀ r) := by
    -- We only need `τ₀.im ≥ 0` or `τ₀.im = 0` or general `τ₀`: let's handle all `τ₀` by checking `τ₀.im`
    by_cases him : 0 ≤ τ₀.im
    · have hτ₁_up : τ₁ ∈ upperPlane := by
        change 0 < τ₁.im; simp only [τ₁, add_im, mul_I_im, ofReal_re]; linarith
      have hev : (fun τ => tetration (τ + 1)) =ᶠ[𝓝 τ₁] fun τ => exp (tetration τ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hτ₁_up] with τ hτ
        exact tetration_step_upperPlane hτ
      exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_ball τ₀ r).isPreconnected hτ₁_ball hev
    · push_neg at him
      have hev : (fun τ => tetration (τ + 1)) =ᶠ[𝓝 τ₀] fun τ => exp (tetration τ) := by
        filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds him] with τ hτ
        exact tetration_step_lowerPlane hτ
      exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_ball τ₀ r).isPreconnected
        (mem_ball_self hr) hev
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with τ hτ
  have hev : (fun w => tetration (w + 1)) =ᶠ[𝓝 τ] fun w => exp (tetration w) := by
    filter_upwards [isOpen_ball.mem_nhds hτ] with w hw using heq_on hw
  refine ⟨heq_on hτ, ?_⟩
  have hd1 : HasDerivAt (fun w => tetration (w + 1)) (deriv tetration (τ + 1)) τ := by
    simpa only [mul_one] using
      (hball hτ).2.differentiableAt.hasDerivAt.comp τ ((hasDerivAt_id' τ).add_const 1)
  have hd2 : HasDerivAt (fun w => exp (tetration w)) (exp (tetration τ) * deriv tetration τ) τ :=
    (hball hτ).1.differentiableAt.hasDerivAt.cexp
  exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2

namespace WeldSystem
variable (s : WeldSystem)

/-- Exponential decay of the residual on any sub-disk `‖w‖ ≤ r < 1`. -/
theorem residual_bound_of_norm_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ w : ℂ, ‖w‖ ≤ r →
      ‖residual (juliaEval n) (s.X w)‖ ≤ C * r ^ n := by
  obtain ⟨C_res, hC_res, hres⟩ := residual_uniform_edge_bound s
  refine ⟨C_res / (1 - r), div_pos hC_res (by linarith), fun n hn w hw => ?_⟩
  have hw1 : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw.trans_lt hr1)
  have h1 : 1 - r ≤ ‖w - weldingUnit s.δ‖ := by
    have htri := norm_sub_norm_le (weldingUnit s.δ) w
    rw [weldingUnit_norm, norm_sub_rev] at htri
    linarith
  have h2 : 1 - r ≤ ‖w - conj (weldingUnit s.δ)‖ := by
    have htri := norm_sub_norm_le (conj (weldingUnit s.δ)) w
    rw [norm_conj, weldingUnit_norm, norm_sub_rev] at htri
    linarith
  have hedge : (1 - r) ^ 2 ≤ ‖edgePoly s.δ w‖ := by
    rw [edgePoly, norm_mul, sq]
    exact mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
  have hsqrt : 1 - r ≤ Real.sqrt ‖edgePoly s.δ w‖ := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - r)]
    exact Real.sqrt_le_sqrt hedge
  have hpow : ‖w‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hw n
  calc
    ‖residual (juliaEval n) (s.X w)‖
        ≤ C_res * ‖w‖ ^ n / Real.sqrt ‖edgePoly s.δ w‖ := hres n hn w hw1
    _ ≤ C_res * r ^ n / (1 - r) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow hC_res.le) (by linarith) hsqrt
    _ = (C_res / (1 - r)) * r ^ n := by ring

/-- Local biholomorphic inverse `g` of `kneser ∘ s.X` near `τ = -1` (`w = 0`),
preserving the upper half-plane and lifting `tetration` to `s.X ∘ g`. -/
theorem exists_local_abel_inverse :
    ∃ ρ₀ r_b : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 / 8 ∧ 0 < r_b ∧ r_b < 1 ∧
      ∃ g : ℂ → ℂ, ∀ τ ∈ ball (-1 : ℂ) ρ₀,
        g τ ∈ ball (0 : ℂ) r_b ∧
        kneser (s.X (g τ)) = τ ∧
        tetration τ = s.X (g τ) ∧
        (0 < τ.im → g τ ∈ weldInterior ∧ s.weldTau (g τ) = τ) := by
  let r_real := s.exists_real_ball.choose
  have hr_pos : 0 < r_real := s.exists_real_ball.choose_spec.1
  have hr_lt1 : r_real < 1 := s.exists_real_ball.choose_spec.2.1
  have hXD : ∀ w ∈ ball (0 : ℂ) r_real, s.X w ∈ disk upperFixedPoint :=
    s.exists_real_ball.choose_spec.2.2.1
  have h0D : (0 : ℂ) ∈ disk upperFixedPoint := by
    change ‖(0 : ℂ)‖ < R; rw [norm_zero]; exact zero_lt_one.trans upperFixedPoint_spec.one_lt
  have hX0 : s.X 0 = 0 := s.charts.zero
  have hXreg0 := s.Xreg (s.charts.real_regular (w := (0 : ℂ)) (by simp [weldClosed]) (by simp))
  let f : ℂ → ℂ := fun w => kneser (s.X w)
  have hf_ana : AnalyticAt ℂ f 0 :=
    (kneser_chart.holo (s.X 0) (hX0.symm ▸ h0D)).comp hXreg0.1
  have hf_deriv : deriv f 0 ≠ 0 := by
    have hcomp : HasDerivAt f (deriv kneser (s.X 0) * deriv s.X 0) 0 :=
      (kneser_chart.holo (s.X 0) (hX0.symm ▸ h0D)).differentiableAt.hasDerivAt.comp
        (0 : ℂ) hXreg0.1.differentiableAt.hasDerivAt
    rw [hcomp.deriv]
    exact mul_ne_zero (kneser_chart.conformal _ (hX0.symm ▸ h0D)) hXreg0.2
  have hf_strict : HasStrictDerivAt f (deriv f 0) 0 :=
    ((hf_ana.contDiffAt (n := 2)).hasStrictDerivAt (by norm_num)).congr_deriv
      hf_ana.differentiableAt.hasDerivAt.deriv.symm
  let e := (hf_strict.hasStrictFDerivAt_equiv hf_deriv).toOpenPartialHomeomorph f
  have h0_src : (0 : ℂ) ∈ e.source :=
    (hf_strict.hasStrictFDerivAt_equiv hf_deriv).mem_toOpenPartialHomeomorph_source
  have hf0 : f 0 = -1 := by simp [f, hX0, kneser_zero]
  have hm1_tgt : (-1 : ℂ) ∈ e.target := by
    rw [← hf0]; exact e.map_source h0_src
  have hsymm_m1 : e.symm (-1) = 0 := by
    rw [← hf0]; exact e.left_inv h0_src
  have hsymm_cont : ContinuousAt e.symm (-1) :=
    (e.continuousOn_symm (-1) hm1_tgt).continuousAt (e.open_target.mem_nhds hm1_tgt)
  have hnear : ∀ᶠ τ in 𝓝 (-1 : ℂ), τ ∈ e.target ∧ e.symm τ ∈ ball (0 : ℂ) (r_real / 2) :=
    Filter.Eventually.and (e.open_target.mem_nhds hm1_tgt)
      (hsymm_cont.eventually (by rw [hsymm_m1]; exact ball_mem_nhds 0 (half_pos hr_pos)))
  obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.mem_nhds_iff.mp hnear
  let ρ₀ := min ρ (1 / 16 : ℝ)
  have hρ₀_pos : 0 < ρ₀ := lt_min hρ (by norm_num)
  refine ⟨ρ₀, r_real / 2, hρ₀_pos, (min_le_right _ _).trans_lt (by norm_num),
    half_pos hr_pos, by linarith, e.symm, fun τ hτ => ?_⟩
  have hτ' : τ ∈ ball (-1 : ℂ) ρ := ball_subset_ball (min_le_left _ _) hτ
  have ⟨hτ_tgt, hw_half⟩ := hball_ρ hτ'
  have hw_real : e.symm τ ∈ ball (0 : ℂ) r_real :=
    ball_subset_ball (half_lt_self hr_pos).le hw_half
  have hfw : kneser (s.X (e.symm τ)) = τ := e.right_inv hτ_tgt
  let w := e.symm τ
  have hw1 : ‖w‖ < 1 := (mem_ball_zero_iff.mp hw_real).trans hr_lt1
  have hX_disk : s.X w ∈ disk upperFixedPoint := hXD w hw_real
  -- Compare signs of w.im and τ.im
  have him_zero (hw0 : w.im = 0) : τ.im = 0 ∧ tetration τ = s.X w := by
    have hcw : conj w = w := Complex.conj_eq_iff_im.mpr hw0
    have hX_conj : conj (s.X w) = s.X w := by
      rw [← s.charts.xs w hw1.le, hcw]
    have hX_im : (s.X w).im = 0 := Complex.conj_eq_iff_im.mp hX_conj
    have hX_re : s.X w = ((s.X w).re : ℂ) := Complex.ext rfl (by simp [hX_im])
    have hx_Ioo : (s.X w).re ∈ Ioo (-R) R := by
      have hnorm : ‖s.X w‖ < R := hX_disk
      rw [hX_re, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hnorm
      exact hnorm
    refine ⟨?_, ?_⟩
    · rw [← hfw, hX_re]; exact kneser_real_im_zero hx_Ioo
    · rw [← hfw, hX_re, (tetration_analyticAt_real hx_Ioo).2.1]
  have him_pos (hwp : 0 < w.im) :
      w ∈ weldInterior ∧ s.weldTau w = τ ∧ 0 < τ.im ∧ tetration τ = s.X w := by
    have hwi : w ∈ weldInterior := ⟨hwp, hw1⟩
    have hwt : s.weldTau w = τ := (s.weldTau_eq_kneser_on_real_ball ⟨hw_real, hwi⟩).trans hfw
    refine ⟨hwi, hwt, hwt ▸ s.weldTau_im_pos hwi, hwt ▸ s.tetration_weldTau hwi⟩
  have him_neg (hwn : w.im < 0) : τ.im < 0 ∧ tetration τ = s.X w := by
    have hcw_ball : conj w ∈ ball (0 : ℂ) r_real := by
      rwa [mem_ball_zero_iff, norm_conj, ← mem_ball_zero_iff]
    have hcw_wi : conj w ∈ weldInterior := ⟨by simp [hwn], by simpa using hw1⟩
    have hcw_tau : s.weldTau (conj w) = kneser (s.X (conj w)) :=
      s.weldTau_eq_kneser_on_real_ball ⟨hcw_ball, hcw_wi⟩
    have hcw_pos : 0 < (kneser (s.X (conj w))).im := hcw_tau ▸ s.weldTau_im_pos hcw_wi
    have hτ_conj : τ = conj (kneser (s.X (conj w))) := by
      rw [← hfw, ← kneser_chart.conj_eq _ (hXD _ hcw_ball), ← s.charts.xs (conj w) (by simpa using hw1.le),
        Complex.conj_conj]
    refine ⟨by rw [hτ_conj, conj_im]; linarith, ?_⟩
    rw [hτ_conj, tetration_conj_of_im_ne hcw_pos.ne', ← hcw_tau, s.tetration_weldTau hcw_wi,
      ← s.charts.xs (conj w) (by simpa using hw1.le), Complex.conj_conj]
  refine ⟨hw_half, hfw, ?_, fun hτp => ?_⟩
  · rcases lt_trichotomy w.im 0 with hlt | heq | hgt
    · exact (him_neg hlt).2
    · exact (him_zero heq).2
    · exact (him_pos hgt).2.2.2
  · rcases lt_trichotomy w.im 0 with hlt | heq | hgt
    · linarith [(him_neg hlt).1]
    · linarith [(him_zero heq).1]
    · exact ⟨(him_pos hgt).1, (him_pos hgt).2.1⟩

/-- Helper: the top cap integral `F (weldTau (flatRay M) + 1) - F (weldTau (flatRay M))`
vanishes exponentially as `M → ∞`. -/
private theorem upper_cauchy_abel_cap_tendsto {d : TipForm (stripLift upperFixedPoint s.F)}
    {T_tip T_hi δ₀ C_Λ C_J C_v R_x C_W : ℝ} {k n : ℕ} {W F : ℂ → ℂ}
    (hT_hi_ge : T_tip ≤ T_hi) (hδ₀_lt1 : δ₀ < 1)
    (hC_Λ : 0 < C_Λ) (hC_J : 0 < C_J) (hC_W : 0 < C_W) (hk : 1 ≤ k)
    (hstrip : ∀ q : ℂ, q.re ≤ -T_tip + 1 → (1 / 4 : ℝ) ≤ q.im → q.im ≤ 2.7 →
      s.flatW d q ∈ weldInterior ∧ AnalyticAt ℂ (s.flatW d) q ∧
      s.X (s.flatW d q) = d.flat q ∧ ‖s.X (s.flatW d q)‖ ≤ R_x ∧
      ‖s.Λ (s.flatW d q)‖ ≤ C_Λ * Real.exp ((beta upperFixedPoint - 1) * q.re) ∧
      ‖(deriv tetration (s.weldTau (s.flatW d q)))⁻¹‖ ≤ C_J * Real.exp (-tipLambda.re * q.re) ∧
      ‖deriv (fun z => s.weldTau (s.flatW d z)) q‖ ≤ C_v)
    (hper : ∀ t : ℝ, T_tip ≤ t →
      s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I + tipDifferencePeriod)) =
        s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I)) + 1)
    (hray_im_large : ∀ q : ℂ, q.re ≤ -T_hi + 1 → (1 / 4 : ℝ) ≤ q.im → q.im ≤ 2.7 →
      1 < (s.weldTau (s.flatW d q)).im)
    (hW_bound : ∀ τ : ℂ, δ₀ < τ.im → ‖W τ‖ ≤ C_W * ‖exp (fullTurn * τ)‖ ^ k)
    (hF_deriv : ∀ τ : ℂ, δ₀ < τ.im → HasDerivAt F (juliaAbel n τ * W τ) τ) :
    Tendsto (fun M : ℝ =>
      ‖F (s.weldTau (s.flatRay d M) + 1) - F (s.weldTau (s.flatRay d M))‖) atTop (𝓝 0) := by
  have hβ1 : 0 < beta upperFixedPoint - 1 := by linarith [beta_upperFixedPoint_gt]
  obtain ⟨M_pn, hM_pn⟩ := (isCompact_closedBall (0 : ℂ) R_x).bddAbove_image
    ((juliaPoly n).continuous.norm.continuousOn)
  let B_pn := max M_pn 1
  have hB_pn : 0 < B_pn := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let α_cap : ℝ := (k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re
  have hα_pos : 0 < α_cap := by
    have := harmonicRate_pos hk; dsimp only [harmonicRate, α_cap] at *; linarith
  let C_cap : ℝ := B_pn * C_J * C_W *
    (C_Λ * Real.exp ((beta upperFixedPoint - 1) * tipDifferencePeriod.re)) ^ k *
    (C_v * ‖tipDifferencePeriod‖)
  have hcap_le (M : ℝ) (hM : T_hi + 2 ≤ M) :
      ‖F (s.weldTau (s.flatRay d M) + 1) - F (s.weldTau (s.flatRay d M))‖ ≤
        C_cap * Real.exp (-α_cap * M) := by
    let qM : ℝ → ℂ := fun u => -(M : ℂ) + (1 / 2 : ℂ) * I + (u : ℂ) * tipDifferencePeriod
    have hqM_in (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        (qM u).re ≤ -T_hi + 1 ∧ (1 / 4 : ℝ) ≤ (qM u).im ∧ (qM u).im ≤ 2.7 := by
      have hre : (qM u).re = -M + u * tipDifferencePeriod.re := by simp [qM]
      have him : (qM u).im = 1 / 2 + u * tipDifferencePeriod.im := by simp [qM]
      have hDr := tipDifferencePeriod_bounds.1
      have hDi := tipDifferencePeriod_bounds.2
      refine ⟨?_, ?_, ?_⟩
      · rw [hre]
        have : u * tipDifferencePeriod.re ≤ 1 * tipDifferencePeriod.re :=
          mul_le_mul_of_nonneg_right hu.2 (by linarith)
        linarith
      · rw [him]; nlinarith [hu.1, hDi.1]
      · rw [him]
        have : u * tipDifferencePeriod.im ≤ 1 * tipDifferencePeriod.im :=
          mul_le_mul_of_nonneg_right hu.2 (by linarith)
        linarith
    let ψM : ℝ → ℂ := fun u => F (s.weldTau (s.flatW d (qM u)))
    have hψM_deriv (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        HasDerivAt ψM
          ((juliaAbel n (s.weldTau (s.flatW d (qM u))) * W (s.weldTau (s.flatW d (qM u)))) *
            (deriv (fun z => s.weldTau (s.flatW d z)) (qM u) * tipDifferencePeriod)) u := by
      have hqi := hqM_in u hu
      have hq := hstrip (qM u) (by linarith) hqi.2.1 hqi.2.2
      have him_gt : δ₀ < (s.weldTau (s.flatW d (qM u))).im :=
        hδ₀_lt1.trans (hray_im_large (qM u) hqi.1 hqi.2.1 hqi.2.2)
      have hline : HasDerivAt qM tipDifferencePeriod u := by
        have hcr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
        simpa only [one_mul] using (hcr.mul_const tipDifferencePeriod).const_add (-(M : ℂ) + (1 / 2 : ℂ) * I)
      have hτd := ((s.weldTau_analytic _ hq.1).comp hq.2.1).differentiableAt.hasDerivAt.comp u hline
      exact (hF_deriv _ him_gt).comp u hτd
    have hinc := norm_increment_le zero_le_one
      (fun u hu => (hψM_deriv u hu).continuousAt.continuousWithinAt)
      (integrableOn_const (C := C_cap * Real.exp (-α_cap * M)) measure_Ioo_lt_top.ne)
      (fun u hu => by
        have hu' := Ioo_subset_Icc_self hu
        have hqi := hqM_in u hu'
        have hq := hstrip (qM u) (by linarith) hqi.2.1 hqi.2.2
        have him_gt : δ₀ < (s.weldTau (s.flatW d (qM u))).im :=
          hδ₀_lt1.trans (hray_im_large (qM u) hqi.1 hqi.2.1 hqi.2.2)
        refine ⟨(hψM_deriv u hu').differentiableAt, ?_⟩
        rw [(hψM_deriv u hu').deriv, norm_mul, norm_mul, juliaAbel, s.tetration_weldTau hq.1,
          norm_div, div_eq_mul_inv, norm_mul]
        have h1 : ‖juliaEval n (s.X (s.flatW d (qM u)))‖ ≤ B_pn :=
          (hM_pn ⟨s.X (s.flatW d (qM u)), mem_closedBall_zero_iff.mpr hq.2.2.2.1, rfl⟩).trans
            (le_max_left _ _)
        have h2 : ‖deriv tetration (s.weldTau (s.flatW d (qM u)))‖⁻¹ ≤
            C_J * Real.exp (tipLambda.re * M) := by
          rw [← norm_inv]
          refine hq.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_J.le)
          have hre : (qM u).re = -M + u * tipDifferencePeriod.re := by simp [qM]
          rw [hre]
          have htl : 0 < tipLambda.re := tipLambda_re_pos
          have hDr : 0 < tipDifferencePeriod.re := by linarith [tipDifferencePeriod_bounds.1.1]
          have hnn : 0 ≤ tipLambda.re * (u * tipDifferencePeriod.re) :=
            mul_nonneg htl.le (mul_nonneg hu'.1 hDr.le)
          linarith
        have h3 : ‖W (s.weldTau (s.flatW d (qM u)))‖ ≤
            C_W * (C_Λ * Real.exp ((beta upperFixedPoint - 1) * tipDifferencePeriod.re)) ^ k *
              Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * M) := by
          have hWb := hW_bound _ him_gt
          rw [s.exp_fullTurn_weldTau hq.1] at hWb
          have hre_le : (qM u).re ≤ -M + tipDifferencePeriod.re := by
            have hre : (qM u).re = -M + u * tipDifferencePeriod.re := by simp [qM]
            rw [hre]
            have : u * tipDifferencePeriod.re ≤ 1 * tipDifferencePeriod.re :=
              mul_le_mul_of_nonneg_right hu'.2 (by linarith [tipDifferencePeriod_bounds.1.1])
            linarith
          have hΛ : ‖s.Λ (s.flatW d (qM u))‖ ≤
              (C_Λ * Real.exp ((beta upperFixedPoint - 1) * tipDifferencePeriod.re)) *
                Real.exp (-(beta upperFixedPoint - 1) * M) := by
            refine hq.2.2.2.2.1.trans ?_
            rw [mul_assoc, ← Real.exp_add]
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC_Λ.le
            nlinarith [hβ1]
          have hΛp := pow_le_pow_left₀ (norm_nonneg _) hΛ k
          rw [mul_pow, ← Real.exp_nat_mul] at hΛp
          calc
            ‖W (s.weldTau (s.flatW d (qM u)))‖ ≤ C_W * ‖s.Λ (s.flatW d (qM u))‖ ^ k := hWb
            _ ≤ C_W * ((C_Λ * Real.exp ((beta upperFixedPoint - 1) * tipDifferencePeriod.re)) ^ k *
                  Real.exp ((k : ℝ) * (-(beta upperFixedPoint - 1) * M))) :=
                mul_le_mul_of_nonneg_left hΛp hC_W.le
            _ = C_W * (C_Λ * Real.exp ((beta upperFixedPoint - 1) * tipDifferencePeriod.re)) ^ k *
                  Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * M) := by
                rw [mul_assoc, show (k : ℝ) * (-(beta upperFixedPoint - 1) * M) =
                  -(k : ℝ) * (beta upperFixedPoint - 1) * M by ring]
        have h4 : ‖deriv (fun z => s.weldTau (s.flatW d z)) (qM u)‖ * ‖tipDifferencePeriod‖ ≤
            C_v * ‖tipDifferencePeriod‖ :=
          mul_le_mul_of_nonneg_right hq.2.2.2.2.2.2 (norm_nonneg _)
        calc
          ‖juliaEval n (s.X (s.flatW d (qM u)))‖ *
              ‖deriv tetration (s.weldTau (s.flatW d (qM u)))‖⁻¹ *
              ‖W (s.weldTau (s.flatW d (qM u)))‖ *
              (‖deriv (fun z => s.weldTau (s.flatW d z)) (qM u)‖ * ‖tipDifferencePeriod‖)
              ≤ B_pn * (C_J * Real.exp (tipLambda.re * M)) *
                  (C_W * (C_Λ * Real.exp ((beta upperFixedPoint - 1) * tipDifferencePeriod.re)) ^ k *
                    Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * M)) *
                  (C_v * ‖tipDifferencePeriod‖) := by
            exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
              h3 (norm_nonneg _) (by positivity)) h4 (by positivity) (by positivity)
          _ = C_cap * Real.exp (-α_cap * M) := by
            dsimp only [C_cap, α_cap]
            have he : Real.exp (tipLambda.re * M) * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * M) =
                Real.exp (-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * M) := by
              rw [← Real.exp_add]; congr 1; ring
            calc
              _ = B_pn * C_J * C_W *
                    (C_Λ * Real.exp ((beta upperFixedPoint - 1) * tipDifferencePeriod.re)) ^ k *
                    (C_v * ‖tipDifferencePeriod‖) *
                    (Real.exp (tipLambda.re * M) * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * M)) := by ring
              _ = _ := by rw [he])
    have hψ1 : ψM 1 = F (s.weldTau (s.flatRay d M) + 1) := by
      simp only [ψM, qM, ofReal_one, one_mul]
      rw [hper M (by linarith)]; rfl
    have hψ0 : ψM 0 = F (s.weldTau (s.flatRay d M)) := by
      simp only [ψM, qM, ofReal_zero, zero_mul, add_zero]; rfl
    rw [hψ1, hψ0] at hinc
    simpa only [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one,
      sub_zero, one_smul, smul_eq_mul, one_mul] using hinc
  have htend : Tendsto (fun M : ℝ => C_cap * Real.exp (-α_cap * M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => -α_cap * M) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos) tendsto_id
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul C_cap
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop (T_hi + 2)).mono hcap_le) htend

/-- Master upper-half-plane Cauchy–Abel integral bound:
for any starting point `w_star ∈ weldInterior`, there exists a strip threshold
`δ₀ ∈ (0, min (s.weldTau w_star).im 1)` and, for every `k ≥ 1`, a constant `C_m > 0`
**independent of `W` and `C_W`**, such that for every 1-periodic holomorphic weight `W`
on `{τ : ℂ | δ₀ < τ.im}` satisfying `‖W τ‖ ≤ C_W * ‖exp (fullTurn * τ)‖ ^ k`,
the horizontal integral over `[s.weldTau w_star, s.weldTau w_star + 1]` is bounded by
`C_m * C_W * n ^ (-harmonicRate k)`. -/
theorem upper_cauchy_abel_bound (w_star : ℂ) (hw_star : w_star ∈ weldInterior) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < (s.weldTau w_star).im ∧ δ₀ < 1 ∧
      ∀ k : ℕ, 1 ≤ k → ∃ C_m : ℝ, 0 < C_m ∧
        ∀ (W : ℂ → ℂ) (C_W : ℝ), 0 < C_W →
          AnalyticOnNhd ℂ W {τ : ℂ | δ₀ < τ.im} →
          (∀ τ : ℂ, δ₀ < τ.im → W (τ + 1) = W τ) →
          (∀ τ : ℂ, δ₀ < τ.im → ‖W τ‖ ≤ C_W * ‖exp (fullTurn * τ)‖ ^ k) →
          ∀ n : ℕ, 1 ≤ n →
            ‖∫ u in (0 : ℝ)..1,
                juliaAbel n (s.weldTau w_star + (u : ℂ)) *
                  W (s.weldTau w_star + (u : ℂ))‖ ≤
              C_m * C_W * (n : ℝ) ^ (-harmonicRate k) := by
  obtain ⟨d⟩ := s.strip.tipForm
  obtain ⟨T_tip, c₀, C_r, C_Λ, C_J, C_v, R_x, hT_ge, hc₀, hC_r, hC_Λ, hC_J, hC_v, hR_x,
    hstrip, hper, hres_ray⟩ := s.tip_asymptotics d
  let w_end := s.flatRay d T_tip
  have hw_end : w_end ∈ weldInterior := by
    have hq := hstrip (-(T_tip : ℂ) + (1 / 2 : ℂ) * I) (by simp) (by simp; norm_num) (by simp; norm_num)
    exact hq.1
  let γA : ℝ → ℂ := fun u => ((1 - u : ℝ) : ℂ) * w_star + (u : ℂ) * w_end
  have hγA_mem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : γA u ∈ weldInterior := by
    have hconv : Convex ℝ weldInterior := by
      have he : weldInterior = upperPlane ∩ ball (0 : ℂ) 1 := by ext z; simp [weldInterior, upperPlane]
      rw [he]; exact upperPlane_convex.inter (convex_ball 0 1)
    have hm := hconv hw_star hw_end (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
    simpa only [γA, Complex.real_smul] using hm
  -- Compactness bounds on Piece A (`γA`)
  let r_seg : ℝ := max ‖w_star‖ ‖w_end‖
  have hr_seg0 : 0 ≤ r_seg := le_trans (norm_nonneg _) (le_max_left _ _)
  have hr_seg1 : r_seg < 1 := max_lt hw_star.2 hw_end.2
  have hγA_norm (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖γA u‖ ≤ r_seg := by
    calc
      ‖γA u‖ ≤ ‖((1 - u : ℝ) : ℂ) * w_star‖ + ‖(u : ℂ) * w_end‖ := norm_add_le _ _
      _ = (1 - u) * ‖w_star‖ + u * ‖w_end‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg hu.1]
      _ ≤ (1 - u) * r_seg + u * r_seg :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hu.2))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hu.1)
      _ = r_seg := by ring
  have hγA_cont : Continuous γA := by unfold γA; fun_prop
  have hτA_cont : ContinuousOn (fun u => s.weldTau (γA u)) (Icc 0 1) :=
    fun u hu => ((s.weldTau_analytic _ (hγA_mem u hu)).continuousAt.comp hγA_cont.continuousAt).continuousWithinAt
  obtain ⟨m_A, hm_A, hm_A_le⟩ := isCompact_Icc.exists_forall_le'
    (continuous_im.comp_continuousOn hτA_cont) (fun u hu => s.weldTau_im_pos (hγA_mem u hu))
  -- Lower bound on `Im (weldTau (flatRay t))` for all `t ≥ T_tip`
  have hβ1 : 0 < beta upperFixedPoint - 1 := by linarith [beta_upperFixedPoint_gt]
  let T_hi : ℝ := max T_tip ((Real.log C_Λ + 2 * Real.pi + 1) / (beta upperFixedPoint - 1) + 2)
  have hT_hi_ge : T_tip ≤ T_hi := le_max_left _ _
  have hray_im_large (q : ℂ) (hqre : q.re ≤ -T_hi + 1) (hq1 : (1 / 4 : ℝ) ≤ q.im) (hq2 : q.im ≤ 2.7) :
      1 < (s.weldTau (s.flatW d q)).im := by
    have hq := hstrip q (by linarith) hq1 hq2
    have hΛ := hq.2.2.2.2.1
    rw [← s.exp_fullTurn_weldTau hq.1, norm_exp] at hΛ
    have hre_ft : (fullTurn * s.weldTau (s.flatW d q)).re = -(2 * Real.pi * (s.weldTau (s.flatW d q)).im) := by
      rw [fullTurn, mul_re]; simp [mul_re, mul_im]
    rw [hre_ft] at hΛ
    have hbig : C_Λ * Real.exp ((beta upperFixedPoint - 1) * q.re) < Real.exp (-(2 * Real.pi)) := by
      rw [show C_Λ = Real.exp (Real.log C_Λ) from (Real.exp_log hC_Λ).symm, ← Real.exp_add]
      apply Real.exp_lt_exp.mpr
      have hT2 : (Real.log C_Λ + 2 * Real.pi + 1) / (beta upperFixedPoint - 1) + 2 ≤ T_hi := le_max_right _ _
      have hmul := (div_le_iff₀ hβ1).mp (by linarith : (Real.log C_Λ + 2 * Real.pi + 1) / (beta upperFixedPoint - 1) ≤ -q.re)
      nlinarith
    have hexp_lt := hΛ.trans_lt hbig
    rw [Real.exp_lt_exp] at hexp_lt
    nlinarith [Real.pi_pos]
  have hray_cont : ContinuousOn (fun t : ℝ => (s.weldTau (s.flatRay d t)).im) (Icc T_tip T_hi) := by
    intro t ht
    have hq := hstrip (-(t : ℂ) + (1 / 2 : ℂ) * I) (by simp; linarith [ht.1]) (by simp; norm_num) (by simp; norm_num)
    have hline : ContinuousAt (fun r : ℝ => -(r : ℂ) + (1 / 2 : ℂ) * I) t := by fun_prop
    have hcomp : ContinuousAt (fun r : ℝ => s.weldTau (s.flatRay d r)) t :=
      ((s.weldTau_analytic _ hq.1).comp hq.2.1).continuousAt.comp_of_eq hline rfl
    exact (continuous_im.continuousAt.comp hcomp).continuousWithinAt
  obtain ⟨m_R, hm_R, hm_R_le⟩ := isCompact_Icc.exists_forall_le' hray_cont (fun t ht =>
    s.weldTau_im_pos (hstrip (-(t : ℂ) + (1 / 2 : ℂ) * I) (by simp; linarith [ht.1])
      (by simp; norm_num) (by simp; norm_num)).1)
  let δ₀ : ℝ := min (min (m_A / 2) (m_R / 2)) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (half_pos hm_A) (half_pos hm_R)) (by norm_num)
  have hδ₀_lt1 : δ₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ₀_A (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : δ₀ < (s.weldTau (γA u)).im := by
    have h1 : δ₀ ≤ m_A / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : m_A ≤ (s.weldTau (γA u)).im := hm_A_le u hu
    linarith
  have hδ₀_star : δ₀ < (s.weldTau w_star).im := by
    simpa only [γA, sub_zero, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] using
      hδ₀_A 0 (left_mem_Icc.mpr zero_le_one)
  have hδ₀_ray (t : ℝ) (ht : T_tip ≤ t) : δ₀ < (s.weldTau (s.flatRay d t)).im := by
    by_cases hle : t ≤ T_hi
    · have h1 : δ₀ ≤ m_R / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [hm_R_le t ⟨ht, hle⟩]
    · push_neg at hle
      have hgt := hray_im_large (-(t : ℂ) + (1 / 2 : ℂ) * I) (by simp; linarith) (by simp; norm_num) (by simp; norm_num)
      change δ₀ < (s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I))).im
      linarith
  -- Compactness bounds on Piece A derivatives
  have hJA_cont : ContinuousOn (fun u => ‖(deriv tetration (s.weldTau (γA u)))⁻¹‖) (Icc 0 1) := by
    intro u hu
    have hτ_up := s.weldTau_im_pos (hγA_mem u hu)
    have hT_d := (tetration_analytic_upperPlane _ hτ_up).deriv.continuousAt.inv₀
      (tetration_deriv_ne_upperPlane hτ_up)
    have hτ_c : ContinuousAt (fun r : ℝ => s.weldTau (γA r)) u :=
      (s.weldTau_analytic _ (hγA_mem u hu)).continuousAt.comp_of_eq hγA_cont.continuousAt rfl
    exact (hT_d.comp_of_eq hτ_c rfl).norm.continuousWithinAt
  obtain ⟨M_JA, hM_JA⟩ := isCompact_Icc.bddAbove_image hJA_cont
  have hDA_cont : ContinuousOn (fun u => ‖deriv s.weldTau (γA u) * (w_end - w_star)‖) (Icc 0 1) := by
    intro u hu
    have hwd := (s.weldTau_analytic _ (hγA_mem u hu)).deriv.continuousAt.comp hγA_cont.continuousAt
    exact (hwd.mul continuousAt_const).norm.continuousWithinAt
  obtain ⟨M_DA, hM_DA⟩ := isCompact_Icc.bddAbove_image hDA_cont
  let B_JA := max M_JA 1
  let B_DA := max M_DA 1
  obtain ⟨C_seg, hC_seg, hres_seg⟩ := s.residual_bound_of_norm_le hr_seg0 hr_seg1
  refine ⟨δ₀, hδ₀_pos, hδ₀_star, hδ₀_lt1, fun k hk => ?_⟩
  have hη_pos : 0 < harmonicRate k := harmonicRate_pos hk
  obtain ⟨C_geom, hC_geom, hgeom⟩ := geom_decay_le_rpow hr_seg0 hr_seg1 (η := harmonicRate k)
  let C_A := C_seg * B_JA * B_DA * C_geom
  let C_B := (C_r * C_J * C_Λ ^ k * C_v) * (c₀ ^ (-harmonicRate k) * Real.Gamma (harmonicRate k))
  have hC_A_pos : 0 < C_A := by dsimp [C_A, B_JA, B_DA]; positivity
  have hC_B_pos : 0 < C_B := by
    have hΓ := Real.Gamma_pos_of_pos hη_pos
    dsimp [C_B]; positivity
  refine ⟨C_A + C_B, add_pos hC_A_pos hC_B_pos, fun W C_W hC_W hW_ana hW_per hW_bound n hn => ?_⟩
  let H₀ : Set ℂ := {τ : ℂ | δ₀ < τ.im}
  have hf_ana : AnalyticOnNhd ℂ (fun τ => juliaAbel n τ * W τ) H₀ :=
    fun τ hτ => (juliaAbel_analytic_upperPlane n (hδ₀_pos.trans hτ)).fun_mul (hW_ana τ hτ)
  let F : ℂ → ℂ := halfPlanePrimitive 0 (δ₀ + 1) (fun τ => juliaAbel n τ * W τ)
  have hF_deriv (τ : ℂ) (hτ : τ ∈ H₀) : HasDerivAt F (juliaAbel n τ * W τ) τ :=
    hasDerivAt_upperHalfPlanePrimitive (by linarith) hf_ana hτ
  let G : ℂ → ℂ := fun τ => F (τ + 1) - F τ
  have hG_deriv (τ : ℂ) (hτ : τ ∈ H₀) :
      HasDerivAt G (residual (juliaEval n) (tetration τ) / deriv tetration τ * W τ) τ := by
    have hτ1 : τ + 1 ∈ H₀ := by change δ₀ < (τ + 1).im; simpa using hτ
    have h1 : HasDerivAt (fun z => F (z + 1)) (juliaAbel n (τ + 1) * W (τ + 1)) τ := by
      simpa only [mul_one] using (hF_deriv (τ + 1) hτ1).comp τ ((hasDerivAt_id' τ).add_const 1)
    have hsub := h1.sub (hF_deriv τ hτ)
    convert hsub using 1
    rw [hW_per τ hτ, ← sub_mul, juliaAbel_step_upperPlane n (hδ₀_pos.trans hτ)]
  -- Step 1: FTC expresses the horizontal integral as `G (s.weldTau w_star)`
  have hInt_eq : ∫ u in (0 : ℝ)..1,
      juliaAbel n (s.weldTau w_star + (u : ℂ)) * W (s.weldTau w_star + (u : ℂ)) =
      G (s.weldTau w_star) := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ => F (s.weldTau w_star + (r : ℂ)))
          (juliaAbel n (s.weldTau w_star + (u : ℂ)) * W (s.weldTau w_star + (u : ℂ))) u := by
      intro u _
      have huH : s.weldTau w_star + (u : ℂ) ∈ H₀ := by
        change δ₀ < (s.weldTau w_star + (u : ℂ)).im; simpa using hδ₀_star
      have hline : HasDerivAt (fun r : ℝ => s.weldTau w_star + (r : ℂ)) 1 u :=
        Complex.ofRealCLM.hasDerivAt.const_add _
      simpa only [mul_one] using (hF_deriv _ huH).comp u hline
    have hint : IntervalIntegrable (fun u : ℝ =>
        juliaAbel n (s.weldTau w_star + (u : ℂ)) * W (s.weldTau w_star + (u : ℂ))) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      intro u _
      have huH : s.weldTau w_star + (u : ℂ) ∈ H₀ := by
        change δ₀ < (s.weldTau w_star + (u : ℂ)).im; simpa using hδ₀_star
      have hline : ContinuousAt (fun r : ℝ => s.weldTau w_star + (r : ℂ)) u := by fun_prop
      exact ((hf_ana _ huH).continuousAt.comp_of_eq hline rfl).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simpa only [G, ofReal_one, ofReal_zero, add_zero] using hftc
  -- Step 2: Piece A bound `‖G (s.weldTau w_end) - G (s.weldTau w_star)‖ ≤ C_A * C_W * n^(-harmonicRate k)`
  have hPieceA : ‖G (s.weldTau w_end) - G (s.weldTau w_star)‖ ≤
      C_A * C_W * (n : ℝ) ^ (-harmonicRate k) := by
    let φA : ℝ → ℂ := fun u => G (s.weldTau (γA u))
    have hφA_deriv (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        HasDerivAt φA
          ((residual (juliaEval n) (s.X (γA u)) / deriv tetration (s.weldTau (γA u)) *
            W (s.weldTau (γA u))) * (deriv s.weldTau (γA u) * (w_end - w_star))) u := by
      have hmem := hγA_mem u hu
      have hline : HasDerivAt γA (w_end - w_star) u := by
        have hcr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
        have h1 : HasDerivAt (fun r : ℝ => ((1 - r : ℝ) : ℂ)) (-1) u := by
          simpa only [ofReal_sub, ofReal_one] using hcr.const_sub (1 : ℂ)
        convert (h1.mul_const w_star).add (hcr.mul_const w_end) using 1; ring
      have hτd := (s.weldTau_analytic _ hmem).differentiableAt.hasDerivAt.comp u hline
      have hGd := (hG_deriv _ (hδ₀_A u hu)).comp u hτd
      rw [s.tetration_weldTau hmem] at hGd
      exact hGd
    have hle := norm_increment_le zero_le_one
      (fun u hu => (hφA_deriv u hu).continuousAt.continuousWithinAt)
      (integrableOn_const (C := C_seg * r_seg ^ n * B_JA * C_W * B_DA) measure_Ioo_lt_top.ne)
      (fun u hu => by
        have hu' := Ioo_subset_Icc_self hu
        refine ⟨(hφA_deriv u hu').differentiableAt, ?_⟩
        rw [(hφA_deriv u hu').deriv, norm_mul, norm_mul, norm_div]
        have h1 : ‖residual (juliaEval n) (s.X (γA u))‖ ≤ C_seg * r_seg ^ n :=
          hres_seg n hn (γA u) (hγA_norm u hu')
        have h2 : ‖deriv tetration (s.weldTau (γA u))‖⁻¹ ≤ B_JA := by
          rw [← norm_inv]
          exact (hM_JA ⟨u, hu', rfl⟩).trans (le_max_left _ _)
        have h3 : ‖W (s.weldTau (γA u))‖ ≤ C_W := by
          have hWb := hW_bound _ (hδ₀_A u hu')
          have hexp_le1 : ‖exp (fullTurn * s.weldTau (γA u))‖ ≤ 1 := by
            rw [s.exp_fullTurn_weldTau (hγA_mem u hu')]
            exact (mem_ball_zero_iff.mp (s.bij.mapsTo (s.η_mem (s.sub (hγA_mem u hu'))))).le
          exact hWb.trans (mul_le_of_le_one_right hC_W.le (pow_le_one₀ (norm_nonneg _) hexp_le1))
        have h4 : ‖deriv s.weldTau (γA u) * (w_end - w_star)‖ ≤ B_DA :=
          (hM_DA ⟨u, hu', rfl⟩).trans (le_max_left _ _)
        rw [div_eq_mul_inv]
        calc
          ‖residual (juliaEval n) (s.X (γA u))‖ * ‖deriv tetration (s.weldTau (γA u))‖⁻¹ *
              ‖W (s.weldTau (γA u))‖ * ‖deriv s.weldTau (γA u) * (w_end - w_star)‖
              ≤ (C_seg * r_seg ^ n) * B_JA * C_W * B_DA := by
            have hB1 : 0 ≤ B_JA := le_trans zero_le_one (le_max_right _ _)
            have hB2 : 0 ≤ B_DA := le_trans zero_le_one (le_max_right _ _)
            exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
              h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity))
    have hφ1 : φA 1 = G (s.weldTau w_end) := by simp [φA, γA]
    have hφ0 : φA 0 = G (s.weldTau w_star) := by simp [φA, γA]
    rw [hφ1, hφ0] at hle
    simp only [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one,
      sub_zero, smul_eq_mul, one_mul] at hle
    calc
      ‖G (s.weldTau w_end) - G (s.weldTau w_star)‖
          ≤ C_seg * r_seg ^ n * B_JA * C_W * B_DA := hle
      _ ≤ C_seg * (C_geom * (n : ℝ) ^ (-harmonicRate k)) * B_JA * C_W * B_DA := by
          have hB1 : 0 ≤ B_JA := le_trans zero_le_one (le_max_right _ _)
          have hB2 : 0 ≤ B_DA := le_trans zero_le_one (le_max_right _ _)
          have hgr := hgeom n hn
          gcongr
      _ = C_A * C_W * (n : ℝ) ^ (-harmonicRate k) := by dsimp [C_A]; ring
  -- Step 3: Piece B bound for any `M ≥ T_tip`:
  -- `‖G (s.weldTau (s.flatRay d M)) - G (s.weldTau w_end)‖ ≤ C_B * C_W * n^(-harmonicRate k)`
  have hPieceB (M : ℝ) (hM : T_tip ≤ M) :
      ‖G (s.weldTau (s.flatRay d M)) - G (s.weldTau w_end)‖ ≤
        C_B * C_W * (n : ℝ) ^ (-harmonicRate k) := by
    let φB : ℝ → ℂ := fun t => G (s.weldTau (s.flatRay d t))
    let gB : ℝ → ℝ := fun t =>
      (C_r * C_J * C_Λ ^ k * C_v * C_W) *
        (Real.exp (-harmonicRate k * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)))
    have hφB_deriv (t : ℝ) (ht : T_tip ≤ t) :
        HasDerivAt φB
          ((residual (juliaEval n) (s.X (s.flatRay d t)) / deriv tetration (s.weldTau (s.flatRay d t)) *
            W (s.weldTau (s.flatRay d t))) *
            (deriv (fun z => s.weldTau (s.flatW d z)) (-(t : ℂ) + (1 / 2 : ℂ) * I) * (-1))) t := by
      have hq := hstrip (-(t : ℂ) + (1 / 2 : ℂ) * I) (by simp; linarith) (by simp; norm_num) (by simp; norm_num)
      have hline : HasDerivAt (fun r : ℝ => -(r : ℂ) + (1 / 2 : ℂ) * I) (-1) t :=
        Complex.ofRealCLM.hasDerivAt.neg.add_const _
      have hτd := ((s.weldTau_analytic _ hq.1).comp hq.2.1).differentiableAt.hasDerivAt.comp t hline
      have hGd := (hG_deriv _ (hδ₀_ray t ht)).comp t hτd
      have htw : tetration (s.weldTau (s.flatRay d t)) = s.X (s.flatRay d t) :=
        s.tetration_weldTau hq.1
      rw [htw] at hGd
      exact hGd
    have hgB_int : IntegrableOn gB (Ioo T_tip M) := by
      have hcont : Continuous gB := by unfold gB; fun_prop
      exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hle := norm_increment_le hM
      (fun t ht => (hφB_deriv t ht.1).continuousAt.continuousWithinAt)
      hgB_int
      (fun t ht => by
        have ht1 : T_tip ≤ t := ht.1.le
        have hq := hstrip (-(t : ℂ) + (1 / 2 : ℂ) * I) (by simp; linarith) (by simp; norm_num) (by simp; norm_num)
        refine ⟨(hφB_deriv t ht1).differentiableAt, ?_⟩
        rw [(hφB_deriv t ht1).deriv, norm_mul, norm_mul, norm_div, norm_mul, norm_neg, norm_one, mul_one]
        have h1 := hres_ray t ht1 n hn
        have h2 : ‖deriv tetration (s.weldTau (s.flatRay d t))‖⁻¹ ≤ C_J * Real.exp (tipLambda.re * t) := by
          rw [← norm_inv]
          simpa [flatRay] using hq.2.2.2.2.2.1
        have h3 : ‖W (s.weldTau (s.flatRay d t))‖ ≤
            C_W * C_Λ ^ k * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t) := by
          have hWb := hW_bound _ (hδ₀_ray t ht1)
          have hexp_eq : exp (fullTurn * s.weldTau (s.flatRay d t)) = s.Λ (s.flatRay d t) :=
            s.exp_fullTurn_weldTau hq.1
          rw [hexp_eq] at hWb
          have hΛ : ‖s.Λ (s.flatRay d t)‖ ≤ C_Λ * Real.exp (-(beta upperFixedPoint - 1) * t) := by
            convert hq.2.2.2.2.1 using 2
            simp; ring
          have hΛp := pow_le_pow_left₀ (norm_nonneg _) hΛ k
          rw [mul_pow, ← Real.exp_nat_mul] at hΛp
          calc
            ‖W (s.weldTau (s.flatRay d t))‖ ≤ C_W * ‖s.Λ (s.flatRay d t)‖ ^ k := hWb
            _ ≤ C_W * (C_Λ ^ k * Real.exp ((k : ℝ) * (-(beta upperFixedPoint - 1) * t))) :=
                mul_le_mul_of_nonneg_left hΛp hC_W.le
            _ = C_W * C_Λ ^ k * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t) := by
                rw [mul_assoc, show (k : ℝ) * (-(beta upperFixedPoint - 1) * t) =
                  -(k : ℝ) * (beta upperFixedPoint - 1) * t by ring]
        have h4 : ‖deriv (fun z => s.weldTau (s.flatW d z)) (-(t : ℂ) + (1 / 2 : ℂ) * I)‖ ≤ C_v :=
          hq.2.2.2.2.2.2
        rw [div_eq_mul_inv]
        calc
          ‖residual (juliaEval n) (s.X (s.flatRay d t))‖ *
              ‖deriv tetration (s.weldTau (s.flatRay d t))‖⁻¹ *
              ‖W (s.weldTau (s.flatRay d t))‖ *
              ‖deriv (fun z => s.weldTau (s.flatW d z)) (-(t : ℂ) + (1 / 2 : ℂ) * I)‖
              ≤ (C_r * Real.exp (t / 2) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t))) *
                  (C_J * Real.exp (tipLambda.re * t)) *
                  (C_W * C_Λ ^ k * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t)) * C_v := by
            exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
              h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity)
          _ = gB t := by
            dsimp only [gB, harmonicRate]
            have hexp_comb :
                Real.exp (t / 2) * Real.exp (tipLambda.re * t) *
                  Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t) =
                Real.exp (-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re - 1 / 2) * t) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc
              _ = (C_r * C_J * C_Λ ^ k * C_v * C_W) *
                    (Real.exp (t / 2) * Real.exp (tipLambda.re * t) *
                      Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t)) *
                    Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by ring
              _ = _ := by rw [hexp_comb]; ring)
    have ⟨hfull_int, hint_tail⟩ :=
      integral_exp_neg_mul_exp_neg_exp_le hη_pos hc₀ (by omega : 0 < n) T_tip
    have hmono_int : ∫ t in Ioo T_tip M,
        Real.exp (-harmonicRate k * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) ≤
        ∫ t in Ioi T_tip,
        Real.exp (-harmonicRate k * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) :=
      setIntegral_mono_set hfull_int (ae_of_all _ fun t => by positivity)
        (Eventually.of_forall fun t ht => ht.1)
    have hconst_pos : 0 ≤ C_r * C_J * C_Λ ^ k * C_v * C_W := by positivity
    calc
      ‖G (s.weldTau (s.flatRay d M)) - G (s.weldTau w_end)‖
          ≤ ∫ t in Ioo T_tip M, gB t := hle
      _ = (C_r * C_J * C_Λ ^ k * C_v * C_W) *
            ∫ t in Ioo T_tip M,
              Real.exp (-harmonicRate k * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by
            dsimp only [gB]; rw [integral_const_mul]
      _ ≤ (C_r * C_J * C_Λ ^ k * C_v * C_W) *
            ((c₀ ^ (-harmonicRate k) * Real.Gamma (harmonicRate k)) * (n : ℝ) ^ (-harmonicRate k)) :=
            mul_le_mul_of_nonneg_left (hmono_int.trans hint_tail) hconst_pos
      _ = C_B * C_W * (n : ℝ) ^ (-harmonicRate k) := by dsimp only [C_B]; ring
  -- Step 4: Top cap vanishes as `M → ∞`
  have hCap_tendsto : Tendsto (fun M : ℝ => ‖G (s.weldTau (s.flatRay d M))‖) atTop (𝓝 0) :=
    s.upper_cauchy_abel_cap_tendsto hT_hi_ge hδ₀_lt1 hC_Λ hC_J hC_W hk
      hstrip hper hray_im_large hW_bound hF_deriv
  -- Step 5: Combine Pieces A, B, and send M → ∞
  rw [hInt_eq]
  have hbound_M : ∀ᶠ M : ℝ in atTop,
      ‖G (s.weldTau w_star)‖ ≤
        (C_A + C_B) * C_W * (n : ℝ) ^ (-harmonicRate k) + ‖G (s.weldTau (s.flatRay d M))‖ := by
    filter_upwards [eventually_ge_atTop T_tip] with M hM
    have htri : ‖G (s.weldTau w_star)‖ ≤
        ‖G (s.weldTau w_end) - G (s.weldTau w_star)‖ +
        ‖G (s.weldTau (s.flatRay d M)) - G (s.weldTau w_end)‖ +
        ‖G (s.weldTau (s.flatRay d M))‖ := by
      have heq : G (s.weldTau w_star) =
          -(G (s.weldTau w_end) - G (s.weldTau w_star)) +
          -(G (s.weldTau (s.flatRay d M)) - G (s.weldTau w_end)) +
          G (s.weldTau (s.flatRay d M)) := by ring
      conv_lhs => rw [heq]
      calc
        _ ≤ ‖-(G (s.weldTau w_end) - G (s.weldTau w_star)) +
              -(G (s.weldTau (s.flatRay d M)) - G (s.weldTau w_end))‖ +
            ‖G (s.weldTau (s.flatRay d M))‖ := norm_add_le _ _
        _ ≤ ‖-(G (s.weldTau w_end) - G (s.weldTau w_star))‖ +
            ‖-(G (s.weldTau (s.flatRay d M)) - G (s.weldTau w_end))‖ +
            ‖G (s.weldTau (s.flatRay d M))‖ := add_le_add_right (norm_add_le _ _) _
        _ = _ := by rw [norm_neg, norm_neg]
    linarith [hPieceA, hPieceB M hM]
  have hlim := hCap_tendsto.const_add ((C_A + C_B) * C_W * (n : ℝ) ^ (-harmonicRate k))
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim hbound_M

end WeldSystem

/-- The `k`-th Kneser harmonic error coefficient of `p_n / P - 1` on `[0, 1]`,
given in the Abel coordinate `τ = kneser x ∈ [-1, 0]` by
`∫ τ in (-1)..0, (p_n(T(τ)) / P(T(τ)) - 1) * exp (2πi k τ) dτ`. -/
def harmonicError (k n : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..1,
    (juliaEval n (x : ℂ) / P (x : ℂ) - 1) * deriv kneser (x : ℂ) * (cylinder kneser (x : ℂ)) ^ k

/-- Change of variables `x = tetration t` rewrites `harmonicError k n` as a Fourier integral
of `juliaAbel n` on `[-1, 0]`. -/
theorem harmonicError_eq_tetration_integral (k n : ℕ) :
    harmonicError k n =
      (deriv kneser 1)⁻¹ *
        ∫ t in (-1 : ℝ)..0,
          (juliaAbel n (t : ℂ) - deriv kneser 1) * exp (fullTurn * (k : ℂ) * (t : ℂ)) := by
  let φ : ℝ → ℝ := fun t => (tetration (t : ℂ)).re
  let φ' : ℝ → ℝ := fun t => (deriv tetration (t : ℂ)).re
  have hreal_t (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) :
      ∃ x : ℝ, x ∈ Ioo (-R) R ∧ kneser (x : ℂ) = (t : ℂ) ∧
        tetration (t : ℂ) = (x : ℂ) ∧ φ t = x ∧
        deriv tetration (t : ℂ) = (φ' t : ℂ) ∧
        HasDerivAt φ (φ' t) t := by
    obtain ⟨x, hx, hxe⟩ := kneser_real_image_covers_Icc ht
    have hkt : kneser (x : ℂ) = (t : ℂ) := Complex.ext hxe (kneser_real_im_zero hx)
    obtain ⟨hT1, hT2, _⟩ := tetration_analyticAt_real hx
    rw [hkt] at hT1 hT2
    have hφx : φ t = x := by simp [φ, hT2]
    have hderiv_real : deriv tetration (t : ℂ) = (φ' t : ℂ) := by
      have hdk : deriv kneser (x : ℂ) = ((deriv kneser (x : ℂ)).re : ℂ) :=
        Complex.ext rfl (kneser_real_deriv_im_zero hx)
      have hdt : deriv tetration (t : ℂ) = (deriv kneser (x : ℂ))⁻¹ := by
        rw [← hkt]; exact tetration_deriv_kneser_real hx
      dsimp only [φ']
      rw [hdt, hdk, ← ofReal_inv, ofReal_re]
    have hhd : HasDerivAt φ (φ' t) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hT1.differentiableAt.hasDerivAt.comp_ofReal
    exact ⟨x, hx, hkt, hT2, hφx, hderiv_real, hhd⟩
  let g : ℝ → ℂ := fun x =>
    (juliaEval n (x : ℂ) / P (x : ℂ) - 1) * deriv kneser (x : ℂ) * (cylinder kneser (x : ℂ)) ^ k
  have hφ_neg1 : φ (-1) = 0 := by
    obtain ⟨x, hx, hkt, _, hφx, _, _⟩ := hreal_t (-1) (left_mem_Icc.mpr (by norm_num))
    have h0 : (0 : ℝ) ∈ Ioo (-R) R :=
      ⟨neg_lt_zero.mpr (zero_lt_one.trans upperFixedPoint_spec.one_lt),
        zero_lt_one.trans upperFixedPoint_spec.one_lt⟩
    have hke : (kneser (x : ℂ)).re = (kneser ((0 : ℝ) : ℂ)).re := by
      rw [hkt, ofReal_zero, kneser_zero]; simp
    rw [hφx, kneser_real_strictMono.injOn hx h0 hke]
  have hφ_zero : φ 0 = 1 := by
    obtain ⟨x, hx, hkt, _, hφx, _, _⟩ := hreal_t 0 (right_mem_Icc.mpr (by norm_num))
    have h1 : (1 : ℝ) ∈ Ioo (-R) R :=
      ⟨by linarith [upperFixedPoint_spec.one_lt], upperFixedPoint_spec.one_lt⟩
    have hke : (kneser (x : ℂ)).re = (kneser ((1 : ℝ) : ℂ)).re := by
      rw [hkt, ofReal_one, kneser_chart.normal]; simp
    rw [hφx, kneser_real_strictMono.injOn hx h1 hke]
  have hφ'_cont : ContinuousOn φ' (uIcc (-1 : ℝ) 0) := by
    rw [uIcc_of_le (by norm_num)]
    intro t ht
    obtain ⟨x, hx, hkt, _, _, _, _⟩ := hreal_t t ht
    have hT := (tetration_analyticAt_real hx).1
    rw [hkt] at hT
    exact (continuous_re.continuousAt.comp
      (hT.deriv.continuousAt.comp continuous_ofReal.continuousAt)).continuousWithinAt
  have hφ_img : MapsTo φ (uIcc (-1 : ℝ) 0) (Icc 0 1) := by
    rw [uIcc_of_le (by norm_num)]
    intro t ht
    obtain ⟨x, hx, hkt, _, hφx, _, _⟩ := hreal_t t ht
    rw [hφx]
    have h0 : (0 : ℝ) ∈ Ioo (-R) R :=
      ⟨neg_lt_zero.mpr (zero_lt_one.trans upperFixedPoint_spec.one_lt),
        zero_lt_one.trans upperFixedPoint_spec.one_lt⟩
    have h1 : (1 : ℝ) ∈ Ioo (-R) R :=
      ⟨by linarith [upperFixedPoint_spec.one_lt], upperFixedPoint_spec.one_lt⟩
    have hre : (kneser (x : ℂ)).re = t := by rw [hkt]; simp
    have h0re : (kneser ((0 : ℝ) : ℂ)).re = -1 := by simp [kneser_zero]
    have h1re : (kneser ((1 : ℝ) : ℂ)).re = 0 := by simp [kneser_chart.normal]
    exact ⟨(kneser_real_strictMono.le_iff_le h0 hx).mp (by linarith [ht.1]),
      (kneser_real_strictMono.le_iff_le hx h1).mp (by linarith [ht.2])⟩
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    intro x hx
    have hxD : (x : ℂ) ∈ disk upperFixedPoint := by
      change ‖(x : ℂ)‖ < R
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2.trans_lt upperFixedPoint_spec.one_lt
    have hP_ne : P (x : ℂ) ≠ 0 := by
      have h1D : (1 : ℂ) ∈ disk upperFixedPoint := by
        change ‖(1 : ℂ)‖ < R; rw [norm_one]; exact upperFixedPoint_spec.one_lt
      unfold P target
      exact div_ne_zero (kneser_chart.conformal 1 h1D) (kneser_chart.conformal (x : ℂ) hxD)
    have hA := (kneser_chart.holo (x : ℂ) hxD).continuousAt.comp continuous_ofReal.continuousAt
    have hAd := (kneser_chart.holo (x : ℂ) hxD).deriv.continuousAt.comp continuous_ofReal.continuousAt
    have hP := (P_analytic (x : ℂ) (mem_ball_zero_iff.mpr hxD)).continuousAt.comp continuous_ofReal.continuousAt
    have hp : ContinuousAt (fun r : ℝ => juliaEval n (r : ℂ)) x := by unfold juliaEval; fun_prop
    have hcyl : ContinuousAt (fun r : ℝ => (cylinder kneser (r : ℂ)) ^ k) x :=
      ((continuous_exp.continuousAt.comp (continuousAt_const.mul hA)).pow k)
    exact ((((hp.div hP hP_ne).sub continuousAt_const).mul hAd).mul hcyl).continuousWithinAt
  have hφ_cont : ContinuousOn φ (uIcc (-1 : ℝ) 0) := by
    rw [uIcc_of_le (by norm_num)]
    intro t ht
    obtain ⟨_, _, _, _, _, _, hhd⟩ := hreal_t t ht
    exact hhd.continuousAt.continuousWithinAt
  have hsub_int := intervalIntegral.integral_comp_smul_deriv''
    (f := φ) (f' := φ') (g := g) (a := -1) (b := 0)
    hφ_cont
    (fun t ht => by
      have ht' : t ∈ Icc (-1 : ℝ) 0 := by
        rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at ht
        exact Ioo_subset_Icc_self ht
      obtain ⟨_, _, _, _, _, _, hhd⟩ := hreal_t t ht'
      exact hhd.hasDerivWithinAt)
    hφ'_cont
    (hg_cont.mono (by rintro _ ⟨t, ht, rfl⟩; exact hφ_img ht))
  rw [hφ_neg1, hφ_zero] at hsub_int
  rw [harmonicError, ← hsub_int, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num)] at ht
  obtain ⟨x, hx, hkt, hTx, hφx, hdt_real, _⟩ := hreal_t t ht
  have hxD : (x : ℂ) ∈ disk upperFixedPoint := by
    change ‖(x : ℂ)‖ < R; rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
  have h1D : (1 : ℂ) ∈ disk upperFixedPoint := by
    change ‖(1 : ℂ)‖ < R; rw [norm_one]; exact upperFixedPoint_spec.one_lt
  have hdk_ne : deriv kneser (x : ℂ) ≠ 0 := kneser_chart.conformal (x : ℂ) hxD
  have hd1_ne : deriv kneser 1 ≠ 0 := kneser_chart.conformal 1 h1D
  have hdt : deriv tetration (t : ℂ) = (deriv kneser (x : ℂ))⁻¹ := by
    rw [← hkt]; exact tetration_deriv_kneser_real hx
  have hcyl : (cylinder kneser (x : ℂ)) ^ k = exp (fullTurn * (k : ℂ) * (t : ℂ)) := by
    rw [cylinder, ← exp_nat_mul, hkt]; congr 1; dsimp [fullTurn]; ring
  dsimp only [g, Function.comp_apply]
  rw [Complex.real_smul, ← hdt_real, hdt, hφx, hcyl]
  have hJA : juliaAbel n (t : ℂ) = juliaEval n (x : ℂ) * deriv kneser (x : ℂ) := by
    rw [← hkt]; exact juliaAbel_eq_real n hx
  rw [hJA, P, target]
  field_simp [hdk_ne, hd1_ne]

/-- For `k ≥ 1`, the constant `-deriv kneser 1` term integrates to `0`, giving the pure
Fourier integral of `juliaAbel n`. -/
theorem harmonicError_eq_integral_of_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    harmonicError k n =
      (deriv kneser 1)⁻¹ *
        ∫ t in (-1 : ℝ)..0, juliaAbel n (t : ℂ) * exp (fullTurn * (k : ℂ) * (t : ℂ)) := by
  rw [harmonicError_eq_tetration_integral]
  congr 1
  have hzero : ∫ t in (-1 : ℝ)..0,
      deriv kneser 1 * exp (fullTurn * (k : ℂ) * (t : ℂ)) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have hfk_ne : fullTurn * (k : ℂ) ≠ 0 :=
      mul_ne_zero two_pi_I_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (fullTurn * (k : ℂ))⁻¹ * exp (fullTurn * (k : ℂ) * (t : ℂ)))
      (f' := fun t : ℝ => exp (fullTurn * (k : ℂ) * (t : ℂ))) (a := -1) (b := 0)
      (fun t _ => by
        have hcr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have h1 : HasDerivAt (fun r : ℝ => fullTurn * (k : ℂ) * (r : ℂ)) (fullTurn * (k : ℂ)) t := by
          simpa only [mul_one] using hcr.const_mul (fullTurn * (k : ℂ))
        convert h1.cexp.const_mul (fullTurn * (k : ℂ))⁻¹ using 1
        dsimp only
        rw [mul_comm (exp _) (fullTurn * (k : ℂ)), ← mul_assoc, inv_mul_cancel₀ hfk_ne, one_mul])
      (by
        apply Continuous.intervalIntegrable
        fun_prop)
    rw [hftc]
    have he1 : exp (fullTurn * (k : ℂ) * ((-1 : ℝ) : ℂ)) = 1 := by
      have heq : fullTurn * (k : ℂ) * ((-1 : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
        dsimp [fullTurn]; push_cast; ring
      rw [heq, exp_int_mul_two_pi_mul_I]
    dsimp only
    rw [ofReal_zero, mul_zero, exp_zero, he1, sub_self, mul_zero]
  have hint1 : IntervalIntegrable (fun t : ℝ =>
      juliaAbel n (t : ℂ) * exp (fullTurn * (k : ℂ) * (t : ℂ))) volume (-1) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    intro t ht
    obtain ⟨x, hx, hxe⟩ := kneser_real_image_covers_Icc ht
    have hkt : kneser (x : ℂ) = (t : ℂ) := Complex.ext hxe (kneser_real_im_zero hx)
    have hja := juliaAbel_analyticAt_real n hx
    rw [hkt] at hja
    exact (hja.continuousAt.comp continuous_ofReal.continuousAt).mul
      (by fun_prop) |>.continuousWithinAt
  have hint2 : IntervalIntegrable (fun t : ℝ =>
      deriv kneser 1 * exp (fullTurn * (k : ℂ) * (t : ℂ))) volume (-1) 0 :=
    (by fun_prop : Continuous fun t : ℝ => deriv kneser 1 * exp (fullTurn * (k : ℂ) * (t : ℂ))).intervalIntegrable _ _
  have hsub : (fun t : ℝ => (juliaAbel n (t : ℂ) - deriv kneser 1) * exp (fullTurn * (k : ℂ) * (t : ℂ))) =
      fun t : ℝ => juliaAbel n (t : ℂ) * exp (fullTurn * (k : ℂ) * (t : ℂ)) -
        deriv kneser 1 * exp (fullTurn * (k : ℂ) * (t : ℂ)) := by
    ext t; ring
  rw [hsub, intervalIntegral.integral_sub hint1 hint2, hzero, sub_zero]

/-- Reusable rectangle shift identity for a holomorphic function `f` on `[a, a+1] × [c, d]`:
expresses the bottom edge integral in terms of the top edge and the vertical difference. -/
private theorem rect_bottom_eq_top_sub_vert {f : ℂ → ℂ} {a c d : ℝ}
    (hf : DifferentiableOn ℂ f (uIcc a (a + 1) ×ℂ uIcc c d))
    (hr : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I + 1)) volume c d)
    (hl : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume c d) :
    ∫ x in a..(a + 1), f ((x : ℂ) + (c : ℂ) * I) =
      (∫ u in (0 : ℝ)..1, f (((a : ℂ) + (d : ℂ) * I) + (u : ℂ))) -
      I * ∫ y in c..d, (f ((a : ℂ) + (y : ℂ) * I + 1) - f ((a : ℂ) + (y : ℂ) * I)) := by
  let z : ℂ := (a : ℂ) + (c : ℂ) * I
  let w : ℂ := ((a + 1 : ℝ) : ℂ) + (d : ℂ) * I
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (by
      have hzre : z.re = a := by simp [z]
      have hwre : w.re = a + 1 := by simp [w]
      have hzim : z.im = c := by simp [z]
      have hwim : w.im = d := by simp [w]
      simpa only [hzre, hwre, hzim, hwim] using hf)
  have hzre : z.re = a := by simp [z]
  have hwre : w.re = a + 1 := by simp [w]
  have hzim : z.im = c := by simp [z]
  have hwim : w.im = d := by simp [w]
  rw [hzre, hwre, hzim, hwim] at hrect
  have htop_shift : ∫ x in a..(a + 1), f ((x : ℂ) + (d : ℂ) * I) =
      ∫ u in (0 : ℝ)..1, f (((a : ℂ) + (d : ℂ) * I) + (u : ℂ)) := by
    have hs := intervalIntegral.integral_comp_add_right
      (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) a (a := 0) (b := 1)
    simp only [zero_add] at hs
    rw [add_comm (1 : ℝ) a] at hs
    rw [← hs]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only; congr 1; push_cast; ring
  have hright_eq : (fun y : ℝ => f (((a + 1 : ℝ) : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I + 1) := by
    ext y; congr 1; push_cast; ring
  rw [intervalIntegral.integral_sub hr hl, ← htop_shift, ← hright_eq]
  simp only [smul_eq_mul] at hrect
  linear_combination hrect

/-- **Target 2 (Harmonic Mode Decay with Exact Linear Slope `beta upperFixedPoint - 1`):**
For every `k ≥ 1`, the `k`-th Kneser harmonic error coefficient of `p_n / P - 1` decays at
the unconditional polynomial rate `O(n^(-harmonicRate k))`, where
`harmonicRate k = k * (beta upperFixedPoint - 1) - tipLambda.re - 1 / 2`. -/
theorem harmonic_coeff_decay (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖harmonicError k n‖ ≤ C * (n : ℝ) ^ (-harmonicRate k) := by
  obtain ⟨s⟩ := exists_weldSystem
  obtain ⟨ρ₀, r_b, hρ₀, _, hr_b0, hr_b1, g, hg⟩ := s.exists_local_abel_inverse
  obtain ⟨δ_s, hδ_s, hstrip⟩ := exists_tetration_strip (a := -1) (b := 0)
    (fun t ht => kneser_real_image_covers_Icc ht)
  -- Pick height `δ₁` inside both `ball (-1) ρ₀` and the analytic strip around `[-1, 0]`
  let δ₁ : ℝ := min (ρ₀ / 2) (δ_s / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hρ₀) (half_pos hδ_s)
  have hδ₁_ρ : δ₁ < ρ₀ := (min_le_left _ _).trans_lt (half_lt_self hρ₀)
  have hδ₁_s : δ₁ ≤ δ_s := (min_le_right _ _).trans (half_lt_self hδ_s).le
  have htop_ball : (-1 : ℂ) + (δ₁ : ℂ) * I ∈ ball (-1 : ℂ) ρ₀ := by
    rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ₁_pos]
    exact hδ₁_ρ
  have htop_im : 0 < ((-1 : ℂ) + (δ₁ : ℂ) * I).im := by simpa using hδ₁_pos
  let w_star := g ((-1 : ℂ) + (δ₁ : ℂ) * I)
  have hw_star : w_star ∈ weldInterior := ((hg _ htop_ball).2.2.2 htop_im).1
  have hτ_star : s.weldTau w_star = (-1 : ℂ) + (δ₁ : ℂ) * I := ((hg _ htop_ball).2.2.2 htop_im).2
  -- Master upper-half-plane bound at `w_star`
  obtain ⟨δ₀, hδ₀, _, _, hmaster⟩ := s.upper_cauchy_abel_bound w_star hw_star
  obtain ⟨C_m, hC_m, hbound_top⟩ := hmaster k hk
  -- Residual bound on the vertical segment `[-1, -1 + i δ₁]`
  obtain ⟨C_b, hC_b, hres_b⟩ := s.residual_bound_of_norm_le hr_b0.le hr_b1
  -- Step identity along `[-1, -1 + i δ₁]`
  have hstep_vert (n : ℕ) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) δ₁) :
      juliaAbel n ((-1 : ℂ) + (y : ℂ) * I + 1) - juliaAbel n ((-1 : ℂ) + (y : ℂ) * I) =
        residual (juliaEval n) (tetration ((-1 : ℂ) + (y : ℂ) * I)) /
          deriv tetration ((-1 : ℂ) + (y : ℂ) * I) := by
    have h1 := hstrip ((-1 : ℂ) + (y : ℂ) * I) ⟨by simp, by simp⟩
      (by simp only [add_im, neg_im, one_im, neg_zero, mul_I_im, ofReal_re, zero_add,
        abs_of_nonneg hy.1]; exact hy.2.trans hδ₁_s)
    have h2 := hstrip ((-1 : ℂ) + (y : ℂ) * I + 1) ⟨by simp, by simp⟩
      (by simp only [add_im, neg_im, one_im, neg_zero, mul_I_im, ofReal_re, zero_add, add_zero,
        abs_of_nonneg hy.1]; exact hy.2.trans hδ₁_s)
    have hst := (tetration_step_of_analytic h1.1 h2.1).self_of_nhds
    unfold juliaAbel residual
    rw [hst.1, hst.2, exp_neg]
    have hdt := h1.2.1
    have hex := exp_ne_zero (tetration ((-1 : ℂ) + (y : ℂ) * I))
    field_simp [hdt, hex]
  -- Uniform bound on `‖(deriv tetration (-1 + iy))⁻¹‖` for `y ∈ [0, δ₁]`
  have hJv_cont : ContinuousOn (fun y : ℝ => ‖(deriv tetration ((-1 : ℂ) + (y : ℂ) * I))⁻¹‖) (Icc 0 δ₁) := by
    intro y hy
    have h1 := hstrip ((-1 : ℂ) + (y : ℂ) * I) ⟨by simp, by simp⟩
      (by simp only [add_im, neg_im, one_im, neg_zero, mul_I_im, ofReal_re, zero_add,
        abs_of_nonneg hy.1]; exact hy.2.trans hδ₁_s)
    have hline : ContinuousAt (fun r : ℝ => (-1 : ℂ) + (r : ℂ) * I) y := by fun_prop
    exact ((h1.1.deriv.continuousAt.inv₀ h1.2.1).comp_of_eq hline rfl).norm.continuousWithinAt
  obtain ⟨M_Jv, hM_Jv⟩ := isCompact_Icc.bddAbove_image hJv_cont
  let B_Jv := max M_Jv 1
  have hB_Jv : 0 < B_Jv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C_g, hC_g, hgeom⟩ := geom_decay_le_rpow hr_b0.le hr_b1 (η := harmonicRate k)
  have hd1_ne : deriv kneser 1 ≠ 0 := by
    have h1D : (1 : ℂ) ∈ disk upperFixedPoint := by
      change ‖(1 : ℂ)‖ < R; rw [norm_one]; exact upperFixedPoint_spec.one_lt
    exact kneser_chart.conformal 1 h1D
  let C_tot := ‖deriv kneser 1‖⁻¹ * (C_m + δ₁ * C_b * B_Jv * C_g)
  have hC_tot : 0 < C_tot := by
    have : 0 < ‖deriv kneser 1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hd1_ne)
    dsimp [C_tot]; positivity
  refine ⟨C_tot, hC_tot, fun n hn => ?_⟩
  let W : ℂ → ℂ := fun τ => exp (fullTurn * (k : ℂ) * τ)
  have hW_ana : AnalyticOnNhd ℂ W {τ : ℂ | δ₀ < τ.im} :=
    fun τ _ => analyticAt_cexp.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
  have hW_per (τ : ℂ) : W (τ + 1) = W τ := by
    dsimp only [W]
    rw [mul_add, mul_one, exp_add]
    have h1 : exp (fullTurn * (k : ℂ)) = 1 := by
      have heq : fullTurn * (k : ℂ) = ((k : ℤ) : ℂ) * (2 * Real.pi * I) := by
        dsimp [fullTurn]; push_cast; ring
      rw [heq, exp_int_mul_two_pi_mul_I]
    rw [h1, mul_one]
  have hW_bound (τ : ℂ) : ‖W τ‖ ≤ 1 * ‖exp (fullTurn * τ)‖ ^ k := by
    rw [one_mul, ← norm_pow, ← exp_nat_mul]
    dsimp only [W]
    rw [show fullTurn * (k : ℂ) * τ = (k : ℕ) * (fullTurn * τ) by ring]
  have htop_bound := hbound_top W 1 zero_lt_one hW_ana (fun τ _ => hW_per τ)
    (fun τ _ => hW_bound τ) n hn
  rw [hτ_star, mul_one] at htop_bound
  -- Rectangle Cauchy theorem on `[-1, 0] × [0, δ₁]`
  let f : ℂ → ℂ := fun τ => juliaAbel n τ * W τ
  have hf_ana_pt (τ : ℂ) (hre : τ.re ∈ Icc (-1 : ℝ) 0) (him : |τ.im| ≤ δ_s) :
      AnalyticAt ℂ f τ := by
    have h1 := hstrip τ hre him
    have hja : AnalyticAt ℂ (juliaAbel n) τ :=
      ((juliaEval_analyticAt n _).comp h1.1).div h1.1.deriv h1.2.1
    have hWa : AnalyticAt ℂ W τ :=
      analyticAt_cexp.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
    exact hja.mul hWa
  have hf_diff : DifferentiableOn ℂ f (uIcc (-1 : ℝ) 0 ×ℂ uIcc 0 δ₁) := by
    intro τ hτ
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), uIcc_of_le hδ₁_pos.le] at hτ
    exact (hf_ana_pt τ hτ.1 (by rw [abs_of_nonneg hτ.2.1]; exact hτ.2.2.trans hδ₁_s)).differentiableAt.differentiableWithinAt
  have hbot_eq : ∫ x in (-1 : ℝ)..0, f (x : ℂ) =
      (∫ u in (0 : ℝ)..1, f (((-1 : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ))) -
      I * ∫ y in (0 : ℝ)..δ₁, (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I)) := by
    have hi_r : IntervalIntegrable (fun y : ℝ => f (((-1 : ℝ) : ℂ) + (y : ℂ) * I + 1)) volume 0 δ₁ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hδ₁_pos.le]
      intro y hy
      have hline : ContinuousAt (fun r : ℝ => ((-1 : ℝ) : ℂ) + (r : ℂ) * I + 1) y := by fun_prop
      have hfa := hf_ana_pt (((-1 : ℝ) : ℂ) + (y : ℂ) * I + 1) ⟨by simp, by simp⟩
        (by simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, one_im, add_zero,
          abs_of_nonneg hy.1]; exact hy.2.trans hδ₁_s)
      exact (hfa.continuousAt.comp_of_eq hline rfl).continuousWithinAt
    have hi_l : IntervalIntegrable (fun y : ℝ => f (((-1 : ℝ) : ℂ) + (y : ℂ) * I)) volume 0 δ₁ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hδ₁_pos.le]
      intro y hy
      have hline : ContinuousAt (fun r : ℝ => ((-1 : ℝ) : ℂ) + (r : ℂ) * I) y := by fun_prop
      have hfa := hf_ana_pt (((-1 : ℝ) : ℂ) + (y : ℂ) * I) ⟨by simp, by simp⟩
        (by simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add,
          abs_of_nonneg hy.1]; exact hy.2.trans hδ₁_s)
      exact (hfa.continuousAt.comp_of_eq hline rfl).continuousWithinAt
    have hdiff' : DifferentiableOn ℂ f (uIcc (-1 : ℝ) (-1 + 1) ×ℂ uIcc 0 δ₁) := by
      simpa only [neg_add_cancel] using hf_diff
    have hr := rect_bottom_eq_top_sub_vert hdiff' hi_r hi_l
    simpa only [neg_add_cancel, ofReal_zero, zero_mul, add_zero, ofReal_neg, ofReal_one] using hr
  -- Bound the vertical difference integral
  have hvert_bound : ‖∫ y in (0 : ℝ)..δ₁,
      (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I))‖ ≤
      δ₁ * C_b * B_Jv * C_g * (n : ℝ) ^ (-harmonicRate k) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I))
      (a := (0 : ℝ)) (b := δ₁) (C := C_b * r_b ^ n * B_Jv) (by
      intro y hy
      rw [uIoc_of_le hδ₁_pos.le] at hy
      have hyc : y ∈ Icc (0 : ℝ) δ₁ := ⟨hy.1.le, hy.2⟩
      have hdiff : f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I) =
          residual (juliaEval n) (tetration ((-1 : ℂ) + (y : ℂ) * I)) /
            deriv tetration ((-1 : ℂ) + (y : ℂ) * I) * W ((-1 : ℂ) + (y : ℂ) * I) := by
        dsimp only [f]
        rw [hW_per, ← sub_mul, hstep_vert n y hyc]
      dsimp only
      rw [hdiff, norm_mul, norm_div, div_eq_mul_inv]
      have hy_ball : (-1 : ℂ) + (y : ℂ) * I ∈ ball (-1 : ℂ) ρ₀ := by
        rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hyc.1]
        exact hyc.2.trans_lt hδ₁_ρ
      have hgy := hg _ hy_ball
      have h1 : ‖residual (juliaEval n) (tetration ((-1 : ℂ) + (y : ℂ) * I))‖ ≤ C_b * r_b ^ n := by
        rw [hgy.2.2.1]; exact hres_b n hn _ (mem_ball_zero_iff.mp hgy.1).le
      have h2 : ‖deriv tetration ((-1 : ℂ) + (y : ℂ) * I)‖⁻¹ ≤ B_Jv := by
        rw [← norm_inv]; exact (hM_Jv ⟨y, hyc, rfl⟩).trans (le_max_left _ _)
      have h3 : ‖W ((-1 : ℂ) + (y : ℂ) * I)‖ ≤ 1 := by
        dsimp only [W]; rw [norm_exp]
        apply Real.exp_le_one_iff.mpr
        have hre : (fullTurn * (k : ℂ) * ((-1 : ℂ) + (y : ℂ) * I)).re = -(2 * Real.pi * (k : ℝ) * y) := by
          dsimp [fullTurn]; simp
        rw [hre]
        have hnn : 0 ≤ 2 * Real.pi * (k : ℝ) * y := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hy0 : 0 ≤ y := hyc.1
          positivity
        linarith
      calc
        _ ≤ (C_b * r_b ^ n) * B_Jv * 1 :=
          mul_le_mul (mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
            h3 (norm_nonneg _) (by positivity)
        _ = C_b * r_b ^ n * B_Jv := mul_one _)
    rw [sub_zero, abs_of_pos hδ₁_pos] at hle
    calc
      _ ≤ C_b * r_b ^ n * B_Jv * δ₁ := hle
      _ ≤ C_b * (C_g * (n : ℝ) ^ (-harmonicRate k)) * B_Jv * δ₁ := by
          have hgr := hgeom n hn; gcongr
      _ = δ₁ * C_b * B_Jv * C_g * (n : ℝ) ^ (-harmonicRate k) := by ring
  rw [harmonicError_eq_integral_of_pos hk n, norm_mul, norm_inv]
  change ‖deriv kneser 1‖⁻¹ * ‖∫ x in (-1 : ℝ)..0, f (x : ℂ)‖ ≤ _
  rw [hbot_eq]
  have htri : ‖(∫ u in (0 : ℝ)..1, f (((-1 : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ))) -
      I * ∫ y in (0 : ℝ)..δ₁, (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I))‖ ≤
      (C_m + δ₁ * C_b * B_Jv * C_g) * (n : ℝ) ^ (-harmonicRate k) := by
    calc
      _ ≤ ‖∫ u in (0 : ℝ)..1, f (((-1 : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ))‖ +
          ‖I * ∫ y in (0 : ℝ)..δ₁, (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I))‖ :=
          norm_sub_le _ _
      _ = ‖∫ u in (0 : ℝ)..1, f (((-1 : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ))‖ +
          ‖∫ y in (0 : ℝ)..δ₁, (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I))‖ := by
          rw [norm_mul, norm_I, one_mul]
      _ ≤ C_m * (n : ℝ) ^ (-harmonicRate k) +
          δ₁ * C_b * B_Jv * C_g * (n : ℝ) ^ (-harmonicRate k) :=
          add_le_add htop_bound hvert_bound
      _ = (C_m + δ₁ * C_b * B_Jv * C_g) * (n : ℝ) ^ (-harmonicRate k) := by ring
  calc
    ‖deriv kneser 1‖⁻¹ * _ ≤ ‖deriv kneser 1‖⁻¹ * ((C_m + δ₁ * C_b * B_Jv * C_g) * (n : ℝ) ^ (-harmonicRate k)) :=
      mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (norm_nonneg _))
    _ = C_tot * (n : ℝ) ^ (-harmonicRate k) := by dsimp [C_tot]; ring

/-! ## Section 6: Paired-Pole Cauchy–Abel Kernel & Pointwise / Taylor Polynomial Rates -/

/-- The 1-periodic paired-pole Cauchy–Abel kernel in the `τ`-plane:
has simple pole of residue `+1` at `τ ≡ τ₀ (mod 1)` and simple pole of residue `-1`
at `τ ≡ 0 (mod 1)`, and decays like `O(exp (-2π Im τ))` as `Im τ → +∞`. -/
def pairedKernel (τ₀ τ : ℂ) : ℂ :=
  fullTurn * exp (fullTurn * τ) *
    ((exp (fullTurn * τ) - exp (fullTurn * τ₀))⁻¹ - (exp (fullTurn * τ) - 1)⁻¹)

theorem pairedKernel_periodic (τ₀ τ : ℂ) : pairedKernel τ₀ (τ + 1) = pairedKernel τ₀ τ := by
  have he : exp (fullTurn * (τ + 1)) = exp (fullTurn * τ) := by
    rw [mul_add, mul_one, exp_add]
    have h1 : exp fullTurn = 1 := by
      dsimp [fullTurn]
      simp
    rw [h1, mul_one]
  simp only [pairedKernel, he]

theorem pairedKernel_conj {τ₀ τ : ℂ}
    (hw0 : exp (fullTurn * τ) ≠ exp (fullTurn * τ₀)) (hw1 : exp (fullTurn * τ) ≠ 1) :
    conj (pairedKernel τ₀ τ) = pairedKernel (conj τ₀) (conj τ) := by
  have hft : conj fullTurn = -fullTurn := by
    dsimp [fullTurn]; simp [map_ofNat]
  have hexp (z : ℂ) : conj (exp (fullTurn * z)) = (exp (fullTurn * conj z))⁻¹ := by
    rw [← exp_conj, map_mul, hft, neg_mul, exp_neg]
  let w := exp (fullTurn * conj τ)
  let w₀ := exp (fullTurn * conj τ₀)
  have hw_ne : w ≠ 0 := exp_ne_zero _
  have hw₀_ne : w₀ ≠ 0 := exp_ne_zero _
  have hne0 : w ≠ w₀ := by
    intro h
    apply hw0
    have h1 : conj (exp (fullTurn * τ)) = conj (exp (fullTurn * τ₀)) := by
      rw [hexp, hexp]; exact congrArg Inv.inv h
    exact star_injective h1
  have hne1 : w ≠ 1 := by
    intro h
    apply hw1
    have h1 : conj (exp (fullTurn * τ)) = conj (1 : ℂ) := by
      rw [hexp, map_one]; simpa [w] using congrArg Inv.inv h
    exact star_injective h1
  have hinv0 : w⁻¹ - w₀⁻¹ ≠ 0 := by
    intro h; exact hne0 (inv_injective (sub_eq_zero.mp h))
  have hinv1 : w⁻¹ - 1 ≠ 0 := by
    intro h; exact hne1 (inv_injective (by simpa using sub_eq_zero.mp h))
  have hsub0 : w - w₀ ≠ 0 := sub_ne_zero.mpr hne0
  have hsub1 : w - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have hsub0' : w₀ - w ≠ 0 := sub_ne_zero.mpr hne0.symm
  have hsub1' : 1 - w ≠ 0 := sub_ne_zero.mpr hne1.symm
  unfold pairedKernel
  simp only [map_mul, map_sub, map_inv₀, map_one, hft, hexp]
  change -fullTurn * w⁻¹ * ((w⁻¹ - w₀⁻¹)⁻¹ - (w⁻¹ - 1)⁻¹) =
    fullTurn * w * ((w - w₀)⁻¹ - (w - 1)⁻¹)
  field_simp [hw_ne, hw₀_ne, hinv0, hinv1, hsub0, hsub1, hsub0', hsub1']
  ring

theorem pairedKernel_upper_props {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ τ₀ : ℂ, |τ₀.im| ≤ δ₀ / 2 →
        AnalyticOnNhd ℂ (pairedKernel τ₀) {τ : ℂ | δ₀ < τ.im} ∧
        (∀ τ : ℂ, δ₀ < τ.im →
          exp (fullTurn * τ) ≠ exp (fullTurn * τ₀) ∧
          exp (fullTurn * τ) ≠ 1 ∧
          ‖pairedKernel τ₀ τ‖ ≤ C_K * ‖exp (fullTurn * τ)‖) := by
  have hnorm_ft (z : ℂ) : ‖exp (fullTurn * z)‖ = Real.exp (-(2 * Real.pi * z.im)) := by
    rw [norm_exp]; congr 1; dsimp [fullTurn]; simp
  let c₁ := Real.exp (-(Real.pi * δ₀)) - Real.exp (-(2 * Real.pi * δ₀))
  let c₂ := 1 - Real.exp (-(2 * Real.pi * δ₀))
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]; rw [sub_pos, Real.exp_lt_exp]; nlinarith [Real.pi_pos]
  have hc₂ : 0 < c₂ := by
    dsimp [c₂]; rw [sub_pos, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  let C_K := (2 * Real.pi) * (c₁⁻¹ + c₂⁻¹)
  have hCK : 0 < C_K := by dsimp [C_K]; positivity
  refine ⟨C_K, hCK, fun τ₀ hτ₀ => ?_⟩
  have hsep (τ : ℂ) (hτ : δ₀ < τ.im) :
      c₁ ≤ ‖exp (fullTurn * τ) - exp (fullTurn * τ₀)‖ ∧
      c₂ ≤ ‖exp (fullTurn * τ) - 1‖ := by
    have hτ_le : ‖exp (fullTurn * τ)‖ ≤ Real.exp (-(2 * Real.pi * δ₀)) := by
      rw [hnorm_ft]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hτ₀_ge : Real.exp (-(Real.pi * δ₀)) ≤ ‖exp (fullTurn * τ₀)‖ := by
      rw [hnorm_ft]; apply Real.exp_le_exp.mpr
      have := (abs_le.mp hτ₀).2
      nlinarith [Real.pi_pos]
    refine ⟨?_, ?_⟩
    · have htri := norm_sub_norm_le (exp (fullTurn * τ₀)) (exp (fullTurn * τ))
      rw [norm_sub_rev] at htri
      dsimp [c₁]; linarith
    · have htri := norm_sub_norm_le (1 : ℂ) (exp (fullTurn * τ))
      rw [norm_one, norm_sub_rev] at htri
      dsimp [c₂]; linarith
  refine ⟨?_, fun τ hτ => ?_⟩
  · intro τ hτ
    have hs := hsep τ hτ
    have hne0 : exp (fullTurn * τ) - exp (fullTurn * τ₀) ≠ 0 :=
      norm_pos_iff.mp (hc₁.trans_le hs.1)
    have hne1 : exp (fullTurn * τ) - 1 ≠ 0 :=
      norm_pos_iff.mp (hc₂.trans_le hs.2)
    have he : AnalyticAt ℂ (fun z => exp (fullTurn * z)) τ :=
      analyticAt_cexp.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
    exact (analyticAt_const.mul he).mul
      ((he.sub analyticAt_const).inv hne0 |>.sub ((he.sub analyticAt_const).inv hne1))
  · have hs := hsep τ hτ
    have hne0 : exp (fullTurn * τ) ≠ exp (fullTurn * τ₀) :=
      sub_ne_zero.mp (norm_pos_iff.mp (hc₁.trans_le hs.1))
    have hne1 : exp (fullTurn * τ) ≠ 1 :=
      sub_ne_zero.mp (norm_pos_iff.mp (hc₂.trans_le hs.2))
    refine ⟨hne0, hne1, ?_⟩
    unfold pairedKernel
    rw [norm_mul, norm_mul]
    have hft : ‖fullTurn‖ = 2 * Real.pi := by
      dsimp [fullTurn]
      rw [norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    have hdiff : ‖(exp (fullTurn * τ) - exp (fullTurn * τ₀))⁻¹ - (exp (fullTurn * τ) - 1)⁻¹‖ ≤
        c₁⁻¹ + c₂⁻¹ := by
      calc
        _ ≤ ‖(exp (fullTurn * τ) - exp (fullTurn * τ₀))⁻¹‖ + ‖(exp (fullTurn * τ) - 1)⁻¹‖ :=
            norm_sub_le _ _
        _ = ‖exp (fullTurn * τ) - exp (fullTurn * τ₀)‖⁻¹ + ‖exp (fullTurn * τ) - 1‖⁻¹ := by
            rw [norm_inv, norm_inv]
        _ ≤ c₁⁻¹ + c₂⁻¹ := add_le_add (inv_anti₀ hc₁ hs.1) (inv_anti₀ hc₂ hs.2)
    rw [hft]
    calc
      (2 * Real.pi) * ‖exp (fullTurn * τ)‖ *
          ‖(exp (fullTurn * τ) - exp (fullTurn * τ₀))⁻¹ - (exp (fullTurn * τ) - 1)⁻¹‖
          ≤ (2 * Real.pi) * ‖exp (fullTurn * τ)‖ * (c₁⁻¹ + c₂⁻¹) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = C_K * ‖exp (fullTurn * τ)‖ := by dsimp [C_K]; ring

/-- Elementary rectangle contour integral of `(τ - z₀)⁻¹` equals `2πi` when `z₀` lies
strictly inside `(a, b) × (-δ, δ)`. -/
private theorem rect_pole_integral {a b δ : ℝ} {z₀ : ℂ}
    (ha : a < z₀.re) (hb : z₀.re < b) (him : |z₀.im| < δ) :
    (∫ x in a..b, (((x : ℂ) + ((-δ : ℝ) : ℂ) * I) - z₀)⁻¹) -
      (∫ x in a..b, (((x : ℂ) + (δ : ℂ) * I) - z₀)⁻¹) +
      I * (∫ y in (-δ)..δ, (((b : ℂ) + (y : ℂ) * I) - z₀)⁻¹) -
      I * (∫ y in (-δ)..δ, (((a : ℂ) + (y : ℂ) * I) - z₀)⁻¹) = fullTurn := by
  have him1 : -δ < z₀.im := (abs_lt.mp him).1
  have him2 : z₀.im < δ := (abs_lt.mp him).2
  have hab : a ≤ b := by linarith
  have hbot : ∫ x in a..b, (((x : ℂ) + ((-δ : ℝ) : ℂ) * I) - z₀)⁻¹ =
      log (((b : ℂ) + ((-δ : ℝ) : ℂ) * I) - z₀) - log (((a : ℂ) + ((-δ : ℝ) : ℂ) * I) - z₀) := by
    have hslit : ∀ x ∈ uIcc a b, ((x : ℂ) + ((-δ : ℝ) : ℂ) * I) - z₀ ∈ slitPlane := fun x _ =>
      mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => log (((x : ℂ) + ((-δ : ℝ) : ℂ) * I) - z₀)) (fun x hx => ?_) ?_
    · have hcr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have hline : HasDerivAt (fun r : ℝ => ((r : ℂ) + ((-δ : ℝ) : ℂ) * I) - z₀) 1 x :=
        (hcr.add_const _).sub_const _
      simpa only [mul_one] using (hasDerivAt_log (hslit x hx)).comp x hline
    · apply ContinuousOn.intervalIntegrable
      intro x hx
      have hne : ((x : ℂ) + ((-δ : ℝ) : ℂ) * I) - z₀ ≠ 0 := slitPlane_ne_zero (hslit x hx)
      exact ((Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub
        continuousAt_const).inv₀ hne |>.continuousWithinAt
  have htop : ∫ x in a..b, (((x : ℂ) + (δ : ℂ) * I) - z₀)⁻¹ =
      log (((b : ℂ) + (δ : ℂ) * I) - z₀) - log (((a : ℂ) + (δ : ℂ) * I) - z₀) := by
    have hslit : ∀ x ∈ uIcc a b, ((x : ℂ) + (δ : ℂ) * I) - z₀ ∈ slitPlane := fun x _ =>
      mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => log (((x : ℂ) + (δ : ℂ) * I) - z₀)) (fun x hx => ?_) ?_
    · have hcr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have hline : HasDerivAt (fun r : ℝ => ((r : ℂ) + (δ : ℂ) * I) - z₀) 1 x :=
        (hcr.add_const _).sub_const _
      simpa only [mul_one] using (hasDerivAt_log (hslit x hx)).comp x hline
    · apply ContinuousOn.intervalIntegrable
      intro x hx
      have hne : ((x : ℂ) + (δ : ℂ) * I) - z₀ ≠ 0 := slitPlane_ne_zero (hslit x hx)
      exact ((Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub
        continuousAt_const).inv₀ hne |>.continuousWithinAt
  have hright : I * ∫ y in (-δ)..δ, (((b : ℂ) + (y : ℂ) * I) - z₀)⁻¹ =
      log (((b : ℂ) + (δ : ℂ) * I) - z₀) - log (((b : ℂ) + ((-δ : ℝ) : ℂ) * I) - z₀) := by
    rw [← intervalIntegral.integral_const_mul]
    have hslit : ∀ y ∈ uIcc (-δ) δ, ((b : ℂ) + (y : ℂ) * I) - z₀ ∈ slitPlane := fun y _ =>
      mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => log (((b : ℂ) + (y : ℂ) * I) - z₀)) (fun y hy => ?_) ?_
    · have hcr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      have hline : HasDerivAt (fun r : ℝ => ((b : ℂ) + (r : ℂ) * I) - z₀) I y := by
        simpa only [one_mul] using ((hcr.mul_const I).const_add (b : ℂ)).sub_const z₀
      have hlg := (hasDerivAt_log (hslit y hy)).comp y hline
      convert hlg using 1; ring
    · apply ContinuousOn.intervalIntegrable
      intro y hy
      have hne : ((b : ℂ) + (y : ℂ) * I) - z₀ ≠ 0 := slitPlane_ne_zero (hslit y hy)
      have hc : ContinuousAt (fun r : ℝ => ((b : ℂ) + (r : ℂ) * I) - z₀) y := by fun_prop
      exact (continuousAt_const.mul (hc.inv₀ hne)).continuousWithinAt
  have hleft : I * ∫ y in (-δ)..δ, (((a : ℂ) + (y : ℂ) * I) - z₀)⁻¹ =
      log (z₀ - ((a : ℂ) + (δ : ℂ) * I)) - log (z₀ - ((a : ℂ) + ((-δ : ℝ) : ℂ) * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    have hslit : ∀ y ∈ uIcc (-δ) δ, z₀ - ((a : ℂ) + (y : ℂ) * I) ∈ slitPlane := fun y _ =>
      mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => log (z₀ - ((a : ℂ) + (y : ℂ) * I))) (fun y hy => ?_) ?_
    · have hcr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      have hline : HasDerivAt (fun r : ℝ => z₀ - ((a : ℂ) + (r : ℂ) * I)) (-I) y := by
        simpa only [one_mul] using ((hcr.mul_const I).const_add (a : ℂ)).const_sub z₀
      have hlg := (hasDerivAt_log (hslit y hy)).comp y hline
      convert hlg using 1
      rw [← neg_sub (((a : ℂ) + (y : ℂ) * I)) z₀, inv_neg]; ring
    · apply ContinuousOn.intervalIntegrable
      intro y hy
      have hne : ((a : ℂ) + (y : ℂ) * I) - z₀ ≠ 0 :=
        neg_ne_zero.mp (by simpa [neg_sub] using slitPlane_ne_zero (hslit y hy))
      have hc : ContinuousAt (fun r : ℝ => ((a : ℂ) + (r : ℂ) * I) - z₀) y := by fun_prop
      exact (continuousAt_const.mul (hc.inv₀ hne)).continuousWithinAt
  rw [hbot, htop, hright, hleft]
  have hpos : log (((a : ℂ) + (δ : ℂ) * I) - z₀) - log (z₀ - ((a : ℂ) + (δ : ℂ) * I)) = Real.pi * I := by
    have hz : 0 < (((a : ℂ) + (δ : ℂ) * I) - z₀).im := by simp; linarith
    rw [← neg_sub ((a : ℂ) + (δ : ℂ) * I) z₀]
    simp only [Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hz, ofReal_sub]; ring
  have hneg : log (((a : ℂ) + ((-δ : ℝ) : ℂ) * I) - z₀) -
      log (z₀ - ((a : ℂ) + ((-δ : ℝ) : ℂ) * I)) = -(Real.pi * I) := by
    have hz : (((a : ℂ) + ((-δ : ℝ) : ℂ) * I) - z₀).im < 0 := by simp; linarith
    rw [← neg_sub ((a : ℂ) + ((-δ : ℝ) : ℂ) * I) z₀]
    simp only [Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hz, ofReal_add]; ring
  dsimp [fullTurn]
  linear_combination hpos - hneg

/-- Residue identity for `H * pairedKernel τ₀` on the rectangle `[a, a + 1] × [-δ, δ]`
when `τ₀` and an integer reference point `m` both lie strictly inside `(a, a + 1) × (-δ, δ)`. -/
private theorem rect_pairedKernel_residue {H : ℂ → ℂ} {a δ : ℝ} {m : ℤ} {τ₀ : ℂ}
    (hδ : 0 < δ)
    (ha_m : a < (m : ℝ)) (hb_m : (m : ℝ) < a + 1)
    (ha_0 : a < τ₀.re) (hb_0 : τ₀.re < a + 1) (him_0 : |τ₀.im| < δ)
    (hH : ∀ τ : ℂ, τ.re ∈ Icc a (a + 1) → |τ.im| ≤ δ → AnalyticAt ℂ H τ) :
    fullTurn * (H τ₀ - H (m : ℂ)) =
      (∫ u in (0 : ℝ)..1, H (((a : ℂ) + ((-δ : ℝ) : ℂ) * I) + (u : ℂ)) *
        pairedKernel τ₀ (((a : ℂ) + ((-δ : ℝ) : ℂ) * I) + (u : ℂ))) -
      (∫ u in (0 : ℝ)..1, H (((a : ℂ) + (δ : ℂ) * I) + (u : ℂ)) *
        pairedKernel τ₀ (((a : ℂ) + (δ : ℂ) * I) + (u : ℂ))) +
      I * (∫ y in (-δ)..δ,
        (H ((a : ℂ) + (y : ℂ) * I + 1) - H ((a : ℂ) + (y : ℂ) * I)) *
          pairedKernel τ₀ ((a : ℂ) + (y : ℂ) * I)) := by
  let E : ℂ → ℂ := fun τ => exp (fullTurn * τ)
  let φ : ℂ → ℂ := fun τ => fullTurn * exp (fullTurn * τ)
  have hE_ana (τ : ℂ) : AnalyticAt ℂ E τ :=
    analyticAt_cexp.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
  have hE_deriv (τ : ℂ) : deriv E τ = φ τ := by
    have h1 : HasDerivAt (fun z => fullTurn * z) fullTurn τ := by
      simpa only [mul_one] using (hasDerivAt_id' τ).const_mul fullTurn
    have h2 : HasDerivAt E (exp (fullTurn * τ) * fullTurn) τ := h1.cexp
    rw [h2.deriv, mul_comm]
  have hEm : E (m : ℂ) = 1 := by
    dsimp [E, fullTurn]
    rw [show 2 * (Real.pi : ℂ) * I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have hdE_ne (z₀ τ : ℂ) (hz1 : a < z₀.re) (hz2 : z₀.re < a + 1)
      (hτ : τ.re ∈ Icc a (a + 1)) : dslope E z₀ τ ≠ 0 := by
    by_cases heq : τ = z₀
    · rw [heq, dslope_same, hE_deriv]
      exact mul_ne_zero two_pi_I_ne_zero (exp_ne_zero _)
    · rw [dslope_of_ne _ heq, slope_def_field]
      apply div_ne_zero _ (sub_ne_zero.mpr heq)
      intro h0
      have hexp : E τ = E z₀ := sub_eq_zero.mp h0
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have hsub : τ - z₀ = (k : ℂ) := by
        apply mul_left_cancel₀ (two_pi_I_ne_zero : fullTurn ≠ 0)
        dsimp [fullTurn] at hk ⊢; linear_combination hk
      have hre : τ.re - z₀.re = (k : ℝ) := by
        have := congrArg Complex.re hsub; simpa using this
      have hlt1 : (-1 : ℝ) < (k : ℝ) := by linarith [hτ.1]
      have hlt2 : (k : ℝ) < 1 := by linarith [hτ.2]
      have hk0 : k = 0 := by
        have h1 : (-1 : ℤ) < k := by exact_mod_cast hlt1
        have h2 : k < 1 := by exact_mod_cast hlt2
        omega
      rw [hk0, Int.cast_zero] at hsub
      exact heq (sub_eq_zero.mp hsub)
  let R₁ : ℂ → ℂ := fun τ =>
    dslope (fun u => H u * φ u - H τ₀ * dslope E τ₀ u) τ₀ τ / dslope E τ₀ τ
  let R₂ : ℂ → ℂ := fun τ =>
    dslope (fun u => H u * φ u - H (m : ℂ) * dslope E (m : ℂ) u) (m : ℂ) τ / dslope E (m : ℂ) τ
  let R : ℂ → ℂ := fun τ => R₁ τ - R₂ τ
  have hR_ana (τ : ℂ) (hre : τ.re ∈ Icc a (a + 1)) (him : |τ.im| ≤ δ) : AnalyticAt ℂ R τ := by
    have hHτ := hH τ hre him
    have hH0 := hH τ₀ ⟨ha_0.le, hb_0.le⟩ him_0.le
    have hHm := hH (m : ℂ) ⟨ha_m.le, hb_m.le⟩ (by simp [hδ.le])
    have hφ_ana (z : ℂ) : AnalyticAt ℂ φ z := analyticAt_const.mul (hE_ana z)
    have hR₁_ana : AnalyticAt ℂ R₁ τ := by
      have hdE_a : AnalyticAt ℂ (dslope E τ₀) τ :=
        (analyticAt_dslope (hE_ana τ₀) τ₀).comp_of_eq analyticAt_id rfl |> fun _ =>
          by
            by_cases heq : τ = τ₀
            · rw [heq]; exact analyticAt_dslope (hE_ana τ₀) τ₀
            · have hev : dslope E τ₀ =ᶠ[𝓝 τ] fun u => (E u - E τ₀) / (u - τ₀) := by
                filter_upwards [isOpen_ne.mem_nhds heq] with u hu
                rw [dslope_of_ne _ hu, slope_def_field]
              exact (((hE_ana τ).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
                (sub_ne_zero.mpr heq)).congr hev.symm
      have hnum_a : AnalyticAt ℂ (dslope (fun u => H u * φ u - H τ₀ * dslope E τ₀ u) τ₀) τ := by
        by_cases heq : τ = τ₀
        · rw [heq]
          exact analyticAt_dslope ((hH0.mul (hφ_ana τ₀)).sub
            (analyticAt_const.mul (analyticAt_dslope (hE_ana τ₀) τ₀))) τ₀
        · have hev : dslope (fun u => H u * φ u - H τ₀ * dslope E τ₀ u) τ₀ =ᶠ[𝓝 τ]
              fun u => ((H u * φ u - H τ₀ * dslope E τ₀ u) -
                (H τ₀ * φ τ₀ - H τ₀ * dslope E τ₀ τ₀)) / (u - τ₀) := by
            filter_upwards [isOpen_ne.mem_nhds heq] with u hu
            rw [dslope_of_ne _ hu, slope_def_field]
          exact ((((hHτ.mul (hφ_ana τ)).sub (analyticAt_const.mul hdE_a)).sub analyticAt_const).div
            (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr heq)).congr hev.symm
      exact hnum_a.div hdE_a (hdE_ne τ₀ τ ha_0 hb_0 hre)
    have hR₂_ana : AnalyticAt ℂ R₂ τ := by
      have hdE_a : AnalyticAt ℂ (dslope E (m : ℂ)) τ := by
        by_cases heq : τ = (m : ℂ)
        · rw [heq]; exact analyticAt_dslope (hE_ana (m : ℂ)) (m : ℂ)
        · have hev : dslope E (m : ℂ) =ᶠ[𝓝 τ] fun u => (E u - E (m : ℂ)) / (u - (m : ℂ)) := by
            filter_upwards [isOpen_ne.mem_nhds heq] with u hu
            rw [dslope_of_ne _ hu, slope_def_field]
          exact (((hE_ana τ).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
            (sub_ne_zero.mpr heq)).congr hev.symm
      have hnum_a : AnalyticAt ℂ (dslope (fun u => H u * φ u - H (m : ℂ) * dslope E (m : ℂ) u) (m : ℂ)) τ := by
        by_cases heq : τ = (m : ℂ)
        · rw [heq]
          exact analyticAt_dslope ((hHm.mul (hφ_ana (m : ℂ))).sub
            (analyticAt_const.mul (analyticAt_dslope (hE_ana (m : ℂ)) (m : ℂ)))) (m : ℂ)
        · have hev : dslope (fun u => H u * φ u - H (m : ℂ) * dslope E (m : ℂ) u) (m : ℂ) =ᶠ[𝓝 τ]
              fun u => ((H u * φ u - H (m : ℂ) * dslope E (m : ℂ) u) -
                (H (m : ℂ) * φ (m : ℂ) - H (m : ℂ) * dslope E (m : ℂ) (m : ℂ))) / (u - (m : ℂ)) := by
            filter_upwards [isOpen_ne.mem_nhds heq] with u hu
            rw [dslope_of_ne _ hu, slope_def_field]
          exact ((((hHτ.mul (hφ_ana τ)).sub (analyticAt_const.mul hdE_a)).sub analyticAt_const).div
            (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr heq)).congr hev.symm
      exact hnum_a.div hdE_a (hdE_ne (m : ℂ) τ (by simpa using ha_m) (by simpa using hb_m) hre)
    exact hR₁_ana.sub hR₂_ana
  have hR_eq {τ : ℂ} (hre : τ.re ∈ Icc a (a + 1)) (hne0 : τ ≠ τ₀) (hnem : τ ≠ (m : ℂ)) :
      R τ = H τ * pairedKernel τ₀ τ - H τ₀ * (τ - τ₀)⁻¹ + H (m : ℂ) * (τ - (m : ℂ))⁻¹ := by
    have h1 : R₁ τ = H τ * φ τ * (E τ - E τ₀)⁻¹ - H τ₀ * (τ - τ₀)⁻¹ := by
      dsimp only [R₁]
      rw [dslope_of_ne _ hne0, slope_def_field, dslope_same, hE_deriv, sub_self, sub_zero]
      have hfac : (τ - τ₀) * dslope E τ₀ τ = E τ - E τ₀ := by
        simpa only [smul_eq_mul] using sub_smul_dslope E τ₀ τ
      have hd1 : dslope E τ₀ τ ≠ 0 := hdE_ne τ₀ τ ha_0 hb_0 hre
      have hsub1 : τ - τ₀ ≠ 0 := sub_ne_zero.mpr hne0
      rw [← hfac]
      field_simp [hd1, hsub1]
    have h2 : R₂ τ = H τ * φ τ * (E τ - 1)⁻¹ - H (m : ℂ) * (τ - (m : ℂ))⁻¹ := by
      dsimp only [R₂]
      rw [dslope_of_ne _ hnem, slope_def_field, dslope_same, hE_deriv, sub_self, sub_zero]
      have hfac : (τ - (m : ℂ)) * dslope E (m : ℂ) τ = E τ - 1 := by
        rw [← hEm]; simpa only [smul_eq_mul] using sub_smul_dslope E (m : ℂ) τ
      have hd2 : dslope E (m : ℂ) τ ≠ 0 :=
        hdE_ne (m : ℂ) τ (by simpa using ha_m) (by simpa using hb_m) hre
      have hsub2 : τ - (m : ℂ) ≠ 0 := sub_ne_zero.mpr hnem
      rw [← hfac]
      field_simp [hd2, hsub2]
    dsimp only [R]
    rw [h1, h2]
    unfold pairedKernel
    dsimp only [E, φ]
    ring
  -- Cauchy's theorem on the rectangle `[a, a + 1] × [-δ, δ]` for `R`
  have hR_diff : DifferentiableOn ℂ R (uIcc a (a + 1) ×ℂ uIcc (-δ) δ) := by
    intro τ hτ
    rw [uIcc_of_le (by linarith : a ≤ a + 1), uIcc_of_le (by linarith : -δ ≤ δ)] at hτ
    exact (hR_ana τ hτ.1 (abs_le.mpr hτ.2)).differentiableAt.differentiableWithinAt
  let z_bl : ℂ := (a : ℂ) + ((-δ : ℝ) : ℂ) * I
  let w_tr : ℂ := ((a + 1 : ℝ) : ℂ) + (δ : ℂ) * I
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn R z_bl w_tr
    (by
      have h1 : z_bl.re = a := by simp [z_bl]
      have h2 : w_tr.re = a + 1 := by simp [w_tr]
      have h3 : z_bl.im = -δ := by simp [z_bl]
      have h4 : w_tr.im = δ := by simp [w_tr]
      simpa only [h1, h2, h3, h4] using hR_diff)
  have h1 : z_bl.re = a := by simp [z_bl]
  have h2 : w_tr.re = a + 1 := by simp [w_tr]
  have h3 : z_bl.im = -δ := by simp [z_bl]
  have h4 : w_tr.im = δ := by simp [w_tr]
  rw [h1, h2, h3, h4] at hrect
  simp only [smul_eq_mul] at hrect
  -- Split each of the 4 boundary integrals of `R` into `H * pairedKernel τ₀`, `-H τ₀ * pole₀`, `+H m * pole_m`
  have hpole0 := rect_pole_integral ha_0 hb_0 him_0
  have hpolem := rect_pole_integral (δ := δ) (z₀ := (m : ℂ)) (by simpa using ha_m)
    (by simpa using hb_m) (by simp [hδ])
  -- Helper: integrability of pole terms and `H * pairedKernel τ₀` on each of the 4 sides
  have hside_split (γ : ℝ → ℂ) (u v : ℝ) (huv : u ≤ v)
      (hγc : Continuous γ)
      (hγin : ∀ t ∈ Icc u v, (γ t).re ∈ Icc a (a + 1) ∧ |(γ t).im| ≤ δ ∧ γ t ≠ τ₀ ∧ γ t ≠ (m : ℂ)) :
      ∫ t in u..v, R (γ t) =
        (∫ t in u..v, H (γ t) * pairedKernel τ₀ (γ t)) -
        H τ₀ * (∫ t in u..v, (γ t - τ₀)⁻¹) +
        H (m : ℂ) * (∫ t in u..v, (γ t - (m : ℂ))⁻¹) := by
    have hcongr : ∫ t in u..v, R (γ t) =
        ∫ t in u..v, (H (γ t) * pairedKernel τ₀ (γ t) - H τ₀ * (γ t - τ₀)⁻¹ +
          H (m : ℂ) * (γ t - (m : ℂ))⁻¹) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le huv] at ht
      have hi := hγin t ht
      exact hR_eq hi.1 hi.2.2.1 hi.2.2.2
    have hiR : IntervalIntegrable (fun t => R (γ t)) volume u v := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le huv]
      intro t ht
      have hi := hγin t ht
      exact ((hR_ana _ hi.1 hi.2.1).continuousAt.comp_of_eq hγc.continuousAt rfl).continuousWithinAt
    have hip0 : IntervalIntegrable (fun t => H τ₀ * (γ t - τ₀)⁻¹) volume u v := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le huv]
      intro t ht
      have hi := hγin t ht
      exact (continuousAt_const.mul ((hγc.continuousAt.sub continuousAt_const).inv₀
        (sub_ne_zero.mpr hi.2.2.1))).continuousWithinAt
    have hipm : IntervalIntegrable (fun t => H (m : ℂ) * (γ t - (m : ℂ))⁻¹) volume u v := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le huv]
      intro t ht
      have hi := hγin t ht
      exact (continuousAt_const.mul ((hγc.continuousAt.sub continuousAt_const).inv₀
        (sub_ne_zero.mpr hi.2.2.2))).continuousWithinAt
    have hiK : IntervalIntegrable (fun t => H (γ t) * pairedKernel τ₀ (γ t)) volume u v := by
      have heq : EqOn (fun t => R (γ t) + H τ₀ * (γ t - τ₀)⁻¹ - H (m : ℂ) * (γ t - (m : ℂ))⁻¹)
          (fun t => H (γ t) * pairedKernel τ₀ (γ t)) (uIcc u v) := by
        intro t ht
        rw [uIcc_of_le huv] at ht
        have hi := hγin t ht
        dsimp only
        rw [hR_eq hi.1 hi.2.2.1 hi.2.2.2]; ring
      exact ((hiR.add hip0).sub hipm).congr (fun t ht => heq (uIoc_subset_uIcc ht))
    rw [hcongr, intervalIntegral.integral_add (hiK.sub hip0) hipm,
      intervalIntegral.integral_sub hiK hip0,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have him1 : -δ < τ₀.im := (abs_lt.mp him_0).1
  have him2 : τ₀.im < δ := (abs_lt.mp him_0).2
  have hbot_s := hside_split (fun x : ℝ => (x : ℂ) + ((-δ : ℝ) : ℂ) * I) a (a + 1) (by linarith)
    (by fun_prop) (fun x hx => ⟨by simpa using hx,
      by simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, abs_neg, abs_of_pos hδ]; exact le_rfl,
      fun h => by have := congrArg Complex.im h; simp at this; linarith,
      fun h => by have := congrArg Complex.im h; simp at this; linarith⟩)
  have htop_s := hside_split (fun x : ℝ => (x : ℂ) + (δ : ℂ) * I) a (a + 1) (by linarith)
    (by fun_prop) (fun x hx => ⟨by simpa using hx,
      by simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, abs_of_pos hδ]; exact le_rfl,
      fun h => by have := congrArg Complex.im h; simp at this; linarith,
      fun h => by have := congrArg Complex.im h; simp at this; linarith⟩)
  have hright_s := hside_split (fun y : ℝ => ((a + 1 : ℝ) : ℂ) + (y : ℂ) * I) (-δ) δ (by linarith)
    (by fun_prop) (fun y hy => ⟨by simp, abs_le.mpr (by simpa using hy),
      fun h => by have := congrArg Complex.re h; simp at this; linarith,
      fun h => by have := congrArg Complex.re h; simp at this; linarith⟩)
  have hleft_s := hside_split (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) (-δ) δ (by linarith)
    (by fun_prop) (fun y hy => ⟨by simp, abs_le.mpr (by simpa using hy),
      fun h => by have := congrArg Complex.re h; simp at this; linarith,
      fun h => by have := congrArg Complex.re h; simp at this; linarith⟩)
  -- Shift horizontal edges to `[0, 1]` and combine vertical edges using periodicity of `pairedKernel`
  have hshift_b : ∫ x in a..(a + 1), H ((x : ℂ) + ((-δ : ℝ) : ℂ) * I) *
      pairedKernel τ₀ ((x : ℂ) + ((-δ : ℝ) : ℂ) * I) =
      ∫ u in (0 : ℝ)..1, H (((a : ℂ) + ((-δ : ℝ) : ℂ) * I) + (u : ℂ)) *
        pairedKernel τ₀ (((a : ℂ) + ((-δ : ℝ) : ℂ) * I) + (u : ℂ)) := by
    have hs := intervalIntegral.integral_comp_add_right
      (fun x : ℝ => H ((x : ℂ) + ((-δ : ℝ) : ℂ) * I) * pairedKernel τ₀ ((x : ℂ) + ((-δ : ℝ) : ℂ) * I))
      a (a := 0) (b := 1)
    simp only [zero_add] at hs; rw [add_comm (1 : ℝ) a] at hs; rw [← hs]
    apply intervalIntegral.integral_congr; intro u _; dsimp only
    rw [show ((u + a : ℝ) : ℂ) + ((-δ : ℝ) : ℂ) * I = ((a : ℂ) + ((-δ : ℝ) : ℂ) * I) + (u : ℂ) by
      push_cast; ring]
  have hshift_t : ∫ x in a..(a + 1), H ((x : ℂ) + (δ : ℂ) * I) *
      pairedKernel τ₀ ((x : ℂ) + (δ : ℂ) * I) =
      ∫ u in (0 : ℝ)..1, H (((a : ℂ) + (δ : ℂ) * I) + (u : ℂ)) *
        pairedKernel τ₀ (((a : ℂ) + (δ : ℂ) * I) + (u : ℂ)) := by
    have hs := intervalIntegral.integral_comp_add_right
      (fun x : ℝ => H ((x : ℂ) + (δ : ℂ) * I) * pairedKernel τ₀ ((x : ℂ) + (δ : ℂ) * I))
      a (a := 0) (b := 1)
    simp only [zero_add] at hs; rw [add_comm (1 : ℝ) a] at hs; rw [← hs]
    apply intervalIntegral.integral_congr; intro u _; dsimp only
    rw [show ((u + a : ℝ) : ℂ) + (δ : ℂ) * I = ((a : ℂ) + (δ : ℂ) * I) + (u : ℂ) by
      push_cast; ring]
  have hvert_comb :
      (∫ y in (-δ)..δ, H (((a + 1 : ℝ) : ℂ) + (y : ℂ) * I) *
        pairedKernel τ₀ (((a + 1 : ℝ) : ℂ) + (y : ℂ) * I)) -
      (∫ y in (-δ)..δ, H ((a : ℂ) + (y : ℂ) * I) * pairedKernel τ₀ ((a : ℂ) + (y : ℂ) * I)) =
      ∫ y in (-δ)..δ,
        (H ((a : ℂ) + (y : ℂ) * I + 1) - H ((a : ℂ) + (y : ℂ) * I)) *
          pairedKernel τ₀ ((a : ℂ) + (y : ℂ) * I) := by
    have hiK_v (b' : ℝ) (hb'_re : b' ∈ Icc a (a + 1)) (hb'_ne0 : b' ≠ τ₀.re) (hb'_nem : b' ≠ (m : ℝ)) :
        IntervalIntegrable (fun y : ℝ => H ((b' : ℂ) + (y : ℂ) * I) *
          pairedKernel τ₀ ((b' : ℂ) + (y : ℂ) * I)) volume (-δ) δ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by linarith : -δ ≤ δ)]
      intro y hy
      have hpt_re : ((b' : ℂ) + (y : ℂ) * I).re ∈ Icc a (a + 1) := by simpa using hb'_re
      have hpt_im : |((b' : ℂ) + (y : ℂ) * I).im| ≤ δ := abs_le.mpr (by simpa using hy)
      have hne0 : (b' : ℂ) + (y : ℂ) * I ≠ τ₀ := fun h =>
        hb'_ne0 (by have := congrArg Complex.re h; simpa using this)
      have hnem : (b' : ℂ) + (y : ℂ) * I ≠ (m : ℂ) := fun h =>
        hb'_nem (by have := congrArg Complex.re h; simpa using this)
      have hline : ContinuousAt (fun r : ℝ => (b' : ℂ) + (r : ℂ) * I) y := by fun_prop
      have hfac0 : ((b' : ℂ) + (y : ℂ) * I - τ₀) * dslope E τ₀ ((b' : ℂ) + (y : ℂ) * I) =
          E ((b' : ℂ) + (y : ℂ) * I) - E τ₀ := by
        simpa only [smul_eq_mul] using sub_smul_dslope E τ₀ ((b' : ℂ) + (y : ℂ) * I)
      have hneE0 : E ((b' : ℂ) + (y : ℂ) * I) - E τ₀ ≠ 0 := by
        rw [← hfac0]; exact mul_ne_zero (sub_ne_zero.mpr hne0) (hdE_ne τ₀ _ ha_0 hb_0 hpt_re)
      have hfacm : ((b' : ℂ) + (y : ℂ) * I - (m : ℂ)) * dslope E (m : ℂ) ((b' : ℂ) + (y : ℂ) * I) =
          E ((b' : ℂ) + (y : ℂ) * I) - 1 := by
        rw [← hEm]; simpa only [smul_eq_mul] using sub_smul_dslope E (m : ℂ) ((b' : ℂ) + (y : ℂ) * I)
      have hneEm : E ((b' : ℂ) + (y : ℂ) * I) - 1 ≠ 0 := by
        rw [← hfacm]
        exact mul_ne_zero (sub_ne_zero.mpr hnem)
          (hdE_ne (m : ℂ) _ (by simpa using ha_m) (by simpa using hb_m) hpt_re)
      have hKc : ContinuousAt (pairedKernel τ₀) ((b' : ℂ) + (y : ℂ) * I) := by
        unfold pairedKernel
        have he : ContinuousAt E ((b' : ℂ) + (y : ℂ) * I) := (hE_ana _).continuousAt
        exact (continuousAt_const.mul he).mul
          (((he.sub continuousAt_const).inv₀ hneE0).sub ((he.sub continuousAt_const).inv₀ hneEm))
      exact (((hH _ hpt_re hpt_im).continuousAt.mul hKc).comp_of_eq hline rfl).continuousWithinAt
    have hir := hiK_v (a + 1) (right_mem_Icc.mpr (by linarith)) hb_0.ne' hb_m.ne'
    have hil := hiK_v a (left_mem_Icc.mpr (by linarith)) ha_0.ne ha_m.ne
    rw [← intervalIntegral.integral_sub hir hil]
    apply intervalIntegral.integral_congr
    intro y _
    have heq : ((a + 1 : ℝ) : ℂ) + (y : ℂ) * I = ((a : ℂ) + (y : ℂ) * I) + 1 := by push_cast; ring
    dsimp only
    rw [heq, pairedKernel_periodic, sub_mul]
  rw [hbot_s, htop_s, hright_s, hleft_s] at hrect
  rw [← hshift_b, ← hshift_t, ← hvert_comb]
  have hcomb :
      (∫ x in a..(a + 1), H ((x : ℂ) + ((-δ : ℝ) : ℂ) * I) * pairedKernel τ₀ ((x : ℂ) + ((-δ : ℝ) : ℂ) * I)) -
      (∫ x in a..(a + 1), H ((x : ℂ) + (δ : ℂ) * I) * pairedKernel τ₀ ((x : ℂ) + (δ : ℂ) * I)) +
      I * ((∫ y in (-δ)..δ, H (((a + 1 : ℝ) : ℂ) + (y : ℂ) * I) * pairedKernel τ₀ (((a + 1 : ℝ) : ℂ) + (y : ℂ) * I)) -
        (∫ y in (-δ)..δ, H ((a : ℂ) + (y : ℂ) * I) * pairedKernel τ₀ ((a : ℂ) + (y : ℂ) * I))) =
      H τ₀ * ((∫ x in a..(a + 1), (((x : ℂ) + ((-δ : ℝ) : ℂ) * I) - τ₀)⁻¹) -
        (∫ x in a..(a + 1), (((x : ℂ) + (δ : ℂ) * I) - τ₀)⁻¹) +
        I * (∫ y in (-δ)..δ, (((a + 1 : ℝ) : ℂ) + (y : ℂ) * I - τ₀)⁻¹) -
        I * (∫ y in (-δ)..δ, ((a : ℂ) + (y : ℂ) * I - τ₀)⁻¹)) -
      H (m : ℂ) * ((∫ x in a..(a + 1), (((x : ℂ) + ((-δ : ℝ) : ℂ) * I) - (m : ℂ))⁻¹) -
        (∫ x in a..(a + 1), (((x : ℂ) + (δ : ℂ) * I) - (m : ℂ))⁻¹) +
        I * (∫ y in (-δ)..δ, (((a + 1 : ℝ) : ℂ) + (y : ℂ) * I - (m : ℂ))⁻¹) -
        I * (∫ y in (-δ)..δ, ((a : ℂ) + (y : ℂ) * I - (m : ℂ))⁻¹)) := by
    linear_combination hrect
  rw [hcomb, hpole0, hpolem]
  ring

/-- Uniform polynomial convergence rate for `juliaAbel n τ - deriv kneser 1` on a single
interior box `[a + ε/2, a + 1 - ε/2] × [-δ₀/2, δ₀/2]` around an integer pole `m ∈ (a, a + 1)`. -/
private theorem juliaAbel_rate_on_box (s : WeldSystem) {a ε δ₁ : ℝ} {m : ℤ}
    {ρ₀ r_b : ℝ} {g : ℂ → ℂ}
    (hε : 0 < ε) (hδ₁ : 0 < δ₁) (hr_b0 : 0 < r_b) (hr_b1 : r_b < 1)
    (hm_lo : a < (m : ℝ)) (hm_hi : (m : ℝ) < a + 1)
    (hm_val : ∀ n : ℕ, 1 ≤ n → juliaAbel n (m : ℂ) = deriv kneser 1)
    (hvert_ball : ∀ y : ℝ, |y| ≤ δ₁ → (a : ℂ) + (y : ℂ) * I ∈ ball (-1 : ℂ) ρ₀)
    (hg : ∀ τ ∈ ball (-1 : ℂ) ρ₀,
      g τ ∈ ball (0 : ℂ) r_b ∧ kneser (s.X (g τ)) = τ ∧ tetration τ = s.X (g τ) ∧
        (0 < τ.im → g τ ∈ weldInterior ∧ s.weldTau (g τ) = τ))
    (hstrip : ∀ τ : ℂ, τ.re ∈ Icc a (a + 1) → |τ.im| ≤ δ₁ →
      AnalyticAt ℂ tetration τ ∧ deriv tetration τ ≠ 0 ∧ tetration τ ∈ ball (0 : ℂ) R) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ δ₀ < δ₁ ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ τ₀ : ℂ,
        τ₀.re ∈ Icc (a + ε / 2) (a + 1 - ε / 2) → |τ₀.im| ≤ δ₀ / 2 →
          ‖juliaAbel n τ₀ - deriv kneser 1‖ ≤ C * (n : ℝ) ^ (-cauchyAbelRate) := by
  have htop_ball : (a : ℂ) + (δ₁ : ℂ) * I ∈ ball (-1 : ℂ) ρ₀ :=
    hvert_ball δ₁ (by rw [abs_of_pos hδ₁])
  have htop_im : 0 < ((a : ℂ) + (δ₁ : ℂ) * I).im := by simpa using hδ₁
  let w_star := g ((a : ℂ) + (δ₁ : ℂ) * I)
  have hw_star : w_star ∈ weldInterior := ((hg _ htop_ball).2.2.2 htop_im).1
  have hτ_star : s.weldTau w_star = (a : ℂ) + (δ₁ : ℂ) * I := ((hg _ htop_ball).2.2.2 htop_im).2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, _, hmaster⟩ := s.upper_cauchy_abel_bound w_star hw_star
  have hδ₀_lt1 : δ₀ < δ₁ := by simpa [hτ_star] using hδ₀_lt
  obtain ⟨C_m, hC_m, hbound_top⟩ := hmaster 1 le_rfl
  obtain ⟨C_K, hC_K, hK_props⟩ := pairedKernel_upper_props hδ₀_pos
  obtain ⟨C_b, hC_b, hres_b⟩ := s.residual_bound_of_norm_le hr_b0.le hr_b1
  obtain ⟨C_g, hC_g, hgeom⟩ := geom_decay_le_rpow hr_b0.le hr_b1 (η := cauchyAbelRate)
  -- Uniform bound on `‖(deriv tetration (a + iy))⁻¹‖` for `y ∈ [-δ₁, δ₁]`
  have hJv_cont : ContinuousOn (fun y : ℝ => ‖(deriv tetration ((a : ℂ) + (y : ℂ) * I))⁻¹‖)
      (Icc (-δ₁) δ₁) := by
    intro y hy
    have h1 := hstrip ((a : ℂ) + (y : ℂ) * I) (by simp)
      (abs_le.mpr (by simpa using hy))
    have hline : ContinuousAt (fun r : ℝ => (a : ℂ) + (r : ℂ) * I) y := by fun_prop
    exact ((h1.1.deriv.continuousAt.inv₀ h1.2.1).comp_of_eq hline rfl).norm.continuousWithinAt
  obtain ⟨M_Jv, hM_Jv⟩ := isCompact_Icc.bddAbove_image hJv_cont
  let B_Jv := max M_Jv 1
  have hB_Jv : 0 < B_Jv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Uniform bound on `‖pairedKernel τ₀ (a + iy)‖` for `y ∈ [-δ₁, δ₁]`, `τ₀` in the box
  have hexp_ne_one_of_re {u : ℂ} (h1 : (-1 : ℝ) < u.re) (h2 : u.re < 0) :
      exp (fullTurn * u) ≠ 1 := by
    intro heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq
    have huk : u = (k : ℂ) := by
      apply mul_left_cancel₀ (two_pi_I_ne_zero : fullTurn ≠ 0)
      dsimp [fullTurn] at hk ⊢; linear_combination hk
    have hre : u.re = (k : ℝ) := by have := congrArg Complex.re huk; simpa using this
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
    have hk2 : k < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
    omega
  -- Compact box for `u = (a + iy) - τ₀` (has `u.re ∈ [-1 + ε/2, -ε/2]`, `|u.im| ≤ 2 * δ₁`)
  let Ku : Set ℂ := Icc (-1 + ε / 2) (-ε / 2) ×ℂ Icc (-(2 * δ₁)) (2 * δ₁)
  have hKu_comp : IsCompact Ku := isCompact_Icc.reProdIm isCompact_Icc
  have hKu_cont : ContinuousOn (fun u : ℂ => ‖exp (fullTurn * u) - 1‖) Ku :=
    ((continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).norm.continuousOn
  have hKu_pos : ∀ u ∈ Ku, 0 < ‖exp (fullTurn * u) - 1‖ := fun u hu => by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr (hexp_ne_one_of_re ?_ ?_))
    · linarith [hu.1.1]
    · linarith [hu.1.2]
  obtain ⟨c_u, hc_u, hc_u_le⟩ := hKu_comp.exists_forall_le' hKu_cont hKu_pos
  -- Compact vertical segment for `exp (fullTurn * (a + iy)) - 1`
  have hKv_pos : ∀ y ∈ Icc (-δ₁) δ₁, 0 < ‖exp (fullTurn * ((a : ℂ) + (y : ℂ) * I)) - 1‖ := by
    intro y _
    refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    have h1 : exp (fullTurn * ((a : ℂ) + (y : ℂ) * I)) =
        exp (fullTurn * (((a : ℂ) + (y : ℂ) * I) - (m : ℂ))) := by
      rw [mul_sub, exp_sub]
      have hm1 : exp (fullTurn * (m : ℂ)) = 1 := by
        dsimp [fullTurn]
        rw [show 2 * (Real.pi : ℂ) * I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [hm1, div_one]
    rw [h1]
    exact hexp_ne_one_of_re (by simp; linarith) (by simp; linarith)
  have hKv_cont : ContinuousOn (fun y : ℝ => ‖exp (fullTurn * ((a : ℂ) + (y : ℂ) * I)) - 1‖)
      (Icc (-δ₁) δ₁) := by
    have hc : Continuous (fun y : ℝ => ‖exp (fullTurn * ((a : ℂ) + (y : ℂ) * I)) - 1‖) := by fun_prop
    exact hc.continuousOn
  obtain ⟨c_v, hc_v, hc_v_le⟩ := isCompact_Icc.exists_forall_le' hKv_cont hKv_pos
  let B_Kv := (2 * Real.pi) * Real.exp (2 * Real.pi * δ₁) *
    ((Real.exp (-(Real.pi * δ₀)) * c_u)⁻¹ + c_v⁻¹)
  have hB_Kv : 0 < B_Kv := by dsimp [B_Kv]; positivity
  have hKv_bound (τ₀ : ℂ) (hτ₀_re : τ₀.re ∈ Icc (a + ε / 2) (a + 1 - ε / 2))
      (hτ₀_im : |τ₀.im| ≤ δ₀ / 2) (y : ℝ) (hy : y ∈ Icc (-δ₁) δ₁) :
      ‖pairedKernel τ₀ ((a : ℂ) + (y : ℂ) * I)‖ ≤ B_Kv := by
    have hnorm_ft (z : ℂ) : ‖exp (fullTurn * z)‖ = Real.exp (-(2 * Real.pi * z.im)) := by
      rw [norm_exp]; congr 1; dsimp [fullTurn]; simp
    have hu_mem : ((a : ℂ) + (y : ℂ) * I) - τ₀ ∈ Ku := by
      refine ⟨⟨by simp; linarith [hτ₀_re.2], by simp; linarith [hτ₀_re.1]⟩, ?_⟩
      have h1 := abs_le.mp hτ₀_im
      exact ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩
    have hden1 : Real.exp (-(Real.pi * δ₀)) * c_u ≤
        ‖exp (fullTurn * ((a : ℂ) + (y : ℂ) * I)) - exp (fullTurn * τ₀)‖ := by
      have hfac : exp (fullTurn * ((a : ℂ) + (y : ℂ) * I)) - exp (fullTurn * τ₀) =
          exp (fullTurn * τ₀) * (exp (fullTurn * (((a : ℂ) + (y : ℂ) * I) - τ₀)) - 1) := by
        rw [mul_sub, mul_one, ← exp_add, ← mul_add, add_sub_cancel]
      rw [hfac, norm_mul, hnorm_ft]
      have h1 : Real.exp (-(Real.pi * δ₀)) ≤ Real.exp (-(2 * Real.pi * τ₀.im)) :=
        Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hτ₀_im).2, Real.pi_pos])
      exact mul_le_mul h1 (hc_u_le _ hu_mem) hc_u.le (Real.exp_pos _).le
    have hden2 : c_v ≤ ‖exp (fullTurn * ((a : ℂ) + (y : ℂ) * I)) - 1‖ := hc_v_le y hy
    have he_top : ‖exp (fullTurn * ((a : ℂ) + (y : ℂ) * I))‖ ≤ Real.exp (2 * Real.pi * δ₁) := by
      rw [hnorm_ft]; apply Real.exp_le_exp.mpr
      have : ((a : ℂ) + (y : ℂ) * I).im = y := by simp
      rw [this]; nlinarith [hy.1, Real.pi_pos]
    unfold pairedKernel
    rw [norm_mul, norm_mul]
    have hft : ‖fullTurn‖ = 2 * Real.pi := by
      dsimp [fullTurn]
      rw [norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [hft]
    have hsub_le : ‖(exp (fullTurn * ((a : ℂ) + (y : ℂ) * I)) - exp (fullTurn * τ₀))⁻¹ -
        (exp (fullTurn * ((a : ℂ) + (y : ℂ) * I)) - 1)⁻¹‖ ≤
        (Real.exp (-(Real.pi * δ₀)) * c_u)⁻¹ + c_v⁻¹ := by
      calc
        _ ≤ ‖(exp (fullTurn * ((a : ℂ) + (y : ℂ) * I)) - exp (fullTurn * τ₀))⁻¹‖ +
            ‖(exp (fullTurn * ((a : ℂ) + (y : ℂ) * I)) - 1)⁻¹‖ := norm_sub_le _ _
        _ = ‖exp (fullTurn * ((a : ℂ) + (y : ℂ) * I)) - exp (fullTurn * τ₀)‖⁻¹ +
            ‖exp (fullTurn * ((a : ℂ) + (y : ℂ) * I)) - 1‖⁻¹ := by rw [norm_inv, norm_inv]
        _ ≤ _ := add_le_add (inv_anti₀ (mul_pos (Real.exp_pos _) hc_u) hden1) (inv_anti₀ hc_v hden2)
    calc
      2 * Real.pi * ‖exp (fullTurn * ((a : ℂ) + (y : ℂ) * I))‖ * _
          ≤ (2 * Real.pi * Real.exp (2 * Real.pi * δ₁)) *
              ((Real.exp (-(Real.pi * δ₀)) * c_u)⁻¹ + c_v⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he_top (by positivity)) hsub_le
            (norm_nonneg _) (by positivity)
      _ = B_Kv := rfl
  let C_box := (2 * Real.pi)⁻¹ * (2 * (C_m * C_K) + (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g))
  have hC_box : 0 < C_box := by dsimp [C_box]; positivity
  refine ⟨δ₀, C_box, hδ₀_pos, hδ₀_lt1, hC_box, fun n hn τ₀ hτ₀_re hτ₀_im => ?_⟩
  have hτ₀_im_lt : |τ₀.im| < δ₁ := hτ₀_im.trans_lt (by linarith)
  have hH_ana (τ : ℂ) (hre : τ.re ∈ Icc a (a + 1)) (him : |τ.im| ≤ δ₁) :
      AnalyticAt ℂ (juliaAbel n) τ := by
    have h1 := hstrip τ hre him
    exact ((juliaEval_analyticAt n _).comp h1.1).div h1.1.deriv h1.2.1
  have hres_id := rect_pairedKernel_residue (H := juliaAbel n) (a := a) (δ := δ₁) (m := m) (τ₀ := τ₀)
    hδ₁ hm_lo hm_hi (by linarith [hτ₀_re.1]) (by linarith [hτ₀_re.2]) hτ₀_im_lt hH_ana
  rw [hm_val n hn] at hres_id
  -- Bound top horizontal integral
  have hK_τ₀ := hK_props τ₀ hτ₀_im
  have htop_b := hbound_top (pairedKernel τ₀) C_K hC_K hK_τ₀.1
    (fun τ _ => pairedKernel_periodic τ₀ τ) (fun τ hτ => by simpa only [pow_one] using (hK_τ₀.2 τ hτ).2.2) n hn
  rw [hτ_star] at htop_b
  -- Bound bottom horizontal integral via conjugation symmetry!
  have hcτ₀_im : |(conj τ₀).im| ≤ δ₀ / 2 := by simpa using hτ₀_im
  have hK_cτ₀ := hK_props (conj τ₀) hcτ₀_im
  have hbot_conj_b := hbound_top (pairedKernel (conj τ₀)) C_K hC_K hK_cτ₀.1
    (fun τ _ => pairedKernel_periodic (conj τ₀) τ) (fun τ hτ => by simpa only [pow_one] using (hK_cτ₀.2 τ hτ).2.2) n hn
  rw [hτ_star] at hbot_conj_b
  have hbot_b : ‖∫ u in (0 : ℝ)..1,
      juliaAbel n (((a : ℂ) + ((-δ₁ : ℝ) : ℂ) * I) + (u : ℂ)) *
        pairedKernel τ₀ (((a : ℂ) + ((-δ₁ : ℝ) : ℂ) * I) + (u : ℂ))‖ ≤
      C_m * C_K * (n : ℝ) ^ (-cauchyAbelRate) := by
    have heq_conj :
        (∫ u in (0 : ℝ)..1,
          juliaAbel n (((a : ℂ) + ((-δ₁ : ℝ) : ℂ) * I) + (u : ℂ)) *
            pairedKernel τ₀ (((a : ℂ) + ((-δ₁ : ℝ) : ℂ) * I) + (u : ℂ))) =
        conj (∫ u in (0 : ℝ)..1,
          juliaAbel n (((a : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ)) *
            pairedKernel (conj τ₀) (((a : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ))) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        ← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      set τu : ℂ := ((a : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ)
      have hτu_conj : conj τu = ((a : ℂ) + ((-δ₁ : ℝ) : ℂ) * I) + (u : ℂ) := by
        simp [τu]
      have hτu_im : δ₀ < τu.im := by simpa [τu] using hδ₀_lt1
      have hτu_ne : τu.im ≠ 0 := (hδ₀_pos.trans hτu_im).ne'
      have hKc := hK_cτ₀.2 τu hτu_im
      rw [← hτu_conj, map_mul, ← juliaAbel_conj n hτu_ne,
        pairedKernel_conj hKc.1 hKc.2.1, Complex.conj_conj]
    rw [heq_conj, norm_conj]
    exact hbot_conj_b
  -- Bound vertical difference integral
  have hvert_b : ‖∫ y in (-δ₁)..δ₁,
      (juliaAbel n ((a : ℂ) + (y : ℂ) * I + 1) - juliaAbel n ((a : ℂ) + (y : ℂ) * I)) *
        pairedKernel τ₀ ((a : ℂ) + (y : ℂ) * I)‖ ≤
      (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g) * (n : ℝ) ^ (-cauchyAbelRate) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ =>
        (juliaAbel n ((a : ℂ) + (y : ℂ) * I + 1) - juliaAbel n ((a : ℂ) + (y : ℂ) * I)) *
          pairedKernel τ₀ ((a : ℂ) + (y : ℂ) * I))
      (a := -δ₁) (b := δ₁) (C := C_b * r_b ^ n * B_Jv * B_Kv) (by
        intro y hy
        rw [uIoc_of_le (by linarith : -δ₁ ≤ δ₁)] at hy
        have hyc : y ∈ Icc (-δ₁) δ₁ := ⟨hy.1.le, hy.2⟩
        have h1 := hstrip ((a : ℂ) + (y : ℂ) * I) (by simp)
          (abs_le.mpr (by simpa using hyc))
        have h2 := hstrip ((a : ℂ) + (y : ℂ) * I + 1) (by simp)
          (abs_le.mpr (by simpa using hyc))
        have hst := (tetration_step_of_analytic h1.1 h2.1).self_of_nhds
        have hstep : juliaAbel n ((a : ℂ) + (y : ℂ) * I + 1) - juliaAbel n ((a : ℂ) + (y : ℂ) * I) =
            residual (juliaEval n) (tetration ((a : ℂ) + (y : ℂ) * I)) /
              deriv tetration ((a : ℂ) + (y : ℂ) * I) := by
          unfold juliaAbel residual
          rw [hst.1, hst.2, exp_neg]
          have hdt := h1.2.1
          have hex := exp_ne_zero (tetration ((a : ℂ) + (y : ℂ) * I))
          field_simp [hdt, hex]
        dsimp only
        rw [hstep, norm_mul, norm_div, div_eq_mul_inv]
        have hgy := hg _ (hvert_ball y (abs_le.mpr hyc))
        have hb1 : ‖residual (juliaEval n) (tetration ((a : ℂ) + (y : ℂ) * I))‖ ≤ C_b * r_b ^ n := by
          rw [hgy.2.2.1]; exact hres_b n hn _ (mem_ball_zero_iff.mp hgy.1).le
        have hb2 : ‖deriv tetration ((a : ℂ) + (y : ℂ) * I)‖⁻¹ ≤ B_Jv := by
          rw [← norm_inv]; exact (hM_Jv ⟨y, hyc, rfl⟩).trans (le_max_left _ _)
        have hb3 : ‖pairedKernel τ₀ ((a : ℂ) + (y : ℂ) * I)‖ ≤ B_Kv :=
          hKv_bound τ₀ hτ₀_re hτ₀_im y hyc
        exact mul_le_mul (mul_le_mul hb1 hb2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
          hb3 (norm_nonneg _) (by positivity))
    have hlen : |δ₁ - -δ₁| = 2 * δ₁ := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]
    rw [hlen] at hle
    calc
      _ ≤ C_b * r_b ^ n * B_Jv * B_Kv * (2 * δ₁) := hle
      _ ≤ C_b * (C_g * (n : ℝ) ^ (-cauchyAbelRate)) * B_Jv * B_Kv * (2 * δ₁) := by
          have hgr := hgeom n hn; gcongr
      _ = (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g) * (n : ℝ) ^ (-cauchyAbelRate) := by ring
  -- Combine all three bounds and divide by `‖fullTurn‖ = 2π`
  have hnorm_id := congrArg norm hres_id
  have hft : ‖fullTurn‖ = 2 * Real.pi := by
    dsimp [fullTurn]
    rw [norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hft] at hnorm_id
  have hrhs_le : (2 * Real.pi) * ‖juliaAbel n τ₀ - deriv kneser 1‖ ≤
      (2 * (C_m * C_K) + (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g)) * (n : ℝ) ^ (-cauchyAbelRate) := by
    rw [hnorm_id]
    calc
      ‖_ - _ + I * _‖ ≤ ‖_ - _‖ + ‖I * _‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := by rw [norm_mul, norm_I, one_mul]; gcongr; exact norm_sub_le _ _
      _ ≤ (C_m * C_K * (n : ℝ) ^ (-cauchyAbelRate) + C_m * C_K * (n : ℝ) ^ (-cauchyAbelRate)) +
          (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g) * (n : ℝ) ^ (-cauchyAbelRate) :=
          add_le_add (add_le_add hbot_b htop_b) hvert_b
      _ = _ := by ring
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  calc
    ‖juliaAbel n τ₀ - deriv kneser 1‖
        = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ‖juliaAbel n τ₀ - deriv kneser 1‖) := by
          field_simp [h2pi.ne']
    _ ≤ (2 * Real.pi)⁻¹ *
          ((2 * (C_m * C_K) + (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g)) * (n : ℝ) ^ (-cauchyAbelRate)) :=
        mul_le_mul_of_nonneg_left hrhs_le (inv_nonneg.mpr h2pi.le)
    _ = C_box * (n : ℝ) ^ (-cauchyAbelRate) := by dsimp [C_box]; ring

/-- **Target 3a (Unconditional Complex-Neighborhood Polynomial Convergence Rate):**
There exists a connected open complex neighborhood `U ⊆ ball 0 R` of `[0, 1]` and a constant
`C > 0` such that `‖p_n(z) - P(z)‖ ≤ C * n^(-cauchyAbelRate)` uniformly on `U` for all `n ≥ 1`,
where `cauchyAbelRate = beta upperFixedPoint - 1 - tipLambda.re - 1 / 2 > 2.15`. -/
theorem julia_polynomial_rate :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ U) ∧ U ⊆ ball (0 : ℂ) R ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ U,
        ‖juliaEval n z - P z‖ ≤ C * (n : ℝ) ^ (-cauchyAbelRate) := by
  obtain ⟨s⟩ := exists_weldSystem
  obtain ⟨ρ₀, r_b, hρ₀, hρ₀_lt, hr_b0, hr_b1, g, hg⟩ := s.exists_local_abel_inverse
  -- Find `ε₁ > 0` so `[-1 - ε₁, ε₁] ⊆ (kneser ∘ ofReal) '' (-R, R)`
  have hR1 : 1 < R := upperFixedPoint_spec.one_lt
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, by linarith⟩
  have h1_mem : (1 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR1⟩
  have hneg_mem : (-R / 2 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, by linarith⟩
  have hpos_mem : ((1 + R) / 2 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, by linarith⟩
  have hk_neg : (kneser ((-R / 2 : ℝ) : ℂ)).re < -1 := by
    have hlt := kneser_real_strictMono hneg_mem h0_mem (by linarith)
    simpa [kneser_zero] using hlt
  have hk_pos : 0 < (kneser (((1 + R) / 2 : ℝ) : ℂ)).re := by
    have hlt := kneser_real_strictMono h1_mem hpos_mem (by linarith)
    simpa [kneser_chart.normal] using hlt
  let ε : ℝ := min (min (ρ₀ / 4) (1 / 8 : ℝ))
    (min ((-1 - (kneser ((-R / 2 : ℝ) : ℂ)).re) / 2) ((kneser (((1 + R) / 2 : ℝ) : ℂ)).re / 2))
  have hε_pos : 0 < ε := lt_min (lt_min (by positivity) (by norm_num))
    (lt_min (by linarith) (by linarith))
  have hε_ρ : ε ≤ ρ₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_8 : ε ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hcov_ext : ∀ t ∈ Icc (-1 - ε) ε, ∃ x : ℝ, x ∈ Ioo (-R) R ∧ (kneser (x : ℂ)).re = t := by
    intro t ht
    have hsub : Icc (-R / 2 : ℝ) ((1 + R) / 2) ⊆ Ioo (-R) R := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcont : ContinuousOn (fun x : ℝ => (kneser (x : ℂ)).re) (Icc (-R / 2) ((1 + R) / 2)) := by
      intro x hx
      have hxD : (x : ℂ) ∈ disk upperFixedPoint := by
        change ‖(x : ℂ)‖ < R; rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hsub hx
      exact (continuous_re.continuousAt.comp
        ((kneser_chart.holo _ hxD).continuousAt.comp continuous_ofReal.continuousAt)).continuousWithinAt
    have h1 : (kneser ((-R / 2 : ℝ) : ℂ)).re ≤ t := by
      have : ε ≤ (-1 - (kneser ((-R / 2 : ℝ) : ℂ)).re) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [ht.1]
    have h2 : t ≤ (kneser (((1 + R) / 2 : ℝ) : ℂ)).re := by
      have : ε ≤ (kneser (((1 + R) / 2 : ℝ) : ℂ)).re / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [ht.2]
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc (by linarith : (-R / 2 : ℝ) ≤ (1 + R) / 2)
      hcont ⟨h1, h2⟩
    exact ⟨x, hsub hx, hxe⟩
  obtain ⟨δ_s, hδ_s, hstrip⟩ := exists_tetration_strip hcov_ext
  let δ₁ : ℝ := min (ρ₀ / 4) (δ_s / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (half_pos hδ_s)
  have hδ₁_ρ : δ₁ ≤ ρ₀ / 4 := min_le_left _ _
  have hδ₁_s : δ₁ ≤ δ_s := (min_le_right _ _).trans (half_lt_self hδ_s).le
  -- Box 1: `a₁ = -1 - ε`, integer pole `m₁ = -1`
  obtain ⟨δ₀₁, C₁, hδ₀₁, hδ₀₁_lt, hC₁, hbox1⟩ := juliaAbel_rate_on_box s
    (a := -1 - ε) (ε := ε) (δ₁ := δ₁) (m := -1) (ρ₀ := ρ₀) (r_b := r_b) (g := g)
    hε_pos hδ₁_pos hr_b0 hr_b1 (by push_cast; linarith) (by push_cast; linarith)
    (fun n _ => by simpa using juliaAbel_neg_one n)
    (fun y hy => by
      rw [mem_ball, Complex.dist_eq]
      have hsub : ((-1 - ε : ℝ) : ℂ) + (y : ℂ) * I - (-1 : ℂ) = (-(ε : ℂ)) + (y : ℂ) * I := by
        push_cast; ring
      rw [hsub]
      calc
        ‖-(ε : ℂ) + (y : ℂ) * I‖ ≤ ‖-(ε : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
        _ = ε + |y| := by
            rw [norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε_pos]
        _ < ρ₀ := by linarith)
    hg
    (fun τ hre him => hstrip τ ⟨hre.1, by linarith [hre.2]⟩ (him.trans hδ₁_s))
  -- Box 2: `a₂ = -1 + ε`, integer pole `m₂ = 0`
  obtain ⟨δ₀₂, C₂, hδ₀₂, hδ₀₂_lt, hC₂, hbox2⟩ := juliaAbel_rate_on_box s
    (a := -1 + ε) (ε := ε) (δ₁ := δ₁) (m := 0) (ρ₀ := ρ₀) (r_b := r_b) (g := g)
    hε_pos hδ₁_pos hr_b0 hr_b1 (by push_cast; linarith) (by push_cast; linarith)
    (fun n hn => by simpa using juliaAbel_zero hn)
    (fun y hy => by
      rw [mem_ball, Complex.dist_eq]
      have hsub : ((-1 + ε : ℝ) : ℂ) + (y : ℂ) * I - (-1 : ℂ) = (ε : ℂ) + (y : ℂ) * I := by
        push_cast; ring
      rw [hsub]
      calc
        ‖(ε : ℂ) + (y : ℂ) * I‖ ≤ ‖(ε : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
        _ = ε + |y| := by
            rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε_pos]
        _ < ρ₀ := by linarith)
    hg
    (fun τ hre him => hstrip τ ⟨by linarith [hre.1], by linarith [hre.2]⟩ (him.trans hδ₁_s))
  let δ₀ := min δ₀₁ δ₀₂
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₀₁ hδ₀₂
  have hδ₀_lt : δ₀ < δ₁ := (min_le_left _ _).trans_lt hδ₀₁_lt
  let B_open : Set ℂ := Ioo (-1 - ε / 2) (ε / 2) ×ℂ Ioo (-(δ₀ / 2)) (δ₀ / 2)
  let B_cl : Set ℂ := Icc (-1 - ε / 2) (ε / 2) ×ℂ Icc (-(δ₀ / 2)) (δ₀ / 2)
  have hB_sub : B_open ⊆ B_cl := fun τ hτ => ⟨Ioo_subset_Icc_self hτ.1, Ioo_subset_Icc_self hτ.2⟩
  have hB_strip (τ : ℂ) (hτ : τ ∈ B_cl) :
      AnalyticAt ℂ tetration τ ∧ deriv tetration τ ≠ 0 ∧ tetration τ ∈ ball (0 : ℂ) R :=
    hstrip τ ⟨by linarith [hτ.1.1], by linarith [hτ.1.2]⟩
      ((abs_le.mpr hτ.2).trans (by linarith))
  -- Combine the two boxes to cover `B_cl`
  have habel_cl (n : ℕ) (hn : 1 ≤ n) (τ : ℂ) (hτ : τ ∈ B_cl) :
      ‖juliaAbel n τ - deriv kneser 1‖ ≤ max C₁ C₂ * (n : ℝ) ^ (-cauchyAbelRate) := by
    have him : |τ.im| ≤ δ₀ / 2 := abs_le.mpr hτ.2
    by_cases hre : τ.re ≤ -3 * ε / 2
    · have h1 := hbox1 n hn τ ⟨by linarith [hτ.1.1], by linarith⟩
        (him.trans (by linarith [min_le_left δ₀₁ δ₀₂]))
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have h2 := hbox2 n hn τ ⟨by linarith, by linarith [hτ.1.2]⟩
        (him.trans (by linarith [min_le_right δ₀₁ δ₀₂]))
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  -- Identity theorem: `kneser (tetration τ) = τ` on `B_open`
  have hB_open_isOpen : IsOpen B_open := isOpen_Ioo.reProdIm isOpen_Ioo
  have hB_open_conv : Convex ℝ B_open := by
    intro x hx y hy a b ha hb hab
    exact ⟨by change (a • x + b • y).re ∈ Ioo (-1 - ε / 2) (ε / 2)
              simpa only [add_re, smul_re, smul_eq_mul] using
                convex_Ioo (-1 - ε / 2) (ε / 2) hx.1 hy.1 ha hb hab,
           by change (a • x + b • y).im ∈ Ioo (-(δ₀ / 2)) (δ₀ / 2)
              simpa only [add_im, smul_im, smul_eq_mul] using
                convex_Ioo (-(δ₀ / 2)) (δ₀ / 2) hx.2 hy.2 ha hb hab⟩
  have hkT_eq : EqOn (fun τ => kneser (tetration τ)) id B_open := by
    have hF : AnalyticOnNhd ℂ (fun τ => kneser (tetration τ)) B_open := fun τ hτ =>
      (kneser_chart.holo _ (mem_ball_zero_iff.mp (hB_strip τ (hB_sub hτ)).2.2)).comp
        (hB_strip τ (hB_sub hτ)).1
    have hG : AnalyticOnNhd ℂ id B_open := fun _ _ => analyticAt_id
    have hm1_in : (-1 : ℂ) ∈ B_open :=
      ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    have hev : (fun τ => kneser (tetration τ)) =ᶠ[𝓝 (-1 : ℂ)] id := by
      filter_upwards [ball_mem_nhds (-1 : ℂ) hρ₀] with τ hτ
      have hgt := hg τ hτ
      rw [hgt.2.2.1, hgt.2.1]; rfl
    exact hF.eqOn_of_preconnected_of_eventuallyEq hG hB_open_conv.isPreconnected hm1_in hev
  -- Bound `‖deriv tetration τ‖` on compact `B_cl`
  have hDT_cont : ContinuousOn (fun τ => ‖deriv tetration τ‖) B_cl := fun τ hτ =>
    (hB_strip τ hτ).1.deriv.continuousAt.norm.continuousWithinAt
  obtain ⟨M_T, hM_T⟩ := (isCompact_Icc.reProdIm isCompact_Icc).bddAbove_image hDT_cont
  let B_T := max M_T 1
  have hB_T : 0 < B_T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let U : Set ℂ := tetration '' B_open
  refine ⟨U, ?_, ?_, ?_, ?_, B_T * max C₁ C₂, mul_pos hB_T (lt_of_lt_of_le hC₁ (le_max_left _ _)),
    fun n hn z hz => ?_⟩
  · -- `IsOpen U` via local inverse function theorem at every `τ ∈ B_open`
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨τ, hτ, rfl⟩
    have hTa := (hB_strip τ (hB_sub hτ)).1
    have hTd := (hB_strip τ (hB_sub hτ)).2.1
    have hstrict : HasStrictDerivAt tetration (deriv tetration τ) τ :=
      ((hTa.contDiffAt (n := 2)).hasStrictDerivAt (by norm_num)).congr_deriv
        hTa.differentiableAt.hasDerivAt.deriv.symm
    let e := (hstrict.hasStrictFDerivAt_equiv hTd).toOpenPartialHomeomorph tetration
    have hτ_src : τ ∈ e.source :=
      (hstrict.hasStrictFDerivAt_equiv hTd).mem_toOpenPartialHomeomorph_source
    have hTτ_tgt : tetration τ ∈ e.target := e.map_source hτ_src
    have hsymm_cont : ContinuousAt e.symm (tetration τ) :=
      (e.continuousOn_symm _ hTτ_tgt).continuousAt (e.open_target.mem_nhds hTτ_tgt)
    have hsymm_val : e.symm (tetration τ) = τ := e.left_inv hτ_src
    have hmem : ∀ᶠ w in 𝓝 (tetration τ), w ∈ e.target ∧ e.symm w ∈ B_open :=
      Filter.Eventually.and (e.open_target.mem_nhds hTτ_tgt)
        (hsymm_cont.eventually (by rw [hsymm_val]; exact hB_open_isOpen.mem_nhds hτ))
    filter_upwards [hmem] with w hw
    exact ⟨e.symm w, hw.2, e.right_inv hw.1⟩
  · -- `IsPreconnected U`
    exact hB_open_conv.isPreconnected.image tetration
      (fun τ hτ => (hB_strip τ (hB_sub hτ)).1.continuousAt.continuousWithinAt)
  · -- `[0, 1] ⊆ U`
    intro x hx
    have hx_Ioo : x ∈ Ioo (-R) R := ⟨by linarith [hx.1], hx.2.trans_lt hR1⟩
    have hre_ge : -1 ≤ (kneser (x : ℂ)).re := by
      have := (kneser_real_strictMono.le_iff_le h0_mem hx_Ioo).mpr hx.1
      simpa [kneser_zero] using this
    have hre_le : (kneser (x : ℂ)).re ≤ 0 := by
      have := (kneser_real_strictMono.le_iff_le hx_Ioo h1_mem).mpr hx.2
      simpa [kneser_chart.normal] using this
    have hk_in : kneser (x : ℂ) ∈ B_open :=
      ⟨⟨by linarith, by linarith⟩,
        ⟨by change -(δ₀ / 2) < (kneser (x : ℂ)).im; rw [kneser_real_im_zero hx_Ioo]; linarith,
         by change (kneser (x : ℂ)).im < δ₀ / 2; rw [kneser_real_im_zero hx_Ioo]; linarith⟩⟩
    exact ⟨kneser (x : ℂ), hk_in, (tetration_analyticAt_real hx_Ioo).2.1⟩
  · -- `U ⊆ ball 0 R`
    rintro z ⟨τ, hτ, rfl⟩
    exact (hB_strip τ (hB_sub hτ)).2.2
  · -- Uniform polynomial bound on `U`
    obtain ⟨τ, hτ, rfl⟩ := hz
    have hTa := (hB_strip τ (hB_sub hτ)).1
    have hTd := (hB_strip τ (hB_sub hτ)).2.1
    have hTz := (hB_strip τ (hB_sub hτ)).2.2
    have hchain : deriv kneser (tetration τ) * deriv tetration τ = 1 := by
      have hev : (fun u => kneser (tetration u)) =ᶠ[𝓝 τ] id := by
        filter_upwards [hB_open_isOpen.mem_nhds hτ] with u hu using hkT_eq hu
      have hc := ((kneser_chart.holo _ (mem_ball_zero_iff.mp hTz)).differentiableAt.hasDerivAt.comp
        τ hTa.differentiableAt.hasDerivAt).congr_of_eventuallyEq hev.symm
      simpa [deriv_id] using hc.deriv.symm
    have hdk_ne : deriv kneser (tetration τ) ≠ 0 :=
      kneser_chart.conformal _ (mem_ball_zero_iff.mp hTz)
    have hdiff : juliaEval n (tetration τ) - P (tetration τ) =
        deriv tetration τ * (juliaAbel n τ - deriv kneser 1) := by
      unfold juliaAbel P target
      have hinv : (deriv kneser (tetration τ))⁻¹ = deriv tetration τ :=
        (eq_inv_of_mul_eq_one_right hchain).symm
      rw [div_eq_mul_inv (deriv kneser 1), hinv]
      field_simp [hTd]
    rw [hdiff, norm_mul]
    have h1 : ‖deriv tetration τ‖ ≤ B_T :=
      (hM_T ⟨τ, hB_sub hτ, rfl⟩).trans (le_max_left _ _)
    have h2 := habel_cl n hn τ (hB_sub hτ)
    calc
      ‖deriv tetration τ‖ * ‖juliaAbel n τ - deriv kneser 1‖
          ≤ B_T * (max C₁ C₂ * (n : ℝ) ^ (-cauchyAbelRate)) :=
          mul_le_mul h1 h2 (norm_nonneg _) hB_T.le
      _ = (B_T * max C₁ C₂) * (n : ℝ) ^ (-cauchyAbelRate) := by ring

/-- **Target 3b (Unconditional Uniform Polynomial Convergence Rate on `[0, 1]`):** -/
theorem julia_interval_polynomial_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖juliaEval n (x : ℂ) - P (x : ℂ)‖ ≤ C * (n : ℝ) ^ (-cauchyAbelRate) := by
  obtain ⟨U, _, _, hIcc, _, C, hC, hbound⟩ := julia_polynomial_rate
  exact ⟨C, hC, fun n hn x hx => hbound n hn (x : ℂ) (hIcc x hx)⟩

/-- **Target 3c (Unconditional Polynomial Convergence Rate for Every Fixed Taylor Coefficient):** -/
theorem julia_coeff_polynomial_rate (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(juliaPoly n).coeff j - iteratedDeriv j P 0 / (j.factorial : ℂ)‖ ≤
        C * (n : ℝ) ^ (-cauchyAbelRate) := by
  obtain ⟨U, hU_open, _, hIcc, hU_ball, C, hC, hbound⟩ := julia_polynomial_rate
  have h0U : (0 : ℂ) ∈ U := hIcc 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds h0U)
  let r₀ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  have hcb_sub : closedBall (0 : ℂ) r₀ ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  refine ⟨C / r₀ ^ j, div_pos hC (pow_pos hr₀ j), fun n hn => ?_⟩
  let g : ℂ → ℂ := fun z => juliaEval n z - P z
  let f : ℂ → ℂ := fun w => g ((r₀ : ℂ) * w)
  have hg_ana (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r₀) : AnalyticAt ℂ g z :=
    (juliaEval_analyticAt n z).sub (P_analytic z (hU_ball (hcb_sub hz)))
  have hf_diff : DifferentiableOn ℂ f (closedBall (0 : ℂ) 1) := by
    intro w hw
    have hzw : (r₀ : ℂ) * w ∈ closedBall (0 : ℂ) r₀ := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
      exact mul_le_of_le_one_right hr₀.le (mem_closedBall_zero_iff.mp hw)
    exact ((hg_ana _ hzw).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl).differentiableAt.differentiableWithinAt
  have hf_bound : ∀ w ∈ sphere (0 : ℂ) 1, ‖f w‖ ≤ C * (n : ℝ) ^ (-cauchyAbelRate) := by
    intro w hw
    have hzw : (r₀ : ℂ) * w ∈ closedBall (0 : ℂ) r₀ := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le,
        mem_sphere_zero_iff_norm.mp hw, mul_one]
    exact hbound n hn _ (hcb_sub hzw)
  have htc := norm_taylorCoeff_le_on_unitCircle hf_diff hf_bound j
  have hg_iter_ana : ∀ k : ℕ, ∀ z ∈ ball (0 : ℂ) r, AnalyticAt ℂ (iteratedDeriv k g) z := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simpa only [iteratedDeriv_zero] using (juliaEval_analyticAt n z).sub (P_analytic z (hU_ball (hball hz)))
    | succ k ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      exact (ih z hz).deriv
  have hscale : iteratedDeriv j f 0 = (r₀ : ℂ) ^ j * iteratedDeriv j g 0 := by
    have hscale_all : ∀ k : ℕ, ∀ w : ℂ, w ∈ ball (0 : ℂ) 1 →
        iteratedDeriv k f w = (r₀ : ℂ) ^ k * iteratedDeriv k g ((r₀ : ℂ) * w) := by
      intro k
      induction k with
      | zero => intro w _; simp [f]
      | succ k ih =>
        intro w hw
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        have hev : iteratedDeriv k f =ᶠ[𝓝 w] fun u => (r₀ : ℂ) ^ k * iteratedDeriv k g ((r₀ : ℂ) * u) := by
          filter_upwards [isOpen_ball.mem_nhds hw] with u hu using ih u hu
        have hzw : (r₀ : ℂ) * w ∈ ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
          exact (mul_le_of_le_one_right hr₀.le (mem_ball_zero_iff.mp hw).le).trans_lt (half_lt_self hr)
        have hgd : DifferentiableAt ℂ (iteratedDeriv k g) ((r₀ : ℂ) * w) :=
          (hg_iter_ana k _ hzw).differentiableAt
        have hd : HasDerivAt (fun u => (r₀ : ℂ) ^ k * iteratedDeriv k g ((r₀ : ℂ) * u))
            ((r₀ : ℂ) ^ k * (deriv (iteratedDeriv k g) ((r₀ : ℂ) * w) * (r₀ : ℂ))) w :=
          (hgd.hasDerivAt.comp w (by simpa only [mul_one] using (hasDerivAt_id' w).const_mul (r₀ : ℂ))).const_mul _
        rw [hev.deriv_eq, hd.deriv, pow_succ]; ring
    simpa using hscale_all j 0 (mem_ball_self zero_lt_one)
  have hgsub : iteratedDeriv j g 0 = iteratedDeriv j (juliaEval n) 0 - iteratedDeriv j P 0 :=
    iteratedDeriv_sub (juliaEval_analyticAt n 0).contDiffAt
      (P_analytic 0 (hU_ball h0U)).contDiffAt
  have hpoly : iteratedDeriv j (juliaEval n) 0 / (j.factorial : ℂ) = (juliaPoly n).coeff j := by
    have h1 : ∀ k : ℕ, iteratedDeriv k (juliaPoly n).eval = (Polynomial.derivative^[k] (juliaPoly n)).eval := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
        exact funext fun _ => (Polynomial.derivative^[k] (juliaPoly n)).deriv
    change iteratedDeriv j (juliaPoly n).eval 0 / (j.factorial : ℂ) = (juliaPoly n).coeff j
    rw [h1 j]
    change (Polynomial.derivative^[j] (juliaPoly n)).eval 0 / (j.factorial : ℂ) = (juliaPoly n).coeff j
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative,
      Nat.zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    exact (div_eq_iff hj).mpr (mul_comm _ _)
  rw [hscale, mul_div_assoc, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀.le,
    hgsub, sub_div, hpoly] at htc
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr₀ j), mul_comm _ (r₀ ^ j)]
  exact htc

/-! ## Section 7: Reconstructed Kneser Real Tetration Polynomial Convergence Rate -/

private theorem abs_log_sub_log_le {m u v : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |Real.log u - Real.log v| ≤ m⁻¹ * |u - v| := by
  have hle (a b : ℝ) (ha : m ≤ a) (hab : a ≤ b) :
      Real.log b - Real.log a ≤ m⁻¹ * (b - a) := by
    have ha0 : 0 < a := hm.trans_le ha
    have hb0 : 0 < b := ha0.trans_le hab
    rw [← Real.log_div hb0.ne' ha0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have h2 : b / a - 1 = a⁻¹ * (b - a) := by field_simp [ha0.ne']
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hm ha) (sub_nonneg.mpr hab))
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hm.trans_le hu) huv)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
    exact hle u v hu huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hm.trans_le hv) hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hle v u hv hvu

private theorem abs_exp_sub_exp_le {M a b : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have hle (u v : ℝ) (hv : v ≤ M) (huv : u ≤ v) :
      Real.exp v - Real.exp u ≤ Real.exp M * (v - u) := by
    have hftc : ∫ t in u..v, Real.exp t = Real.exp v - Real.exp u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_exp t)
        Real.continuous_exp.continuousOn.intervalIntegrable
    rw [← hftc]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) huv
      Real.continuous_exp.continuousOn.intervalIntegrable
      continuousOn_const.intervalIntegrable
      (fun t ht => Real.exp_le_exp.mpr (ht.2.trans hv))
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hle a b hb hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle b a ha hba

private theorem iterate_exp_lipschitz (K : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ k ≤ K, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |Real.exp^[k] u - Real.exp^[k] v| ≤ L * |u - v| := by
  have hexp_mono (k : ℕ) : Monotone (Real.exp^[k]) := by
    induction k with
    | zero => exact monotone_id
    | succ k ih =>
      intro a b hab
      simp only [Function.iterate_succ_apply']
      exact Real.exp_le_exp.mpr (ih hab)
  have hexp_ge_one (k : ℕ) : 1 ≤ Real.exp (Real.exp^[k] 1) := by
    apply Real.one_le_exp
    have h0 : (0 : ℝ) ≤ Real.exp^[k] 1 := by
      induction k with
      | zero => norm_num
      | succ k _ => simp only [Function.iterate_succ_apply']; exact (Real.exp_pos _).le
    exact h0
  induction K with
  | zero =>
    refine ⟨1, zero_lt_one, fun k hk u _ v _ => ?_⟩
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0; simp
  | succ K ih =>
    obtain ⟨L, hL, hL_bound⟩ := ih
    let L' := Real.exp (Real.exp^[K] 1) * L
    have hL'_pos : 0 < L' := mul_pos (Real.exp_pos _) hL
    have hL_le : L ≤ L' := le_mul_of_one_le_left hL.le (hexp_ge_one K)
    refine ⟨L', hL'_pos, fun k hk u hu v hv => ?_⟩
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact (hL_bound k (Nat.lt_succ_iff.mp hlt) u hu v hv).trans
        (mul_le_mul_of_nonneg_right hL_le (abs_nonneg _))
    · simp only [Function.iterate_succ_apply']
      have hu_le : Real.exp^[K] u ≤ Real.exp^[K] 1 := hexp_mono K hu.2
      have hv_le : Real.exp^[K] v ≤ Real.exp^[K] 1 := hexp_mono K hv.2
      calc
        |Real.exp (Real.exp^[K] u) - Real.exp (Real.exp^[K] v)|
            ≤ Real.exp (Real.exp^[K] 1) * |Real.exp^[K] u - Real.exp^[K] v| :=
            abs_exp_sub_exp_le hu_le hv_le
        _ ≤ Real.exp (Real.exp^[K] 1) * (L * |u - v|) :=
            mul_le_mul_of_nonneg_left (hL_bound K le_rfl u hu v hv) (Real.exp_pos _).le
        _ = L' * |u - v| := by dsimp [L']; ring

/-- Quantitative polynomial convergence rate for the inverse coordinate `root (coord (poly n))`
uniformly on `[0, 1]`. -/
theorem root_polynomial_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ h ∈ Icc (0 : ℝ) 1,
      |Reconstruction.root (Reconstruction.coord (Reconstruction.poly n)) h -
        Reconstruction.root (fun x => Reconstruction.abel x + 1) h| ≤
        C * (n : ℝ) ^ (-cauchyAbelRate) := by
  obtain ⟨C₀, hC₀, hrate⟩ := julia_interval_polynomial_rate
  have hJ_disk (x : ℝ) (hx : x ∈ Reconstruction.J) : (x : ℂ) ∈ disk upperFixedPoint := by
    change ‖(x : ℂ)‖ < R
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.trans_lt upperFixedPoint_spec.one_lt
  have hJ_Ioo (x : ℝ) (hx : x ∈ Reconstruction.J) : x ∈ Ioo (-R) R :=
    ⟨by linarith [hx.1, upperFixedPoint_spec.one_lt], hx.2.trans_lt upperFixedPoint_spec.one_lt⟩
  have hfield_cont : ContinuousOn Reconstruction.field Reconstruction.J := by
    intro x hx
    exact (Complex.continuous_re.continuousAt.comp
      ((P_analytic _ (mem_ball_zero_iff.mpr (hJ_disk x hx))).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨m_f, hm_f, hm_f_le⟩ := isCompact_Icc.exists_forall_le' hfield_cont
    (fun x hx => Reconstruction.field_pos x hx)
  have hslope_cont : ContinuousOn Reconstruction.slope Reconstruction.J := by
    intro x hx
    exact (Complex.continuous_re.continuousAt.comp
      ((kneser_chart.holo _ (hJ_disk x hx)).deriv.continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨s₀, hs₀, hs₀_le⟩ := isCompact_Icc.exists_forall_le' hslope_cont
    (fun x hx => kneser_real_deriv_pos (hJ_Ioo x hx))
  have hM1_eq : Reconstruction.mass Reconstruction.field 1 = (Reconstruction.slope 1)⁻¹ := by
    have h1 := Reconstruction.mass_exact 1 (right_mem_Icc.mpr zero_le_one)
    have ha1 : Reconstruction.abel 1 = 0 := by simp [Reconstruction.abel, kneser_chart.normal]
    rw [ha1, zero_add, one_div] at h1
    exact h1
  have hM1_pos : 0 < Reconstruction.mass Reconstruction.field 1 := by
    rw [hM1_eq]; exact inv_pos.mpr (hs₀.trans_le (hs₀_le 1 (right_mem_Icc.mpr zero_le_one)))
  let M₁ := Reconstruction.mass Reconstruction.field 1
  let C_mass := 2 * C₀ / m_f ^ 2
  have hC_mass : 0 < C_mass := by dsimp [C_mass]; positivity
  let C_coord := 4 * C_mass / M₁
  have hC_coord : 0 < C_coord := by dsimp [C_coord]; positivity
  let C_root := C_coord / s₀
  have hC_root : 0 < C_root := div_pos hC_coord hs₀
  -- Rate tends to 0 so denominators stay bounded below eventually
  have htend0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-cauchyAbelRate)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (harmonicRate_pos le_rfl)).comp tendsto_natCast_atTop_atTop
  have hev_f : ∀ᶠ n : ℕ in atTop, C₀ * (n : ℝ) ^ (-cauchyAbelRate) ≤ m_f / 2 := by
    have h := (htend0.const_mul C₀).eventually (Iio_mem_nhds (by rw [mul_zero]; exact half_pos hm_f))
    exact h.mono fun n hn => hn.le
  have hev_M : ∀ᶠ n : ℕ in atTop, C_mass * (n : ℝ) ^ (-cauchyAbelRate) ≤ M₁ / 2 := by
    have h := (htend0.const_mul C_mass).eventually (Iio_mem_nhds (by rw [mul_zero]; exact half_pos hM1_pos))
    exact h.mono fun n hn => hn.le
  -- Lower bound `s₀ * |y - x| ≤ |(abel y + 1) - (abel x + 1)|` on `J`
  have habel_lip (x y : ℝ) (hx : x ∈ Reconstruction.J) (hy : y ∈ Reconstruction.J) :
      s₀ * |y - x| ≤ |(Reconstruction.abel y + 1) - (Reconstruction.abel x + 1)| := by
    have hderiv (t : ℝ) (ht : t ∈ Reconstruction.J) :
        HasDerivAt Reconstruction.abel (Reconstruction.slope t) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        (kneser_chart.holo _ (hJ_disk t ht)).differentiableAt.hasDerivAt.comp_ofReal
    have hinc (u v : ℝ) (hu : u ∈ Reconstruction.J) (hv : v ∈ Reconstruction.J) (huv : u ≤ v) :
        s₀ * (v - u) ≤ Reconstruction.abel v - Reconstruction.abel u := by
      have hsub : Icc u v ⊆ Reconstruction.J := Icc_subset_Icc hu.1 hv.2
      have hftc : ∫ t in u..v, Reconstruction.slope t =
          Reconstruction.abel v - Reconstruction.abel u :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hderiv t (hsub (by rwa [uIcc_of_le huv] at ht)))
          (hslope_cont.mono (by rwa [uIcc_of_le huv])).intervalIntegrable
      rw [← hftc]
      have hmono := intervalIntegral.integral_mono_on (μ := volume) huv
        continuousOn_const.intervalIntegrable
        (hslope_cont.mono (by rwa [uIcc_of_le huv])).intervalIntegrable
        (fun t ht => hs₀_le t (hsub ht))
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
    rw [add_sub_add_right_eq_sub]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact (hinc x y hx hy hxy).trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub, abs_sub_comm]
      exact (hinc y x hy hx hyx).trans (le_abs_self _)
  refine ⟨C_root, hC_root, ?_⟩
  filter_upwards [eventually_ge_atTop 1, Reconstruction.eventual_coord, hev_f, hev_M]
    with n hn hcoord_n hf_n hM_n h hh
  have hpoly_diff (x : ℝ) (hx : x ∈ Reconstruction.J) :
      |Reconstruction.poly n x - Reconstruction.field x| ≤ C₀ * (n : ℝ) ^ (-cauchyAbelRate) := by
    have h1 := hrate n hn x hx
    have hre : Reconstruction.poly n x - Reconstruction.field x =
        (juliaEval n (x : ℂ) - P (x : ℂ)).re := by simp [Reconstruction.poly, Reconstruction.field]
    rw [hre]
    exact (Complex.abs_re_le_norm _).trans h1
  have hpoly_lo (x : ℝ) (hx : x ∈ Reconstruction.J) : m_f / 2 ≤ Reconstruction.poly n x := by
    have h1 := abs_le.mp (hpoly_diff x hx)
    linarith [hm_f_le x hx]
  have hinv_diff (x : ℝ) (hx : x ∈ Reconstruction.J) :
      |(Reconstruction.poly n x)⁻¹ - (Reconstruction.field x)⁻¹| ≤
        C_mass * (n : ℝ) ^ (-cauchyAbelRate) := by
    have hp_pos : 0 < Reconstruction.poly n x := (half_pos hm_f).trans_le (hpoly_lo x hx)
    have hf_pos : 0 < Reconstruction.field x := hm_f.trans_le (hm_f_le x hx)
    have heq : (Reconstruction.poly n x)⁻¹ - (Reconstruction.field x)⁻¹ =
        (Reconstruction.field x - Reconstruction.poly n x) /
          (Reconstruction.poly n x * Reconstruction.field x) := by
      field_simp [hp_pos.ne', hf_pos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hp_pos hf_pos), abs_sub_comm]
    have hden : m_f ^ 2 / 2 ≤ Reconstruction.poly n x * Reconstruction.field x := by
      have hmul := mul_le_mul (hpoly_lo x hx) (hm_f_le x hx) hm_f.le hp_pos.le
      linarith [sq m_f]
    calc
      |Reconstruction.poly n x - Reconstruction.field x| /
          (Reconstruction.poly n x * Reconstruction.field x)
          ≤ (C₀ * (n : ℝ) ^ (-cauchyAbelRate)) / (m_f ^ 2 / 2) :=
          div_le_div₀ (by positivity) (hpoly_diff x hx) (by positivity) hden
      _ = C_mass * (n : ℝ) ^ (-cauchyAbelRate) := by dsimp [C_mass]; ring
  have hmass_diff (x : ℝ) (hx : x ∈ Reconstruction.J) :
      |Reconstruction.mass (Reconstruction.poly n) x -
        Reconstruction.mass Reconstruction.field x| ≤ C_mass * (n : ℝ) ^ (-cauchyAbelRate) := by
    have hp_cont : ContinuousOn (fun t => (Reconstruction.poly n t)⁻¹) (uIcc 0 x) := by
      rw [uIcc_of_le hx.1]
      have hpc : Continuous (Reconstruction.poly n) := by unfold Reconstruction.poly juliaEval; fun_prop
      exact hpc.continuousOn.inv₀ fun t ht => ((half_pos hm_f).trans_le
        (hpoly_lo t ⟨ht.1, ht.2.trans hx.2⟩)).ne'
    have hf_cont : ContinuousOn (fun t => (Reconstruction.field t)⁻¹) (uIcc 0 x) := by
      rw [uIcc_of_le hx.1]
      exact (hfield_cont.mono (Icc_subset_Icc le_rfl hx.2)).inv₀ fun t ht =>
        (Reconstruction.field_pos t ⟨ht.1, ht.2.trans hx.2⟩).ne'
    rw [Reconstruction.mass, Reconstruction.mass,
      ← intervalIntegral.integral_sub hp_cont.intervalIntegrable hf_cont.intervalIntegrable]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => (Reconstruction.poly n t)⁻¹ - (Reconstruction.field t)⁻¹)
      (a := 0) (b := x) (C := C_mass * (n : ℝ) ^ (-cauchyAbelRate)) (by
        intro t ht
        rw [uIoc_of_le hx.1] at ht
        simpa only [Real.norm_eq_abs] using hinv_diff t ⟨ht.1.le, ht.2.trans hx.2⟩)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hle
    exact hle.trans (mul_le_of_le_one_right (by positivity) hx.2)
  have hmass_field_le (x : ℝ) (hx : x ∈ Reconstruction.J) :
      |Reconstruction.mass Reconstruction.field x| ≤ M₁ := by
    have hme := Reconstruction.mass_exact x hx
    have hax : Reconstruction.abel x + 1 ∈ Reconstruction.J := by
      have hce := Reconstruction.coord_exact hx
      have heq := hme
      rw [Reconstruction.coord] at hce
      have h0 : Reconstruction.abel 0 = -1 := by simp [Reconstruction.abel, kneser_zero]
      have h1 : Reconstruction.abel 1 = 0 := by simp [Reconstruction.abel, kneser_chart.normal]
      have hlo : Reconstruction.abel 0 ≤ Reconstruction.abel x :=
        kneser_real_strictMono.monotoneOn (hJ_Ioo 0 (left_mem_Icc.mpr zero_le_one)) (hJ_Ioo x hx) hx.1
      have hhi : Reconstruction.abel x ≤ Reconstruction.abel 1 :=
        kneser_real_strictMono.monotoneOn (hJ_Ioo x hx) (hJ_Ioo 1 (right_mem_Icc.mpr zero_le_one)) hx.2
      exact ⟨by linarith, by linarith⟩
    rw [hme, abs_of_nonneg (div_nonneg hax.1 (hs₀.trans_le (hs₀_le 1 (right_mem_Icc.mpr zero_le_one))).le)]
    change (Reconstruction.abel x + 1) / Reconstruction.slope 1 ≤ M₁
    rw [show M₁ = (Reconstruction.slope 1)⁻¹ from hM1_eq, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (hs₀.trans_le (hs₀_le 1 (right_mem_Icc.mpr zero_le_one))).le) hax.2
  have hcoord_diff (x : ℝ) (hx : x ∈ Reconstruction.J) :
      |Reconstruction.coord (Reconstruction.poly n) x - (Reconstruction.abel x + 1)| ≤
        C_coord * (n : ℝ) ^ (-cauchyAbelRate) := by
    have hce : Reconstruction.coord Reconstruction.field x = Reconstruction.abel x + 1 :=
      Reconstruction.coord_exact hx
    rw [← hce, Reconstruction.coord, Reconstruction.coord]
    have hm1_diff := hmass_diff 1 (right_mem_Icc.mpr zero_le_one)
    have hm1_lo : M₁ / 2 ≤ Reconstruction.mass (Reconstruction.poly n) 1 := by
      have := abs_le.mp hm1_diff; linarith
    have hm1_pos : 0 < Reconstruction.mass (Reconstruction.poly n) 1 := (half_pos hM1_pos).trans_le hm1_lo
    have hM1_ne : M₁ ≠ 0 := hM1_pos.ne'
    have heq : Reconstruction.mass (Reconstruction.poly n) x / Reconstruction.mass (Reconstruction.poly n) 1 -
        Reconstruction.mass Reconstruction.field x / M₁ =
        ((Reconstruction.mass (Reconstruction.poly n) x - Reconstruction.mass Reconstruction.field x) * M₁ +
          Reconstruction.mass Reconstruction.field x *
            (M₁ - Reconstruction.mass (Reconstruction.poly n) 1)) /
          (Reconstruction.mass (Reconstruction.poly n) 1 * M₁) := by
      field_simp [hm1_pos.ne', hM1_ne]
      ring
    rw [heq, abs_div, abs_of_pos (mul_pos hm1_pos hM1_pos)]
    have hnum : |(Reconstruction.mass (Reconstruction.poly n) x - Reconstruction.mass Reconstruction.field x) * M₁ +
        Reconstruction.mass Reconstruction.field x * (M₁ - Reconstruction.mass (Reconstruction.poly n) 1)| ≤
        2 * M₁ * (C_mass * (n : ℝ) ^ (-cauchyAbelRate)) := by
      calc
        _ ≤ |(Reconstruction.mass (Reconstruction.poly n) x - Reconstruction.mass Reconstruction.field x) * M₁| +
            |Reconstruction.mass Reconstruction.field x * (M₁ - Reconstruction.mass (Reconstruction.poly n) 1)| :=
            abs_add_le _ _
        _ = |Reconstruction.mass (Reconstruction.poly n) x - Reconstruction.mass Reconstruction.field x| * M₁ +
            |Reconstruction.mass Reconstruction.field x| *
              |Reconstruction.mass (Reconstruction.poly n) 1 - M₁| := by
            rw [abs_mul, abs_mul, abs_of_pos hM1_pos, abs_sub_comm M₁]
        _ ≤ (C_mass * (n : ℝ) ^ (-cauchyAbelRate)) * M₁ +
            M₁ * (C_mass * (n : ℝ) ^ (-cauchyAbelRate)) :=
            add_le_add (mul_le_mul_of_nonneg_right (hmass_diff x hx) hM1_pos.le)
              (mul_le_mul (hmass_field_le x hx) hm1_diff (abs_nonneg _) hM1_pos.le)
        _ = 2 * M₁ * (C_mass * (n : ℝ) ^ (-cauchyAbelRate)) := by ring
    have hden : M₁ ^ 2 / 2 ≤ Reconstruction.mass (Reconstruction.poly n) 1 * M₁ := by
      have := mul_le_mul_of_nonneg_right hm1_lo hM1_pos.le
      linarith [sq M₁]
    calc
      _ ≤ (2 * M₁ * (C_mass * (n : ℝ) ^ (-cauchyAbelRate))) / (M₁ ^ 2 / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = C_coord * (n : ℝ) ^ (-cauchyAbelRate) := by
          dsimp [C_coord]; field_simp [hM1_pos.ne']; ring
  obtain ⟨hxn_mem, hxn_eq⟩ := hcoord_n.solve hh
  obtain ⟨hx_mem, hx_eq⟩ := Reconstruction.exact_coord.solve hh
  let xn := Reconstruction.root (Reconstruction.coord (Reconstruction.poly n)) h
  let x0 := Reconstruction.root (fun x => Reconstruction.abel x + 1) h
  have hlip : s₀ * |xn - x0| ≤ |(Reconstruction.abel xn + 1) - (Reconstruction.abel x0 + 1)| :=
    habel_lip x0 xn hx_mem hxn_mem
  have hrhs_eq : (Reconstruction.abel xn + 1) - (Reconstruction.abel x0 + 1) =
      (Reconstruction.abel xn + 1) - Reconstruction.coord (Reconstruction.poly n) xn := by
    change (Reconstruction.abel xn + 1) - (Reconstruction.abel x0 + 1) = _
    rw [hx_eq, hxn_eq]
  rw [hrhs_eq, abs_sub_comm (Reconstruction.abel xn + 1)] at hlip
  have hle : s₀ * |xn - x0| ≤ C_coord * (n : ℝ) ^ (-cauchyAbelRate) :=
    hlip.trans (hcoord_diff xn hxn_mem)
  change |xn - x0| ≤ C_root * (n : ℝ) ^ (-cauchyAbelRate)
  rw [show C_root * (n : ℝ) ^ (-cauchyAbelRate) = (C_coord * (n : ℝ) ^ (-cauchyAbelRate)) / s₀ by
    dsimp [C_root]; ring, le_div_iff₀ hs₀, mul_comm]
  exact hle

/-- **Target 4 (Unconditional Kneser Real Tetration Polynomial Convergence Rate):**
For every compact subset `H ⊆ (-2, ∞)`, there exists a constant `C > 0` such that
eventually `|Reconstruction.Tn n h - Reconstruction.T h| ≤ C * n^(-cauchyAbelRate)`
uniformly for all `h ∈ H`, where `cauchyAbelRate = beta upperFixedPoint - 1 - tipLambda.re - 1 / 2 > 2.15`. -/
theorem tetration_polynomial_rate (H : Set ℝ) (hH_comp : IsCompact H) (hH_sub : H ⊆ Ioi (-2 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ h ∈ H,
      |Reconstruction.Tn n h - Reconstruction.T h| ≤ C * (n : ℝ) ^ (-cauchyAbelRate) := by
  obtain ⟨C_r, hC_r, hroot_rate⟩ := root_polynomial_rate
  by_cases hH_emp : H = ∅
  · subst hH_emp
    exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ hh => hh.elim⟩
  have hH_ne : H.Nonempty := Set.nonempty_iff_ne_empty.mpr hH_emp
  obtain ⟨a, ha, ha_le⟩ := hH_comp.exists_forall_le' continuousOn_id
    (show ∀ x ∈ H, -2 < id x from fun x hx => hH_sub hx)
  obtain ⟨b, hb_ge⟩ := hH_comp.bddAbove
  let d : ℝ := min (a + 2) 1
  have hd_pos : 0 < d := lt_min (by linarith) zero_lt_one
  have hd_J : d ∈ Reconstruction.J := ⟨hd_pos.le, min_le_right _ _⟩
  let m : ℝ := Reconstruction.root (fun x => Reconstruction.abel x + 1) d / 2
  have hm_pos : 0 < m := half_pos (Reconstruction.exact_coord.root_pos hd_J hd_pos)
  let K_max : ℕ := ⌊b + 1⌋₊
  obtain ⟨L_exp, hL_exp, hL_bound⟩ := iterate_exp_lipschitz K_max
  let C_H : ℝ := max (m⁻¹ * C_r) (L_exp * C_r)
  have hC_H : 0 < C_H := lt_of_lt_of_le (mul_pos (inv_pos.mpr hm_pos) hC_r) (le_max_left _ _)
  have htend0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-cauchyAbelRate)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (harmonicRate_pos le_rfl)).comp tendsto_natCast_atTop_atTop
  have hev_m : ∀ᶠ n : ℕ in atTop, C_r * (n : ℝ) ^ (-cauchyAbelRate) ≤ m := by
    have h := (htend0.const_mul C_r).eventually (Iio_mem_nhds (by rw [mul_zero]; exact hm_pos))
    exact h.mono fun n hn => hn.le
  refine ⟨C_H, hC_H, ?_⟩
  filter_upwards [Reconstruction.eventual_coord, hroot_rate, hev_m] with n hcoord_n hrr hm_n y hy
  unfold Reconstruction.Tn Reconstruction.T Reconstruction.extend
  by_cases hlt : y < -1
  · rw [if_pos hlt, if_pos hlt]
    have hay : a ≤ y := ha_le y hy
    have hy2_J : y + 2 ∈ Reconstruction.J :=
      ⟨by linarith, by linarith⟩
    have hy2_ge_d : d ≤ y + 2 := (min_le_left _ _).trans (by linarith)
    have hr_exact_ge : 2 * m ≤ Reconstruction.root (fun x => Reconstruction.abel x + 1) (y + 2) := by
      rw [show 2 * m = Reconstruction.root (fun x => Reconstruction.abel x + 1) d by dsimp [m]; ring]
      exact Reconstruction.exact_coord.root_mono.monotoneOn hd_J hy2_J hy2_ge_d
    have hdiff := hrr (y + 2) hy2_J
    have hr_n_ge : m ≤ Reconstruction.root (Reconstruction.coord (Reconstruction.poly n)) (y + 2) := by
      have := abs_le.mp hdiff; linarith
    calc
      |Real.log (Reconstruction.root (Reconstruction.coord (Reconstruction.poly n)) (y + 2)) -
          Real.log (Reconstruction.root (fun x => Reconstruction.abel x + 1) (y + 2))|
          ≤ m⁻¹ * |Reconstruction.root (Reconstruction.coord (Reconstruction.poly n)) (y + 2) -
              Reconstruction.root (fun x => Reconstruction.abel x + 1) (y + 2)| :=
          abs_log_sub_log_le hm_pos hr_n_ge (by linarith)
      _ ≤ m⁻¹ * (C_r * (n : ℝ) ^ (-cauchyAbelRate)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hm_pos.le)
      _ = (m⁻¹ * C_r) * (n : ℝ) ^ (-cauchyAbelRate) := by ring
      _ ≤ C_H * (n : ℝ) ^ (-cauchyAbelRate) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [if_neg hlt, if_neg hlt]
    have hk_le : ⌊y + 1⌋₊ ≤ K_max := Nat.floor_mono (add_le_add_right (hb_ge hy) 1)
    have hfrac_J : y + 1 - ↑⌊y + 1⌋₊ ∈ Reconstruction.J :=
      ⟨sub_nonneg.mpr (Nat.floor_le (by linarith : 0 ≤ y + 1)),
        by linarith [Nat.lt_floor_add_one (y + 1)]⟩
    have hu_J := (hcoord_n.solve hfrac_J).1
    have hv_J := (Reconstruction.exact_coord.solve hfrac_J).1
    calc
      |Real.exp^[⌊y + 1⌋₊] (Reconstruction.root (Reconstruction.coord (Reconstruction.poly n)) (y + 1 - ↑⌊y + 1⌋₊)) -
          Real.exp^[⌊y + 1⌋₊] (Reconstruction.root (fun x => Reconstruction.abel x + 1) (y + 1 - ↑⌊y + 1⌋₊))|
          ≤ L_exp * |Reconstruction.root (Reconstruction.coord (Reconstruction.poly n)) (y + 1 - ↑⌊y + 1⌋₊) -
              Reconstruction.root (fun x => Reconstruction.abel x + 1) (y + 1 - ↑⌊y + 1⌋₊)| :=
          hL_bound ⌊y + 1⌋₊ hk_le _ hu_J _ hv_J
      _ ≤ L_exp * (C_r * (n : ℝ) ^ (-cauchyAbelRate)) :=
          mul_le_mul_of_nonneg_left (hrr _ hfrac_J) hL_exp.le
      _ = (L_exp * C_r) * (n : ℝ) ^ (-cauchyAbelRate) := by ring
      _ ≤ C_H * (n : ℝ) ^ (-cauchyAbelRate) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end
end FiniteJulia
