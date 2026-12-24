import FiniteJulia.OpenQuestions.ZoomLimit
import FiniteJulia.OpenQuestions.HalfPlanePoisson

/-!
# Exact Harmonic Oscillation Law, Nonvanishing Leading Mode, and Sign Changes (Milestone B Stage 3)

We formalize Theorem B1 Step 3:

1. **Exact Harmonic Oscillation Asymptotic (`harmonicError_asymptotic_limit`):**
   For every harmonic mode `k ≥ 1`,
   `exp ((k + firstDefectOrder s) * stripFrequency tipDifferencePeriod * log n) * harmonicError k n → harmonicLimitConst s d k`,
   equivalently in `cpow` form
   `(n : ℂ) ^ ((k + m₀) * ((β - 1) + i (ω / 2))) * harmonicError k n → harmonicLimitConst s d k`,
   together with the conjugate form for `conj (harmonicError k n)` and the exact modulus limit
   `n ^ ((k + m₀) * (β - 1)) * ‖harmonicError k n‖ → ‖harmonicLimitConst s d k‖`.

2. **Non-Vanishing of a Harmonic Limit Constant (`exists_nonzero_harmonic_limit`):**
   Closing the Stieltjes moment indeterminacy trap via the exact Cauchy representation of
   `E(v) = zoomLimit s d v - leadingDefectCoeff s d * exp (defectComplexExp s * v)` on the
   three overlapping `tipDifferencePeriod`-strips `y ∈ {0.05, 1.57, 3.09}` (covering the wide
   strip `Im v ∈ [0.10, 4.69]` of width `4.59 > π`) together with `N`-th remainder optimization
   and `entire_wideStrip_doubleExp_decay_zero` (`HalfPlanePoisson.lean`), we prove
   `∃ k ≥ 1, harmonicLimitConst s d k ≠ 0`.

3. **Infinitely Many Sign Changes & Matching Interval Lower Bound:**
   Using `0 < rotationFrequency upperFixedPoint`, we deduce:
   - `harmonicError_infinitely_many_sign_changes` / `harmonicError_oscillates`: infinitely many
     positive and negative values for both `(harmonicError k n).re` and `(harmonicError k n).im`,
     with exact power-law modulus `‖harmonicError k n‖ ~ ‖C‖ * n ^ (-((k + m₀) * (β - 1)))`.
   - `julia_interval_error_lower_bound`: unconditional matching polynomial lower bound on
     `sup_{x ∈ [0, 1]} ‖juliaEval n x - P x‖` (and pointwise witness `x ∈ [0, 1]`).
   - `finite_julia_harmonic_oscillation`: parameter-free top-level theorem instantiated via
     `Preprint.geometry`.
-/

namespace FiniteJulia
open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real Interval
noncomputable section

/-! ## Section 1: Harmonic Limit Constant & Elementary Integral Helpers -/

/-- Exact Mellin integral of `zoomResidual s d` along the horizontal line `Im v = y`. -/
def harmonicMellinIntegral (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (k : ℕ) (y : ℝ) : ℂ :=
  ∫ x : ℝ,
    zoomResidual s d ((x : ℂ) + (y : ℂ) * I) *
      Complex.exp (((k : ℂ) * stripFrequency tipDifferencePeriod - tipLambda) *
        ((x : ℂ) + (y : ℂ) * I))

/-- Exact nonzero algebraic prefactor linking `harmonicError k n` to `harmonicMellinIntegral`. -/
def harmonicLimitPrefactor (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (k : ℕ) : ℂ :=
  -((deriv s.κ 0 * etaTipConst s d) ^ k) /
    (deriv kneser 1 * tipDifferencePeriod * upperFixedPoint * d.g 0 * deriv d.ψ 0)

theorem tipDifferencePeriod_ne_zero : tipDifferencePeriod ≠ 0 := fun he => by
  have h := tipDifferencePeriod_bounds.2.1
  rw [he, zero_im] at h
  norm_num at h

theorem stripFrequency_tipDifferencePeriod_ne_zero :
    stripFrequency tipDifferencePeriod ≠ 0 := by
  unfold stripFrequency
  exact div_ne_zero two_pi_I_ne_zero tipDifferencePeriod_ne_zero

theorem stripFrequency_tipDifferencePeriod_mul_self :
    stripFrequency tipDifferencePeriod * tipDifferencePeriod = fullTurn := by
  unfold stripFrequency fullTurn
  exact div_mul_cancel₀ _ tipDifferencePeriod_ne_zero

theorem harmonicLimitPrefactor_ne_zero (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (k : ℕ) :
    harmonicLimitPrefactor s d k ≠ 0 := by
  unfold harmonicLimitPrefactor
  refine div_ne_zero (neg_ne_zero.mpr (pow_ne_zero k (mul_ne_zero (s.kd 0 s.zero_mem)
    (etaTipConst_ne_zero s d)))) ?_
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero deriv_kneser_one_ne_zero tipDifferencePeriod_ne_zero)
        upperFixedPoint_spec.ne_zero')
      d.unit)
    d.reg

/-- Canonical complex harmonic oscillation limit constant `C_k` for mode `k ≥ 1`. -/
def harmonicLimitConst (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (k : ℕ) : ℂ :=
  harmonicLimitPrefactor s d k * harmonicMellinIntegral s d k (1 / 2)

theorem rotationFrequency_upperFixedPoint_pos : 0 < rotationFrequency upperFixedPoint := by
  unfold rotationFrequency
  have hre : 0 < upperFixedPoint.re := upperFixedPoint_spec.re_pos
  have hnorm : 0 < ‖upperFixedPoint‖ := zero_lt_one.trans upperFixedPoint_spec.one_lt
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Elementary pointwise peak inequality: for `r > 0`, `a > 0`, `s > 0`,
`s ^ r * exp (-a * s) ≤ (r / (exp 1 * a)) ^ r`. -/
private theorem rpow_mul_exp_neg_le {r a s : ℝ} (hr : 0 < r) (ha : 0 < a) (hs : 0 < s) :
    s ^ r * Real.exp (-a * s) ≤ (r / (Real.exp 1 * a)) ^ r := by
  have hq : 0 < a * s / r := div_pos (mul_pos ha hs) hr
  have hlog : Real.log (a * s / r) ≤ a * s / r - 1 := Real.log_le_sub_one_of_pos hq
  have hmul : r * Real.log (a * s / r) ≤ a * s - r := by
    have h := mul_le_mul_of_nonneg_left hlog hr.le
    rw [mul_sub, mul_div_cancel₀ _ hr.ne', mul_one] at h
    exact h
  have hrhs_pos : 0 < r / (Real.exp 1 * a) := div_pos hr (mul_pos (Real.exp_pos 1) ha)
  have hlog_lhs : Real.log (s ^ r * Real.exp (-a * s)) = r * Real.log s - a * s := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hs r).ne' (Real.exp_pos _).ne',
      Real.log_rpow hs, Real.log_exp]
    ring
  have hlog_rhs : Real.log ((r / (Real.exp 1 * a)) ^ r) =
      r * Real.log r - r - r * Real.log a := by
    rw [Real.log_rpow hrhs_pos, Real.log_div hr.ne' (mul_pos (Real.exp_pos 1) ha).ne',
      Real.log_mul (Real.exp_pos 1).ne' ha.ne', Real.log_exp]
    ring
  have hlog_q : Real.log (a * s / r) = Real.log a + Real.log s - Real.log r := by
    rw [Real.log_div (mul_pos ha hs).ne' hr.ne', Real.log_mul ha.ne' hs.ne']
  rw [hlog_q] at hmul
  have hle : Real.log (s ^ r * Real.exp (-a * s)) ≤ Real.log ((r / (Real.exp 1 * a)) ^ r) := by
    rw [hlog_lhs, hlog_rhs]; linarith only [hmul]
  have hpos1 : 0 < s ^ r * Real.exp (-a * s) := mul_pos (Real.rpow_pos_of_pos hs r) (Real.exp_pos _)
  have hpos2 : 0 < (r / (Real.exp 1 * a)) ^ r := Real.rpow_pos_of_pos hrhs_pos r
  rwa [Real.log_le_log_iff hpos1 hpos2] at hle

/-- Integrability of `x ↦ exp (η * x) * exp (-c * exp x)` on `ℝ` for any `η > 0`, `c > 0`. -/
private theorem integrable_exp_mul_exp_neg_exp {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (η * x) * Real.exp (-c * Real.exp x)) := by
  have hcont : Continuous (fun x : ℝ => Real.exp (η * x) * Real.exp (-c * Real.exp x)) := by fun_prop
  have hbot : IntegrableOn (fun x : ℝ => Real.exp (η * x) * Real.exp (-c * Real.exp x)) (Iic 0) := by
    have hint0 : IntegrableOn (fun x : ℝ => Real.exp (η * x)) (Iic 0) :=
      integrableOn_exp_mul_Iic hη 0
    refine hint0.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
    rw [Real.norm_of_nonneg (by positivity)]
    have hle1 : Real.exp (-c * Real.exp x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := mul_pos hc (Real.exp_pos x); linarith only [this])
    exact mul_le_of_le_one_right (Real.exp_pos _).le hle1
  have htop : IntegrableOn (fun x : ℝ => Real.exp (η * x) * Real.exp (-c * Real.exp x)) (Ioi 0) := by
    have hint1 : IntegrableOn (fun x : ℝ =>
        ((η + 1) / (Real.exp 1 * c)) ^ (η + 1) * Real.exp (-x)) (Ioi 0) := by
      have h1 : IntegrableOn (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) (Ioi 0) :=
        integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      simpa only [neg_one_mul] using h1.const_mul (((η + 1) / (Real.exp 1 * c)) ^ (η + 1))
    refine hint1.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_of_nonneg (by positivity)]
    have hpk := rpow_mul_exp_neg_le (r := η + 1) (a := c) (s := Real.exp x)
      (by linarith) hc (Real.exp_pos x)
    rw [← Real.exp_mul, mul_comm x] at hpk
    have h1 := mul_le_mul_of_nonneg_right hpk (Real.exp_pos (-x)).le
    have hrew : Real.exp ((η + 1) * x) * Real.exp (-c * Real.exp x) * Real.exp (-x) =
        Real.exp (η * x) * Real.exp (-c * Real.exp x) := by
      rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
    rwa [hrew] at h1
  have hunion : (Iic (0 : ℝ)) ∪ (Ioi (0 : ℝ)) = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hbot.union htop

/-- Exact integral `∫ x : ℝ, exp x * exp (-a * exp x) = a⁻¹` for `a > 0`. -/
private theorem integral_exp_mul_exp_neg_mul_exp {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp x * Real.exp (-a * Real.exp x)) ∧
    (∫ x : ℝ, Real.exp x * Real.exp (-a * Real.exp x)) = a⁻¹ := by
  let F : ℝ → ℝ := fun x => -a⁻¹ * Real.exp (-a * Real.exp x)
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (Real.exp x * Real.exp (-a * Real.exp x)) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -a * Real.exp t) (-a * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul (-a)
    have h2 : HasDerivAt F (-a⁻¹ * (Real.exp (-a * Real.exp x) * (-a * Real.exp x))) x :=
      h1.exp.const_mul (-a⁻¹)
    convert h2 using 1
    field_simp [ha.ne']
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -a * Real.exp x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) Real.tendsto_exp_atTop
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul (-a⁻¹)
  have hF_bot : Tendsto F atBot (𝓝 (-a⁻¹)) := by
    have h1 : Tendsto (fun x : ℝ => -a * Real.exp x) atBot (𝓝 0) := by
      simpa only [mul_zero] using Real.tendsto_exp_atBot.const_mul (-a)
    simpa only [Real.exp_zero, mul_one] using
      (Real.continuous_exp.continuousAt.tendsto.comp h1).const_mul (-a⁻¹)
  have hint : Integrable (fun x : ℝ => Real.exp x * Real.exp (-a * Real.exp x)) := by
    simpa only [one_mul] using integrable_exp_mul_exp_neg_exp zero_lt_one ha
  refine ⟨hint, ?_⟩
  have heq := integral_of_hasDerivAt_of_tendsto hF_deriv hint hF_bot hF_top
  simpa only [zero_sub, neg_neg] using heq

/-- Explicit upper bound on `∫ x : ℝ, exp (p * x) * exp (-c * exp x)` for `1 < p` and `0 < c`,
via the elementary peak inequality (zero Stirling / `Real.Gamma` asymptotics needed). -/
private theorem integral_exp_mul_exp_neg_exp_le {p c : ℝ} (hp : 1 < p) (hc : 0 < c) :
    (∫ x : ℝ, Real.exp (p * x) * Real.exp (-c * Real.exp x)) ≤
      (2 / c) * (2 * (p - 1) / (Real.exp 1 * c)) ^ (p - 1) := by
  let a : ℝ := c / 2
  have ha : 0 < a := half_pos hc
  have h1 := integral_exp_mul_exp_neg_mul_exp ha
  have h2 := integrable_exp_mul_exp_neg_exp (by linarith : 0 < p) hc
  let M : ℝ := ((p - 1) / (Real.exp 1 * a)) ^ (p - 1)
  have hpt : ∀ x : ℝ, Real.exp (p * x) * Real.exp (-c * Real.exp x) ≤
      M * (Real.exp x * Real.exp (-a * Real.exp x)) := fun x => by
    have hpk := rpow_mul_exp_neg_le (r := p - 1) (a := a) (s := Real.exp x)
      (by linarith) ha (Real.exp_pos x)
    rw [← Real.exp_mul, mul_comm x] at hpk
    have hsplit : Real.exp (p * x) * Real.exp (-c * Real.exp x) =
        (Real.exp ((p - 1) * x) * Real.exp (-a * Real.exp x)) *
          (Real.exp x * Real.exp (-a * Real.exp x)) := by
      have h1' : Real.exp ((p - 1) * x) * Real.exp x = Real.exp (p * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2' : Real.exp (-a * Real.exp x) * Real.exp (-a * Real.exp x) =
          Real.exp (-c * Real.exp x) := by
        rw [← Real.exp_add]; congr 1; dsimp [a]; ring
      calc
        Real.exp (p * x) * Real.exp (-c * Real.exp x)
          = (Real.exp ((p - 1) * x) * Real.exp x) *
              (Real.exp (-a * Real.exp x) * Real.exp (-a * Real.exp x)) := by rw [h1', h2']
        _ = _ := by ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hpk (by positivity)
  have hmono := integral_mono h2 (h1.1.const_mul M) hpt
  rw [integral_const_mul, h1.2] at hmono
  have hrew : M * a⁻¹ = (2 / c) * (2 * (p - 1) / (Real.exp 1 * c)) ^ (p - 1) := by
    dsimp [M, a]
    rw [show (c / 2)⁻¹ = 2 / c by rw [inv_div], mul_comm _ (2 / c)]
    congr 2
    field_simp [hc.ne', (Real.exp_pos 1).ne']
  rwa [hrew] at hmono

/-- Integrability of the Mellin integrand on `Im v = y` for every `k ≥ 1` and `y ∈ (0, π)`. -/
theorem harmonicMellinIntegrand_integrable (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) {k : ℕ} (hk : 1 ≤ k)
    {y : ℝ} (hy0 : 0 < y) (hyπ : y < Real.pi) :
    Integrable (fun x : ℝ =>
      zoomResidual s d ((x : ℂ) + (y : ℂ) * I) *
        Complex.exp (((k : ℂ) * stripFrequency tipDifferencePeriod - tipLambda) *
          ((x : ℂ) + (y : ℂ) * I))) := by
  obtain ⟨C_res, hC_res, hres_dec⟩ := zoomResidual_interior_decay s d
  have hsinδ : 0 < Real.sin s.δ := Real.sin_pos_of_pos_of_lt_pi s.charts.lift.pos s.charts.lift.lt
  have hsiny : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 hyπ
  have hη_pos : 0 < (k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hβ := beta_upperFixedPoint_gt
    have hα := tipLambda_re_lt
    nlinarith only [hk1, hβ, hα]
  let νk : ℂ := (k : ℂ) * stripFrequency tipDifferencePeriod - tipLambda
  have hνk_re : νk.re = (k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re := by
    simp [νk, stripFrequency_tipDifferencePeriod_eq]
  have hcont : Continuous (fun x : ℝ =>
      zoomResidual s d ((x : ℂ) + (y : ℂ) * I) * Complex.exp (νk * ((x : ℂ) + (y : ℂ) * I))) :=
    ((zoomResidual_differentiable s d).continuous.comp (by fun_prop)).mul (by fun_prop)
  have hdom := (integrable_exp_mul_exp_neg_exp hη_pos
    (show 0 < 2 * Real.sin s.δ * Real.sin y by positivity)).const_mul (C_res * Real.exp (-νk.im * y))
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_exp, mul_re]
  have h1 := hres_dec ((x : ℂ) + (y : ℂ) * I) (by simpa using hy0.le) (by simpa using hyπ.le)
  have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  rw [hre, him] at h1 ⊢
  change ‖zoomResidual s d ((x : ℂ) + (y : ℂ) * I)‖ * Real.exp (νk.re * x - νk.im * y) ≤ _
  rw [hνk_re]
  calc
    ‖zoomResidual s d ((x : ℂ) + (y : ℂ) * I)‖ *
        Real.exp (((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * x - νk.im * y)
      ≤ (C_res * Real.exp (-2 * Real.sin s.δ * Real.exp x * Real.sin y)) *
          Real.exp (((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * x - νk.im * y) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = C_res * Real.exp (-νk.im * y) *
          (Real.exp (((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * x) *
            Real.exp (-(2 * Real.sin s.δ * Real.sin y) * Real.exp x)) := by
        rw [sub_eq_add_neg, Real.exp_add]
        have hrew : -2 * Real.sin s.δ * Real.exp x * Real.sin y =
            -(2 * Real.sin s.δ * Real.sin y) * Real.exp x := by ring
        rw [hrew]; ring

/-- **Contour Independence of `harmonicMellinIntegral`:**
For every `k ≥ 1` and `y₁, y₂ ∈ (0, π)`,
`harmonicMellinIntegral s d k y₁ = harmonicMellinIntegral s d k y₂`. -/
theorem harmonicMellinIntegral_eq_of_mem_Ioo (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) {k : ℕ} (hk : 1 ≤ k)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Ioo (0 : ℝ) Real.pi) (hy₂ : y₂ ∈ Ioo (0 : ℝ) Real.pi) :
    harmonicMellinIntegral s d k y₁ = harmonicMellinIntegral s d k y₂ := by
  wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
  · exact (this hy₂ hy₁ (le_of_not_ge hle)).symm
  let νk : ℂ := (k : ℂ) * stripFrequency tipDifferencePeriod - tipLambda
  let h : ℂ → ℂ := fun v => zoomResidual s d v * Complex.exp (νk * v)
  have hh_diff : Differentiable ℂ h :=
    (zoomResidual_differentiable s d).mul
      (Complex.differentiable_exp.comp (differentiable_id.const_mul νk))
  have hνk_re : νk.re = (k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re := by
    simp [νk, stripFrequency_tipDifferencePeriod_eq]
  have hη_pos : 0 < νk.re := by
    rw [hνk_re]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hβ := beta_upperFixedPoint_gt
    have hα := tipLambda_re_lt
    nlinarith only [hk1, hβ, hα]
  obtain ⟨C_res, hC_res, hres_dec⟩ := zoomResidual_interior_decay s d
  have hsinδ : 0 < Real.sin s.δ := Real.sin_pos_of_pos_of_lt_pi s.charts.lift.pos s.charts.lift.lt
  obtain ⟨c_s, hc_s, hcs_le⟩ := isCompact_Icc.exists_forall_le' Real.continuous_sin.continuousOn
    (fun y hy => Real.sin_pos_of_pos_of_lt_pi (hy₁.1.trans_le hy.1) (hy.2.trans_lt hy₂.2))
  let K_im : ℝ := Real.exp (|νk.im| * Real.pi)
  have hh_bd (x y : ℝ) (hy : y ∈ Icc y₁ y₂) :
      ‖h ((x : ℂ) + (y : ℂ) * I)‖ ≤
        C_res * K_im * Real.exp (νk.re * x) * Real.exp (-(2 * Real.sin s.δ * c_s) * Real.exp x) := by
    dsimp [h]
    rw [norm_mul, Complex.norm_exp, mul_re]
    have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [hre, him]
    have h1 := hres_dec ((x : ℂ) + (y : ℂ) * I) (by rw [him]; linarith only [hy₁.1, hy.1])
      (by rw [him]; linarith only [hy₂.2, hy.2])
    rw [hre, him] at h1
    have h2 : Real.exp (-2 * Real.sin s.δ * Real.exp x * Real.sin y) ≤
        Real.exp (-(2 * Real.sin s.δ * c_s) * Real.exp x) := by
      apply Real.exp_le_exp.mpr
      have hse : 0 ≤ 2 * Real.sin s.δ * Real.exp x := by positivity
      have hm := mul_le_mul_of_nonneg_left (hcs_le y hy) hse
      linarith only [hm]
    have h3 : Real.exp (νk.re * x - νk.im * y) ≤ K_im * Real.exp (νk.re * x) := by
      dsimp [K_im]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hy_abs : |y| ≤ Real.pi := abs_le.mpr
        ⟨by linarith only [hy₁.1, hy.1, Real.pi_pos], by linarith only [hy₂.2, hy.2]⟩
      have ha : -(νk.im * y) ≤ |νk.im| * Real.pi :=
        (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy_abs (abs_nonneg _))
      linarith only [ha]
    have h4 := mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 hC_res.le)) h3
      (Real.exp_pos _).le (by positivity)
    linarith only [h4, show C_res * Real.exp (-(2 * Real.sin s.δ * c_s) * Real.exp x) *
      (K_im * Real.exp (νk.re * x)) =
      C_res * K_im * Real.exp (νk.re * x) * Real.exp (-(2 * Real.sin s.δ * c_s) * Real.exp x) by ring]
  have hrect_eq (R : ℝ) :
      (∫ x in (-R)..R, h ((x : ℂ) + (y₁ : ℂ) * I)) -
      (∫ x in (-R)..R, h ((x : ℂ) + (y₂ : ℂ) * I)) =
      I * (∫ y in y₁..y₂, h ((-R : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in y₁..y₂, h ((R : ℂ) + (y : ℂ) * I)) := by
    let z : ℂ := (-R : ℂ) + (y₁ : ℂ) * I
    let w : ℂ := (R : ℂ) + (y₂ : ℂ) * I
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h z w hh_diff.differentiableOn
    have hzre : z.re = -R := by simp [z]
    have hwre : w.re = R := by simp [w]
    have hzim : z.im = y₁ := by simp [z]
    have hwim : w.im = y₂ := by simp [w]
    rw [hzre, hwre, hzim, hwim] at h0
    simp only [smul_eq_mul, ofReal_neg] at h0
    linear_combination h0
  have hbot_lim : Tendsto (fun R : ℝ => ∫ x in (-R)..R, h ((x : ℂ) + (y₁ : ℂ) * I)) atTop
      (𝓝 (harmonicMellinIntegral s d k y₁)) :=
    intervalIntegral_tendsto_integral (harmonicMellinIntegrand_integrable s d hk hy₁.1 hy₁.2)
      tendsto_neg_atTop_atBot tendsto_id
  have htop_lim : Tendsto (fun R : ℝ => ∫ x in (-R)..R, h ((x : ℂ) + (y₂ : ℂ) * I)) atTop
      (𝓝 (harmonicMellinIntegral s d k y₂)) :=
    intervalIntegral_tendsto_integral (harmonicMellinIntegrand_integrable s d hk hy₂.1 hy₂.2)
      tendsto_neg_atTop_atBot tendsto_id
  have hleft_lim : Tendsto (fun R : ℝ => ∫ y in y₁..y₂, h ((-R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h0 : Tendsto (fun R : ℝ => (C_res * K_im * Real.exp (-νk.re * R)) * |y₂ - y₁|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => -νk.re * R) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη_pos) tendsto_id
      simpa only [mul_zero, zero_mul] using
        ((Real.tendsto_exp_atBot.comp h1).const_mul (C_res * K_im)).mul_const |y₂ - y₁|
    refine squeeze_zero (fun _ => norm_nonneg _) (fun R => ?_) h0
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le hle] at hy
    have h1 := hh_bd (-R) y ⟨hy.1.le, hy.2⟩
    have hle1 : Real.exp (-(2 * Real.sin s.δ * c_s) * Real.exp (-R)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 < 2 * Real.sin s.δ * c_s * Real.exp (-R) := by positivity
        linarith only [this])
    simpa only [ofReal_neg, mul_neg, neg_mul] using h1.trans (mul_le_of_le_one_right (by positivity) hle1)
  have hright_lim : Tendsto (fun R : ℝ => ∫ y in y₁..y₂, h ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    let c_v : ℝ := 2 * Real.sin s.δ * c_s
    have hc_v : 0 < c_v := by dsimp [c_v]; positivity
    let M_r : ℝ := C_res * K_im * ((νk.re + 1) / (Real.exp 1 * c_v)) ^ (νk.re + 1) * |y₂ - y₁|
    have h0 : Tendsto (fun R : ℝ => M_r * Real.exp (-R)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul M_r
    refine squeeze_zero (fun _ => norm_nonneg _) (fun R => ?_) h0
    have hle_int : ‖∫ y in y₁..y₂, h ((R : ℂ) + (y : ℂ) * I)‖ ≤
        (C_res * K_im * ((νk.re + 1) / (Real.exp 1 * c_v)) ^ (νk.re + 1) * Real.exp (-R)) * |y₂ - y₁| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      rw [uIoc_of_le hle] at hy
      have h1 := hh_bd R y ⟨hy.1.le, hy.2⟩
      have hpk := rpow_mul_exp_neg_le (r := νk.re + 1) (a := c_v) (s := Real.exp R)
        (by linarith) hc_v (Real.exp_pos R)
      rw [← Real.exp_mul, mul_comm R] at hpk
      have h2 := mul_le_mul_of_nonneg_right hpk (Real.exp_pos (-R)).le
      have hrew : Real.exp ((νk.re + 1) * R) * Real.exp (-c_v * Real.exp R) * Real.exp (-R) =
          Real.exp (νk.re * R) * Real.exp (-c_v * Real.exp R) := by
        rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
      rw [hrew] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_res * K_im by positivity)
      dsimp only [c_v] at h3
      linarith only [h1, h3,
        show C_res * K_im * Real.exp (νk.re * R) * Real.exp (-(2 * Real.sin s.δ * c_s) * Real.exp R) =
          C_res * K_im * (Real.exp (νk.re * R) * Real.exp (-(2 * Real.sin s.δ * c_s) * Real.exp R)) by ring,
        show C_res * K_im * (((νk.re + 1) / (Real.exp 1 * (2 * Real.sin s.δ * c_s))) ^ (νk.re + 1) * Real.exp (-R)) =
          C_res * K_im * ((νk.re + 1) / (Real.exp 1 * (2 * Real.sin s.δ * c_s))) ^ (νk.re + 1) * Real.exp (-R) by ring]
    linarith only [hle_int,
      show (C_res * K_im * ((νk.re + 1) / (Real.exp 1 * c_v)) ^ (νk.re + 1) * Real.exp (-R)) * |y₂ - y₁| =
        M_r * Real.exp (-R) by dsimp [M_r]; ring]
  have hrhs_lim : Tendsto (fun R : ℝ =>
      I * (∫ y in y₁..y₂, h ((-R : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in y₁..y₂, h ((R : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_self] using (hleft_lim.const_mul I).sub (hright_lim.const_mul I)
  have hsub_lim : Tendsto (fun R : ℝ =>
      (∫ x in (-R)..R, h ((x : ℂ) + (y₁ : ℂ) * I)) -
      (∫ x in (-R)..R, h ((x : ℂ) + (y₂ : ℂ) * I))) atTop (𝓝 0) :=
    hrhs_lim.congr fun R => (hrect_eq R).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique (hbot_lim.sub htop_lim) hsub_lim)

/-! ## Section 2: Exact Harmonic Oscillation Asymptotic (`harmonicError_asymptotic_limit`) -/

/-- Uniform exponential decay of `‖s.flatRay d t‖` for sufficiently large `t`. -/
private theorem flatRay_norm_le_exp (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ T_b c_b : ℝ, 2 ≤ T_b ∧ 0 < c_b ∧
      ∀ t : ℝ, T_b ≤ t →
        ‖s.flatRay d t‖ ≤ Real.exp (-c_b * Real.exp (-t)) := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hsinδ : 0 < Real.sin s.δ := Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hsep : 0 < tipSep s.δ := tipSep_pos hδ hπ
  have hs110 : 0 < Real.sin (1 / 10 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith only [Real.pi_gt_three])
  obtain ⟨r_b, hr_b, hback⟩ := Metric.mem_nhds_iff.mp
    (d.back_hol.continuousAt.eventually
      (by rw [d.back_zero]; exact Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 10)))
  obtain ⟨r_w, hr_w, hwin⟩ := Metric.mem_nhds_iff.mp (tipWindow_nhds hδ hπ)
  let r₀ : ℝ := min r_b (r_w * Real.exp (-1 / 10))
  have hr₀ : 0 < r₀ := lt_min hr_b (mul_pos hr_w (Real.exp_pos _))
  let T_b : ℝ := max 2 (-Real.log r₀ + 1)
  let c_b : ℝ := tipSep s.δ ^ 2 / (2 * Real.sin s.δ) * Real.sin (1 / 10 : ℝ) * Real.exp (-1 / 10)
  refine ⟨T_b, c_b, le_max_left _ _, by dsimp [c_b]; positivity, fun t ht => ?_⟩
  let q : ℂ := -(t : ℂ) + (1 / 2 : ℂ) * I
  have hq_norm : ‖Complex.exp q‖ < r₀ := by
    have hq_re : q.re = -t := by simp [q]
    rw [Complex.norm_exp, hq_re]
    have h1 : -Real.log r₀ < t := by linarith only [ht, le_max_right (2 : ℝ) (-Real.log r₀ + 1)]
    exact (Real.lt_log_iff_exp_lt hr₀).mp (by linarith only [h1])
  have hb_sm : ‖d.back (Complex.exp q)‖ < 1 / 10 :=
    mem_ball_zero_iff.mp (hback (mem_ball_zero_iff.mpr (hq_norm.trans_le (min_le_left _ _))))
  let v : ℂ := q + d.back (Complex.exp q)
  have hre_abs := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hb_sm)
  have him_abs := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hb_sm)
  have hv_re1 : -t - 1 / 10 < v.re := by
    simp only [v, q, add_re, neg_re, ofReal_re, mul_I_re, div_ofNat_im, one_im, zero_div,
      neg_zero, add_zero]
    linarith only [hre_abs.1]
  have hv_re2 : v.re < -t + 1 / 10 := by
    simp only [v, q, add_re, neg_re, ofReal_re, mul_I_re, div_ofNat_im, one_im, zero_div,
      neg_zero, add_zero]
    linarith only [hre_abs.2]
  have hv_im1 : (1 / 10 : ℝ) < v.im := by
    simp only [v, q, add_im, neg_im, ofReal_im, neg_zero, mul_I_im, div_ofNat_re, one_re, zero_add]
    linarith only [him_abs.1]
  have hv_im2 : v.im < 3 / 5 := by
    simp only [v, q, add_im, neg_im, ofReal_im, neg_zero, mul_I_im, div_ofNat_re, one_re, zero_add]
    linarith only [him_abs.2]
  have htw : TipWindow s.δ (Complex.exp v) := by
    apply hwin; rw [mem_ball_zero_iff, Complex.norm_exp]
    have h1 : Real.exp (-t) < r_w * Real.exp (-1 / 10) := by
      have h2 := hq_norm.trans_le (min_le_right _ _)
      have hq_re : q.re = -t := by simp [q]
      rwa [Complex.norm_exp, hq_re] at h2
    calc
      Real.exp v.re < Real.exp (-t + 1 / 10) := Real.exp_lt_exp.mpr hv_re2
      _ = Real.exp (-t) * Real.exp (1 / 10) := Real.exp_add _ _
      _ < (r_w * Real.exp (-1 / 10)) * Real.exp (1 / 10) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      _ = r_w := by
        rw [mul_assoc, ← Real.exp_add, show (-1 / 10 : ℝ) + 1 / 10 = 0 by norm_num, Real.exp_zero, mul_one]
  have hsin_lo : Real.sin (1 / 10 : ℝ) ≤ Real.sin v.im :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_gt_three]⟩
      ⟨by linarith only [Real.pi_pos, hv_im1], by linarith only [Real.pi_gt_three, hv_im2]⟩
      hv_im1.le
  have hexp_im : Real.exp (-t) * Real.exp (-1 / 10) * Real.sin (1 / 10 : ℝ) ≤ (Complex.exp v).im := by
    rw [Complex.exp_im]
    have ha : Real.exp (-t) * Real.exp (-1 / 10) ≤ Real.exp v.re := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hv_re1])
    exact mul_le_mul ha hsin_lo hs110.le (Real.exp_pos _).le
  have hsf := htw.small_factor (le_trans (by positivity) hexp_im)
  change ‖weldingMobius s.δ (Complex.exp v)‖ ≤ _
  apply hsf.trans (Real.exp_le_exp.mpr _)
  have hcoef : 0 ≤ tipSep s.δ ^ 2 / (2 * Real.sin s.δ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hexp_im hcoef
  dsimp only [c_b]; linarith only [hmul]

/-- Exact derivative ratio `(deriv tetration (s.weldTau w))⁻¹ * deriv (s.weldTau ∘ s.flatW d) q`
on the open upper tip strip `q.re ≤ -T_r`, `1/4 < q.im < 2.7`. -/
private theorem flatW_ratio_exact (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ T_r : ℝ, 2 ≤ T_r ∧
      ∀ q : ℂ, q.re ≤ -T_r → (1 / 4 : ℝ) < q.im → q.im < 2.7 →
        let w := s.flatW d q
        let u := Complex.exp (tipLambda * q) * d.g 0
        w ∈ weldInterior ∧
        AnalyticAt ℂ (s.flatW d) q ∧
        s.X w = d.flat q ∧
        s.η w = etaTipConst s d * Complex.exp (stripFrequency tipDifferencePeriod * q) ∧
        (deriv tetration (s.weldTau w))⁻¹ * deriv (fun z => s.weldTau (s.flatW d z)) q =
          Complex.exp (-tipLambda * q) /
            (tipDifferencePeriod * upperFixedPoint * d.g 0 * deriv d.ψ u *
              (kneserPsi s (s.η w)) ^ 2) := by
  obtain ⟨T_tip, _, _, _, _, _, _, hT_tip, _, _, _, _, _, _, hstrip₀, _, _⟩ := s.tip_asymptotics d
  have hη_spec := (exists_eta_flatW_exact s d).choose_spec
  let T_η := (exists_eta_flatW_exact s d).choose
  have hη_ex := hη_spec.2.choose_spec.2
  obtain ⟨r_u, hr_u, hball_u⟩ := Metric.mem_nhds_iff.mp
    (d.hol.eventually_analyticAt.and (d.hol.deriv.continuousAt.eventually_ne d.reg))
  have hα : 0 < tipLambda.re := tipLambda_re_pos
  have hg0_pos : 0 < ‖d.g 0‖ := norm_pos_iff.mpr d.unit
  let T_u : ℝ := (Real.log (‖d.g 0‖ / r_u) + |tipLambda.im| * 4 + 1) / tipLambda.re
  let T_r : ℝ := max (max T_tip T_η) T_u + 2
  have hT_r_ge : 2 ≤ T_r := by
    dsimp [T_r]; linarith only [hT_tip, le_max_left T_tip T_η, le_max_left (max T_tip T_η) T_u]
  refine ⟨T_r, hT_r_ge, fun q hqre h1 h2 => ?_⟩
  have hTtip_le : T_tip ≤ T_r - 2 := by
    dsimp [T_r]; linarith only [le_max_left T_tip T_η, le_max_left (max T_tip T_η) T_u]
  have hTη_le : T_η ≤ T_r - 2 := by
    dsimp [T_r]; linarith only [le_max_right T_tip T_η, le_max_left (max T_tip T_η) T_u]
  have hTu_le : T_u ≤ T_r - 2 := by
    dsimp [T_r]; linarith only [le_max_right (max T_tip T_η) T_u]
  have hst := hstrip₀ q (by linarith only [hqre, hTtip_le]) h1.le h2.le
  have hηq := hη_ex q (by dsimp only [T_η] at hTη_le; linarith only [hqre, hTη_le]) h1.le h2.le
  let w := s.flatW d q
  let u := Complex.exp (tipLambda * q) * d.g 0
  have hu_b : u ∈ ball (0 : ℂ) r_u := by
    rw [mem_ball_zero_iff, show u = Complex.exp (tipLambda * q) * d.g 0 from rfl, norm_mul, Complex.norm_exp]
    have hqi : |q.im| ≤ 4 := abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
    have hre_b : (tipLambda * q).re ≤ tipLambda.re * q.re + |tipLambda.im| * 4 := by
      rw [Complex.mul_re]
      have ha : -(tipLambda.im * q.im) ≤ |tipLambda.im| * 4 :=
        (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hqi (abs_nonneg _))
      linarith only [ha]
    have hmul : Real.log (‖d.g 0‖ / r_u) + |tipLambda.im| * 4 + 1 ≤ tipLambda.re * T_u := by
      dsimp only [T_u]; rw [mul_div_cancel₀ _ hα.ne']
    have hlt : (tipLambda * q).re < -Real.log (‖d.g 0‖ / r_u) := by nlinarith only [hre_b, hqre, hTu_le, hmul, hα]
    calc
      Real.exp (tipLambda * q).re * ‖d.g 0‖
        < Real.exp (-Real.log (‖d.g 0‖ / r_u)) * ‖d.g 0‖ :=
          mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hlt) hg0_pos
      _ = r_u := by rw [Real.exp_neg, Real.exp_log (div_pos hg0_pos hr_u), inv_div, div_mul_cancel₀ _ hg0_pos.ne']
  obtain ⟨hψ_ana, hψ_dne⟩ := hball_u hu_b
  let S_open : Set ℂ := {z : ℂ | z.re < -T_tip + 1 ∧ (1 / 4 : ℝ) < z.im ∧ z.im < 2.7}
  have hS_open : IsOpen S_open :=
    (isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
  have hq_in : q ∈ S_open := ⟨by linarith only [hqre, hTtip_le], h1, h2⟩
  have hT_ev : (fun z => tetration (s.weldTau (s.flatW d z))) =ᶠ[𝓝 q] d.flat := by
    filter_upwards [hS_open.mem_nhds hq_in] with z hz
    have hsz := hstrip₀ z hz.1.le hz.2.1.le hz.2.2.le
    rw [s.tetration_weldTau hsz.1, hsz.2.2.1]
  have hτ_ana : AnalyticAt ℂ (fun z => s.weldTau (s.flatW d z)) q :=
    (s.weldTau_analytic _ hst.1).comp hst.2.1
  have hT_comp : HasDerivAt (fun z => tetration (s.weldTau (s.flatW d z)))
      (deriv tetration (s.weldTau w) * deriv (fun z => s.weldTau (s.flatW d z)) q) q := by
    simpa only [Function.comp_def] using
      (tetration_analytic_upperPlane _ (s.weldTau_im_pos hst.1)).differentiableAt.hasDerivAt.comp q
        hτ_ana.differentiableAt.hasDerivAt
  have hfi_d : HasDerivAt (fun z => Complex.exp (tipLambda * z) * d.g 0) (tipLambda * u) q := by
    have ha : HasDerivAt (fun z => Complex.exp (tipLambda * z)) (Complex.exp (tipLambda * q) * tipLambda) q := by
      simpa only [mul_one] using ((hasDerivAt_id' q).const_mul tipLambda).cexp
    convert ha.mul_const (d.g 0) using 1
    dsimp [u]; ring
  have hflat_d : HasDerivAt d.flat (deriv d.ψ u * (tipLambda * u)) q :=
    hψ_ana.differentiableAt.hasDerivAt.comp q hfi_d
  have hchain : deriv tetration (s.weldTau w) * deriv (fun z => s.weldTau (s.flatW d z)) q =
      deriv d.ψ u * (tipLambda * u) :=
    (hT_comp.congr_of_eventuallyEq hT_ev.symm).unique hflat_d
  -- Exact value of `deriv tetration (s.weldTau w)` from `deriv_tetration_weldTau_eq_koenigs`
  have hdt_eq : deriv tetration (s.weldTau w) =
      upperFixedPoint * (u * deriv d.ψ u) * kneserPsi s (s.η w) := by
    have h1' := deriv_tetration_weldTau_eq_koenigs s hst.1
    rw [koenigsCoeff, hst.2.2.1, hηq.2.2.2.1, hηq.2.2.2.2] at h1'
    apply mul_left_cancel₀ deriv_kneser_one_ne_zero
    rw [h1']; dsimp [u]; ring
  have hdt_ne : deriv tetration (s.weldTau w) ≠ 0 := tetration_deriv_ne_upperPlane (s.weldTau_im_pos hst.1)
  have hu_ne : u ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) d.unit
  have hL_ne : upperFixedPoint ≠ 0 := upperFixedPoint_spec.ne_zero'
  have hD_ne : tipDifferencePeriod ≠ 0 := tipDifferencePeriod_ne_zero
  have hpsi_ne : kneserPsi s (s.η w) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdt_eq; exact hdt_ne hdt_eq
  have hLD : tipLambda * tipDifferencePeriod = upperFixedPoint := tipLambda_differencePeriod
  have hratio : (deriv tetration (s.weldTau w))⁻¹ * deriv (fun z => s.weldTau (s.flatW d z)) q =
      Complex.exp (-tipLambda * q) /
        (tipDifferencePeriod * upperFixedPoint * d.g 0 * deriv d.ψ u * (kneserPsi s (s.η w)) ^ 2) := by
    have hτd : deriv (fun z => s.weldTau (s.flatW d z)) q =
        (deriv tetration (s.weldTau w))⁻¹ * (deriv d.ψ u * (tipLambda * u)) := by
      rw [← hchain, ← mul_assoc, inv_mul_cancel₀ hdt_ne, one_mul]
    rw [hτd, ← mul_assoc, hdt_eq]
    have hlam : tipLambda = upperFixedPoint / tipDifferencePeriod := by
      rw [← hLD, mul_div_cancel_right₀ _ hD_ne]
    have hexp_inv : Complex.exp (-tipLambda * q) = (Complex.exp (tipLambda * q))⁻¹ := by
      rw [neg_mul, Complex.exp_neg]
    dsimp only [u]
    have hexp_ne : Complex.exp (tipLambda * q) ≠ 0 := Complex.exp_ne_zero _
    rw [hexp_inv]
    have hlam_u : tipLambda * (Complex.exp (tipLambda * q) * d.g 0) =
        (upperFixedPoint / tipDifferencePeriod) * (Complex.exp (tipLambda * q) * d.g 0) := by
      rw [← hlam]
    conv_lhs => rw [hlam_u]
    field_simp [hL_ne, hD_ne, d.unit, hψ_dne, hpsi_ne, hexp_ne]
  exact ⟨hst.1, hst.2.1, hst.2.2.1, hηq.2.2.1, hratio⟩

/-- Top cap vanishing along `s.flatRay d M` as `M → ∞` for the harmonic weight
`W_k τ = exp (fullTurn * k * τ)`. -/
private theorem harmonic_cap_tendsto (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) {k n : ℕ} (hk : 1 ≤ k)
    {T_hi δ₀ C_Λ C_J C_v R_x : ℝ} {F : ℂ → ℂ}
    (hδ₀_lt1 : δ₀ < 1) (hC_Λ : 0 < C_Λ) (hC_J : 0 < C_J)
    (hstrip : ∀ q : ℂ, q.re ≤ -T_hi + 1 → (1 / 4 : ℝ) ≤ q.im → q.im ≤ 2.7 →
      s.flatW d q ∈ weldInterior ∧
      AnalyticAt ℂ (s.flatW d) q ∧
      s.X (s.flatW d q) = d.flat q ∧
      ‖s.X (s.flatW d q)‖ ≤ R_x ∧
      ‖s.Λ (s.flatW d q)‖ ≤ C_Λ * Real.exp ((beta upperFixedPoint - 1) * q.re) ∧
      ‖(deriv tetration (s.weldTau (s.flatW d q)))⁻¹‖ ≤ C_J * Real.exp (-tipLambda.re * q.re) ∧
      ‖deriv (fun z => s.weldTau (s.flatW d z)) q‖ ≤ C_v)
    (hper : ∀ t : ℝ, T_hi ≤ t →
      s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I + tipDifferencePeriod)) =
        s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I)) + 1)
    (hray_im_large : ∀ q : ℂ, q.re ≤ -T_hi + 1 → (1 / 4 : ℝ) ≤ q.im → q.im ≤ 2.7 →
      1 < (s.weldTau (s.flatW d q)).im)
    (hF_deriv : ∀ τ : ℂ, δ₀ < τ.im →
      HasDerivAt F (juliaAbel n τ * Complex.exp (fullTurn * (k : ℂ) * τ)) τ) :
    Tendsto (fun M : ℝ => F (s.weldTau (s.flatRay d M) + 1) - F (s.weldTau (s.flatRay d M)))
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  let W : ℂ → ℂ := fun τ => Complex.exp (fullTurn * (k : ℂ) * τ)
  have hW_bd (τ : ℂ) : ‖W τ‖ ≤ ‖Complex.exp (fullTurn * τ)‖ ^ k := by
    rw [← norm_pow, ← Complex.exp_nat_mul]
    dsimp [W]
    rw [show fullTurn * (k : ℂ) * τ = (k : ℕ) * (fullTurn * τ) by ring]
  have hβ1 : 0 < beta upperFixedPoint - 1 := by linarith only [beta_upperFixedPoint_gt]
  have hα_pos : 0 < (k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith only [hk1, beta_upperFixedPoint_gt, tipLambda_re_lt]
  have hpn_cont : ContinuousOn (fun z => ‖juliaEval n z‖) (closedBall (0 : ℂ) R_x) :=
    ((juliaPoly n).continuous.norm).continuousOn
  obtain ⟨M_pn, hM_pn⟩ := (isCompact_closedBall (0 : ℂ) R_x).bddAbove_image hpn_cont
  let B_pn := max M_pn 1
  let α_cap := (k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re
  let C_cap := B_pn * C_J * (C_Λ * Real.exp ((beta upperFixedPoint - 1) * tipDifferencePeriod.re)) ^ k *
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
          mul_le_mul_of_nonneg_right hu.2 (by linarith only [hDr.1])
        linarith only [hM, this, hDr.2]
      · rw [him]; nlinarith only [hu.1, hDi.1]
      · rw [him]
        have : u * tipDifferencePeriod.im ≤ 1 * tipDifferencePeriod.im :=
          mul_le_mul_of_nonneg_right hu.2 (by linarith only [hDi.1])
        linarith only [this, hDi.2]
    let ψM : ℝ → ℂ := fun u => F (s.weldTau (s.flatW d (qM u)))
    have hψM_deriv (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        HasDerivAt ψM
          ((juliaAbel n (s.weldTau (s.flatW d (qM u))) * W (s.weldTau (s.flatW d (qM u)))) *
            (deriv (fun z => s.weldTau (s.flatW d z)) (qM u) * tipDifferencePeriod)) u := by
      have hqi := hqM_in u hu
      have hq := hstrip (qM u) hqi.1 hqi.2.1 hqi.2.2
      have him_gt : δ₀ < (s.weldTau (s.flatW d (qM u))).im :=
        hδ₀_lt1.trans (hray_im_large (qM u) hqi.1 hqi.2.1 hqi.2.2)
      have hline : HasDerivAt qM tipDifferencePeriod u := by
        have hcr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
        simpa only [one_mul] using
          (hcr.mul_const tipDifferencePeriod).const_add (-(M : ℂ) + (1 / 2 : ℂ) * I)
      have hτd := ((s.weldTau_analytic _ hq.1).comp hq.2.1).differentiableAt.hasDerivAt.comp u hline
      exact (hF_deriv _ him_gt).comp u hτd
    have hinc := norm_increment_le zero_le_one
      (fun u hu => (hψM_deriv u hu).continuousAt.continuousWithinAt)
      (integrableOn_const (C := C_cap * Real.exp (-α_cap * M)) measure_Ioo_lt_top.ne)
      (fun u hu => by
        have hu' := Ioo_subset_Icc_self hu
        have hqi := hqM_in u hu'
        have hq := hstrip (qM u) hqi.1 hqi.2.1 hqi.2.2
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
          have hDr : 0 < tipDifferencePeriod.re := by linarith only [tipDifferencePeriod_bounds.1.1]
          have hnn : 0 ≤ tipLambda.re * (u * tipDifferencePeriod.re) :=
            mul_nonneg tipLambda_re_pos.le (mul_nonneg hu'.1 hDr.le)
          linarith only [hnn]
        have h3 : ‖W (s.weldTau (s.flatW d (qM u)))‖ ≤
            (C_Λ * Real.exp ((beta upperFixedPoint - 1) * tipDifferencePeriod.re)) ^ k *
              Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * M) := by
          have hWb := hW_bd (s.weldTau (s.flatW d (qM u)))
          rw [s.exp_fullTurn_weldTau hq.1] at hWb
          have hre_le : (qM u).re ≤ -M + tipDifferencePeriod.re := by
            have hre : (qM u).re = -M + u * tipDifferencePeriod.re := by simp [qM]
            rw [hre]
            have : u * tipDifferencePeriod.re ≤ 1 * tipDifferencePeriod.re :=
              mul_le_mul_of_nonneg_right hu'.2 (by linarith only [tipDifferencePeriod_bounds.1.1])
            linarith only [this]
          have hΛ : ‖s.Λ (s.flatW d (qM u))‖ ≤
              (C_Λ * Real.exp ((beta upperFixedPoint - 1) * tipDifferencePeriod.re)) *
                Real.exp (-(beta upperFixedPoint - 1) * M) := by
            refine hq.2.2.2.2.1.trans ?_
            rw [mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hβ1, hre_le])) hC_Λ.le
          have hΛp := pow_le_pow_left₀ (norm_nonneg _) hΛ k
          rw [mul_pow, ← Real.exp_nat_mul] at hΛp
          refine hWb.trans (hΛp.trans_eq ?_)
          congr 2; ring
        have h4 : ‖deriv (fun z => s.weldTau (s.flatW d z)) (qM u)‖ * ‖tipDifferencePeriod‖ ≤
            C_v * ‖tipDifferencePeriod‖ :=
          mul_le_mul_of_nonneg_right hq.2.2.2.2.2.2 (norm_nonneg _)
        calc
          ‖juliaEval n (s.X (s.flatW d (qM u)))‖ *
              ‖deriv tetration (s.weldTau (s.flatW d (qM u)))‖⁻¹ *
              ‖W (s.weldTau (s.flatW d (qM u)))‖ *
              (‖deriv (fun z => s.weldTau (s.flatW d z)) (qM u)‖ * ‖tipDifferencePeriod‖)
              ≤ B_pn * (C_J * Real.exp (tipLambda.re * M)) *
                  ((C_Λ * Real.exp ((beta upperFixedPoint - 1) * tipDifferencePeriod.re)) ^ k *
                    Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * M)) *
                  (C_v * ‖tipDifferencePeriod‖) :=
            mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
              h3 (norm_nonneg _) (by positivity)) h4 (by positivity) (by positivity)
          _ = C_cap * Real.exp (-α_cap * M) := by
            dsimp only [C_cap, α_cap]
            have he : Real.exp (tipLambda.re * M) * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * M) =
                Real.exp (-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * M) := by
              rw [← Real.exp_add]; congr 1; ring
            calc
              _ = B_pn * C_J *
                    (C_Λ * Real.exp ((beta upperFixedPoint - 1) * tipDifferencePeriod.re)) ^ k *
                    (C_v * ‖tipDifferencePeriod‖) *
                    (Real.exp (tipLambda.re * M) * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * M)) := by ring
              _ = _ := by rw [he])
    have hψ1 : ψM 1 = F (s.weldTau (s.flatRay d M) + 1) := by
      simp only [ψM, qM, ofReal_one, one_mul]
      rw [hper M (by linarith only [hM])]; rfl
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

/-- Helper: any geometrically decaying error `‖e n‖ ≤ C * r^n` (`0 ≤ r < 1`) multiplied by
`exp (z * log n)` tends to `0`. -/
private theorem tendsto_exp_log_mul_geom_zero {e : ℕ → ℂ} {z : ℂ} {C r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hbd : ∀ n : ℕ, 1 ≤ n → ‖e n‖ ≤ C * r ^ n) :
    Tendsto (fun n : ℕ => Complex.exp (z * (Real.log (n : ℝ) : ℂ)) * e n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  obtain ⟨A, hA, hgeom⟩ := geom_decay_le_rpow hr0 hr1 (η := z.re + 1)
  have hlim : Tendsto (fun n : ℕ => (max C 0 * A) * (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop).const_mul (max C 0 * A)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    mul_comm z.re, ← Real.rpow_def_of_pos hn_pos]
  have he_le : ‖e n‖ ≤ max C 0 * (A * (n : ℝ) ^ (-(z.re + 1))) :=
    (hbd n hn).trans (mul_le_mul (le_max_left _ _) (hgeom n hn) (pow_nonneg hr0 n) (le_max_right _ _))
  calc
    (n : ℝ) ^ z.re * ‖e n‖
      ≤ (n : ℝ) ^ z.re * (max C 0 * (A * (n : ℝ) ^ (-(z.re + 1)))) :=
        mul_le_mul_of_nonneg_left he_le (Real.rpow_nonneg hn_pos.le _)
    _ = (max C 0 * A) * ((n : ℝ) ^ z.re * (n : ℝ) ^ (-(z.re + 1))) := by ring
    _ = (max C 0 * A) * (n : ℝ) ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; congr 2; ring

/-- Reusable rectangle shift identity on `[a, a+1] × [c, d]`. -/
private theorem harm_rect_bottom_eq_top_sub_vert {f : ℂ → ℂ} {a c d : ℝ}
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
    intro u _; dsimp only; congr 1; push_cast; ring
  have hright_eq : (fun y : ℝ => f (((a + 1 : ℝ) : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I + 1) := by
    ext y; congr 1; push_cast; ring
  rw [intervalIntegral.integral_sub hr hl, ← htop_shift, ← hright_eq]
  simp only [smul_eq_mul] at hrect
  linear_combination hrect

set_option maxHeartbeats 800000 in
/-- **Headline Theorem 1 (`harmonicError_asymptotic_limit`):**
For every harmonic mode `k ≥ 1`,
`exp ((k + firstDefectOrder s) * stripFrequency tipDifferencePeriod * log n) * harmonicError k n → harmonicLimitConst s d k`. -/
theorem harmonicError_asymptotic_limit (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
      Complex.exp (((k + firstDefectOrder s : ℕ) : ℂ) *
        stripFrequency tipDifferencePeriod * (Real.log (n : ℝ) : ℂ)) *
        harmonicError k n)
      atTop (𝓝 (harmonicLimitConst s d k)) := by
  -- Assemble geometric/analytic setup
  obtain ⟨ρ₀, r_b, hρ₀, _, hr_b0, hr_b1, g, hg⟩ := s.exists_local_abel_inverse
  obtain ⟨δ_s, hδ_s, hstrip_real⟩ := exists_tetration_strip (a := -1) (b := 0)
    (fun t ht => kneser_real_image_covers_Icc ht)
  obtain ⟨T_tip, _, _, C_Λ, C_J, C_v, R_x, hT_tip, _, _, hC_Λ, hC_J, hC_v, _,
    hstrip_tip, hper_tip, _⟩ := s.tip_asymptotics d
  obtain ⟨T_b, c_b, hT_b, hc_b, hray_exp⟩ := flatRay_norm_le_exp s d
  obtain ⟨T_r, hT_r, hratio_ex⟩ := flatW_ratio_exact s d
  obtain ⟨C_res, hC_res, hres_sharp⟩ := residual_sharp_defect_bound s
  let T₀ : ℝ := max (max T_tip T_b) T_r + 1
  have hT₀_tip : T_tip ≤ T₀ := by dsimp [T₀]; linarith only [le_max_left T_tip T_b, le_max_left (max T_tip T_b) T_r]
  have hT₀_b : T_b ≤ T₀ := by dsimp [T₀]; linarith only [le_max_right T_tip T_b, le_max_left (max T_tip T_b) T_r]
  have hT₀_r : T_r ≤ T₀ := by dsimp [T₀]; linarith only [le_max_right (max T_tip T_b) T_r]
  -- Pick height `δ₁` and starting point `w_star`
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
  -- Piece A segment from `w_star` to `w_end = s.flatRay d T₀`
  let w_end := s.flatRay d T₀
  have hw_end : w_end ∈ weldInterior :=
    (hstrip_tip (-(T₀ : ℂ) + (1 / 2 : ℂ) * I) (by simp; linarith only [hT₀_tip])
      (by simp; norm_num) (by simp; norm_num)).1
  let γA : ℝ → ℂ := fun u => ((1 - u : ℝ) : ℂ) * w_star + (u : ℂ) * w_end
  have hγA_mem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : γA u ∈ weldInterior := by
    have hconv : Convex ℝ weldInterior := by
      have he : weldInterior = upperPlane ∩ ball (0 : ℂ) 1 := by ext z; simp [weldInterior, upperPlane]
      rw [he]; exact upperPlane_convex.inter (convex_ball 0 1)
    simpa only [γA, Complex.real_smul] using hconv hw_star hw_end (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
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
  -- Lower bound `δ₀` on `Im (s.weldTau ...)` along Piece A and the ray `t ≥ T₀`
  have hβ1 : 0 < beta upperFixedPoint - 1 := by linarith only [beta_upperFixedPoint_gt]
  let T_hi : ℝ := max T₀ ((Real.log C_Λ + 2 * Real.pi + 1) / (beta upperFixedPoint - 1) + 2)
  have hT_hi_ge : T₀ ≤ T_hi := le_max_left _ _
  have hray_im_large (q : ℂ) (hqre : q.re ≤ -T_hi + 1) (hq1 : (1 / 4 : ℝ) ≤ q.im) (hq2 : q.im ≤ 2.7) :
      1 < (s.weldTau (s.flatW d q)).im := by
    have hq := hstrip_tip q (by linarith only [hqre, hT_hi_ge, hT₀_tip]) hq1 hq2
    have hΛ := hq.2.2.2.2.1
    rw [← s.exp_fullTurn_weldTau hq.1, Complex.norm_exp] at hΛ
    have hre_ft : (fullTurn * s.weldTau (s.flatW d q)).re = -(2 * Real.pi * (s.weldTau (s.flatW d q)).im) := by
      rw [fullTurn, mul_re]; simp [mul_re, mul_im]
    rw [hre_ft] at hΛ
    have hbig : C_Λ * Real.exp ((beta upperFixedPoint - 1) * q.re) < Real.exp (-(2 * Real.pi)) := by
      rw [show C_Λ = Real.exp (Real.log C_Λ) from (Real.exp_log hC_Λ).symm, ← Real.exp_add]
      apply Real.exp_lt_exp.mpr
      have hT2 : (Real.log C_Λ + 2 * Real.pi + 1) / (beta upperFixedPoint - 1) + 2 ≤ T_hi := le_max_right _ _
      have hmul := (div_le_iff₀ hβ1).mp (by linarith only [hqre, hT2] :
        (Real.log C_Λ + 2 * Real.pi + 1) / (beta upperFixedPoint - 1) ≤ -q.re)
      nlinarith only [hmul, hβ1]
    have hexp_lt := hΛ.trans_lt hbig
    rw [Real.exp_lt_exp] at hexp_lt
    nlinarith only [hexp_lt, Real.pi_pos]
  have hray_cont : ContinuousOn (fun t : ℝ => (s.weldTau (s.flatRay d t)).im) (Icc T₀ T_hi) := by
    intro t ht
    have hq := hstrip_tip (-(t : ℂ) + (1 / 2 : ℂ) * I) (by simp; linarith only [ht.1, hT₀_tip])
      (by simp; norm_num) (by simp; norm_num)
    have hline : ContinuousAt (fun r : ℝ => -(r : ℂ) + (1 / 2 : ℂ) * I) t := by fun_prop
    have hcomp : ContinuousAt (fun r : ℝ => s.weldTau (s.flatRay d r)) t :=
      ((s.weldTau_analytic _ hq.1).comp hq.2.1).continuousAt.comp_of_eq hline rfl
    exact (continuous_im.continuousAt.comp hcomp).continuousWithinAt
  obtain ⟨m_R, hm_R, hm_R_le⟩ := isCompact_Icc.exists_forall_le' hray_cont (fun t ht =>
    s.weldTau_im_pos (hstrip_tip (-(t : ℂ) + (1 / 2 : ℂ) * I)
      (by simp; linarith only [ht.1, hT₀_tip]) (by simp; norm_num) (by simp; norm_num)).1)
  let δ₀ : ℝ := min (min (m_A / 2) (m_R / 2)) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (half_pos hm_A) (half_pos hm_R)) (by norm_num)
  have hδ₀_lt1 : δ₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ₀_A (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : δ₀ < (s.weldTau (γA u)).im := by
    have h1 : δ₀ ≤ m_A / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : m_A ≤ (s.weldTau (γA u)).im := hm_A_le u hu
    linarith only [h1, hm_A, h2]
  have hδ₀_star : δ₀ < (s.weldTau w_star).im := by
    simpa only [γA, sub_zero, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] using
      hδ₀_A 0 (left_mem_Icc.mpr zero_le_one)
  have hδ₀_ray (t : ℝ) (ht : T₀ ≤ t) : δ₀ < (s.weldTau (s.flatRay d t)).im := by
    by_cases hle : t ≤ T_hi
    · have h1 : δ₀ ≤ m_R / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith only [h1, hm_R, hm_R_le t ⟨ht, hle⟩]
    · push_neg at hle
      have hgt := hray_im_large (-(t : ℂ) + (1 / 2 : ℂ) * I) (by simp; linarith only [hle])
        (by simp; norm_num) (by simp; norm_num)
      change δ₀ < (s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I))).im
      linarith only [hδ₀_lt1, hgt]
  -- Compactness bounds for vertical segment and Piece A
  have hJv_cont : ContinuousOn (fun y : ℝ => ‖(deriv tetration ((-1 : ℂ) + (y : ℂ) * I))⁻¹‖) (Icc 0 δ₁) := by
    intro y hy
    have h1 := hstrip_real ((-1 : ℂ) + (y : ℂ) * I) ⟨by simp, by simp⟩
      (by simp only [add_im, neg_im, one_im, neg_zero, mul_I_im, ofReal_re, zero_add,
        abs_of_nonneg hy.1]; exact hy.2.trans hδ₁_s)
    have hline : ContinuousAt (fun r : ℝ => (-1 : ℂ) + (r : ℂ) * I) y := by fun_prop
    exact ((h1.1.deriv.continuousAt.inv₀ h1.2.1).comp_of_eq hline rfl).norm.continuousWithinAt
  obtain ⟨M_Jv, hM_Jv⟩ := isCompact_Icc.bddAbove_image hJv_cont
  let B_Jv := max M_Jv 1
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
  obtain ⟨C_b, hC_b, hres_b⟩ := s.residual_bound_of_norm_le hr_b0.le hr_b1
  obtain ⟨C_seg, hC_seg, hres_seg⟩ := s.residual_bound_of_norm_le hr_seg0 hr_seg1
  -- Define weight `W_k`, exact ray integrand `rayInt n t`, and decompose `harmonicError k n`
  let W : ℂ → ℂ := fun τ => Complex.exp (fullTurn * (k : ℂ) * τ)
  have hW_per (τ : ℂ) : W (τ + 1) = W τ := by
    dsimp only [W]
    rw [mul_add, mul_one, Complex.exp_add]
    have h1 : Complex.exp (fullTurn * (k : ℂ)) = 1 := by
      have heq : fullTurn * (k : ℂ) = ((k : ℤ) : ℂ) * (2 * Real.pi * I) := by
        dsimp [fullTurn]; push_cast; ring
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1, mul_one]
  let rayInt (n : ℕ) (t : ℝ) : ℂ :=
    residual (juliaEval n) (s.X (s.flatRay d t)) / deriv tetration (s.weldTau (s.flatRay d t)) *
      W (s.weldTau (s.flatRay d t)) *
      deriv (fun z => s.weldTau (s.flatW d z)) (-(t : ℂ) + (1 / 2 : ℂ) * I)
  have hrayInt_cont (n : ℕ) : ContinuousOn (rayInt n) (Ici T₀) := by
    intro t ht
    have ht' : T₀ ≤ t := ht
    have hq := hstrip_tip (-(t : ℂ) + (1 / 2 : ℂ) * I) (by simp; linarith only [ht', hT₀_tip])
      (by simp; norm_num) (by simp; norm_num)
    have hline : ContinuousAt (fun r : ℝ => -(r : ℂ) + (1 / 2 : ℂ) * I) t := by fun_prop
    have hfw : ContinuousAt (fun r : ℝ => s.flatRay d r) t := hq.2.1.continuousAt.comp_of_eq hline rfl
    have hτ : ContinuousAt (fun r : ℝ => s.weldTau (s.flatRay d r)) t :=
      (s.weldTau_analytic _ hq.1).continuousAt.comp_of_eq hfw rfl
    have hX : ContinuousAt (fun r : ℝ => s.X (s.flatRay d r)) t :=
      (s.Xreg (s.regular (s.sub hq.1))).1.continuousAt.comp_of_eq hfw rfl
    have hres_c : ContinuousAt (fun r : ℝ => residual (juliaEval n) (s.X (s.flatRay d r))) t := by
      have h1 : ContinuousAt (fun z : ℂ => residual (juliaEval n) z) (s.X (s.flatRay d t)) := by
        unfold residual; exact ((Complex.continuous_exp.comp continuous_neg).continuousAt.mul
          ((juliaPoly n).continuous.continuousAt.comp Complex.continuous_exp.continuousAt)).sub
          (juliaPoly n).continuous.continuousAt
      exact h1.comp_of_eq hX rfl
    have hdt_c : ContinuousAt (fun r : ℝ => deriv tetration (s.weldTau (s.flatRay d r))) t :=
      (tetration_analytic_upperPlane _ (s.weldTau_im_pos hq.1)).deriv.continuousAt.comp_of_eq hτ rfl
    have hW_c : ContinuousAt (fun r : ℝ => W (s.weldTau (s.flatRay d r))) t :=
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)).comp_of_eq hτ rfl
    have hdτ_c : ContinuousAt (fun r : ℝ => deriv (fun z => s.weldTau (s.flatW d z)) (-(r : ℂ) + (1 / 2 : ℂ) * I)) t :=
      ((s.weldTau_analytic _ hq.1).comp hq.2.1).deriv.continuousAt.comp_of_eq hline rfl
    exact (((hres_c.div hdt_c (tetration_deriv_ne_upperPlane (s.weldTau_im_pos hq.1))).mul hW_c).mul hdτ_c).continuousWithinAt
  have hη_pos : 0 < (k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith only [hk1, beta_upperFixedPoint_gt, tipLambda_re_lt]
  have hrayInt_bd (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : T₀ ≤ t) :
      ‖rayInt n t‖ ≤
        (C_res * C_J * C_Λ ^ k * C_v) * (n : ℝ) ^ (-defectExponent s) *
          Real.exp (-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * t) *
          Real.exp (-c_b * (n : ℝ) * Real.exp (-t)) := by
    have hq := hstrip_tip (-(t : ℂ) + (1 / 2 : ℂ) * I) (by simp; linarith only [ht, hT₀_tip])
      (by simp; norm_num) (by simp; norm_num)
    have hsmall : ‖s.flatRay d t‖ ≤ Real.exp (-c_b * Real.exp (-t)) := hray_exp t (hT₀_b.trans ht)
    have hpow : ‖s.flatRay d t‖ ^ n ≤ Real.exp (-c_b * (n : ℝ) * Real.exp (-t)) := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hsmall n
      rw [← Real.exp_nat_mul] at hp
      convert hp using 2; ring
    have h1 : ‖residual (juliaEval n) (s.X (s.flatRay d t))‖ ≤
        C_res * (n : ℝ) ^ (-defectExponent s) * Real.exp (-c_b * (n : ℝ) * Real.exp (-t)) :=
      (hres_sharp n hn _ (mem_ball_zero_iff.mpr hq.1.2)).trans
        (mul_le_mul_of_nonneg_left hpow (by positivity))
    have h2 : ‖deriv tetration (s.weldTau (s.flatRay d t))‖⁻¹ ≤ C_J * Real.exp (tipLambda.re * t) := by
      rw [← norm_inv]; simpa [WeldSystem.flatRay] using hq.2.2.2.2.2.1
    have h3 : ‖W (s.weldTau (s.flatRay d t))‖ ≤ C_Λ ^ k * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t) := by
      have hW1 : ‖W (s.weldTau (s.flatRay d t))‖ = ‖s.Λ (s.flatRay d t)‖ ^ k := by
        dsimp only [WeldSystem.flatRay]
        rw [← s.exp_fullTurn_weldTau hq.1, ← norm_pow, ← Complex.exp_nat_mul]
        dsimp [W]; rw [show fullTurn * (k : ℂ) * s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I)) =
          (k : ℕ) * (fullTurn * s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I))) by ring]
      rw [hW1]
      have hΛ : ‖s.Λ (s.flatRay d t)‖ ≤ C_Λ * Real.exp (-(beta upperFixedPoint - 1) * t) := by
        convert hq.2.2.2.2.1 using 2; simp; ring
      have hΛp := pow_le_pow_left₀ (norm_nonneg _) hΛ k
      rw [mul_pow, ← Real.exp_nat_mul] at hΛp
      refine hΛp.trans_eq ?_; congr 2; ring
    have h4 : ‖deriv (fun z => s.weldTau (s.flatW d z)) (-(t : ℂ) + (1 / 2 : ℂ) * I)‖ ≤ C_v :=
      hq.2.2.2.2.2.2
    dsimp only [rayInt]
    rw [norm_mul, norm_mul, norm_div, div_eq_mul_inv]
    calc
      ‖residual (juliaEval n) (s.X (s.flatRay d t))‖ *
          ‖deriv tetration (s.weldTau (s.flatRay d t))‖⁻¹ *
          ‖W (s.weldTau (s.flatRay d t))‖ *
          ‖deriv (fun z => s.weldTau (s.flatW d z)) (-(t : ℂ) + (1 / 2 : ℂ) * I)‖
        ≤ (C_res * (n : ℝ) ^ (-defectExponent s) * Real.exp (-c_b * (n : ℝ) * Real.exp (-t))) *
            (C_J * Real.exp (tipLambda.re * t)) *
            (C_Λ ^ k * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t)) * C_v :=
          mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
            h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity)
      _ = (C_res * C_J * C_Λ ^ k * C_v) * (n : ℝ) ^ (-defectExponent s) *
            (Real.exp (tipLambda.re * t) * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t)) *
            Real.exp (-c_b * (n : ℝ) * Real.exp (-t)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 3; ring
  have hrayInt_int (n : ℕ) (hn : 1 ≤ n) : IntegrableOn (rayInt n) (Ioi T₀) := by
    have hdom := (integral_exp_neg_mul_exp_neg_exp_le hη_pos hc_b (by omega : 0 < n) T₀).1.const_mul
      ((C_res * C_J * C_Λ ^ k * C_v) * (n : ℝ) ^ (-defectExponent s))
    refine hdom.mono' ((hrayInt_cont n).mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1 := hrayInt_bd n hn t ht.le
    linarith only [h1, show (C_res * C_J * C_Λ ^ k * C_v) * (n : ℝ) ^ (-defectExponent s) *
      Real.exp (-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * t) *
      Real.exp (-c_b * (n : ℝ) * Real.exp (-t)) =
      (C_res * C_J * C_Λ ^ k * C_v) * (n : ℝ) ^ (-defectExponent s) *
        (Real.exp (-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * t) *
          Real.exp (-c_b * (n : ℝ) * Real.exp (-t))) by ring]
  -- Exact decomposition of `harmonicError k n` for every `n ≥ 1`
  let vertErr (n : ℕ) : ℂ :=
    -(deriv kneser 1)⁻¹ * I * ∫ y in (0 : ℝ)..δ₁,
      (juliaAbel n ((-1 : ℂ) + (y : ℂ) * I + 1) * W ((-1 : ℂ) + (y : ℂ) * I + 1) -
        juliaAbel n ((-1 : ℂ) + (y : ℂ) * I) * W ((-1 : ℂ) + (y : ℂ) * I))
  let pieceAErr (n : ℕ) : ℂ :=
    -(deriv kneser 1)⁻¹ *
      (let F := halfPlanePrimitive 0 (δ₀ + 1) (fun τ => juliaAbel n τ * W τ)
       (F (s.weldTau w_end + 1) - F (s.weldTau w_end)) -
       (F (s.weldTau w_star + 1) - F (s.weldTau w_star)))
  have hdecomp (n : ℕ) (hn : 1 ≤ n) :
      harmonicError k n = vertErr n + pieceAErr n + (deriv kneser 1)⁻¹ * ∫ t in Ioi T₀, rayInt n t := by
    let H₀ : Set ℂ := {τ : ℂ | δ₀ < τ.im}
    have hf_ana : AnalyticOnNhd ℂ (fun τ => juliaAbel n τ * W τ) H₀ :=
      fun τ hτ => (juliaAbel_analytic_upperPlane n (hδ₀_pos.trans hτ)).fun_mul
        (analyticAt_cexp.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl)
    let F : ℂ → ℂ := halfPlanePrimitive 0 (δ₀ + 1) (fun τ => juliaAbel n τ * W τ)
    have hF_deriv (τ : ℂ) (hτ : τ ∈ H₀) : HasDerivAt F (juliaAbel n τ * W τ) τ :=
      hasDerivAt_upperHalfPlanePrimitive (by linarith only [hδ₀_pos]) hf_ana hτ
    let G : ℂ → ℂ := fun τ => F (τ + 1) - F τ
    have hG_deriv (τ : ℂ) (hτ : τ ∈ H₀) :
        HasDerivAt G (residual (juliaEval n) (tetration τ) / deriv tetration τ * W τ) τ := by
      have hτ1 : τ + 1 ∈ H₀ := by change δ₀ < (τ + 1).im; simpa using hτ
      have h1 : HasDerivAt (fun z => F (z + 1)) (juliaAbel n (τ + 1) * W (τ + 1)) τ := by
        simpa only [mul_one] using (hF_deriv (τ + 1) hτ1).comp τ ((hasDerivAt_id' τ).add_const 1)
      have hsub := h1.sub (hF_deriv τ hτ)
      convert hsub using 1
      rw [hW_per τ, ← sub_mul, juliaAbel_step_upperPlane n (hδ₀_pos.trans hτ)]
    -- Rectangle Cauchy shift from `[-1, 0]` to `[-1 + i δ₁, i δ₁]`
    let f : ℂ → ℂ := fun τ => juliaAbel n τ * W τ
    have hf_ana_pt (τ : ℂ) (hre : τ.re ∈ Icc (-1 : ℝ) 0) (him : |τ.im| ≤ δ_s) :
        AnalyticAt ℂ f τ := by
      have h1 := hstrip_real τ hre him
      exact (((juliaEval_analyticAt n _).comp h1.1).div h1.1.deriv h1.2.1).mul
        (analyticAt_cexp.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl)
    have hbot_eq : ∫ x in (-1 : ℝ)..0, f (x : ℂ) =
        (∫ u in (0 : ℝ)..1, f (((-1 : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ))) -
        I * ∫ y in (0 : ℝ)..δ₁, (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I)) := by
      have hf_diff : DifferentiableOn ℂ f (uIcc (-1 : ℝ) (-1 + 1) ×ℂ uIcc 0 δ₁) := by
        intro τ hτ
        rw [neg_add_cancel, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), uIcc_of_le hδ₁_pos.le] at hτ
        exact (hf_ana_pt τ hτ.1 (by rw [abs_of_nonneg hτ.2.1]; exact hτ.2.2.trans hδ₁_s)).differentiableAt.differentiableWithinAt
      have hi_r : IntervalIntegrable (fun y : ℝ => f (((-1 : ℝ) : ℂ) + (y : ℂ) * I + 1)) volume 0 δ₁ := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hδ₁_pos.le]
        intro y hy
        have hline : ContinuousAt (fun r : ℝ => ((-1 : ℝ) : ℂ) + (r : ℂ) * I + 1) y := by fun_prop
        have hfa := hf_ana_pt (((-1 : ℝ) : ℂ) + (y : ℂ) * I + 1) ⟨by simp, by simp⟩
          (by simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, one_im, add_zero,
            abs_of_nonneg hy.1]; exact hy.2.trans hδ₁_s)
        exact (hfa.continuousAt.comp_of_eq hline rfl).continuousWithinAt
      have hi_l : IntervalIntegrable (fun y : ℝ => f (((-1 : ℝ) : ℂ) + (y : ℂ) * I)) volume 0 δ₁ := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hδ₁_pos.le]
        intro y hy
        have hline : ContinuousAt (fun r : ℝ => ((-1 : ℝ) : ℂ) + (r : ℂ) * I) y := by fun_prop
        have hfa := hf_ana_pt (((-1 : ℝ) : ℂ) + (y : ℂ) * I) ⟨by simp, by simp⟩
          (by simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add,
            abs_of_nonneg hy.1]; exact hy.2.trans hδ₁_s)
        exact (hfa.continuousAt.comp_of_eq hline rfl).continuousWithinAt
      simpa only [neg_add_cancel, ofReal_zero, zero_mul, add_zero, ofReal_neg, ofReal_one] using
        harm_rect_bottom_eq_top_sub_vert hf_diff hi_r hi_l
    -- FTC on the horizontal top edge `s.weldTau w_star + u`
    have hInt_top : ∫ u in (0 : ℝ)..1, f (((-1 : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ)) = G (s.weldTau w_star) := by
      rw [← hτ_star]
      have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun r : ℝ => F (s.weldTau w_star + (r : ℂ))) (f (s.weldTau w_star + (u : ℂ))) u := by
        intro u _
        have huH : s.weldTau w_star + (u : ℂ) ∈ H₀ := by change δ₀ < (s.weldTau w_star + (u : ℂ)).im; simpa using hδ₀_star
        have hline : HasDerivAt (fun r : ℝ => s.weldTau w_star + (r : ℂ)) 1 u :=
          Complex.ofRealCLM.hasDerivAt.const_add _
        simpa only [mul_one] using (hF_deriv _ huH).comp u hline
      have hint : IntervalIntegrable (fun u : ℝ => f (s.weldTau w_star + (u : ℂ))) volume 0 1 := by
        apply ContinuousOn.intervalIntegrable
        intro u _
        have huH : s.weldTau w_star + (u : ℂ) ∈ H₀ := by change δ₀ < (s.weldTau w_star + (u : ℂ)).im; simpa using hδ₀_star
        have hline : ContinuousAt (fun r : ℝ => s.weldTau w_star + (r : ℂ)) u := by fun_prop
        exact ((hf_ana _ huH).continuousAt.comp_of_eq hline rfl).continuousWithinAt
      simpa only [G, ofReal_one, ofReal_zero, add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    -- FTC along Piece B (`[T₀, M]`) and send `M → ∞`
    have hPieceB_exact : G (s.weldTau w_end) = ∫ t in Ioi T₀, rayInt n t := by
      let φB : ℝ → ℂ := fun t => G (s.weldTau (s.flatRay d t))
      have hφB_deriv (t : ℝ) (ht : T₀ ≤ t) : HasDerivAt φB (-rayInt n t) t := by
        have hq := hstrip_tip (-(t : ℂ) + (1 / 2 : ℂ) * I) (by simp; linarith only [ht, hT₀_tip])
          (by simp; norm_num) (by simp; norm_num)
        have hline : HasDerivAt (fun r : ℝ => -(r : ℂ) + (1 / 2 : ℂ) * I) (-1) t :=
          Complex.ofRealCLM.hasDerivAt.neg.add_const _
        have hτd := ((s.weldTau_analytic _ hq.1).comp hq.2.1).differentiableAt.hasDerivAt.comp t hline
        have hGd := (hG_deriv _ (hδ₀_ray t ht)).comp t hτd
        have hGd' : HasDerivAt φB
            ((residual (juliaEval n) (s.X (s.flatRay d t)) /
              deriv tetration (s.weldTau (s.flatRay d t)) * W (s.weldTau (s.flatRay d t))) *
              (deriv (fun z => s.weldTau (s.flatW d z)) (-(t : ℂ) + (1 / 2 : ℂ) * I) * (-1))) t := by
          have h1 : HasDerivAt φB
              ((residual (juliaEval n) (tetration (s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I)))) /
                deriv tetration (s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I))) *
                W (s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I)))) *
                (deriv (fun z => s.weldTau (s.flatW d z)) (-(t : ℂ) + (1 / 2 : ℂ) * I) * (-1))) t := by
            simpa only [Function.comp_def, φB, WeldSystem.flatRay] using hGd
          rw [s.tetration_weldTau hq.1] at h1
          simpa only [WeldSystem.flatRay] using h1
        convert hGd' using 1
        dsimp [rayInt]; ring
      have hftc (M : ℝ) (hM : T₀ ≤ M) :
          φB T₀ - φB M = ∫ t in T₀..M, rayInt n t := by
        have hint : IntervalIntegrable (fun t => -rayInt n t) volume T₀ M :=
          ((hrayInt_cont n).mono (by rw [uIcc_of_le hM]; exact Icc_subset_Ici_self)).neg.intervalIntegrable
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hφB_deriv t (by rw [uIcc_of_le hM] at ht; exact ht.1)) hint
        rw [intervalIntegral.integral_neg] at h1
        linear_combination h1
      have hcap : Tendsto φB atTop (𝓝 0) :=
        harmonic_cap_tendsto s d hk hδ₀_lt1 hC_Λ hC_J
          (fun q hre h1 h2 => hstrip_tip q (by linarith only [hre, hT_hi_ge, hT₀_tip]) h1 h2)
          (fun t ht => hper_tip t (by linarith only [ht, hT_hi_ge, hT₀_tip]))
          hray_im_large hF_deriv
      have hlim_lhs : Tendsto (fun M : ℝ => φB T₀ - φB M) atTop (𝓝 (φB T₀)) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hcap
      have hlim_rhs : Tendsto (fun M : ℝ => ∫ t in T₀..M, rayInt n t) atTop (𝓝 (∫ t in Ioi T₀, rayInt n t)) :=
        intervalIntegral_tendsto_integral_Ioi T₀ (hrayInt_int n hn) tendsto_id
      exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ((eventually_ge_atTop T₀).mono fun M hM => (hftc M hM).symm))
    rw [harmonicError_eq_integral_of_pos hk n]
    change (deriv kneser 1)⁻¹ * ∫ x in (-1 : ℝ)..0, f (x : ℂ) = _
    rw [hbot_eq, hInt_top]
    have hsplit_G : G (s.weldTau w_star) = -(G (s.weldTau w_end) - G (s.weldTau w_star)) + ∫ t in Ioi T₀, rayInt n t := by
      rw [← hPieceB_exact]; ring
    rw [hsplit_G]
    dsimp only [vertErr, pieceAErr, G, F, f]
    ring
  -- Bound `vertErr n` and `pieceAErr n` geometrically → both vanish after scaling!
  have hvert_tend : Tendsto (fun n : ℕ =>
      Complex.exp (((k + firstDefectOrder s : ℕ) : ℂ) *
        stripFrequency tipDifferencePeriod * (Real.log (n : ℝ) : ℂ)) * vertErr n) atTop (𝓝 0) := by
    apply tendsto_exp_log_mul_geom_zero (C := ‖(deriv kneser 1)⁻¹‖ * (C_b * B_Jv * δ₁)) hr_b0.le hr_b1
    intro n hn
    dsimp only [vertErr]
    rw [norm_mul, norm_mul, norm_neg, norm_I, mul_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ =>
        juliaAbel n ((-1 : ℂ) + (y : ℂ) * I + 1) * W ((-1 : ℂ) + (y : ℂ) * I + 1) -
          juliaAbel n ((-1 : ℂ) + (y : ℂ) * I) * W ((-1 : ℂ) + (y : ℂ) * I))
      (a := (0 : ℝ)) (b := δ₁) (C := C_b * r_b ^ n * B_Jv) (by
        intro y hy
        rw [uIoc_of_le hδ₁_pos.le] at hy
        have hyc : y ∈ Icc (0 : ℝ) δ₁ := ⟨hy.1.le, hy.2⟩
        have h1 := hstrip_real ((-1 : ℂ) + (y : ℂ) * I) ⟨by simp, by simp⟩
          (by simp only [add_im, neg_im, one_im, neg_zero, mul_I_im, ofReal_re, zero_add,
            abs_of_nonneg hyc.1]; exact hyc.2.trans hδ₁_s)
        have h2 := hstrip_real ((-1 : ℂ) + (y : ℂ) * I + 1) ⟨by simp, by simp⟩
          (by simp only [add_im, neg_im, one_im, neg_zero, mul_I_im, ofReal_re, zero_add, add_zero,
            abs_of_nonneg hyc.1]; exact hyc.2.trans hδ₁_s)
        have hst := (tetration_step_of_analytic h1.1 h2.1).self_of_nhds
        have hstep : juliaAbel n ((-1 : ℂ) + (y : ℂ) * I + 1) - juliaAbel n ((-1 : ℂ) + (y : ℂ) * I) =
            residual (juliaEval n) (tetration ((-1 : ℂ) + (y : ℂ) * I)) /
              deriv tetration ((-1 : ℂ) + (y : ℂ) * I) := by
          unfold juliaAbel residual; rw [hst.1, hst.2, Complex.exp_neg]
          field_simp [h1.2.1, Complex.exp_ne_zero _]
        dsimp only
        rw [hW_per, ← sub_mul, hstep, norm_mul, norm_div, div_eq_mul_inv]
        have hy_ball : (-1 : ℂ) + (y : ℂ) * I ∈ ball (-1 : ℂ) ρ₀ := by
          rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hyc.1]
          exact hyc.2.trans_lt hδ₁_ρ
        have hgy := hg _ hy_ball
        have hb1 : ‖residual (juliaEval n) (tetration ((-1 : ℂ) + (y : ℂ) * I))‖ ≤ C_b * r_b ^ n := by
          rw [hgy.2.2.1]; exact hres_b n hn _ (mem_ball_zero_iff.mp hgy.1).le
        have hb2 : ‖deriv tetration ((-1 : ℂ) + (y : ℂ) * I)‖⁻¹ ≤ B_Jv := by
          rw [← norm_inv]; exact (hM_Jv ⟨y, hyc, rfl⟩).trans (le_max_left _ _)
        have hb3 : ‖W ((-1 : ℂ) + (y : ℂ) * I)‖ ≤ 1 := by
          dsimp only [W]; rw [Complex.norm_exp]
          apply Real.exp_le_one_iff.mpr
          have hre : (fullTurn * (k : ℂ) * ((-1 : ℂ) + (y : ℂ) * I)).re = -(2 * Real.pi * (k : ℝ) * y) := by
            dsimp [fullTurn]; simp
          rw [hre]
          have : 0 ≤ 2 * Real.pi * (k : ℝ) * y := by have := hyc.1; positivity
          linarith only [this]
        have hB_nn : 0 ≤ B_Jv := le_trans zero_le_one (le_max_right _ _)
        exact (mul_le_mul (mul_le_mul hb1 hb2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
          hb3 (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    rw [sub_zero, abs_of_pos hδ₁_pos] at hle
    linarith only [hle, show C_b * r_b ^ n * B_Jv * δ₁ = C_b * B_Jv * δ₁ * r_b ^ n by ring]
  have hpieceA_tend : Tendsto (fun n : ℕ =>
      Complex.exp (((k + firstDefectOrder s : ℕ) : ℂ) *
        stripFrequency tipDifferencePeriod * (Real.log (n : ℝ) : ℂ)) * pieceAErr n) atTop (𝓝 0) := by
    apply tendsto_exp_log_mul_geom_zero (C := ‖(deriv kneser 1)⁻¹‖ * (C_seg * B_JA * B_DA)) hr_seg0 hr_seg1
    intro n hn
    dsimp only [pieceAErr]
    rw [norm_mul, norm_neg, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    let H₀ : Set ℂ := {τ : ℂ | δ₀ < τ.im}
    have hf_ana : AnalyticOnNhd ℂ (fun τ => juliaAbel n τ * W τ) H₀ :=
      fun τ hτ => (juliaAbel_analytic_upperPlane n (hδ₀_pos.trans hτ)).fun_mul
        (analyticAt_cexp.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl)
    let F : ℂ → ℂ := halfPlanePrimitive 0 (δ₀ + 1) (fun τ => juliaAbel n τ * W τ)
    have hF_deriv (τ : ℂ) (hτ : τ ∈ H₀) : HasDerivAt F (juliaAbel n τ * W τ) τ :=
      hasDerivAt_upperHalfPlanePrimitive (by linarith only [hδ₀_pos]) hf_ana hτ
    let G : ℂ → ℂ := fun τ => F (τ + 1) - F τ
    have hG_deriv (τ : ℂ) (hτ : τ ∈ H₀) :
        HasDerivAt G (residual (juliaEval n) (tetration τ) / deriv tetration τ * W τ) τ := by
      have hτ1 : τ + 1 ∈ H₀ := by change δ₀ < (τ + 1).im; simpa using hτ
      have h1 : HasDerivAt (fun z => F (z + 1)) (juliaAbel n (τ + 1) * W (τ + 1)) τ := by
        simpa only [mul_one] using (hF_deriv (τ + 1) hτ1).comp τ ((hasDerivAt_id' τ).add_const 1)
      have hsub := h1.sub (hF_deriv τ hτ)
      convert hsub using 1
      rw [hW_per τ, ← sub_mul, juliaAbel_step_upperPlane n (hδ₀_pos.trans hτ)]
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
      rwa [s.tetration_weldTau hmem] at hGd
    have hle := norm_increment_le zero_le_one
      (fun u hu => (hφA_deriv u hu).continuousAt.continuousWithinAt)
      (integrableOn_const (C := C_seg * r_seg ^ n * B_JA * B_DA) measure_Ioo_lt_top.ne)
      (fun u hu => by
        have hu' := Ioo_subset_Icc_self hu
        refine ⟨(hφA_deriv u hu').differentiableAt, ?_⟩
        rw [(hφA_deriv u hu').deriv, norm_mul, norm_mul, norm_div, div_eq_mul_inv]
        have h1 : ‖residual (juliaEval n) (s.X (γA u))‖ ≤ C_seg * r_seg ^ n :=
          hres_seg n hn (γA u) (hγA_norm u hu')
        have h2 : ‖deriv tetration (s.weldTau (γA u))‖⁻¹ ≤ B_JA := by
          rw [← norm_inv]; exact (hM_JA ⟨u, hu', rfl⟩).trans (le_max_left _ _)
        have h3 : ‖W (s.weldTau (γA u))‖ ≤ 1 := by
          have hW1 : ‖W (s.weldTau (γA u))‖ = ‖s.Λ (γA u)‖ ^ k := by
            rw [← s.exp_fullTurn_weldTau (hγA_mem u hu'), ← norm_pow, ← Complex.exp_nat_mul]
            dsimp [W]; rw [show fullTurn * (k : ℂ) * s.weldTau (γA u) =
              (k : ℕ) * (fullTurn * s.weldTau (γA u)) by ring]
          rw [hW1]
          exact pow_le_one₀ (norm_nonneg _)
            (mem_ball_zero_iff.mp (s.bij.mapsTo (s.η_mem (s.sub (hγA_mem u hu'))))).le
        have h4 : ‖deriv s.weldTau (γA u) * (w_end - w_star)‖ ≤ B_DA :=
          (hM_DA ⟨u, hu', rfl⟩).trans (le_max_left _ _)
        have hB1 : 0 ≤ B_JA := le_trans zero_le_one (le_max_right _ _)
        have hB2 : 0 ≤ B_DA := le_trans zero_le_one (le_max_right _ _)
        calc
          _ ≤ (C_seg * r_seg ^ n) * B_JA * 1 * B_DA :=
            mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
              h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity)
          _ = C_seg * r_seg ^ n * B_JA * B_DA := by ring)
    have hφ1 : φA 1 = G (s.weldTau w_end) := by simp [φA, γA]
    have hφ0 : φA 0 = G (s.weldTau w_star) := by simp [φA, γA]
    rw [hφ1, hφ0, MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one,
      sub_zero, smul_eq_mul, one_mul] at hle
    exact hle.trans_eq (by ring)
  -- Main Piece B integral: substitute `t = Real.log n - x` and apply Dominated Convergence!
  let scaleC (n : ℕ) : ℂ :=
    Complex.exp (((k + firstDefectOrder s : ℕ) : ℂ) *
      stripFrequency tipDifferencePeriod * (Real.log (n : ℝ) : ℂ))
  let F_n (n : ℕ) (x : ℝ) : ℂ :=
    Set.indicator (Iio (Real.log (n : ℝ) - T₀))
      (fun y => (deriv kneser 1)⁻¹ * scaleC n * rayInt n (Real.log (n : ℝ) - y)) x
  let F_lim (x : ℝ) : ℂ :=
    harmonicLimitPrefactor s d k *
      (zoomResidual s d ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) *
        Complex.exp (((k : ℂ) * stripFrequency tipDifferencePeriod - tipLambda) *
          ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * I)))
  have hInt_sub (n : ℕ) :
      scaleC n * ((deriv kneser 1)⁻¹ * ∫ t in Ioi T₀, rayInt n t) = ∫ x : ℝ, F_n n x := by
    rw [← mul_assoc, mul_comm (scaleC n) (deriv kneser 1)⁻¹, ← integral_const_mul,
      ← integral_indicator measurableSet_Ioi]
    have hshift := MeasureTheory.integral_sub_left_eq_self
      (Set.indicator (Ioi T₀) (fun t => (deriv kneser 1)⁻¹ * scaleC n * rayInt n t))
      volume (Real.log (n : ℝ))
    rw [← hshift]
    congr 1; ext x
    dsimp only [F_n]
    by_cases hx : x < Real.log (n : ℝ) - T₀
    · have h1 : Real.log (n : ℝ) - x ∈ Ioi T₀ := by change T₀ < Real.log (n : ℝ) - x; linarith only [hx]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show x ∈ Iio (Real.log (n : ℝ) - T₀) from hx)]
    · have h1 : Real.log (n : ℝ) - x ∉ Ioi T₀ := by change ¬ (T₀ < Real.log (n : ℝ) - x); linarith only [hx]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show x ∉ Iio (Real.log (n : ℝ) - T₀) from hx)]
  -- Dominating function on `ℝ`
  let C_dom : ℝ := ‖(deriv kneser 1)⁻¹‖ * (C_res * C_J * C_Λ ^ k * C_v)
  let bound (x : ℝ) : ℝ :=
    C_dom * (Real.exp (((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * x) *
      Real.exp (-c_b * Real.exp x))
  have hbound_int : Integrable bound := (integrable_exp_mul_exp_neg_exp hη_pos hc_b).const_mul C_dom
  have hFn_meas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (F_n n) volume := by
    refine Eventually.of_forall fun n => ?_
    have hcont : ContinuousOn (fun y : ℝ => (deriv kneser 1)⁻¹ * scaleC n * rayInt n (Real.log (n : ℝ) - y))
        (Iio (Real.log (n : ℝ) - T₀)) := by
      have h1 : ContinuousOn (fun y : ℝ => rayInt n (Real.log (n : ℝ) - y)) (Iio (Real.log (n : ℝ) - T₀)) :=
        (hrayInt_cont n).comp (continuous_const.sub continuous_id).continuousOn
          (fun y hy => show T₀ ≤ Real.log (n : ℝ) - y by change y < Real.log (n : ℝ) - T₀ at hy; linarith only [hy])
      exact continuousOn_const.mul h1
    exact (aestronglyMeasurable_indicator_iff measurableSet_Iio).mpr
      (hcont.aestronglyMeasurable measurableSet_Iio)
  have hFn_bd : ∀ᶠ n : ℕ in atTop, ∀ᵐ x : ℝ, ‖F_n n x‖ ≤ bound x := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall fun x => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    by_cases hx : x ∈ Iio (Real.log (n : ℝ) - T₀)
    · dsimp only [F_n]
      rw [Set.indicator_of_mem hx, norm_mul, norm_mul]
      have ht : T₀ ≤ Real.log (n : ℝ) - x := by change x < Real.log (n : ℝ) - T₀ at hx; linarith only [hx]
      have hrb := hrayInt_bd n hn (Real.log (n : ℝ) - x) ht
      have hsc : ‖scaleC n‖ = (n : ℝ) ^ (((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1)) := by
        dsimp only [scaleC]
        rw [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, mul_re,
          natCast_re, natCast_im, zero_mul, sub_zero, stripFrequency_tipDifferencePeriod_eq,
          add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
          Real.rpow_def_of_pos hn_pos, mul_comm]
      have hexp_t : Real.exp (-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * (Real.log (n : ℝ) - x)) =
          (n : ℝ) ^ (-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re)) *
            Real.exp (((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * x) := by
        rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg,
          show -(-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * x) =
            ((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * x by ring,
          Real.rpow_def_of_pos hn_pos]
        congr 2; ring
      have hexp_cb : Real.exp (-c_b * (n : ℝ) * Real.exp (-(Real.log (n : ℝ) - x))) =
          Real.exp (-c_b * Real.exp x) := by
        congr 1
        rw [show -(Real.log (n : ℝ) - x) = x - Real.log (n : ℝ) by ring, Real.exp_sub,
          Real.exp_log hn_pos]
        field_simp [hn_pos.ne']
      have hpow_cancel :
          (n : ℝ) ^ (((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1)) *
            (n : ℝ) ^ (-defectExponent s) *
            (n : ℝ) ^ (-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re)) = 1 := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        have h0 : ((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1) +
            (-defectExponent s) + (-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re)) = 0 := by
          unfold defectExponent; push_cast; ring
        rw [h0, Real.rpow_zero]
      rw [hexp_t, hexp_cb] at hrb
      rw [hsc]
      calc
        ‖(deriv kneser 1)⁻¹‖ * (n : ℝ) ^ (((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1)) *
            ‖rayInt n (Real.log (n : ℝ) - x)‖
          ≤ ‖(deriv kneser 1)⁻¹‖ * (n : ℝ) ^ (((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1)) *
              ((C_res * C_J * C_Λ ^ k * C_v) * (n : ℝ) ^ (-defectExponent s) *
                ((n : ℝ) ^ (-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re)) *
                  Real.exp (((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * x)) *
                Real.exp (-c_b * Real.exp x)) :=
            mul_le_mul_of_nonneg_left hrb (by positivity)
        _ = C_dom * ((n : ℝ) ^ (((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1)) *
              (n : ℝ) ^ (-defectExponent s) *
              (n : ℝ) ^ (-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re))) *
              (Real.exp (((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re) * x) *
                Real.exp (-c_b * Real.exp x)) := by dsimp [C_dom]; ring
        _ = bound x := by rw [hpow_cancel, mul_one]
    · dsimp only [F_n]
      rw [Set.indicator_of_notMem hx, norm_zero]
      dsimp only [bound, C_dom]; positivity
  -- Pointwise convergence `F_n n x → F_lim x` for every `x : ℝ`
  have hFn_lim : ∀ᵐ x : ℝ, Tendsto (fun n : ℕ => F_n n x) atTop (𝓝 (F_lim x)) := by
    refine Eventually.of_forall fun x => ?_
    let v : ℂ := (x : ℂ) + ((1 / 2 : ℝ) : ℂ) * I
    let q_n (n : ℕ) : ℂ := -(Real.log (n : ℝ) : ℂ) + v
    have hq_re_eq (n : ℕ) : (q_n n).re = -Real.log (n : ℝ) + x := by
      simp only [q_n, v, add_re, neg_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero,
        zero_mul, sub_zero, add_zero]
    have hq_im_eq (n : ℕ) : (q_n n).im = 1 / 2 := by
      simp only [q_n, v, add_im, neg_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_zero,
        mul_one, neg_zero, zero_add, add_zero]
    have hq_left : Tendsto (fun n : ℕ => -Real.log (n : ℝ) + x) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atBot_add
        tendsto_const_nhds
    have hu_zero : Tendsto (fun n : ℕ => Complex.exp (tipLambda * q_n n) * d.g 0) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => Complex.exp (tipLambda * q_n n)) atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        have heq : (fun n : ℕ => ‖Complex.exp (tipLambda * q_n n)‖) =
            fun n : ℕ => Real.exp (tipLambda.re * (-Real.log (n : ℝ) + x) + -(tipLambda.im * (1 / 2))) := by
          ext n; rw [Complex.norm_exp, mul_re, hq_re_eq, hq_im_eq, sub_eq_add_neg]
        rw [heq]
        exact Real.tendsto_exp_atBot.comp ((hq_left.const_mul_atBot tipLambda_re_pos).atBot_add tendsto_const_nhds)
      simpa only [zero_mul] using h0.mul_const (d.g 0)
    have hη_zero : Tendsto (fun n : ℕ =>
        etaTipConst s d * Complex.exp (stripFrequency tipDifferencePeriod * q_n n)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => Complex.exp (stripFrequency tipDifferencePeriod * q_n n)) atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        have hre : (stripFrequency tipDifferencePeriod).re = beta upperFixedPoint - 1 := by
          rw [stripFrequency_tipDifferencePeriod_eq]; simp
        have heq : (fun n : ℕ => ‖Complex.exp (stripFrequency tipDifferencePeriod * q_n n)‖) =
            fun n : ℕ => Real.exp ((beta upperFixedPoint - 1) * (-Real.log (n : ℝ) + x) +
              -((stripFrequency tipDifferencePeriod).im * (1 / 2))) := by
          ext n; rw [Complex.norm_exp, mul_re, hre, hq_re_eq, hq_im_eq, sub_eq_add_neg]
        rw [heq]
        exact Real.tendsto_exp_atBot.comp ((hq_left.const_mul_atBot hβ1).atBot_add tendsto_const_nhds)
      simpa only [mul_zero] using h0.const_mul (etaTipConst s d)
    have hdψ_lim : Tendsto (fun n : ℕ => deriv d.ψ (Complex.exp (tipLambda * q_n n) * d.g 0))
        atTop (𝓝 (deriv d.ψ 0)) :=
      d.hol.deriv.continuousAt.tendsto.comp hu_zero
    have hpsi_lim : Tendsto (fun n : ℕ =>
        kneserPsi s (etaTipConst s d * Complex.exp (stripFrequency tipDifferencePeriod * q_n n)))
        atTop (𝓝 1) := by
      simpa only [kneserPsi_zero] using (kneserPsi_analyticOnNhd s 0 s.zero_mem).continuousAt.tendsto.comp hη_zero
    have hdslope_lim : Tendsto (fun n : ℕ =>
        dslope s.κ 0 (etaTipConst s d * Complex.exp (stripFrequency tipDifferencePeriod * q_n n)))
        atTop (𝓝 (deriv s.κ 0)) := by
      simpa only [dslope_same] using (analyticAt_dslope (s.kh 0 s.zero_mem) 0).continuousAt.tendsto.comp hη_zero
    have hres_lim : Tendsto (fun n : ℕ =>
        zoomScale s n * residual (juliaEval n) (d.flat (q_n n))) atTop (𝓝 (-zoomResidual s d v)) := by
      have h1 := (zoom_neg_residual_flat_tendsto s d v).neg
      simpa only [neg_neg] using h1
    have hden_ne : tipDifferencePeriod * upperFixedPoint * d.g 0 * deriv d.ψ 0 * (1 : ℂ) ^ 2 ≠ 0 := by
      rw [one_pow, mul_one]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero tipDifferencePeriod_ne_zero upperFixedPoint_spec.ne_zero') d.unit) d.reg
    have hden_lim : Tendsto (fun n : ℕ =>
        tipDifferencePeriod * upperFixedPoint * d.g 0 *
          deriv d.ψ (Complex.exp (tipLambda * q_n n) * d.g 0) *
          (kneserPsi s (etaTipConst s d * Complex.exp (stripFrequency tipDifferencePeriod * q_n n))) ^ 2)
        atTop (𝓝 (tipDifferencePeriod * upperFixedPoint * d.g 0 * deriv d.ψ 0 * (1 : ℂ) ^ 2)) :=
      ((hdψ_lim.const_mul (tipDifferencePeriod * upperFixedPoint * d.g 0)).mul (hpsi_lim.pow 2))
    have hcomb_lim : Tendsto (fun n : ℕ =>
        (deriv kneser 1)⁻¹ *
          ((zoomScale s n * residual (juliaEval n) (d.flat (q_n n))) *
            (etaTipConst s d ^ k *
              (dslope s.κ 0 (etaTipConst s d * Complex.exp (stripFrequency tipDifferencePeriod * q_n n))) ^ k) *
            Complex.exp (((k : ℂ) * stripFrequency tipDifferencePeriod - tipLambda) * v)) /
          (tipDifferencePeriod * upperFixedPoint * d.g 0 *
            deriv d.ψ (Complex.exp (tipLambda * q_n n) * d.g 0) *
            (kneserPsi s (etaTipConst s d * Complex.exp (stripFrequency tipDifferencePeriod * q_n n))) ^ 2))
        atTop (𝓝 (F_lim x)) := by
      have hnum_lim := (((hres_lim.mul ((hdslope_lim.pow k).const_mul (etaTipConst s d ^ k))).mul_const
        (Complex.exp (((k : ℂ) * stripFrequency tipDifferencePeriod - tipLambda) * v))).const_mul (deriv kneser 1)⁻¹)
      have hdiv := hnum_lim.div hden_lim hden_ne
      have hval_eq :
          (deriv kneser 1)⁻¹ *
            (-zoomResidual s d v * (etaTipConst s d ^ k * deriv s.κ 0 ^ k) *
              Complex.exp (((k : ℂ) * stripFrequency tipDifferencePeriod - tipLambda) * v)) /
            (tipDifferencePeriod * upperFixedPoint * d.g 0 * deriv d.ψ 0 * (1 : ℂ) ^ 2) = F_lim x := by
        dsimp only [F_lim, harmonicLimitPrefactor, v]
        rw [one_pow, mul_one, mul_pow]
        have hne1 := deriv_kneser_one_ne_zero
        have hne2 := tipDifferencePeriod_ne_zero
        have hne3 := upperFixedPoint_spec.ne_zero'
        have hne4 := d.unit
        have hne5 := d.reg
        field_simp [hne1, hne2, hne3, hne4, hne5]
      rwa [hval_eq] at hdiv
    refine hcomb_lim.congr' ?_
    have hlog_gt : ∀ᶠ n : ℕ in atTop, x < Real.log (n : ℝ) - T₀ :=
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop (x + T₀))).mono fun n hn => by
        change x + T₀ < Real.log (n : ℝ) at hn; linarith only [hn]
    filter_upwards [hlog_gt] with n hn
    have hq_eq : -((Real.log (n : ℝ) - x : ℝ) : ℂ) + (1 / 2 : ℂ) * I = q_n n := by
      dsimp [q_n, v]; push_cast; ring
    have hq_re : (q_n n).re ≤ -T_r := by
      rw [hq_re_eq]; linarith only [hn, hT₀_r]
    have hrat := hratio_ex (q_n n) hq_re (by rw [hq_im_eq]; norm_num) (by rw [hq_im_eq]; norm_num)
    have hW_eq : W (s.weldTau (s.flatW d (q_n n))) =
        (etaTipConst s d) ^ k *
          (dslope s.κ 0 (s.η (s.flatW d (q_n n)))) ^ k *
          Complex.exp ((k : ℂ) * stripFrequency tipDifferencePeriod * q_n n) := by
      have h1 : W (s.weldTau (s.flatW d (q_n n))) = (s.Λ (s.flatW d (q_n n))) ^ k := by
        rw [← s.exp_fullTurn_weldTau hrat.1, ← Complex.exp_nat_mul]
        dsimp [W]; rw [show fullTurn * (k : ℂ) * s.weldTau (s.flatW d (q_n n)) =
          (k : ℕ) * (fullTurn * s.weldTau (s.flatW d (q_n n))) by ring]
      have hκ_eq : s.Λ (s.flatW d (q_n n)) =
          s.η (s.flatW d (q_n n)) * dslope s.κ 0 (s.η (s.flatW d (q_n n))) := by
        change s.κ (s.η (s.flatW d (q_n n))) = _
        simpa only [sub_zero, s.k0, smul_eq_mul] using
          (sub_smul_dslope s.κ 0 (s.η (s.flatW d (q_n n)))).symm
      rw [h1, hκ_eq, hrat.2.2.2.1, mul_pow, mul_pow, ← Complex.exp_nat_mul]
      rw [show (k : ℕ) * (stripFrequency tipDifferencePeriod * q_n n) =
        (k : ℂ) * stripFrequency tipDifferencePeriod * q_n n by ring]
      ring
    have hexp_comb :
        scaleC n * Complex.exp (-tipLambda * q_n n) *
          Complex.exp ((k : ℂ) * stripFrequency tipDifferencePeriod * q_n n) =
        zoomScale s n * Complex.exp (((k : ℂ) * stripFrequency tipDifferencePeriod - tipLambda) * v) := by
      dsimp only [scaleC, zoomScale, defectComplexExp, q_n]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp only [F_n]
    rw [Set.indicator_of_mem (show x ∈ Iio (Real.log (n : ℝ) - T₀) from hn)]
    dsimp only [rayInt, WeldSystem.flatRay]
    rw [hq_eq, hrat.2.2.1]
    have hray_step :
        residual (juliaEval n) (d.flat (q_n n)) / deriv tetration (s.weldTau (s.flatW d (q_n n))) *
          W (s.weldTau (s.flatW d (q_n n))) * deriv (fun z => s.weldTau (s.flatW d z)) (q_n n) =
        residual (juliaEval n) (d.flat (q_n n)) * W (s.weldTau (s.flatW d (q_n n))) *
          ((deriv tetration (s.weldTau (s.flatW d (q_n n))))⁻¹ *
            deriv (fun z => s.weldTau (s.flatW d z)) (q_n n)) := by
      rw [div_eq_mul_inv]; ring
    rw [hray_step, hrat.2.2.2.2, hW_eq, hrat.2.2.2.1]
    set den := tipDifferencePeriod * upperFixedPoint * d.g 0 *
      deriv d.ψ (Complex.exp (tipLambda * q_n n) * d.g 0) *
      (kneserPsi s (etaTipConst s d * Complex.exp (stripFrequency tipDifferencePeriod * q_n n))) ^ 2
    set dsl := dslope s.κ 0 (etaTipConst s d * Complex.exp (stripFrequency tipDifferencePeriod * q_n n))
    have hrearr :
        (deriv kneser 1)⁻¹ * scaleC n *
          (residual (juliaEval n) (d.flat (q_n n)) *
            (etaTipConst s d ^ k * dsl ^ k *
              Complex.exp ((k : ℂ) * stripFrequency tipDifferencePeriod * q_n n)) *
            (Complex.exp (-tipLambda * q_n n) / den)) =
        (deriv kneser 1)⁻¹ *
          ((scaleC n * Complex.exp (-tipLambda * q_n n) *
              Complex.exp ((k : ℂ) * stripFrequency tipDifferencePeriod * q_n n)) *
            residual (juliaEval n) (d.flat (q_n n)) *
            (etaTipConst s d ^ k * dsl ^ k)) / den := by ring
    rw [hrearr, hexp_comb]
    ring
  have hmain_lim : Tendsto (fun n : ℕ => ∫ x : ℝ, F_n n x) atTop (𝓝 (harmonicLimitConst s d k)) := by
    have h1 := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      hFn_meas hFn_bd hbound_int hFn_lim
    have hlim_eq : (∫ x : ℝ, F_lim x) = harmonicLimitConst s d k := by
      dsimp only [F_lim, harmonicLimitConst, harmonicMellinIntegral]
      rw [integral_const_mul]
    rwa [hlim_eq] at h1
  -- Combine `vertErr`, `pieceAErr`, and `main`!
  have hsum_lim : Tendsto (fun n : ℕ =>
      scaleC n * vertErr n + scaleC n * pieceAErr n + ∫ x : ℝ, F_n n x)
      atTop (𝓝 (harmonicLimitConst s d k)) := by
    simpa only [zero_add] using (hvert_tend.add hpieceA_tend).add hmain_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hdecomp n hn, mul_add, mul_add, hInt_sub n]

/-- Equivalent `cpow` form of `harmonicError_asymptotic_limit`:
`(n : ℂ) ^ ((k + m₀) * ((β - 1) + i (ω / 2))) * harmonicError k n → harmonicLimitConst s d k`. -/
theorem harmonicError_cpow_asymptotic_limit (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
      ((n : ℂ) ^ (((k + firstDefectOrder s : ℕ) : ℂ) *
        (((beta upperFixedPoint - 1 : ℝ) : ℂ) +
          ((rotationFrequency upperFixedPoint / 2 : ℝ) : ℂ) * I))) *
        harmonicError k n)
      atTop (𝓝 (harmonicLimitConst s d k)) := by
  refine (harmonicError_asymptotic_limit s d k hk).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_eq : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [Complex.cpow_def_of_ne_zero hn_ne, hlog_eq, stripFrequency_tipDifferencePeriod_eq,
    mul_comm (Complex.ofReal (Real.log _))]

/-- Conjugate `cpow` form (corresponding to standard Fourier coefficients `conj (harmonicError k n)`):
`(n : ℂ) ^ ((k + m₀) * ((β - 1) - i (ω / 2))) * conj (harmonicError k n) → conj (harmonicLimitConst s d k)`. -/
theorem harmonicError_conj_cpow_asymptotic_limit (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
      ((n : ℂ) ^ (((k + firstDefectOrder s : ℕ) : ℂ) *
        (((beta upperFixedPoint - 1 : ℝ) : ℂ) -
          ((rotationFrequency upperFixedPoint / 2 : ℝ) : ℂ) * I))) *
        conj (harmonicError k n))
      atTop (𝓝 (conj (harmonicLimitConst s d k))) := by
  have h1 := Complex.continuous_conj.continuousAt.tendsto.comp
    (harmonicError_asymptotic_limit s d k hk)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_eq : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  dsimp only [Function.comp_apply]
  rw [map_mul, ← Complex.exp_conj, Complex.cpow_def_of_ne_zero hn_ne, hlog_eq]
  congr 2
  rw [stripFrequency_tipDifferencePeriod_eq]
  simp only [map_mul, map_add, map_natCast, conj_ofReal, conj_I, mul_neg]
  ring

/-- Exact power-law modulus limit for every `k ≥ 1`:
`n ^ ((k + m₀) * (β - 1)) * ‖harmonicError k n‖ → ‖harmonicLimitConst s d k‖`. -/
theorem harmonicError_norm_asymptotic_limit (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1)) *
        ‖harmonicError k n‖)
      atTop (𝓝 ‖harmonicLimitConst s d k‖) := by
  have h1 := (harmonicError_asymptotic_limit s d k hk).norm
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    mul_re, natCast_re, natCast_im, zero_mul, sub_zero, stripFrequency_tipDifferencePeriod_eq,
    add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
    Real.rpow_def_of_pos hn_pos, mul_comm (Real.log _)]

/-! ## Section 3: Exact Cauchy Representation on `D`-Period Strips & Non-Vanishing (`exists_nonzero_harmonic_limit`) -/

/-- Exact separation bound: for `u : ℂ` with `u.im ∈ [0.05, tipDifferencePeriod.im - 0.05]`,
`‖exp (stripFrequency tipDifferencePeriod * u) - 1‖ ≥ 1 / 100`. -/
private theorem norm_exp_stripFreq_sub_one_ge {u : ℂ}
    (hu1 : (0.05 : ℝ) ≤ u.im) (hu2 : u.im ≤ tipDifferencePeriod.im - 0.05) :
    (1 / 100 : ℝ) ≤ ‖Complex.exp (stripFrequency tipDifferencePeriod * u) - 1‖ := by
  let D := tipDifferencePeriod
  let w := stripFrequency D * u
  have hDr := tipDifferencePeriod_bounds.1
  have hDi := tipDifferencePeriod_im_tight
  have hD_ne : D ≠ 0 := tipDifferencePeriod_ne_zero
  -- Exact identity `D.im * w.im = 2 * π * u.im + D.re * w.re` (from `D * w = 2πi * u`)
  have hident : D.im * w.im = 2 * Real.pi * u.im + D.re * w.re := by
    have hDw : D * w = fullTurn * u := by
      dsimp only [w]
      rw [← mul_assoc, mul_comm D, stripFrequency_tipDifferencePeriod_mul_self]
    have hre := congrArg Complex.re hDw
    simp only [mul_re, fullTurn_re, fullTurn_im, zero_mul, zero_sub] at hre
    linarith only [hre]
  rcases le_total (1 / 10 : ℝ) |w.re| with hbig | hsmall
  · have htri : |Real.exp w.re - 1| ≤ ‖Complex.exp w - 1‖ := by
      have := abs_norm_sub_norm_le (Complex.exp w) 1
      rwa [Complex.norm_exp, norm_one] at this
    refine le_trans ?_ htri
    rcases le_or_gt 0 w.re with hpos | hneg
    · rw [abs_of_nonneg hpos] at hbig
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hpos))]
      linarith only [Real.add_one_le_exp w.re, hbig]
    · rw [abs_of_neg hneg] at hbig
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hneg.le)), neg_sub]
      have h1 : (11 / 10 : ℝ) ≤ Real.exp (-w.re) := by linarith only [Real.add_one_le_exp (-w.re), hbig]
      rw [Real.exp_neg] at h1
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 11 / 10) h1
      rw [inv_inv] at hinv
      linarith only [hinv]
  · have hwre_b := abs_le.mp hsmall
    have hdim_pos : 0 < D.im := by linarith only [hDi.1]
    have hwim_lo : (0.15 : ℝ) < w.im := by
      have h1 : D.im * (0.15 : ℝ) < 2 * Real.pi * u.im + D.re * w.re := by
        nlinarith only [hu1, hDr.1, hDr.2, hDi.1, hDi.2, hwre_b.1, hwre_b.2, Real.pi_gt_d6]
      exact lt_of_mul_lt_mul_left (by linarith only [h1, hident]) hdim_pos.le
    have hwim_hi : w.im < 2 * Real.pi - 0.15 := by
      have h1 : 2 * Real.pi * u.im + D.re * w.re < D.im * (2 * Real.pi - 0.15) := by
        nlinarith only [hu2, hDr.1, hDr.2, hDi.1, hDi.2, hwre_b.1, hwre_b.2, Real.pi_gt_d6, Real.pi_lt_d6]
      exact lt_of_mul_lt_mul_left (by linarith only [h1, hident]) hdim_pos.le
    have hcos_le : Real.cos w.im ≤ 0.99 := by
      have hcos_015 : Real.cos (0.15 : ℝ) ≤ 0.99 := by
        have h := Real.cos_bound (x := 0.15) (by norm_num)
        rw [abs_le] at h; norm_num at h; linarith only [h.2]
      rcases le_total w.im Real.pi with hle | hgt
      · exact (Real.strictAntiOn_cos.antitoneOn
          ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩
          ⟨by linarith only [hwim_lo], hle⟩ hwim_lo.le).trans hcos_015
      · have h1 := Real.strictAntiOn_cos.antitoneOn
          ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩
          ⟨by linarith only [hwim_hi], by linarith only [hgt]⟩ (by linarith only [hwim_hi] : (0.15 : ℝ) ≤ 2 * Real.pi - w.im)
        rw [Real.cos_two_pi_sub] at h1
        exact h1.trans hcos_015
    have hexp_lo : (9 / 10 : ℝ) ≤ Real.exp w.re := by linarith only [Real.add_one_le_exp w.re, hwre_b.1]
    have hsq_exp : ‖Complex.exp w - 1‖ ^ 2 =
        (Real.exp w.re - 1) ^ 2 + 2 * Real.exp w.re * (1 - Real.cos w.im) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, Complex.exp_re, one_re, sub_im, Complex.exp_im, one_im, sub_zero]
      linear_combination (Real.exp w.re) ^ 2 * Real.sin_sq_add_cos_sq w.im
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hsq_exp]
    have hsq0 : 0 ≤ (Real.exp w.re - 1) ^ 2 := sq_nonneg _
    nlinarith only [hsq0, hexp_lo, hcos_le]

set_option maxHeartbeats 800000 in
/-- Exact Cauchy integral representation for `E(v) = zoomLimit s d v - d_{m₀} * exp ((λ + m₀ μ₁) v)`
on any `D`-period strip `Im v ∈ (y, y + Im D)` with `y ∈ [0.05, 3.09]`. -/
private theorem zoomError_cauchy_representation (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) {y : ℝ} (hy1 : (0.05 : ℝ) ≤ y) (hy2 : y ≤ 3.09)
    {v₀ : ℂ} (hv₁ : y < v₀.im) (hv₂ : v₀.im < y + tipDifferencePeriod.im) :
    let E : ℂ → ℂ := fun v => zoomLimit s d v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)
    let μ₁ : ℂ := stripFrequency tipDifferencePeriod
    Complex.exp (-tipLambda * v₀) * E v₀ =
      tipDifferencePeriod⁻¹ * ∫ x : ℝ,
        (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) /
          (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) - Complex.exp (μ₁ * v₀))) *
        (Complex.exp (-tipLambda * ((x : ℂ) + (y : ℂ) * I)) *
          zoomResidual s d ((x : ℂ) + (y : ℂ) * I)) := by
  intro E μ₁
  let D := tipDifferencePeriod
  have hD_ne : D ≠ 0 := tipDifferencePeriod_ne_zero
  have hμ₁_ne : μ₁ ≠ 0 := stripFrequency_tipDifferencePeriod_ne_zero
  have hμ₁_re : μ₁.re = beta upperFixedPoint - 1 := by
    dsimp [μ₁]; rw [stripFrequency_tipDifferencePeriod_eq]; simp
  have hβ1 : 0 < beta upperFixedPoint - 1 := by linarith only [beta_upperFixedPoint_gt]
  have hη : 0 < beta upperFixedPoint - 1 - tipLambda.re := by
    linarith only [beta_upperFixedPoint_gt, tipLambda_re_lt]
  have hy_top_le : y + D.im ≤ tipPeriod.im - Real.pi - 0.05 := by
    have hK_im : tipPeriod.im - Real.pi = Real.pi + D.im := by
      dsimp [D, tipDifferencePeriod]; rw [fullTurn_im]; ring
    linarith only [hy2, hK_im, Real.pi_gt_d6]
  have hD_im_pos : 0 < D.im := by linarith only [tipDifferencePeriod_im_tight.1]
  -- Define entire `G_E(v) = exp (-tipLambda * v) * E(v)` and verify `G_E(v) - G_E(v + D) = exp (-λ v) * R(v)`
  let G_E : ℂ → ℂ := fun v => Complex.exp (-tipLambda * v) * E v
  have hG_diff : Differentiable ℂ G_E :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul (-tipLambda))).mul
      ((zoomLimit_differentiable s d).sub
        ((Complex.differentiable_exp.comp (differentiable_id.const_mul (defectComplexExp s))).const_mul _))
  have hG_jump (v : ℂ) : G_E v - G_E (v + D) = Complex.exp (-tipLambda * v) * zoomResidual s d v := by
    have hL_ne : upperFixedPoint ≠ 0 := upperFixedPoint_spec.ne_zero'
    have hper : zoomLimit s d (v + D) = zoomLimit s d (v - fullTurn) := by
      rw [← zoomLimit_periodic s d (v - fullTurn)]; congr 1; dsimp [D, tipDifferencePeriod]; ring
    have hexp_lam : Complex.exp (-tipLambda * (v + D)) = Complex.exp (-tipLambda * v) * upperFixedPoint⁻¹ := by
      rw [mul_add, Complex.exp_add, show -tipLambda * D = -(tipLambda * D) by ring,
        tipLambda_differencePeriod, Complex.exp_neg, upperFixedPoint_spec.fixed]
    have hexp_def : Complex.exp (defectComplexExp s * (v + D)) =
        Complex.exp (defectComplexExp s * v) * upperFixedPoint := by
      rw [mul_add, Complex.exp_add, exp_defectComplexExp_mul_tipDifferencePeriod s]
    dsimp only [G_E, E, zoomResidual]
    rw [hexp_lam, hper, hexp_def]
    field_simp [hL_ne]; ring
  -- Exponential kernel `E_μ v = exp (μ₁ * v)` and removable-singularity quotient `R v`
  let E_μ : ℂ → ℂ := fun v => Complex.exp (μ₁ * v)
  let φ : ℂ → ℂ := fun v => μ₁ * E_μ v
  let K : ℂ → ℂ := fun v => φ v / (E_μ v - E_μ v₀)
  have hE_ana (v : ℂ) : AnalyticAt ℂ E_μ v :=
    analyticAt_cexp.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
  have hE_deriv (v : ℂ) : deriv E_μ v = φ v := by
    have h1 : HasDerivAt (fun z => μ₁ * z) μ₁ v := by simpa only [mul_one] using (hasDerivAt_id' v).const_mul μ₁
    rw [h1.cexp.deriv, mul_comm]
  have hE_per (v : ℂ) : E_μ (v + D) = E_μ v := by
    dsimp [E_μ]; rw [mul_add, Complex.exp_add, stripFrequency_tipDifferencePeriod_mul_self, exp_fullTurn, mul_one]
  have hK_per (v : ℂ) : K (v + D) = K v := by dsimp [K, φ]; rw [hE_per]
  have hdE_ne (v : ℂ) (hv : v.im ∈ Icc y (y + D.im)) : dslope E_μ v₀ v ≠ 0 := by
    by_cases heq : v = v₀
    · rw [heq, dslope_same, hE_deriv]; exact mul_ne_zero hμ₁_ne (Complex.exp_ne_zero _)
    · rw [dslope_of_ne _ heq, slope_def_field]
      apply div_ne_zero _ (sub_ne_zero.mpr heq)
      intro h0
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (sub_eq_zero.mp h0)
      have hsub : v - v₀ = (m : ℂ) * D := by
        apply mul_left_cancel₀ hμ₁_ne
        rw [mul_sub, ← mul_assoc, mul_comm μ₁ (m : ℂ), mul_assoc, stripFrequency_tipDifferencePeriod_mul_self]
        dsimp [fullTurn]; linear_combination hm
      have him := congrArg Complex.im hsub
      simp only [sub_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero] at him
      have hlt1 : (-1 : ℝ) * D.im < (m : ℝ) * D.im := by linarith only [him, hv.1, hv₂]
      have hlt2 : (m : ℝ) * D.im < 1 * D.im := by linarith only [him, hv.2, hv₁]
      have hm1 : (-1 : ℤ) < m := by exact_mod_cast (lt_of_mul_lt_mul_right hlt1 hD_im_pos.le)
      have hm2 : m < 1 := by exact_mod_cast (lt_of_mul_lt_mul_right hlt2 hD_im_pos.le)
      have hm0 : m = 0 := by omega
      rw [hm0, Int.cast_zero, zero_mul] at hsub
      exact heq (sub_eq_zero.mp hsub)
  let R_f : ℂ → ℂ := fun v =>
    dslope (fun u => G_E u * φ u - G_E v₀ * dslope E_μ v₀ u) v₀ v / dslope E_μ v₀ v
  have hR_ana (v : ℂ) (hv : v.im ∈ Icc y (y + D.im)) : AnalyticAt ℂ R_f v := by
    have hGa := hG_diff.analyticAt v
    have hG0 := hG_diff.analyticAt v₀
    have hφa (z : ℂ) : AnalyticAt ℂ φ z := analyticAt_const.mul (hE_ana z)
    have hdEa : AnalyticAt ℂ (dslope E_μ v₀) v := by
      by_cases heq : v = v₀
      · rw [heq]; exact analyticAt_dslope (hE_ana v₀) v₀
      · have hev : dslope E_μ v₀ =ᶠ[𝓝 v] fun u => (E_μ u - E_μ v₀) / (u - v₀) := by
          filter_upwards [isOpen_ne.mem_nhds heq] with u hu
          rw [dslope_of_ne _ hu, slope_def_field]
        exact (((hE_ana v).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
          (sub_ne_zero.mpr heq)).congr hev.symm
    have hnuma : AnalyticAt ℂ (dslope (fun u => G_E u * φ u - G_E v₀ * dslope E_μ v₀ u) v₀) v := by
      by_cases heq : v = v₀
      · rw [heq]; exact analyticAt_dslope ((hG0.mul (hφa v₀)).sub
          (analyticAt_const.mul (analyticAt_dslope (hE_ana v₀) v₀))) v₀
      · have hev : dslope (fun u => G_E u * φ u - G_E v₀ * dslope E_μ v₀ u) v₀ =ᶠ[𝓝 v]
            fun u => ((G_E u * φ u - G_E v₀ * dslope E_μ v₀ u) -
              (G_E v₀ * φ v₀ - G_E v₀ * dslope E_μ v₀ v₀)) / (u - v₀) := by
          filter_upwards [isOpen_ne.mem_nhds heq] with u hu
          rw [dslope_of_ne _ hu, slope_def_field]
        exact ((((hGa.mul (hφa v)).sub (analyticAt_const.mul hdEa)).sub analyticAt_const).div
          (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr heq)).congr hev.symm
    exact hnuma.div hdEa (hdE_ne v hv)
  have hR_eq {v : ℂ} (hv : v.im ∈ Icc y (y + D.im)) (hne : v ≠ v₀) :
      R_f v = G_E v * K v - G_E v₀ * (v - v₀)⁻¹ := by
    dsimp only [R_f, K]
    rw [dslope_of_ne _ hne, slope_def_field, dslope_same, hE_deriv, sub_self, sub_zero]
    have hfac : (v - v₀) * dslope E_μ v₀ v = E_μ v - E_μ v₀ := by
      simpa only [smul_eq_mul] using sub_smul_dslope E_μ v₀ v
    rw [← hfac]
    field_simp [hdE_ne v hv, sub_ne_zero.mpr hne]
  -- Decay bounds on `G_E v * K v` across the closed strip `v.im ∈ [y, y + D.im]`
  obtain ⟨C_wide, hC_wide, hwide⟩ := zoomLimit_asymptotic_core s d
  obtain ⟨B_left, hB_left⟩ := zoomLimit_left_bounded s d y (y + D.im)
  -- Uniform lower bound on `‖E_μ v - E_μ v₀‖ / max ‖E_μ v‖ ‖E_μ v₀‖` for `|v.re| ≥ R₁` and along `y, y + D.im`
  let K_lam : ℝ := Real.exp (|tipLambda.im| * (y + D.im + 1))
  let K_def : ℝ := Real.exp (|(defectComplexExp s).im| * (y + D.im + 1))
  let K_mu : ℝ := Real.exp (|μ₁.im| * (y + D.im + 1))
  have hG_right_bd (v : ℂ) (hre : 0 ≤ v.re) (him : v.im ∈ Icc y (y + D.im)) :
      ‖G_E v‖ ≤ K_lam * C_wide * Real.exp (-(beta upperFixedPoint - 1) * v.re) := by
    have h1 := hwide v hre ⟨hy1.trans him.1, him.2.trans hy_top_le⟩
    dsimp only [G_E, E]; rw [norm_mul, Complex.norm_exp, mul_re, neg_re, neg_im]
    have hv_abs : |v.im| ≤ y + D.im + 1 := abs_le.mpr ⟨by linarith only [hy1, him.1, hD_im_pos], by linarith only [him.2]⟩
    have ha : tipLambda.im * v.im ≤ |tipLambda.im| * (y + D.im + 1) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv_abs (abs_nonneg _))
    have hlam : Real.exp (-tipLambda.re * v.re - -tipLambda.im * v.im) ≤ K_lam * Real.exp (-tipLambda.re * v.re) := by
      dsimp [K_lam]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [ha])
    have h2 := mul_le_mul hlam h1 (norm_nonneg _) (by positivity)
    calc
      _ ≤ K_lam * Real.exp (-tipLambda.re * v.re) * (C_wide * Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re)) := h2
      _ = K_lam * C_wide * (Real.exp (-tipLambda.re * v.re) * Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re)) := by ring
      _ = K_lam * C_wide * Real.exp (-(beta upperFixedPoint - 1) * v.re) := by rw [← Real.exp_add]; congr 2; ring
  let B_E : ℝ := max B_left 0 + ‖leadingDefectCoeff s d‖ * K_def
  have hG_left_bd (v : ℂ) (hre : v.re ≤ 0) (him : v.im ∈ Icc y (y + D.im)) :
      ‖G_E v‖ ≤ K_lam * B_E * Real.exp (-tipLambda.re * v.re) := by
    have h1 := hB_left v hre him
    have hv_abs : |v.im| ≤ y + D.im + 1 := abs_le.mpr ⟨by linarith only [hy1, him.1, hD_im_pos], by linarith only [him.2]⟩
    have h2 : ‖leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)‖ ≤ ‖leadingDefectCoeff s d‖ * K_def := by
      rw [norm_mul, Complex.norm_exp, mul_re, defectComplexExp_re]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      dsimp [K_def]; apply Real.exp_le_exp.mpr
      have hM : 0 < defectExponent s := by linarith only [defectExponent_gt s]
      have ha : -((defectComplexExp s).im * v.im) ≤ |(defectComplexExp s).im| * (y + D.im + 1) :=
        (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv_abs (abs_nonneg _))
      nlinarith only [hM, hre, ha]
    have hE_bd : ‖E v‖ ≤ B_E := (norm_sub_le _ _).trans (add_le_add (h1.trans (le_max_left _ _)) h2)
    dsimp only [G_E]; rw [norm_mul, Complex.norm_exp, mul_re, neg_re, neg_im]
    have ha : tipLambda.im * v.im ≤ |tipLambda.im| * (y + D.im + 1) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv_abs (abs_nonneg _))
    have hlam : Real.exp (-tipLambda.re * v.re - -tipLambda.im * v.im) ≤ K_lam * Real.exp (-tipLambda.re * v.re) := by
      dsimp [K_lam]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [ha])
    exact (mul_le_mul hlam hE_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  -- Threshold `R₁` so `‖E_μ v‖ ≥ 2 ‖E_μ v₀‖` for `v.re ≥ R₁` and `‖E_μ v‖ ≤ ‖E_μ v₀‖ / 2` for `v.re ≤ -R₁`
  have hEμ_norm_lo (v : ℂ) (him : v.im ∈ Icc y (y + D.im)) :
      K_mu⁻¹ * Real.exp ((beta upperFixedPoint - 1) * v.re) ≤ ‖E_μ v‖ := by
    dsimp [E_μ, K_mu]; rw [Complex.norm_exp, mul_re, hμ₁_re, ← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hv_abs : |v.im| ≤ y + D.im + 1 := abs_le.mpr ⟨by linarith only [hy1, him.1, hD_im_pos], by linarith only [him.2]⟩
    have ha : μ₁.im * v.im ≤ |μ₁.im| * (y + D.im + 1) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv_abs (abs_nonneg _))
    linarith only [ha]
  have hEμ_norm_hi (v : ℂ) (him : v.im ∈ Icc y (y + D.im)) :
      ‖E_μ v‖ ≤ K_mu * Real.exp ((beta upperFixedPoint - 1) * v.re) := by
    dsimp [E_μ, K_mu]; rw [Complex.norm_exp, mul_re, hμ₁_re, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hv_abs : |v.im| ≤ y + D.im + 1 := abs_le.mpr ⟨by linarith only [hy1, him.1, hD_im_pos], by linarith only [him.2]⟩
    have ha : -(μ₁.im * v.im) ≤ |μ₁.im| * (y + D.im + 1) :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv_abs (abs_nonneg _))
    linarith only [ha]
  let R₁ : ℝ := max (|v₀.re| + 1)
    ((Real.log (2 * K_mu * (‖E_μ v₀‖ + ‖E_μ v₀‖⁻¹ + 1)) + 1) / (beta upperFixedPoint - 1) + 1)
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hK_right_bd (v : ℂ) (hre : R₁ ≤ v.re) (him : v.im ∈ Icc y (y + D.im)) :
      ‖K v‖ ≤ 2 * ‖μ₁‖ := by
    have hE_ge : 2 * ‖E_μ v₀‖ ≤ ‖E_μ v‖ := by
      have h1 : (Real.log (2 * K_mu * (‖E_μ v₀‖ + ‖E_μ v₀‖⁻¹ + 1)) + 1) / (beta upperFixedPoint - 1) ≤ v.re :=
        (by have := le_max_right (|v₀.re| + 1)
              ((Real.log (2 * K_mu * (‖E_μ v₀‖ + ‖E_μ v₀‖⁻¹ + 1)) + 1) / (beta upperFixedPoint - 1) + 1)
            linarith only [hre, this])
      have h2 := (div_le_iff₀ hβ1).mp h1
      have h3 : 2 * K_mu * ‖E_μ v₀‖ ≤ Real.exp ((beta upperFixedPoint - 1) * v.re) := by
        have hpos : 0 < 2 * K_mu * (‖E_μ v₀‖ + ‖E_μ v₀‖⁻¹ + 1) := by dsimp [K_mu]; positivity
        calc
          2 * K_mu * ‖E_μ v₀‖ ≤ 2 * K_mu * (‖E_μ v₀‖ + ‖E_μ v₀‖⁻¹ + 1) := by
            have : 0 ≤ ‖E_μ v₀‖⁻¹ + 1 := by positivity
            nlinarith only [this, Real.exp_pos (|μ₁.im| * (y + D.im + 1))]
          _ = Real.exp (Real.log (2 * K_mu * (‖E_μ v₀‖ + ‖E_μ v₀‖⁻¹ + 1))) := (Real.exp_log hpos).symm
          _ ≤ Real.exp ((beta upperFixedPoint - 1) * v.re) := Real.exp_le_exp.mpr (by linarith only [h2])
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (Real.exp_pos (|μ₁.im| * (y + D.im + 1))).le)
      have hK_cancel : K_mu⁻¹ * (2 * K_mu * ‖E_μ v₀‖) = 2 * ‖E_μ v₀‖ := by
        have hne : K_mu ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hne]
      rw [hK_cancel] at h4
      exact h4.trans (hEμ_norm_lo v him)
    have hsub : ‖E_μ v‖ / 2 ≤ ‖E_μ v - E_μ v₀‖ := by
      have htri := norm_sub_norm_le (E_μ v) (E_μ v₀); linarith only [htri, hE_ge]
    dsimp [K, φ]; rw [norm_div, norm_mul]
    have hEv_pos : 0 < ‖E_μ v‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    calc
      ‖μ₁‖ * ‖E_μ v‖ / ‖E_μ v - E_μ v₀‖ ≤ ‖μ₁‖ * ‖E_μ v‖ / (‖E_μ v‖ / 2) :=
        div_le_div_of_nonneg_left (by positivity) (half_pos hEv_pos) hsub
      _ = 2 * ‖μ₁‖ := by field_simp [hEv_pos.ne']
  have hK_left_bd (v : ℂ) (hre : v.re ≤ -R₁) (him : v.im ∈ Icc y (y + D.im)) :
      ‖K v‖ ≤ (2 * ‖μ₁‖ * K_mu / ‖E_μ v₀‖) * Real.exp ((beta upperFixedPoint - 1) * v.re) := by
    have hE_le : ‖E_μ v‖ ≤ ‖E_μ v₀‖ / 2 := by
      have h1 : (Real.log (2 * K_mu * (‖E_μ v₀‖ + ‖E_μ v₀‖⁻¹ + 1)) + 1) / (beta upperFixedPoint - 1) ≤ -v.re := by
        have := le_max_right (|v₀.re| + 1)
          ((Real.log (2 * K_mu * (‖E_μ v₀‖ + ‖E_μ v₀‖⁻¹ + 1)) + 1) / (beta upperFixedPoint - 1) + 1)
        linarith only [hre, this]
      have h2 := (div_le_iff₀ hβ1).mp h1
      have hpos : 0 < 2 * K_mu * (‖E_μ v₀‖ + ‖E_μ v₀‖⁻¹ + 1) := by dsimp [K_mu]; positivity
      have hEv0_pos : 0 < ‖E_μ v₀‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
      have h3 : 2 * K_mu * ‖E_μ v₀‖⁻¹ ≤ Real.exp (-(beta upperFixedPoint - 1) * v.re) := by
        calc
          2 * K_mu * ‖E_μ v₀‖⁻¹ ≤ 2 * K_mu * (‖E_μ v₀‖ + ‖E_μ v₀‖⁻¹ + 1) := by
            have : 0 ≤ ‖E_μ v₀‖ + 1 := by positivity
            nlinarith only [this, Real.exp_pos (|μ₁.im| * (y + D.im + 1))]
          _ = Real.exp (Real.log (2 * K_mu * (‖E_μ v₀‖ + ‖E_μ v₀‖⁻¹ + 1))) := (Real.exp_log hpos).symm
          _ ≤ Real.exp (-(beta upperFixedPoint - 1) * v.re) := Real.exp_le_exp.mpr (by linarith only [h2])
      have h4 : Real.exp ((beta upperFixedPoint - 1) * v.re) ≤ (2 * K_mu * ‖E_μ v₀‖⁻¹)⁻¹ := by
        rw [show (beta upperFixedPoint - 1) * v.re = -(-(beta upperFixedPoint - 1) * v.re) by ring, Real.exp_neg]
        exact inv_anti₀ (by positivity) h3
      have h5 := (hEμ_norm_hi v him).trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)
      have hrew : K_mu * (2 * K_mu * ‖E_μ v₀‖⁻¹)⁻¹ = ‖E_μ v₀‖ / 2 := by
        have : K_mu ≠ 0 := (Real.exp_pos _).ne'
        field_simp [this, hEv0_pos.ne']
      rwa [hrew] at h5
    have hsub : ‖E_μ v₀‖ / 2 ≤ ‖E_μ v - E_μ v₀‖ := by
      have htri := norm_sub_norm_le (E_μ v₀) (E_μ v); rw [norm_sub_rev] at htri; linarith only [htri, hE_le]
    dsimp [K, φ]; rw [norm_div, norm_mul]
    have hEv0_pos : 0 < ‖E_μ v₀‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    calc
      ‖μ₁‖ * ‖E_μ v‖ / ‖E_μ v - E_μ v₀‖
        ≤ ‖μ₁‖ * (K_mu * Real.exp ((beta upperFixedPoint - 1) * v.re)) / (‖E_μ v₀‖ / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hEμ_norm_hi v him) (norm_nonneg _))
            (half_pos hEv0_pos) hsub
      _ = (2 * ‖μ₁‖ * K_mu / ‖E_μ v₀‖) * Real.exp ((beta upperFixedPoint - 1) * v.re) := by ring
  -- Integrability of `x ↦ G_E (x + i y') * K (x + i y')` on `ℝ` for `y' ∈ {y, y + D.im}`
  have hline_int (y' : ℝ) (hy' : y' ∈ Icc y (y + D.im)) (hy'_ne : y' ≠ v₀.im) :
      Integrable (fun x : ℝ => G_E ((x : ℂ) + (y' : ℂ) * I) * K ((x : ℂ) + (y' : ℂ) * I)) := by
    have hcont : Continuous (fun x : ℝ => G_E ((x : ℂ) + (y' : ℂ) * I) * K ((x : ℂ) + (y' : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]
      intro x
      have hv_ne : (x : ℂ) + (y' : ℂ) * I ≠ v₀ := fun h =>
        hy'_ne (by have := congrArg Complex.im h; simpa using this)
      have hfac : ((x : ℂ) + (y' : ℂ) * I - v₀) * dslope E_μ v₀ ((x : ℂ) + (y' : ℂ) * I) =
          E_μ ((x : ℂ) + (y' : ℂ) * I) - E_μ v₀ := by
        simpa only [smul_eq_mul] using sub_smul_dslope E_μ v₀ ((x : ℂ) + (y' : ℂ) * I)
      have hden_ne : E_μ ((x : ℂ) + (y' : ℂ) * I) - E_μ v₀ ≠ 0 := by
        rw [← hfac]; exact mul_ne_zero (sub_ne_zero.mpr hv_ne) (hdE_ne _ (by simpa using hy'))
      have hline : ContinuousAt (fun r : ℝ => (r : ℂ) + (y' : ℂ) * I) x := by fun_prop
      have hKc : ContinuousAt K ((x : ℂ) + (y' : ℂ) * I) :=
        (continuousAt_const.mul (hE_ana _).continuousAt).div
          ((hE_ana _).continuousAt.sub continuousAt_const) hden_ne
      exact ((hG_diff.continuous.continuousAt.mul hKc).comp_of_eq hline rfl)
    have hmid : IntegrableOn (fun x : ℝ => G_E ((x : ℂ) + (y' : ℂ) * I) * K ((x : ℂ) + (y' : ℂ) * I))
        (Icc (-R₁) R₁) := hcont.continuousOn.integrableOn_Icc
    have hleft : IntegrableOn (fun x : ℝ => G_E ((x : ℂ) + (y' : ℂ) * I) * K ((x : ℂ) + (y' : ℂ) * I))
        (Iic (-R₁)) := by
      have hdom := (integrableOn_exp_mul_Iic hη (-R₁)).const_mul (K_lam * B_E * (2 * ‖μ₁‖ * K_mu / ‖E_μ v₀‖))
      refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      have hx' : x ≤ -R₁ := hx
      have h1 := hG_left_bd ((x : ℂ) + (y' : ℂ) * I) (by simp; linarith only [hx', hR₁_pos]) (by simpa using hy')
      have h2 := hK_left_bd ((x : ℂ) + (y' : ℂ) * I) (by simpa using hx') (by simpa using hy')
      rw [norm_mul]
      calc
        ‖G_E ((x : ℂ) + (y' : ℂ) * I)‖ * ‖K ((x : ℂ) + (y' : ℂ) * I)‖
          ≤ (K_lam * B_E * Real.exp (-tipLambda.re * x)) *
              ((2 * ‖μ₁‖ * K_mu / ‖E_μ v₀‖) * Real.exp ((beta upperFixedPoint - 1) * x)) :=
            mul_le_mul (by simpa using h1) (by simpa using h2) (norm_nonneg _) (by positivity)
        _ = K_lam * B_E * (2 * ‖μ₁‖ * K_mu / ‖E_μ v₀‖) *
              (Real.exp (-tipLambda.re * x) * Real.exp ((beta upperFixedPoint - 1) * x)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hright : IntegrableOn (fun x : ℝ => G_E ((x : ℂ) + (y' : ℂ) * I) * K ((x : ℂ) + (y' : ℂ) * I))
        (Ioi R₁) := by
      have hdom := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ1) R₁).const_mul (K_lam * C_wide * (2 * ‖μ₁‖))
      refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : R₁ < x := hx
      have h1 := hG_right_bd ((x : ℂ) + (y' : ℂ) * I) (by simp; linarith only [hx', hR₁_pos]) (by simpa using hy')
      have h2 := hK_right_bd ((x : ℂ) + (y' : ℂ) * I) (by simp; linarith only [hx']) (by simpa using hy')
      rw [norm_mul]
      exact (mul_le_mul (by simpa using h1) (by simpa using h2) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hunion : (Iic (-R₁) ∪ Icc (-R₁) R₁) ∪ Ioi R₁ = univ := by
      ext x; simp only [mem_union, mem_Iic, mem_Icc, mem_Ioi, mem_univ, iff_true]
      rcases le_or_gt x (-R₁) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_or_gt x R₁ with h2 | h2
        · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
        · exact Or.inr h2
    rw [← integrableOn_univ, ← hunion]
    exact (hleft.union hmid).union hright
  -- Rectangle residue identity for every `R ≥ R₁`
  have hrect_res (R : ℝ) (hR : R₁ ≤ R) :
      fullTurn * G_E v₀ =
        (∫ x in (-R)..R, G_E ((x : ℂ) + (y : ℂ) * I) * K ((x : ℂ) + (y : ℂ) * I)) -
        (∫ x in (-R)..R, G_E ((x : ℂ) + ((y + D.im : ℝ) : ℂ) * I) * K ((x : ℂ) + ((y + D.im : ℝ) : ℂ) * I)) +
        I * (∫ t in y..(y + D.im), G_E ((R : ℂ) + (t : ℂ) * I) * K ((R : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in y..(y + D.im), G_E ((-R : ℂ) + (t : ℂ) * I) * K ((-R : ℂ) + (t : ℂ) * I)) := by
    have hRv₀ : |v₀.re| < R := lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans hR)
    have hR_lo : -R < v₀.re := (abs_lt.mp hRv₀).1
    have hR_hi : v₀.re < R := (abs_lt.mp hRv₀).2
    let z_bl : ℂ := (-R : ℂ) + (y : ℂ) * I
    let w_tr : ℂ := (R : ℂ) + ((y + D.im : ℝ) : ℂ) * I
    have hR_diff : DifferentiableOn ℂ R_f (uIcc (-R) R ×ℂ uIcc y (y + D.im)) := by
      intro v hv
      rw [uIcc_of_le (by linarith only [hR_lo, hR_hi] : -R ≤ R), uIcc_of_le (by linarith only [hD_im_pos])] at hv
      exact (hR_ana v hv.2).differentiableAt.differentiableWithinAt
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn R_f z_bl w_tr
      (by
        have h1 : z_bl.re = -R := by simp [z_bl]
        have h2 : w_tr.re = R := by simp [w_tr]
        have h3 : z_bl.im = y := by simp [z_bl]
        have h4 : w_tr.im = y + D.im := by simp [w_tr]
        simpa only [h1, h2, h3, h4] using hR_diff)
    have h1 : z_bl.re = -R := by simp [z_bl]
    have h2 : w_tr.re = R := by simp [w_tr]
    have h3 : z_bl.im = y := by simp [z_bl]
    have h4 : w_tr.im = y + D.im := by simp [w_tr]
    rw [h1, h2, h3, h4] at hrect
    simp only [smul_eq_mul, ofReal_neg] at hrect
    have hpole := rect_pole_integral_gen hR_lo hR_hi hv₁ hv₂
    have hside_split (γ : ℝ → ℂ) (u v : ℝ) (huv : u ≤ v) (hγc : Continuous γ)
        (hγin : ∀ t ∈ Icc u v, (γ t).im ∈ Icc y (y + D.im) ∧ γ t ≠ v₀) :
        ∫ t in u..v, R_f (γ t) =
          (∫ t in u..v, G_E (γ t) * K (γ t)) - G_E v₀ * (∫ t in u..v, (γ t - v₀)⁻¹) := by
      have hcongr : ∫ t in u..v, R_f (γ t) =
          ∫ t in u..v, (G_E (γ t) * K (γ t) - G_E v₀ * (γ t - v₀)⁻¹) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le huv] at ht; exact hR_eq (hγin t ht).1 (hγin t ht).2
      have hiR : IntervalIntegrable (fun t => R_f (γ t)) volume u v := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le huv]
        intro t ht; exact ((hR_ana _ (hγin t ht).1).continuousAt.comp_of_eq hγc.continuousAt rfl).continuousWithinAt
      have hip : IntervalIntegrable (fun t => G_E v₀ * (γ t - v₀)⁻¹) volume u v := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le huv]
        intro t ht
        exact (continuousAt_const.mul ((hγc.continuousAt.sub continuousAt_const).inv₀
          (sub_ne_zero.mpr (hγin t ht).2))).continuousWithinAt
      have hiK : IntervalIntegrable (fun t => G_E (γ t) * K (γ t)) volume u v := by
        have heq : EqOn (fun t => R_f (γ t) + G_E v₀ * (γ t - v₀)⁻¹)
            (fun t => G_E (γ t) * K (γ t)) (uIcc u v) := fun t ht => by
          rw [uIcc_of_le huv] at ht; dsimp only; rw [hR_eq (hγin t ht).1 (hγin t ht).2]; ring
        exact (hiR.add hip).congr (fun t ht => heq (uIoc_subset_uIcc ht))
      rw [hcongr, intervalIntegral.integral_sub hiK hip, intervalIntegral.integral_const_mul]
    have hbot_s := hside_split (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) (-R) R (by linarith only [hR_lo, hR_hi])
      (by fun_prop) (fun x _ => ⟨⟨by simp, by simp [hD_im_pos.le]⟩,
        fun h => by have := congrArg Complex.im h; simp at this; linarith only [this, hv₁]⟩)
    have htop_s := hside_split (fun x : ℝ => (x : ℂ) + ((y + D.im : ℝ) : ℂ) * I) (-R) R (by linarith only [hR_lo, hR_hi])
      (by fun_prop) (fun x _ => ⟨⟨by simp [hD_im_pos.le], by simp⟩,
        fun h => by have := congrArg Complex.im h; simp at this; linarith only [this, hv₂]⟩)
    have hright_s := hside_split (fun t : ℝ => (R : ℂ) + (t : ℂ) * I) y (y + D.im) (by linarith only [hD_im_pos])
      (by fun_prop) (fun t ht => ⟨by simpa using ht,
        fun h => by have := congrArg Complex.re h; simp at this; linarith only [this, hR_hi]⟩)
    have hleft_s := hside_split (fun t : ℝ => (-R : ℂ) + (t : ℂ) * I) y (y + D.im) (by linarith only [hD_im_pos])
      (by fun_prop) (fun t ht => ⟨by simpa using ht,
        fun h => by have := congrArg Complex.re h; simp at this; linarith only [this, hR_lo]⟩)
    rw [hbot_s, htop_s, hright_s, hleft_s] at hrect
    simp only [ofReal_neg] at hpole
    linear_combination -hrect - G_E v₀ * hpole
  -- Send `R → +∞`: both vertical sides vanish, horizontal sides converge to full `ℝ` integrals!
  have hbot_lim : Tendsto (fun R : ℝ =>
      ∫ x in (-R)..R, G_E ((x : ℂ) + (y : ℂ) * I) * K ((x : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ x : ℝ, G_E ((x : ℂ) + (y : ℂ) * I) * K ((x : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (hline_int y (left_mem_Icc.mpr (by linarith only [hD_im_pos])) hv₁.ne)
      tendsto_neg_atTop_atBot tendsto_id
  have htop_lim : Tendsto (fun R : ℝ =>
      ∫ x in (-R)..R, G_E ((x : ℂ) + ((y + D.im : ℝ) : ℂ) * I) * K ((x : ℂ) + ((y + D.im : ℝ) : ℂ) * I)) atTop
      (𝓝 (∫ x : ℝ, G_E ((x : ℂ) + ((y + D.im : ℝ) : ℂ) * I) * K ((x : ℂ) + ((y + D.im : ℝ) : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (hline_int (y + D.im) (right_mem_Icc.mpr (by linarith only [hD_im_pos])) hv₂.ne')
      tendsto_neg_atTop_atBot tendsto_id
  have hright_lim : Tendsto (fun R : ℝ =>
      ∫ t in y..(y + D.im), G_E ((R : ℂ) + (t : ℂ) * I) * K ((R : ℂ) + (t : ℂ) * I)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h0 : Tendsto (fun R : ℝ => (K_lam * C_wide * (2 * ‖μ₁‖) * D.im) *
        Real.exp (-(beta upperFixedPoint - 1) * R)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => -(beta upperFixedPoint - 1) * R) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ1) tendsto_id
      simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul (K_lam * C_wide * (2 * ‖μ₁‖) * D.im)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop R₁] with R hR
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => G_E ((R : ℂ) + (t : ℂ) * I) * K ((R : ℂ) + (t : ℂ) * I))
      (a := y) (b := y + D.im)
      (C := K_lam * C_wide * Real.exp (-(beta upperFixedPoint - 1) * R) * (2 * ‖μ₁‖)) (by
        intro t ht; rw [uIoc_of_le (by linarith only [hD_im_pos])] at ht
        have him : ((R : ℂ) + (t : ℂ) * I).im ∈ Icc y (y + D.im) := by simpa using ⟨ht.1.le, ht.2⟩
        have h1 := hG_right_bd ((R : ℂ) + (t : ℂ) * I) (by simp; linarith only [hR, hR₁_pos]) him
        have h2 := hK_right_bd ((R : ℂ) + (t : ℂ) * I) (by simpa using hR) him
        dsimp only; rw [norm_mul]
        exact mul_le_mul (by simpa using h1) (by simpa using h2) (norm_nonneg _) (by positivity))
    rw [show y + D.im - y = D.im by ring, abs_of_pos hD_im_pos] at hle
    exact hle.trans_eq (by ring)
  have hleft_lim : Tendsto (fun R : ℝ =>
      ∫ t in y..(y + D.im), G_E ((-R : ℂ) + (t : ℂ) * I) * K ((-R : ℂ) + (t : ℂ) * I)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h0 : Tendsto (fun R : ℝ => (K_lam * B_E * (2 * ‖μ₁‖ * K_mu / ‖E_μ v₀‖) * D.im) *
        Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * R)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => -(beta upperFixedPoint - 1 - tipLambda.re) * R) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη) tendsto_id
      simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul _
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop R₁] with R hR
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => G_E ((-R : ℂ) + (t : ℂ) * I) * K ((-R : ℂ) + (t : ℂ) * I))
      (a := y) (b := y + D.im)
      (C := K_lam * B_E * (2 * ‖μ₁‖ * K_mu / ‖E_μ v₀‖) *
        Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * R)) (by
        intro t ht; rw [uIoc_of_le (by linarith only [hD_im_pos])] at ht
        have him : ((-R : ℂ) + (t : ℂ) * I).im ∈ Icc y (y + D.im) := by simpa using ⟨ht.1.le, ht.2⟩
        have h1 := hG_left_bd ((-R : ℂ) + (t : ℂ) * I) (by simp; linarith only [hR, hR₁_pos]) him
        have h2 := hK_left_bd ((-R : ℂ) + (t : ℂ) * I) (by simp; linarith only [hR]) him
        dsimp only; rw [norm_mul]
        calc
          _ ≤ (K_lam * B_E * Real.exp (-tipLambda.re * (-R))) *
                ((2 * ‖μ₁‖ * K_mu / ‖E_μ v₀‖) * Real.exp ((beta upperFixedPoint - 1) * (-R))) :=
              mul_le_mul (by simpa using h1) (by simpa using h2) (norm_nonneg _) (by positivity)
          _ = K_lam * B_E * (2 * ‖μ₁‖ * K_mu / ‖E_μ v₀‖) *
                (Real.exp (-tipLambda.re * (-R)) * Real.exp ((beta upperFixedPoint - 1) * (-R))) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring)
    rw [show y + D.im - y = D.im by ring, abs_of_pos hD_im_pos] at hle
    exact hle.trans_eq (by ring)
  have hfull_eq : fullTurn * G_E v₀ =
      (∫ x : ℝ, G_E ((x : ℂ) + (y : ℂ) * I) * K ((x : ℂ) + (y : ℂ) * I)) -
      (∫ x : ℝ, G_E ((x : ℂ) + ((y + D.im : ℝ) : ℂ) * I) * K ((x : ℂ) + ((y + D.im : ℝ) : ℂ) * I)) := by
    have hlim := ((hbot_lim.sub htop_lim).add (hright_lim.const_mul I)).sub (hleft_lim.const_mul I)
    simp only [mul_zero, add_zero, sub_zero] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds
      (hlim.congr' ((eventually_ge_atTop R₁).mono fun R hR => (hrect_res R hR).symm))
  -- Translate top integral by `x ↦ x + D.re` and combine via `hK_per` + `hG_jump`!
  have htop_shift :
      (∫ x : ℝ, G_E ((x : ℂ) + ((y + D.im : ℝ) : ℂ) * I) * K ((x : ℂ) + ((y + D.im : ℝ) : ℂ) * I)) =
      ∫ x : ℝ, G_E (((x : ℂ) + (y : ℂ) * I) + D) * K ((x : ℂ) + (y : ℂ) * I) := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun x : ℝ => G_E ((x : ℂ) + ((y + D.im : ℝ) : ℂ) * I) * K ((x : ℂ) + ((y + D.im : ℝ) : ℂ) * I)) D.re]
    congr 1; ext x
    have hpt : ((x + D.re : ℝ) : ℂ) + ((y + D.im : ℝ) : ℂ) * I = ((x : ℂ) + (y : ℂ) * I) + D := by
      apply Complex.ext <;> simp
    rw [hpt, hK_per]
  have hint_top_shifted : Integrable (fun x : ℝ => G_E (((x : ℂ) + (y : ℂ) * I) + D) * K ((x : ℂ) + (y : ℂ) * I)) := by
    have h1 := (hline_int (y + D.im) (right_mem_Icc.mpr (by linarith only [hD_im_pos])) hv₂.ne').comp_add_right D.re
    refine h1.congr (Eventually.of_forall fun x => ?_)
    have hpt : ((x + D.re : ℝ) : ℂ) + ((y + D.im : ℝ) : ℂ) * I = ((x : ℂ) + (y : ℂ) * I) + D := by
      apply Complex.ext <;> simp
    dsimp only [Function.comp_apply]; rw [hpt, hK_per]
  rw [htop_shift, ← integral_sub (hline_int y (left_mem_Icc.mpr (by linarith only [hD_im_pos])) hv₁.ne)
    hint_top_shifted] at hfull_eq
  have hcomb :
      (∫ x : ℝ, (G_E ((x : ℂ) + (y : ℂ) * I) * K ((x : ℂ) + (y : ℂ) * I) -
        G_E (((x : ℂ) + (y : ℂ) * I) + D) * K ((x : ℂ) + (y : ℂ) * I))) =
      μ₁ * ∫ x : ℝ,
        (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) /
          (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) - Complex.exp (μ₁ * v₀))) *
        (Complex.exp (-tipLambda * ((x : ℂ) + (y : ℂ) * I)) *
          zoomResidual s d ((x : ℂ) + (y : ℂ) * I)) := by
    rw [← integral_const_mul]
    congr 1; ext x
    rw [← sub_mul, hG_jump]
    dsimp only [K, φ, E_μ]; ring
  rw [hcomb] at hfull_eq
  have hft_ne : fullTurn ≠ 0 := two_pi_I_ne_zero
  have hdiv_eq : μ₁ / fullTurn = D⁻¹ := by
    dsimp [μ₁, stripFrequency, fullTurn, D]
    field_simp [hD_ne, hft_ne]
  have hres := congrArg (fun z => fullTurn⁻¹ * z) hfull_eq
  dsimp only at hres
  rw [← mul_assoc, inv_mul_cancel₀ hft_ne, one_mul, ← mul_assoc, ← div_eq_inv_mul, hdiv_eq] at hres
  exact hres

/-- Elementary finite geometric identity: for `w ≠ 0` and `z ≠ w`,
`z / (z - w) = -(∑ k ∈ Finset.Icc 1 N, (z / w)^k) + z^(N+1) / (w^N * (z - w))`. -/
private theorem div_sub_eq_neg_geom_sum_add_rem {z w : ℂ} (hw : w ≠ 0) (hzw : z ≠ w) (N : ℕ) :
    z / (z - w) = -(∑ k ∈ Finset.Icc 1 N, (z / w) ^ k) + z ^ (N + 1) / (w ^ N * (z - w)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), neg_add, ih]
    have hsub : z - w ≠ 0 := sub_ne_zero.mpr hzw
    have hwn : w ^ N ≠ 0 := pow_ne_zero N hw
    rw [div_pow, pow_succ, pow_succ]
    field_simp [hw, hwn, hsub]
    ring

/-- If all harmonic limit constants vanish (`∀ k ≥ 1, harmonicLimitConst s d k = 0`),
then `E(v) = zoomLimit s d v - d_{m₀} * exp (defectComplexExp s * v)` decays double-exponentially
on any sub-strip `v.im ∈ [y + 0.05, y + Im D - 0.05]` for `y ∈ [0.05, 3.09]`. -/
private theorem zoomError_strip_doubleExp_decay_of_all_zero (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F))
    (hall : ∀ k : ℕ, 1 ≤ k → harmonicLimitConst s d k = 0)
    {y : ℝ} (hy1 : (0.05 : ℝ) ≤ y) (hy2 : y ≤ 3.09) :
    ∃ R₀ C c : ℝ, 0 ≤ R₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ v : ℂ, R₀ ≤ v.re → y + 0.05 ≤ v.im → v.im ≤ y + tipDifferencePeriod.im - 0.05 →
        ‖zoomLimit s d v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)‖ ≤
          C * Real.exp (-c * Real.exp v.re) := by
  let D := tipDifferencePeriod
  let μ₁ := stripFrequency D
  let E : ℂ → ℂ := fun v => zoomLimit s d v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)
  have hy_Ioo : y ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith only [hy1], by linarith only [hy2, Real.pi_gt_d6]⟩
  have hhalf_Ioo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) Real.pi := ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩
  -- All Mellin moments vanish on `Im v = y`!
  have hmom_zero (k : ℕ) (hk : 1 ≤ k) : harmonicMellinIntegral s d k y = 0 := by
    have h1 := hall k hk
    unfold harmonicLimitConst at h1
    have h2 : harmonicMellinIntegral s d k (1 / 2) = 0 :=
      (mul_eq_zero.mp h1).resolve_left (harmonicLimitPrefactor_ne_zero s d k)
    rw [harmonicMellinIntegral_eq_of_mem_Ioo s d hk hy_Ioo hhalf_Ioo, h2]
  -- Parameters for the `N`-th remainder optimization
  let B : ℝ := beta upperFixedPoint - 1
  have hB_gt : (3.446 : ℝ) < B := by dsimp [B]; linarith only [beta_upperFixedPoint_gt]
  have hB_pos : 0 < B := by linarith only [hB_gt]
  have hμ₁_re : μ₁.re = B := by dsimp [μ₁, B]; rw [stripFrequency_tipDifferencePeriod_eq]; simp
  have hμ₁_im : μ₁.im = rotationFrequency upperFixedPoint / 2 := by
    dsimp [μ₁]; rw [stripFrequency_tipDifferencePeriod_eq]; simp
  have hω_pos : 0 < μ₁.im := by rw [hμ₁_im]; exact half_pos rotationFrequency_upperFixedPoint_pos
  have hsinδ : 0 < Real.sin s.δ := Real.sin_pos_of_pos_of_lt_pi s.charts.lift.pos s.charts.lift.lt
  have hsiny : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy_Ioo.1 hy_Ioo.2
  let c_y : ℝ := 2 * Real.sin s.δ * Real.sin y
  have hc_y : 0 < c_y := by dsimp [c_y]; positivity
  let K_A : ℝ := Real.exp (μ₁.im * D.im / B)
  have hK_A_pos : 0 < K_A := Real.exp_pos _
  have hK_A_ge1 : 1 ≤ K_A := by
    apply Real.one_le_exp; have hDi : 0 < D.im := by linarith only [tipDifferencePeriod_im_tight.1]
    positivity
  obtain ⟨C_res, hC_res, hres_dec⟩ := zoomResidual_interior_decay s d
  let K_lam : ℝ := Real.exp (|tipLambda.im| * (D.im + 1))
  let C_pre : ℝ := ‖D⁻¹‖ * 100 * C_res * K_lam * (2 / c_y) * K_A ^ (tipLambda.re + 1)
  have hC_pre : 0 < C_pre := by
    have hDn : 0 < ‖D⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero tipDifferencePeriod_ne_zero)
    dsimp [C_pre]; positivity
  let c_star : ℝ := c_y / (2 * K_A)
  have hc_star : 0 < c_star := by dsimp [c_star]; positivity
  let R₀ : ℝ := max 0 (Real.log (2 * B / c_star) + 1)
  let C_fin : ℝ := C_pre * Real.exp (B + tipLambda.re + 1)
  refine ⟨R₀, C_fin, c_star, le_max_left _ _, by dsimp [C_fin]; positivity, hc_star,
    fun v₀ hv₀_re hv₀_lo hv₀_hi => ?_⟩
  have hv₁ : y < v₀.im := by linarith only [hv₀_lo]
  have hv₂ : v₀.im < y + D.im := by linarith only [hv₀_hi]
  have hD_im_pos : 0 < D.im := by linarith only [tipDifferencePeriod_im_tight.1]
  -- Exact Cauchy representation and `N`-th remainder formula for any `N ≥ 1`
  have hker_bd (x : ℝ) :
      ‖Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) /
        (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) - Complex.exp (μ₁ * v₀))‖ ≤ 100 := by
    have hsep := norm_exp_stripFreq_sub_one_ge (u := v₀ - ((x : ℂ) + (y : ℂ) * I))
      (by simp; linarith only [hv₀_lo]) (by simp; linarith only [hv₀_hi])
    have hfac : Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) - Complex.exp (μ₁ * v₀) =
        -(Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) *
          (Complex.exp (μ₁ * (v₀ - ((x : ℂ) + (y : ℂ) * I))) - 1)) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, ← mul_add, add_sub_cancel]; ring
    rw [hfac, norm_div, norm_neg, norm_mul, div_mul_eq_div_div,
      div_self (norm_pos_iff.mpr (Complex.exp_ne_zero _)).ne', one_div]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 100) hsep
    norm_num at hinv; exact hinv
  have hrem_eq (N : ℕ) (hN : 1 ≤ N) :
      Complex.exp (-tipLambda * v₀) * E v₀ =
        D⁻¹ * (Complex.exp (-(N : ℂ) * μ₁ * v₀) *
          ∫ x : ℝ,
            (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) /
              (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) - Complex.exp (μ₁ * v₀))) *
            (Complex.exp (((N : ℂ) * μ₁ - tipLambda) * ((x : ℂ) + (y : ℂ) * I)) *
              zoomResidual s d ((x : ℂ) + (y : ℂ) * I))) := by
    have hcauchy := zoomError_cauchy_representation s d hy1 hy2 hv₁ hv₂
    rw [hcauchy]; congr 1
    let g_rem (x : ℝ) : ℂ :=
      Complex.exp (-(N : ℂ) * μ₁ * v₀) *
        ((Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) /
          (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) - Complex.exp (μ₁ * v₀))) *
        (Complex.exp (((N : ℂ) * μ₁ - tipLambda) * ((x : ℂ) + (y : ℂ) * I)) *
          zoomResidual s d ((x : ℂ) + (y : ℂ) * I)))
    let g_k (k : ℕ) (x : ℝ) : ℂ :=
      -(Complex.exp (-(k : ℂ) * μ₁ * v₀) *
        (zoomResidual s d ((x : ℂ) + (y : ℂ) * I) *
          Complex.exp (((k : ℂ) * μ₁ - tipLambda) * ((x : ℂ) + (y : ℂ) * I))))
    have hpt (x : ℝ) :
        (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) /
          (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) - Complex.exp (μ₁ * v₀))) *
        (Complex.exp (-tipLambda * ((x : ℂ) + (y : ℂ) * I)) *
          zoomResidual s d ((x : ℂ) + (y : ℂ) * I)) =
        (∑ k ∈ Finset.Icc 1 N, g_k k x) + g_rem x := by
      have hne : Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) ≠ Complex.exp (μ₁ * v₀) := by
        have hsep := norm_exp_stripFreq_sub_one_ge (u := v₀ - ((x : ℂ) + (y : ℂ) * I))
          (by simp; linarith only [hv₀_lo]) (by simp; linarith only [hv₀_hi])
        intro heq
        have h1 : Complex.exp (μ₁ * (v₀ - ((x : ℂ) + (y : ℂ) * I))) = 1 := by
          rw [mul_sub, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
        rw [h1, sub_self, norm_zero] at hsep; norm_num at hsep
      have hgeom := div_sub_eq_neg_geom_sum_add_rem (Complex.exp_ne_zero (μ₁ * v₀)) hne N
      rw [hgeom, add_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [g_k]
        rw [div_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, div_eq_mul_inv, ← Complex.exp_neg]
        have hexp1 : Complex.exp ((k : ℕ) * (μ₁ * ((x : ℂ) + (y : ℂ) * I))) *
            Complex.exp (-tipLambda * ((x : ℂ) + (y : ℂ) * I)) =
            Complex.exp (((k : ℂ) * μ₁ - tipLambda) * ((x : ℂ) + (y : ℂ) * I)) := by
          rw [← Complex.exp_add]; congr 1; ring
        have hexp2 : -((k : ℕ) * (μ₁ * v₀)) = -(k : ℂ) * μ₁ * v₀ := by ring
        rw [hexp2]
        linear_combination -(zoomResidual s d ((x : ℂ) + (y : ℂ) * I) *
          Complex.exp (-(k : ℂ) * μ₁ * v₀)) * hexp1
      · dsimp only [g_rem]
        rw [pow_succ', ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        have hexp1 : Complex.exp ((N : ℕ) * (μ₁ * ((x : ℂ) + (y : ℂ) * I))) *
            Complex.exp (-tipLambda * ((x : ℂ) + (y : ℂ) * I)) =
            Complex.exp (((N : ℂ) * μ₁ - tipLambda) * ((x : ℂ) + (y : ℂ) * I)) := by
          rw [← Complex.exp_add]; congr 1; ring
        have hexp2 : (Complex.exp ((N : ℕ) * (μ₁ * v₀)))⁻¹ = Complex.exp (-(N : ℂ) * μ₁ * v₀) := by
          rw [← Complex.exp_neg]; congr 1; ring
        rw [div_eq_mul_inv _ (_ * _), mul_inv, hexp2]
        set q := Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) - Complex.exp (μ₁ * v₀)
        calc
          Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) *
              Complex.exp ((N : ℕ) * (μ₁ * ((x : ℂ) + (y : ℂ) * I))) *
              (Complex.exp (-(N : ℂ) * μ₁ * v₀) * q⁻¹) *
              (Complex.exp (-tipLambda * ((x : ℂ) + (y : ℂ) * I)) *
                zoomResidual s d ((x : ℂ) + (y : ℂ) * I))
            = Complex.exp (-(N : ℂ) * μ₁ * v₀) *
                ((Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) / q) *
                  ((Complex.exp ((N : ℕ) * (μ₁ * ((x : ℂ) + (y : ℂ) * I))) *
                    Complex.exp (-tipLambda * ((x : ℂ) + (y : ℂ) * I))) *
                    zoomResidual s d ((x : ℂ) + (y : ℂ) * I))) := by rw [div_eq_mul_inv]; ring
          _ = _ := by rw [hexp1]
    have hgk_int (k : ℕ) (hk : k ∈ Finset.Icc 1 N) : Integrable (g_k k) :=
      ((harmonicMellinIntegrand_integrable s d (Finset.mem_Icc.mp hk).1 hy_Ioo.1 hy_Ioo.2).const_mul _).neg
    have hrem_int : Integrable g_rem := by
      have hηN : 0 < (N : ℝ) * B - tipLambda.re := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith only [hN1, hB_gt, tipLambda_re_lt]
      have hcont : Continuous g_rem := by
        rw [continuous_iff_continuousAt]
        intro x
        have hden_ne : Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) - Complex.exp (μ₁ * v₀) ≠ 0 := by
          have hsep := norm_exp_stripFreq_sub_one_ge (u := v₀ - ((x : ℂ) + (y : ℂ) * I))
            (by simp; linarith only [hv₀_lo]) (by simp; linarith only [hv₀_hi])
          intro h0
          have h1 : Complex.exp (μ₁ * (v₀ - ((x : ℂ) + (y : ℂ) * I))) = 1 := by
            rw [mul_sub, Complex.exp_sub, sub_eq_zero.mp h0, div_self (Complex.exp_ne_zero _)]
          rw [h1, sub_self, norm_zero] at hsep; norm_num at hsep
        have hline : ContinuousAt (fun r : ℝ => (r : ℂ) + (y : ℂ) * I) x := by fun_prop
        have hker : ContinuousAt (fun r : ℝ =>
            Complex.exp (μ₁ * ((r : ℂ) + (y : ℂ) * I)) /
              (Complex.exp (μ₁ * ((r : ℂ) + (y : ℂ) * I)) - Complex.exp (μ₁ * v₀))) x :=
          ((Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hline)).div
            ((Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hline)).sub continuousAt_const)
            hden_ne)
        have hres_c : ContinuousAt (fun r : ℝ => zoomResidual s d ((r : ℂ) + (y : ℂ) * I)) x :=
          (zoomResidual_differentiable s d).continuous.continuousAt.comp_of_eq hline rfl
        have hexp_c : ContinuousAt (fun r : ℝ =>
            Complex.exp (((N : ℂ) * μ₁ - tipLambda) * ((r : ℂ) + (y : ℂ) * I))) x := by fun_prop
        exact continuousAt_const.mul (hker.mul (hexp_c.mul hres_c))
      have hdom := (integrable_exp_mul_exp_neg_exp hηN hc_y).const_mul
        (‖Complex.exp (-(N : ℂ) * μ₁ * v₀)‖ * 100 * C_res * Real.exp (-((N : ℝ) * μ₁.im - tipLambda.im) * y))
      refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      dsimp only [g_rem]
      rw [norm_mul, norm_mul, norm_mul]
      have h1 := hker_bd x
      have h2 := hres_dec ((x : ℂ) + (y : ℂ) * I) (by simp; linarith only [hy1]) (by simp; linarith only [hy_Ioo.2])
      have hre_pt : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
      have him_pt : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
      rw [hre_pt, him_pt] at h2
      have hre_c : ((N : ℂ) * μ₁ - tipLambda).re = (N : ℝ) * B - tipLambda.re := by simp [hμ₁_re]
      have him_c : ((N : ℂ) * μ₁ - tipLambda).im = (N : ℝ) * μ₁.im - tipLambda.im := by simp
      have hexp_n : ‖Complex.exp (((N : ℂ) * μ₁ - tipLambda) * ((x : ℂ) + (y : ℂ) * I))‖ =
          Real.exp (((N : ℝ) * B - tipLambda.re) * x - ((N : ℝ) * μ₁.im - tipLambda.im) * y) := by
        rw [Complex.norm_exp, mul_re, hre_pt, him_pt, hre_c, him_c]
      rw [hexp_n]
      have hrew_exp : Real.exp (-2 * Real.sin s.δ * Real.exp x * Real.sin y) =
          Real.exp (-c_y * Real.exp x) := by dsimp [c_y]; congr 1; ring
      rw [hrew_exp] at h2
      have hinner : ‖Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) /
            (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) - Complex.exp (μ₁ * v₀))‖ *
          (Real.exp (((N : ℝ) * B - tipLambda.re) * x - ((N : ℝ) * μ₁.im - tipLambda.im) * y) *
            ‖zoomResidual s d ((x : ℂ) + (y : ℂ) * I)‖) ≤
          100 * C_res * Real.exp (-((N : ℝ) * μ₁.im - tipLambda.im) * y) *
            (Real.exp (((N : ℝ) * B - tipLambda.re) * x) * Real.exp (-c_y * Real.exp x)) := by
        calc
          _ ≤ 100 * (Real.exp (((N : ℝ) * B - tipLambda.re) * x - ((N : ℝ) * μ₁.im - tipLambda.im) * y) *
                (C_res * Real.exp (-c_y * Real.exp x))) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) (by positivity) (by norm_num)
          _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
      exact (mul_le_mul_of_nonneg_left hinner (norm_nonneg _)).trans_eq (by ring)
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_add (integrable_finset_sum _ hgk_int) hrem_int,
      integral_finset_sum _ hgk_int]
    have hsum0 : ∑ k ∈ Finset.Icc 1 N, ∫ x : ℝ, g_k k x = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      dsimp only [g_k]
      rw [integral_neg, integral_const_mul, show (∫ x : ℝ, _) = harmonicMellinIntegral s d k y from rfl,
        hmom_zero k (Finset.mem_Icc.mp hk).1, mul_zero, neg_zero]
    rw [hsum0, zero_add, integral_const_mul]
  -- Pick optimal `N = ⌊c_star * exp v₀.re / B⌋₊`!
  let S : ℝ := c_star * Real.exp v₀.re
  have hS_ge : 2 * B ≤ S := by
    have h1 : Real.log (2 * B / c_star) + 1 ≤ v₀.re := (le_max_right _ _).trans hv₀_re
    have h2 : 2 * B / c_star ≤ Real.exp v₀.re := by
      rw [← Real.exp_log (div_pos (by positivity) hc_star)]
      exact Real.exp_le_exp.mpr (by linarith only [h1])
    rw [div_le_iff₀ hc_star] at h2
    dsimp [S]; linarith only [h2]
  let N : ℕ := ⌊S / B⌋₊
  have hN_ge2 : 2 ≤ N := Nat.le_floor (by push_cast; rw [le_div_iff₀ hB_pos]; linarith only [hS_ge])
  have hN_pos : 1 ≤ N := by omega
  have hNB_le : (N : ℝ) * B ≤ S := by
    have h1 : (N : ℝ) ≤ S / B := Nat.floor_le (by positivity)
    rwa [le_div_iff₀ hB_pos] at h1
  have hNB_gt : S - B < (N : ℝ) * B := by
    have h1 : S / B < (N : ℝ) + 1 := Nat.lt_floor_add_one (S / B)
    have h2 := (div_lt_iff₀ hB_pos).mp h1
    linarith only [h2]
  have hp_gt1 : 1 < (N : ℝ) * B - tipLambda.re := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
    nlinarith only [hN2, hB_gt, tipLambda_re_lt]
  -- Bound `‖E v₀‖ = ‖exp (tipLambda * v₀) * (exp (-tipLambda * v₀) * E v₀)‖` using `hrem_eq N`!
  have hE_eq : E v₀ = Complex.exp (tipLambda * v₀) * (Complex.exp (-tipLambda * v₀) * E v₀) := by
    rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
  change ‖E v₀‖ ≤ _
  rw [hE_eq, hrem_eq N hN_pos, norm_mul, norm_mul, norm_mul]
  -- Uniform bound on the integral in `hrem_eq N`
  have hint_bd :
      ‖∫ x : ℝ,
        (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) /
          (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) - Complex.exp (μ₁ * v₀))) *
        (Complex.exp (((N : ℂ) * μ₁ - tipLambda) * ((x : ℂ) + (y : ℂ) * I)) *
          zoomResidual s d ((x : ℂ) + (y : ℂ) * I))‖ ≤
      (100 * C_res * Real.exp (-((N : ℝ) * μ₁.im - tipLambda.im) * y)) *
        ∫ x : ℝ, Real.exp (((N : ℝ) * B - tipLambda.re) * x) * Real.exp (-c_y * Real.exp x) := by
    rw [← integral_const_mul]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((integrable_exp_mul_exp_neg_exp (by linarith only [hp_gt1]) hc_y).const_mul _)
      (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [norm_mul, norm_mul, Complex.norm_exp, mul_re]
    have h1 := hker_bd x
    have h2 := hres_dec ((x : ℂ) + (y : ℂ) * I) (by simp; linarith only [hy1]) (by simp; linarith only [hy_Ioo.2])
    have hre_pt : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
    have him_pt : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [hre_pt, him_pt] at h2 ⊢
    have hre_coeff : ((N : ℂ) * μ₁ - tipLambda).re = (N : ℝ) * B - tipLambda.re := by
      simp [hμ₁_re]
    have him_coeff : ((N : ℂ) * μ₁ - tipLambda).im = (N : ℝ) * μ₁.im - tipLambda.im := by
      simp
    rw [hre_coeff, him_coeff]
    have hrew_exp : Real.exp (-2 * Real.sin s.δ * Real.exp x * Real.sin y) =
        Real.exp (-c_y * Real.exp x) := by dsimp [c_y]; congr 1; ring
    rw [hrew_exp] at h2
    calc
      ‖Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) /
            (Complex.exp (μ₁ * ((x : ℂ) + (y : ℂ) * I)) - Complex.exp (μ₁ * v₀))‖ *
          (Real.exp (((N : ℝ) * B - tipLambda.re) * x - ((N : ℝ) * μ₁.im - tipLambda.im) * y) *
            ‖zoomResidual s d ((x : ℂ) + (y : ℂ) * I)‖)
        ≤ 100 * (Real.exp (((N : ℝ) * B - tipLambda.re) * x - ((N : ℝ) * μ₁.im - tipLambda.im) * y) *
            (C_res * Real.exp (-c_y * Real.exp x))) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) (by positivity) (by norm_num)
      _ = 100 * C_res * Real.exp (-((N : ℝ) * μ₁.im - tipLambda.im) * y) *
            (Real.exp (((N : ℝ) * B - tipLambda.re) * x) * Real.exp (-c_y * Real.exp x)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
  -- Combine with `‖exp (tipLambda * v₀)‖` and `‖exp (-N * μ₁ * v₀)‖` and `integral_exp_mul_exp_neg_exp_le`!
  have hpeak := integral_exp_mul_exp_neg_exp_le hp_gt1 hc_y
  let r : ℝ := (N : ℝ) * B - tipLambda.re - 1
  have hr_pos : 0 < r := by dsimp [r]; linarith only [hp_gt1]
  have h1_peak : (2 * r / (Real.exp 1 * c_y)) ^ r ≤ (2 * ((N : ℝ) * B) / (Real.exp 1 * c_y)) ^ r := by
    apply Real.rpow_le_rpow (by positivity) _ hr_pos.le
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [tipLambda_re_pos]
  have hnorm_pref :
      ‖Complex.exp (tipLambda * v₀)‖ * ‖Complex.exp (-(N : ℂ) * μ₁ * v₀)‖ *
        Real.exp (-((N : ℝ) * μ₁.im - tipLambda.im) * y) ≤
      K_lam * K_A ^ ((N : ℝ) * B) * (Real.exp v₀.re) ^ (-r) := by
    rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
    have hexp_KA : K_A ^ ((N : ℝ) * B) = Real.exp ((N : ℝ) * μ₁.im * D.im) := by
      dsimp only [K_A]; rw [← Real.exp_mul]; congr 1; field_simp [hB_pos.ne']
    have hexp_r : (Real.exp v₀.re) ^ (-r) = Real.exp (-r * v₀.re) := by
      rw [← Real.exp_mul, mul_comm]
    rw [hexp_KA, hexp_r]; dsimp only [K_lam]; rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hre1 : (tipLambda * v₀).re = tipLambda.re * v₀.re - tipLambda.im * v₀.im := by rw [mul_re]
    have hre2 : (-(N : ℂ) * μ₁ * v₀).re = -(N : ℝ) * B * v₀.re + (N : ℝ) * μ₁.im * v₀.im := by
      rw [mul_re, mul_re, mul_im, neg_re, neg_im, natCast_re, natCast_im, neg_zero, zero_mul,
        sub_zero, zero_mul, add_zero, hμ₁_re]; ring
    rw [hre1, hre2]
    have hv_re_nn : 0 ≤ v₀.re := (le_max_left _ _).trans hv₀_re
    have hdy_le : v₀.im - y ≤ D.im := by linarith only [hv₂]
    have hdy_abs : |v₀.im - y| ≤ D.im + 1 := abs_le.mpr ⟨by linarith only [hv₁, hD_im_pos], by linarith only [hv₂]⟩
    have ha1 : -(tipLambda.im * (v₀.im - y)) ≤ |tipLambda.im| * (D.im + 1) :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdy_abs (abs_nonneg _))
    have ha2 : (N : ℝ) * μ₁.im * (v₀.im - y) ≤ (N : ℝ) * μ₁.im * D.im := by
      have : 0 ≤ (N : ℝ) * μ₁.im := by positivity
      exact mul_le_mul_of_nonneg_left hdy_le this
    dsimp only [r]
    linarith only [hv_re_nn, ha1, ha2]
  have hKA_split : K_A ^ ((N : ℝ) * B) = K_A ^ (tipLambda.re + 1) * K_A ^ r := by
    rw [← Real.rpow_add hK_A_pos]; congr 1; dsimp [r]; ring
  have hpow_comb :
      K_A ^ r * (Real.exp v₀.re) ^ (-r) * (2 * ((N : ℝ) * B) / (Real.exp 1 * c_y)) ^ r =
      ((N : ℝ) * B / (Real.exp 1 * S)) ^ r := by
    rw [Real.rpow_neg (Real.exp_pos v₀.re).le, ← Real.inv_rpow (Real.exp_pos v₀.re).le,
      ← Real.mul_rpow hK_A_pos.le (inv_nonneg.mpr (Real.exp_pos v₀.re).le),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; dsimp only [S, c_star]
    field_simp [hc_y.ne', hK_A_pos.ne', (Real.exp_pos v₀.re).ne', (Real.exp_pos 1).ne']
  have hpow_le_exp : ((N : ℝ) * B / (Real.exp 1 * S)) ^ r ≤ Real.exp (B + tipLambda.re + 1) * Real.exp (-S) := by
    have hbase : (N : ℝ) * B / (Real.exp 1 * S) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]
      have h1 := mul_le_mul_of_nonneg_right hNB_le (Real.exp_pos 1).le
      linarith only [h1]
    have h1 : ((N : ℝ) * B / (Real.exp 1 * S)) ^ r ≤ (Real.exp (-1)) ^ r :=
      Real.rpow_le_rpow (by positivity) hbase hr_pos.le
    rw [← Real.exp_mul] at h1
    refine h1.trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [r]; linarith only [hNB_gt]))
  -- Assemble final inequality!
  calc
    ‖Complex.exp (tipLambda * v₀)‖ * (‖D⁻¹‖ * (‖Complex.exp (-(N : ℂ) * μ₁ * v₀)‖ * ‖∫ x : ℝ, _‖))
      ≤ ‖Complex.exp (tipLambda * v₀)‖ * (‖D⁻¹‖ * (‖Complex.exp (-(N : ℂ) * μ₁ * v₀)‖ *
          ((100 * C_res * Real.exp (-((N : ℝ) * μ₁.im - tipLambda.im) * y)) *
            ((2 / c_y) * (2 * ((N : ℝ) * B) / (Real.exp 1 * c_y)) ^ r)))) := by
        have hcomb1 : ‖∫ x : ℝ, _‖ ≤ (100 * C_res * Real.exp (-((N : ℝ) * μ₁.im - tipLambda.im) * y)) *
            ((2 / c_y) * (2 * ((N : ℝ) * B) / (Real.exp 1 * c_y)) ^ r) :=
          hint_bd.trans (mul_le_mul_of_nonneg_left (hpeak.trans (mul_le_mul_of_nonneg_left h1_peak (by positivity)))
            (by positivity))
        gcongr
    _ = ‖D⁻¹‖ * 100 * C_res * (2 / c_y) *
          (‖Complex.exp (tipLambda * v₀)‖ * ‖Complex.exp (-(N : ℂ) * μ₁ * v₀)‖ *
            Real.exp (-((N : ℝ) * μ₁.im - tipLambda.im) * y)) *
          (2 * ((N : ℝ) * B) / (Real.exp 1 * c_y)) ^ r := by ring
    _ ≤ ‖D⁻¹‖ * 100 * C_res * (2 / c_y) *
          (K_lam * K_A ^ ((N : ℝ) * B) * (Real.exp v₀.re) ^ (-r)) *
          (2 * ((N : ℝ) * B) / (Real.exp 1 * c_y)) ^ r := by gcongr
    _ = C_pre * (K_A ^ r * (Real.exp v₀.re) ^ (-r) * (2 * ((N : ℝ) * B) / (Real.exp 1 * c_y)) ^ r) := by
        rw [hKA_split]; dsimp [C_pre]; ring
    _ = C_pre * ((N : ℝ) * B / (Real.exp 1 * S)) ^ r := by rw [hpow_comb]
    _ ≤ C_pre * (Real.exp (B + tipLambda.re + 1) * Real.exp (-S)) :=
        mul_le_mul_of_nonneg_left hpow_le_exp hC_pre.le
    _ = C_fin * Real.exp (-c_star * Real.exp v₀.re) := by dsimp [C_fin, S]; ring

/-- **Headline Theorem 2 (`exists_nonzero_harmonic_limit`):**
There exists a harmonic mode `k ≥ 1` whose exact complex limit constant `harmonicLimitConst s d k`
is nonzero! (Closes the Stieltjes moment indeterminacy trap via `entire_wideStrip_doubleExp_decay_zero`.) -/
theorem exists_nonzero_harmonic_limit (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ k : ℕ, 1 ≤ k ∧ harmonicLimitConst s d k ≠ 0 := by
  by_contra hall
  push_neg at hall
  -- Cover `[0.10, 4.69]` (width `4.59 > π`) by three overlapping `D`-period strips `y ∈ {0.05, 1.57, 3.09}`!
  obtain ⟨R₁, C₁, c₁, _, hC₁, hc₁, hb₁⟩ :=
    zoomError_strip_doubleExp_decay_of_all_zero s d hall (y := 0.05) (by norm_num) (by norm_num)
  obtain ⟨R₂, C₂, c₂, _, hC₂, hc₂, hb₂⟩ :=
    zoomError_strip_doubleExp_decay_of_all_zero s d hall (y := 1.57) (by norm_num) (by norm_num)
  obtain ⟨R₃, C₃, c₃, _, hC₃, hc₃, hb₃⟩ :=
    zoomError_strip_doubleExp_decay_of_all_zero s d hall (y := 3.09) (by norm_num) (by norm_num)
  let R₀ : ℝ := max R₁ (max R₂ R₃)
  let C_max : ℝ := max C₁ (max C₂ C₃)
  let c_min : ℝ := min c₁ (min c₂ c₃)
  have hc_min : 0 < c_min := lt_min hc₁ (lt_min hc₂ hc₃)
  have hD_im := tipDifferencePeriod_im_tight
  let E : ℂ → ℂ := fun v => zoomLimit s d v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)
  have hE_diff : Differentiable ℂ E :=
    (zoomLimit_differentiable s d).sub
      ((Complex.differentiable_exp.comp (differentiable_id.const_mul (defectComplexExp s))).const_mul _)
  have hE_wide : ∀ v : ℂ, R₀ ≤ v.re → (0.10 : ℝ) ≤ v.im → v.im ≤ 4.69 →
      ‖E v‖ ≤ C_max * Real.exp (-c_min * Real.exp v.re) := by
    intro v hv_re hv1 hv2
    have hR1 : R₁ ≤ v.re := (le_max_left _ _).trans hv_re
    have hR2 : R₂ ≤ v.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hv_re
    have hR3 : R₃ ≤ v.re := ((le_max_right _ _).trans (le_max_right _ _)).trans hv_re
    rcases le_or_gt v.im 1.65 with h1 | h1
    · have hb := hb₁ v hR1 (by linarith only [hv1]) (by linarith only [h1, hD_im.1])
      exact hb.trans (mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.mpr (by have : c_min ≤ c₁ := min_le_left _ _; nlinarith only [this, Real.exp_pos v.re]))
        (Real.exp_pos _).le (le_trans hC₁.le (le_max_left _ _)))
    · rcases le_or_gt v.im 3.17 with h2 | h2
      · have hb := hb₂ v hR2 (by linarith only [h1]) (by linarith only [h2, hD_im.1])
        exact hb.trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
          (Real.exp_le_exp.mpr (by have : c_min ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _); nlinarith only [this, Real.exp_pos v.re]))
          (Real.exp_pos _).le (le_trans hC₁.le (le_max_left _ _)))
      · have hb := hb₃ v hR3 (by linarith only [h2]) (by linarith only [hv2, hD_im.1])
        exact hb.trans (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
          (Real.exp_le_exp.mpr (by have : c_min ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _); nlinarith only [this, Real.exp_pos v.re]))
          (Real.exp_pos _).le (le_trans hC₁.le (le_max_left _ _)))
  -- Apply `entire_wideStrip_doubleExp_decay_zero` (`HalfPlanePoisson.lean`) to force `E ≡ 0`!
  have hE_zero : ∀ v : ℂ, E v = 0 :=
    entire_wideStrip_doubleExp_decay_zero (by linarith only [Real.pi_lt_d2]) hc_min hE_diff hE_wide
  -- Contradict `tipPeriod`-periodicity of `zoomLimit s d`!
  have h0 : zoomLimit s d 0 = leadingDefectCoeff s d := by
    have h := sub_eq_zero.mp (hE_zero 0); simpa using h
  have hK : zoomLimit s d tipPeriod = leadingDefectCoeff s d * Complex.exp (defectComplexExp s * tipPeriod) :=
    sub_eq_zero.mp (hE_zero tipPeriod)
  have hper : zoomLimit s d tipPeriod = zoomLimit s d 0 := by
    simpa only [zero_add] using zoomLimit_periodic s d 0
  rw [hK, h0] at hper
  have hexp1 : Complex.exp (defectComplexExp s * tipPeriod) = 1 :=
    mul_left_cancel₀ (leadingDefectCoeff_ne_zero s d) (by simpa only [mul_one] using hper)
  have hnorm1 : Real.exp (defectComplexExp s * tipPeriod).re = 1 := by
    have h := congrArg norm hexp1; rwa [Complex.norm_exp, norm_one] at h
  have hlt1 : Real.exp (defectComplexExp s * tipPeriod).re < 1 :=
    Real.exp_lt_one_iff.mpr (defectComplexExp_mul_tipPeriod_re_neg s)
  linarith only [hnorm1, hlt1]

/-! ## Section 4: Infinitely Many Sign Changes, Interval Lower Bound & Top-Level Theorem -/

/-- General oscillation lemma: if `exp ((p + i Ω) * log n) * h n → C ≠ 0` with `Ω > 0`,
then both `(h n).re` and `(h n).im` take strictly positive and strictly negative values
infinitely often. -/
theorem oscillating_complex_sign_changes {h : ℕ → ℂ} {p Ω : ℝ} {C : ℂ}
    (hΩ : 0 < Ω) (hC : C ≠ 0)
    (hlim : Tendsto (fun n : ℕ =>
      Complex.exp (((p : ℂ) + (Ω : ℂ) * I) * (Real.log (n : ℝ) : ℂ)) * h n)
      atTop (𝓝 C)) :
    (∃ᶠ n in atTop, 0 < (h n).re) ∧
    (∃ᶠ n in atTop, (h n).re < 0) ∧
    (∃ᶠ n in atTop, 0 < (h n).im) ∧
    (∃ᶠ n in atTop, (h n).im < 0) := by
  have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC
  -- Unified directional witness: for any `θ : ℝ`, `0 < (exp (-I * θ) * h n).re` infinitely often!
  have hdir (θ : ℝ) : ∃ᶠ n : ℕ in atTop, 0 < (Complex.exp (-I * (θ : ℂ)) * h n).re := by
    rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim (‖C‖ / 2) (half_pos hC_pos)
    let N₂ : ℕ := max (max N₀ N₁) (max 2 (⌈4 * Ω⌉₊ + 1))
    have hN₂_0 : N₀ ≤ N₂ := (le_max_left _ _).trans (le_max_left _ _)
    have hN₂_1 : N₁ ≤ N₂ := (le_max_right _ _).trans (le_max_left _ _)
    have hN₂_2 : 2 ≤ N₂ := (le_max_left _ _).trans (le_max_right _ _)
    have hN₂_Ω : 4 * Ω < (N₂ : ℝ) := by
      have h1 : ⌈4 * Ω⌉₊ + 1 ≤ N₂ := (le_max_right _ _).trans (le_max_right _ _)
      have h2 : 4 * Ω ≤ (⌈4 * Ω⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : ((⌈4 * Ω⌉₊ : ℝ) + 1) ≤ (N₂ : ℝ) := by exact_mod_cast h1
      linarith only [h2, h3]
    let φ : ℝ := C.arg
    let m : ℤ := ⌈(Ω * Real.log ((N₂ : ℝ) + 1) - (φ - θ)) / (2 * Real.pi)⌉ + 1
    let t : ℝ := (φ - θ + (m : ℝ) * (2 * Real.pi)) / Ω
    have ht_gt : Real.log ((N₂ : ℝ) + 1) < t := by
      have hm_gt : (Ω * Real.log ((N₂ : ℝ) + 1) - (φ - θ)) / (2 * Real.pi) < (m : ℝ) := by
        dsimp [m]; push_cast; linarith only [Int.le_ceil ((Ω * Real.log ((N₂ : ℝ) + 1) - (φ - θ)) / (2 * Real.pi))]
      have hmul := (div_lt_iff₀ Real.two_pi_pos).mp hm_gt
      dsimp [t]; rw [lt_div_iff₀ hΩ]; linarith only [hmul]
    have hexp_t_gt : (N₂ : ℝ) + 1 < Real.exp t := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (N₂ : ℝ) + 1)]
      exact Real.exp_lt_exp.mpr ht_gt
    let n : ℕ := ⌊Real.exp t⌋₊
    have hn_ge_N₂ : N₂ ≤ n := by
      have h1 : (N₂ : ℝ) ≤ Real.exp t := by linarith only [hexp_t_gt]
      exact Nat.le_floor h1
    have hn_ge_1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge_1
    have hn_le_et : (n : ℝ) ≤ Real.exp t := Nat.floor_le (Real.exp_pos t).le
    have het_lt_n1 : Real.exp t < (n : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp t)
    have hlog_le : Real.log (n : ℝ) ≤ t := by
      have h := Real.log_le_log hn_pos hn_le_et; rwa [Real.log_exp] at h
    have ht_lt_log : t < Real.log ((n : ℝ) + 1) := by
      have h := Real.log_lt_log (Real.exp_pos t) het_lt_n1; rwa [Real.log_exp] at h
    have hstep_lt : t - Real.log (n : ℝ) < 1 / (n : ℝ) := by
      have h1 : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
        rw [← Real.log_div (by positivity) hn_pos.ne']; congr 1; field_simp [hn_pos.ne']
      have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (n : ℝ) by positivity)
      linarith only [ht_lt_log, h1, h2]
    let δ : ℝ := Ω * (t - Real.log (n : ℝ))
    have hδ_nn : 0 ≤ δ := mul_nonneg hΩ.le (sub_nonneg.mpr hlog_le)
    have hδ_lt : δ < 1 / 4 := by
      have h1 : δ < Ω / (n : ℝ) := by
        dsimp [δ]; rw [div_eq_mul_inv, ← one_div]; exact mul_lt_mul_of_pos_left hstep_lt hΩ
      have h2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_N₂
      have h3 : Ω / (n : ℝ) < 1 / 4 := by
        rw [div_lt_div_iff₀ hn_pos (by norm_num)]; linarith only [hN₂_Ω, h2]
      linarith only [h1, h3]
    -- Compare `n^p * exp (-I * θ) * h n` with `‖C‖ * exp (I * δ)`
    have hnear : ‖Complex.exp (((p : ℂ) + (Ω : ℂ) * I) * (Real.log (n : ℝ) : ℂ)) * h n - C‖ < ‖C‖ / 2 := by
      simpa only [Complex.dist_eq] using hN₁ n (hN₂_1.trans hn_ge_N₂)
    let rot : ℂ := Complex.exp (-I * (θ : ℂ) - I * ((Ω * Real.log (n : ℝ) : ℝ) : ℂ))
    have hrot_norm : ‖rot‖ = 1 := by
      have hre : (-I * (θ : ℂ) - I * ((Ω * Real.log (n : ℝ) : ℝ) : ℂ)).re = 0 := by
        simp only [sub_re, mul_re, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im,
          neg_zero, zero_mul, mul_zero, sub_self]
      dsimp [rot]; rw [Complex.norm_exp, hre, Real.exp_zero]
    have hrot_C : rot * C = (‖C‖ : ℂ) * Complex.exp ((δ : ℂ) * I) := by
      have hC_pol : (‖C‖ : ℂ) * Complex.exp ((φ : ℂ) * I) = C := Complex.norm_mul_exp_arg_mul_I C
      conv_lhs => rw [← hC_pol]
      rw [← mul_assoc, mul_comm rot, mul_assoc, ← Complex.exp_add]
      congr 1
      have h2pim : Complex.exp ((m : ℂ) * (2 * Real.pi * I)) = 1 := Complex.exp_int_mul_two_pi_mul_I m
      have harg_eq : (-I * (θ : ℂ) - I * ((Ω * Real.log (n : ℝ) : ℝ) : ℂ)) + (φ : ℂ) * I =
          (δ : ℂ) * I - (m : ℂ) * (2 * Real.pi * I) := by
        have hΩt : Ω * t = φ - θ + (m : ℝ) * (2 * Real.pi) := by
          dsimp [t]; exact mul_div_cancel₀ _ hΩ.ne'
        have hδ_eq : δ = φ - θ + (m : ℝ) * (2 * Real.pi) - Ω * Real.log (n : ℝ) := by
          dsimp [δ]; linarith only [hΩt]
        rw [hδ_eq]; push_cast; ring
      rw [harg_eq, Complex.exp_sub, h2pim, div_one]
    have hrot_h : rot * (Complex.exp (((p : ℂ) + (Ω : ℂ) * I) * (Real.log (n : ℝ) : ℂ)) * h n) =
        (((n : ℝ) ^ p : ℝ) : ℂ) * (Complex.exp (-I * (θ : ℂ)) * h n) := by
      rw [← mul_assoc, ← Complex.exp_add, Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp,
        ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hdist : ‖(((n : ℝ) ^ p : ℝ) : ℂ) * (Complex.exp (-I * (θ : ℂ)) * h n) -
        (‖C‖ : ℂ) * Complex.exp ((δ : ℂ) * I)‖ < ‖C‖ / 2 := by
      rw [← hrot_h, ← hrot_C, ← mul_sub, norm_mul, hrot_norm, one_mul]
      exact hnear
    have hre_diff : (‖C‖ * Real.cos δ) - (n : ℝ) ^ p * (Complex.exp (-I * (θ : ℂ)) * h n).re < ‖C‖ / 2 := by
      have h1 := (Complex.abs_re_le_norm _).trans_lt hdist
      have hre : ((((n : ℝ) ^ p : ℝ) : ℂ) * (Complex.exp (-I * (θ : ℂ)) * h n) -
          (‖C‖ : ℂ) * Complex.exp ((δ : ℂ) * I)).re =
          (n : ℝ) ^ p * (Complex.exp (-I * (θ : ℂ)) * h n).re - ‖C‖ * Real.cos δ := by
        simp [Complex.exp_ofReal_mul_I_re]
      rw [hre] at h1
      linarith only [(abs_lt.mp h1).1]
    have hcos_gt : (1 / 2 : ℝ) < Real.cos δ := by
      have h1 : Real.cos (1 / 4 : ℝ) ≤ Real.cos δ :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨hδ_nn, by linarith only [hδ_lt, Real.pi_gt_three]⟩
          ⟨by norm_num, by linarith only [Real.pi_gt_three]⟩ hδ_lt.le
      have h2 := Real.cos_bound (x := 1 / 4) (by norm_num)
      rw [abs_le] at h2; norm_num at h2
      linarith only [h1, h2.1]
    have hprod_pos : 0 < (n : ℝ) ^ p * (Complex.exp (-I * (θ : ℂ)) * h n).re := by
      nlinarith only [hre_diff, hcos_gt, hC_pos]
    exact ⟨n, hN₂_0.trans hn_ge_N₂, pos_of_mul_pos_right hprod_pos (Real.rpow_nonneg hn_pos.le p)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hdir 0
  · refine (hdir Real.pi).mono fun n hn => ?_
    have he : Complex.exp (-I * (Real.pi : ℂ)) = -1 := by
      rw [show -I * (Real.pi : ℂ) = -(Real.pi * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [he, neg_one_mul, neg_re] at hn; linarith only [hn]
  · refine (hdir (Real.pi / 2)).mono fun n hn => ?_
    have he : Complex.exp (-I * ((Real.pi / 2 : ℝ) : ℂ)) = -I := by
      rw [show -I * ((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi / 2 : ℂ) * I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    rw [he, neg_mul, neg_re, I_mul_re, neg_neg] at hn; exact hn
  · refine (hdir (-(Real.pi / 2))).mono fun n hn => ?_
    have he : Complex.exp (-I * ((-(Real.pi / 2) : ℝ) : ℂ)) = I := by
      rw [show -I * ((-(Real.pi / 2) : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    rw [he, I_mul_re] at hn; linarith only [hn]

/-- **Headline Theorem 3 (`harmonicError_infinitely_many_sign_changes`):**
There exists a harmonic mode `k ≥ 1` and a nonzero complex limit `C ≠ 0` such that:
1. `(n : ℂ) ^ ((k + m₀) * ((β - 1) + i (ω / 2))) * harmonicError k n → C`,
2. `n ^ ((k + m₀) * (β - 1)) * ‖harmonicError k n‖ → ‖C‖` (proving the shifted power law is EXACT),
3. Both `(harmonicError k n).re` and `(harmonicError k n).im` change sign infinitely often! -/
theorem harmonicError_infinitely_many_sign_changes (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ (k : ℕ) (C : ℂ), 1 ≤ k ∧ C ≠ 0 ∧
      Tendsto (fun n : ℕ =>
        ((n : ℂ) ^ (((k + firstDefectOrder s : ℕ) : ℂ) *
          (((beta upperFixedPoint - 1 : ℝ) : ℂ) +
            ((rotationFrequency upperFixedPoint / 2 : ℝ) : ℂ) * I))) *
          harmonicError k n)
        atTop (𝓝 C) ∧
      Tendsto (fun n : ℕ =>
        (n : ℝ) ^ (((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1)) *
          ‖harmonicError k n‖)
        atTop (𝓝 ‖C‖) ∧
      ((∃ᶠ n in atTop, 0 < (harmonicError k n).re) ∧ (∃ᶠ n in atTop, (harmonicError k n).re < 0)) ∧
      ((∃ᶠ n in atTop, 0 < (harmonicError k n).im) ∧ (∃ᶠ n in atTop, (harmonicError k n).im < 0)) := by
  obtain ⟨k, hk, hC⟩ := exists_nonzero_harmonic_limit s d
  let C := harmonicLimitConst s d k
  have hlim := harmonicError_asymptotic_limit s d k hk
  have hcpow := harmonicError_cpow_asymptotic_limit s d k hk
  have hnorm := harmonicError_norm_asymptotic_limit s d k hk
  let p : ℝ := ((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1)
  let Ω : ℝ := ((k + firstDefectOrder s : ℕ) : ℝ) * (rotationFrequency upperFixedPoint / 2)
  have hΩ_pos : 0 < Ω := by
    have hk1 : (1 : ℝ) ≤ ((k + firstDefectOrder s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + firstDefectOrder s)
    have hrot := rotationFrequency_upperFixedPoint_pos
    dsimp [Ω]; positivity
  have hlim' : Tendsto (fun n : ℕ =>
      Complex.exp (((p : ℂ) + (Ω : ℂ) * I) * (Real.log (n : ℝ) : ℂ)) * harmonicError k n)
      atTop (𝓝 C) := by
    refine hlim.congr fun n => ?_
    congr 2
    rw [stripFrequency_tipDifferencePeriod_eq]
    dsimp [p, Ω]; push_cast; ring
  have hosc := oscillating_complex_sign_changes hΩ_pos hC hlim'
  exact ⟨k, C, hk, hC, hcpow, hnorm, ⟨hosc.1, hosc.2.1⟩, ⟨hosc.2.2.1, hosc.2.2.2⟩⟩

/-- Alias for `harmonicError_infinitely_many_sign_changes`. -/
theorem harmonicError_oscillates (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ (k : ℕ) (C : ℂ), 1 ≤ k ∧ C ≠ 0 ∧
      Tendsto (fun n : ℕ =>
        ((n : ℂ) ^ (((k + firstDefectOrder s : ℕ) : ℂ) *
          (((beta upperFixedPoint - 1 : ℝ) : ℂ) +
            ((rotationFrequency upperFixedPoint / 2 : ℝ) : ℂ) * I))) *
          harmonicError k n)
        atTop (𝓝 C) ∧
      Tendsto (fun n : ℕ =>
        (n : ℝ) ^ (((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1)) *
          ‖harmonicError k n‖)
        atTop (𝓝 ‖C‖) ∧
      ((∃ᶠ n in atTop, 0 < (harmonicError k n).re) ∧ (∃ᶠ n in atTop, (harmonicError k n).re < 0)) ∧
      ((∃ᶠ n in atTop, 0 < (harmonicError k n).im) ∧ (∃ᶠ n in atTop, (harmonicError k n).im < 0)) :=
  harmonicError_infinitely_many_sign_changes s d

/-- **Bonus Corollary (`julia_interval_error_lower_bound`):**
Unconditional matching polynomial lower bound on the uniform error of `juliaEval n - P` on `[0, 1]`,
both as an explicit witness `x ∈ [0, 1]` and as a lower bound on the supremum error on `[0, 1]`. -/
theorem julia_interval_error_lower_bound (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (∃ x ∈ Icc (0 : ℝ) 1,
        c * (n : ℝ) ^ (-(((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1))) ≤
          ‖juliaEval n (x : ℂ) - P (x : ℂ)‖) ∧
      c * (n : ℝ) ^ (-(((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1))) ≤
        sSup {y : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, y = ‖juliaEval n (x : ℂ) - P (x : ℂ)‖} := by
  obtain ⟨k, C, hk, hC, _, hnorm_lim, _, _⟩ := harmonicError_infinitely_many_sign_changes s d
  have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hR1 : 1 < R := upperFixedPoint_spec.one_lt
  have hx_disk (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : (x : ℂ) ∈ disk upperFixedPoint := by
    change ‖(x : ℂ)‖ < R
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.trans_lt hR1
  have hx_Ioo (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ Ioo (-R) R :=
    ⟨by linarith only [hx.1, hR1], hx.2.trans_lt hR1⟩
  have hcont_K : ContinuousOn (fun x : ℝ => ‖(deriv kneser (x : ℂ)) ^ 2 / deriv kneser 1‖) (Icc 0 1) := by
    intro x hx
    have h1 := (kneser_chart.holo (x : ℂ) (hx_disk x hx)).deriv.continuousAt.comp continuous_ofReal.continuousAt
    exact ((h1.pow 2).div_const (deriv kneser 1)).norm.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hcont_K
  let M_K : ℝ := max M₀ 1
  have hM_K_pos : 0 < M_K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η : ℝ := ((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1)
  let c : ℝ := ‖C‖ / (4 * M_K)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨k, hk, c, hc_pos, ?_⟩
  have hev_lo : ∀ᶠ n : ℕ in atTop, ‖C‖ / 2 < (n : ℝ) ^ η * ‖harmonicError k n‖ :=
    hnorm_lim.eventually (Ioi_mem_nhds (half_lt_self hC_pos))
  filter_upwards [eventually_ge_atTop 1, hev_lo] with n hn hlo
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Pointwise lower bound `‖harmonicError k n‖ > (‖C‖ / 2) * n ^ (-η)`
  have hh_lo : (‖C‖ / 2) * (n : ℝ) ^ (-η) < ‖harmonicError k n‖ := by
    have h1 := mul_lt_mul_of_pos_right hlo (Real.rpow_pos_of_pos hn_pos (-η))
    rw [mul_right_comm, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul] at h1
    exact h1
  -- Proof of witness `x ∈ [0, 1]` by contradiction via integral bound on `harmonicError k n`
  have hwit : ∃ x ∈ Icc (0 : ℝ) 1, c * (n : ℝ) ^ (-η) ≤ ‖juliaEval n (x : ℂ) - P (x : ℂ)‖ := by
    by_contra hnot
    push_neg at hnot
    have hint_le : ‖harmonicError k n‖ ≤ M_K * (c * (n : ℝ) ^ (-η)) := by
      unfold harmonicError
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x : ℝ =>
          (juliaEval n (x : ℂ) / P (x : ℂ) - 1) * deriv kneser (x : ℂ) * (cylinder kneser (x : ℂ)) ^ k)
        (a := (0 : ℝ)) (b := 1) (C := M_K * (c * (n : ℝ) ^ (-η))) (by
          intro x hx
          rw [uIoc_of_le zero_le_one] at hx
          have hxc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
          have hP_ne : P (x : ℂ) ≠ 0 := by
            unfold P target
            exact div_ne_zero deriv_kneser_one_ne_zero (kneser_chart.conformal (x : ℂ) (hx_disk x hxc))
          have hrew : (juliaEval n (x : ℂ) / P (x : ℂ) - 1) * deriv kneser (x : ℂ) =
              ((deriv kneser (x : ℂ)) ^ 2 / deriv kneser 1) * (juliaEval n (x : ℂ) - P (x : ℂ)) := by
            have h1 : juliaEval n (x : ℂ) / P (x : ℂ) - 1 = (juliaEval n (x : ℂ) - P (x : ℂ)) / P (x : ℂ) := by
              field_simp [hP_ne]
            rw [h1]; unfold P target
            have hdk := kneser_chart.conformal (x : ℂ) (hx_disk x hxc)
            field_simp [hdk, deriv_kneser_one_ne_zero]
          have hcyl : ‖(cylinder kneser (x : ℂ)) ^ k‖ = 1 := by
            rw [norm_pow, cylinder, Complex.norm_exp]
            have hre : (2 * (Real.pi : ℂ) * I * kneser (x : ℂ)).re = 0 := by
              simp [kneser_real_im_zero (hx_Ioo x hxc)]
            rw [hre, Real.exp_zero, one_pow]
          dsimp only
          rw [hrew, norm_mul, norm_mul, hcyl, mul_one]
          exact mul_le_mul ((hM₀ ⟨x, hxc, rfl⟩).trans (le_max_left _ _)) (hnot x hxc).le
            (norm_nonneg _) hM_K_pos.le)
      simpa only [sub_zero, abs_one, mul_one] using hle
    have hMk_c : M_K * (c * (n : ℝ) ^ (-η)) = (‖C‖ / 4) * (n : ℝ) ^ (-η) := by
      dsimp [c]; field_simp [hM_K_pos.ne']
    rw [hMk_c] at hint_le
    have hlt_bad : (‖C‖ / 4) * (n : ℝ) ^ (-η) < (‖C‖ / 2) * (n : ℝ) ^ (-η) :=
      mul_lt_mul_of_pos_right (by linarith only [hC_pos]) (Real.rpow_pos_of_pos hn_pos (-η))
    linarith only [hh_lo, hint_le, hlt_bad]
  refine ⟨hwit, ?_⟩
  obtain ⟨x, hx, hxe⟩ := hwit
  have hcont_err : ContinuousOn (fun t : ℝ => ‖juliaEval n (t : ℂ) - P (t : ℂ)‖) (Icc 0 1) := by
    intro t ht
    have hp : ContinuousAt (fun r : ℝ => juliaEval n (r : ℂ)) t := by unfold juliaEval; fun_prop
    have hP : ContinuousAt (fun r : ℝ => P (r : ℂ)) t :=
      (P_analytic _ (mem_ball_zero_iff.mpr (hx_disk t ht))).continuousAt.comp continuous_ofReal.continuousAt
    exact (hp.sub hP).norm.continuousWithinAt
  have hbdd : BddAbove {y : ℝ | ∃ t ∈ Icc (0 : ℝ) 1, y = ‖juliaEval n (t : ℂ) - P (t : ℂ)‖} := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont_err
    exact ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact hM ⟨t, ht, rfl⟩⟩
  exact hxe.trans (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- **Parameter-Free Top-Level Theorem (`finite_julia_harmonic_oscillation`):**
Instantiated unconditionally via `Preprint.geometry`, proving exact complex harmonic oscillation,
exact shifted power-law modulus, infinitely many sign changes of both real and imaginary parts,
and a matching polynomial lower bound on the uniform error on `[0, 1]`. -/
theorem finite_julia_harmonic_oscillation :
    ∃ (k m₀ : ℕ) (C : ℂ), 1 ≤ k ∧ 1 ≤ m₀ ∧ C ≠ 0 ∧
      Tendsto (fun n : ℕ =>
        ((n : ℂ) ^ (((k + m₀ : ℕ) : ℂ) *
          (((beta upperFixedPoint - 1 : ℝ) : ℂ) +
            ((rotationFrequency upperFixedPoint / 2 : ℝ) : ℂ) * I))) *
          harmonicError k n)
        atTop (𝓝 C) ∧
      Tendsto (fun n : ℕ =>
        (n : ℝ) ^ (((k + m₀ : ℕ) : ℝ) * (beta upperFixedPoint - 1)) * ‖harmonicError k n‖)
        atTop (𝓝 ‖C‖) ∧
      ((∃ᶠ n in atTop, 0 < (harmonicError k n).re) ∧ (∃ᶠ n in atTop, (harmonicError k n).re < 0)) ∧
      ((∃ᶠ n in atTop, 0 < (harmonicError k n).im) ∧ (∃ᶠ n in atTop, (harmonicError k n).im < 0)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        (∃ x ∈ Icc (0 : ℝ) 1,
          c * (n : ℝ) ^ (-(((k + m₀ : ℕ) : ℝ) * (beta upperFixedPoint - 1))) ≤
            ‖juliaEval n (x : ℂ) - P (x : ℂ)‖) ∧
        c * (n : ℝ) ^ (-(((k + m₀ : ℕ) : ℝ) * (beta upperFixedPoint - 1))) ≤
          sSup {y : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, y = ‖juliaEval n (x : ℂ) - P (x : ℂ)‖}) := by
  obtain ⟨s, _, _, _, _, ⟨d⟩, _⟩ := Preprint.geometry
  obtain ⟨k, C, hk, hC, hcpow, hnorm, hre, him⟩ := harmonicError_infinitely_many_sign_changes s d
  -- Build the matching interval lower bound for the SAME `k`
  have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hR1 : 1 < R := upperFixedPoint_spec.one_lt
  have hx_disk (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : (x : ℂ) ∈ disk upperFixedPoint := by
    change ‖(x : ℂ)‖ < R
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.trans_lt hR1
  have hx_Ioo (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ Ioo (-R) R :=
    ⟨by linarith only [hx.1, hR1], hx.2.trans_lt hR1⟩
  have hcont_K : ContinuousOn (fun x : ℝ => ‖(deriv kneser (x : ℂ)) ^ 2 / deriv kneser 1‖) (Icc 0 1) := by
    intro x hx
    have h1 := (kneser_chart.holo (x : ℂ) (hx_disk x hx)).deriv.continuousAt.comp continuous_ofReal.continuousAt
    exact ((h1.pow 2).div_const (deriv kneser 1)).norm.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hcont_K
  let M_K : ℝ := max M₀ 1
  have hM_K_pos : 0 < M_K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η : ℝ := ((k + firstDefectOrder s : ℕ) : ℝ) * (beta upperFixedPoint - 1)
  let c : ℝ := ‖C‖ / (4 * M_K)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hlb : ∀ᶠ n : ℕ in atTop,
      (∃ x ∈ Icc (0 : ℝ) 1, c * (n : ℝ) ^ (-η) ≤ ‖juliaEval n (x : ℂ) - P (x : ℂ)‖) ∧
      c * (n : ℝ) ^ (-η) ≤ sSup {y : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, y = ‖juliaEval n (x : ℂ) - P (x : ℂ)‖} := by
    have hev_lo : ∀ᶠ n : ℕ in atTop, ‖C‖ / 2 < (n : ℝ) ^ η * ‖harmonicError k n‖ :=
      hnorm.eventually (Ioi_mem_nhds (half_lt_self hC_pos))
    filter_upwards [eventually_ge_atTop 1, hev_lo] with n hn hlo
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hh_lo : (‖C‖ / 2) * (n : ℝ) ^ (-η) < ‖harmonicError k n‖ := by
      have h1 := mul_lt_mul_of_pos_right hlo (Real.rpow_pos_of_pos hn_pos (-η))
      rw [mul_right_comm, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul] at h1
      exact h1
    have hwit : ∃ x ∈ Icc (0 : ℝ) 1, c * (n : ℝ) ^ (-η) ≤ ‖juliaEval n (x : ℂ) - P (x : ℂ)‖ := by
      by_contra hnot
      push_neg at hnot
      have hint_le : ‖harmonicError k n‖ ≤ M_K * (c * (n : ℝ) ^ (-η)) := by
        unfold harmonicError
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun x : ℝ =>
            (juliaEval n (x : ℂ) / P (x : ℂ) - 1) * deriv kneser (x : ℂ) * (cylinder kneser (x : ℂ)) ^ k)
          (a := (0 : ℝ)) (b := 1) (C := M_K * (c * (n : ℝ) ^ (-η))) (by
            intro x hx
            rw [uIoc_of_le zero_le_one] at hx
            have hxc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
            have hP_ne : P (x : ℂ) ≠ 0 := by
              unfold P target
              exact div_ne_zero deriv_kneser_one_ne_zero (kneser_chart.conformal (x : ℂ) (hx_disk x hxc))
            have hrew : (juliaEval n (x : ℂ) / P (x : ℂ) - 1) * deriv kneser (x : ℂ) =
                ((deriv kneser (x : ℂ)) ^ 2 / deriv kneser 1) * (juliaEval n (x : ℂ) - P (x : ℂ)) := by
              have h1 : juliaEval n (x : ℂ) / P (x : ℂ) - 1 = (juliaEval n (x : ℂ) - P (x : ℂ)) / P (x : ℂ) := by
                field_simp [hP_ne]
              rw [h1]; unfold P target
              have hdk := kneser_chart.conformal (x : ℂ) (hx_disk x hxc)
              field_simp [hdk, deriv_kneser_one_ne_zero]
            have hcyl : ‖(cylinder kneser (x : ℂ)) ^ k‖ = 1 := by
              rw [norm_pow, cylinder, Complex.norm_exp]
              have hre : (2 * (Real.pi : ℂ) * I * kneser (x : ℂ)).re = 0 := by
                simp [kneser_real_im_zero (hx_Ioo x hxc)]
              rw [hre, Real.exp_zero, one_pow]
            dsimp only
            rw [hrew, norm_mul, norm_mul, hcyl, mul_one]
            exact mul_le_mul ((hM₀ ⟨x, hxc, rfl⟩).trans (le_max_left _ _)) (hnot x hxc).le
              (norm_nonneg _) hM_K_pos.le)
        simpa only [sub_zero, abs_one, mul_one] using hle
      have hMk_c : M_K * (c * (n : ℝ) ^ (-η)) = (‖C‖ / 4) * (n : ℝ) ^ (-η) := by
        dsimp [c]; field_simp [hM_K_pos.ne']
      rw [hMk_c] at hint_le
      have hlt_bad : (‖C‖ / 4) * (n : ℝ) ^ (-η) < (‖C‖ / 2) * (n : ℝ) ^ (-η) :=
        mul_lt_mul_of_pos_right (by linarith only [hC_pos]) (Real.rpow_pos_of_pos hn_pos (-η))
      linarith only [hh_lo, hint_le, hlt_bad]
    refine ⟨hwit, ?_⟩
    obtain ⟨x, hx, hxe⟩ := hwit
    have hcont_err : ContinuousOn (fun t : ℝ => ‖juliaEval n (t : ℂ) - P (t : ℂ)‖) (Icc 0 1) := by
      intro t ht
      have hp : ContinuousAt (fun r : ℝ => juliaEval n (r : ℂ)) t := by unfold juliaEval; fun_prop
      have hP : ContinuousAt (fun r : ℝ => P (r : ℂ)) t :=
        (P_analytic _ (mem_ball_zero_iff.mpr (hx_disk t ht))).continuousAt.comp continuous_ofReal.continuousAt
      exact (hp.sub hP).norm.continuousWithinAt
    have hbdd : BddAbove {y : ℝ | ∃ t ∈ Icc (0 : ℝ) 1, y = ‖juliaEval n (t : ℂ) - P (t : ℂ)‖} := by
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont_err
      exact ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact hM ⟨t, ht, rfl⟩⟩
    exact hxe.trans (le_csSup hbdd ⟨x, hx, rfl⟩)
  exact ⟨k, firstDefectOrder s, C, hk, one_le_firstDefectOrder s, hC, hcpow, hnorm, hre, him, ⟨c, hc_pos, hlb⟩⟩

end
end FiniteJulia
