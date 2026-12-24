import FiniteJulia.OpenQuestions.DefectBound

/-!
# Unique Entire `K`-Periodic Zoom Limit `Δ` and Nonvanishing Residual `R` (Milestone B Stage 2)

We formalize Theorem B1 Step 2:
1. Complex zoom exponent `defectComplexExp s = tipLambda + m₀ * μ₁`, rescaled defect sequence
   `zoomDefectSeq s d n v`, and exact Möbius power limit
   `‖weldingMobius δ (exp (-log n + v))‖ ^ n → exp (-2 sin δ * e^{Re v} * sin (Im v))`.
2. Local uniform boundedness on all of `ℂ` along `atTop`, ultrafilter limits, and uniqueness
   of every subsequential limit via `flatProfile_zero` (`Tip/FlatProfile.lean`), yielding
   full-sequence locally uniform convergence `zoomDefectSeq s d → zoomLimit s d` on `ℂ`.
3. Structural properties of `zoomLimit` (`Δ`) and `zoomResidual` (`R(v) = Δ(v) - L⁻¹ Δ(v - J₀)`):
   - Entire (`zoomLimit_differentiable`, `zoomResidual_differentiable`) and `tipPeriod`-periodic
     (`zoomLimit_periodic`, `zoomResidual_periodic`),
   - Uniformly bounded on every left half-strip `{v | v.re ≤ R ∧ v.im ∈ [a, b]}`
     (`zoomLimit_left_strip_bounded`, `zoomLimit_left_bounded`),
   - Exact wide-strip asymptotic expansion on `v.im ∈ [ε, tipPeriod.im - π - ε]`
     (in particular `[0.05, tipPeriod.im - π - 0.05] ⊇ [0.05, 4.74]`) with
     `O(exp (-(β - 1 - α) Re v))` remainder (`zoomLimit_asymptotic_wide`, `zoomLimit_asymptotic_core`),
   - Exact interior residual decay `‖R(v)‖ ≤ C * exp (-2 sin δ * e^{Re v} * sin (Im v))`
     (and sharp `(1 + tipSep δ * e^{Re v}) ^ (-(3/2 - α))` factor) on `v.im ∈ [0, π]`
     (`zoomResidual_interior_sharp_decay`, `zoomResidual_interior_decay`),
   - Polynomial upper bound `‖Δ(v)‖ ≤ C * (1 + e^{Re v}) ^ defectExponent s` on `v.im ∈ [0, π]`
     (`zoomLimit_poly_upper`),
   - Nonvanishing `∃ v, zoomResidual s d v ≠ 0` by a clean Liouville argument (`zoomResidual_ne_zero`).
-/

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia
noncomputable section

/-! ## Section 1: Complex Zoom Exponent, Rescaled Defect Sequence, and Exact Möbius Power Limit -/

/-- Complex zoom exponent `λ + m₀ * μ₁` where `m₀ = firstDefectOrder s` and
`μ₁ = stripFrequency tipDifferencePeriod`. -/
def defectComplexExp (s : WeldSystem) : ℂ :=
  tipLambda + (firstDefectOrder s : ℂ) * stripFrequency tipDifferencePeriod

theorem stripFrequency_tipDifferencePeriod_eq :
    stripFrequency tipDifferencePeriod =
      ((beta upperFixedPoint - 1 : ℝ) : ℂ) +
      ((rotationFrequency upperFixedPoint / 2 : ℝ) : ℂ) * I := by
  have hD_ne : tipDifferencePeriod ≠ 0 := fun he => by
    have h := tipDifferencePeriod_bounds.2.1
    rw [he, zero_im] at h
    norm_num at h
  have h1 : stripFrequency tipDifferencePeriod =
      stripFrequency upperFixedPoint / stripGamma upperFixedPoint := by
    rw [div_eq_mul_inv, ← tipLambda, stripFrequency, stripFrequency, ← tipLambda_differencePeriod]
    field_simp [hD_ne, tipLambda_ne]
  rw [h1, stripFrequency_components upperFixedPoint_spec.ne_zero']

theorem defectComplexExp_re (s : WeldSystem) :
    (defectComplexExp s).re = defectExponent s := by
  unfold defectComplexExp defectExponent
  rw [stripFrequency_tipDifferencePeriod_eq]
  simp

theorem defectComplexExp_im (s : WeldSystem) :
    (defectComplexExp s).im =
      tipLambda.im + (firstDefectOrder s : ℝ) * (rotationFrequency upperFixedPoint / 2) := by
  unfold defectComplexExp
  rw [stripFrequency_tipDifferencePeriod_eq]
  simp

theorem exp_defectComplexExp_mul_tipDifferencePeriod (s : WeldSystem) :
    Complex.exp (defectComplexExp s * tipDifferencePeriod) = upperFixedPoint := by
  have hD_ne : tipDifferencePeriod ≠ 0 := fun he => by
    have h := tipDifferencePeriod_bounds.2.1
    rw [he, zero_im] at h
    norm_num at h
  unfold defectComplexExp
  rw [add_mul, Complex.exp_add, tipLambda_differencePeriod, upperFixedPoint_spec.fixed]
  have hμD : stripFrequency tipDifferencePeriod * tipDifferencePeriod = 2 * Real.pi * I := by
    rw [stripFrequency, div_mul_cancel₀ _ hD_ne]
  rw [mul_assoc, hμD, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem defectComplexExp_mul_tipPeriod_re_neg (s : WeldSystem) :
    (defectComplexExp s * tipPeriod).re < 0 := by
  have hD_ne : tipDifferencePeriod ≠ 0 := fun he => by
    have h := tipDifferencePeriod_bounds.2.1
    rw [he, zero_im] at h
    norm_num at h
  have hK_eq : tipPeriod = tipDifferencePeriod + fullTurn := by
    dsimp [tipDifferencePeriod]; ring
  have hμK : stripFrequency tipDifferencePeriod * tipPeriod =
      fullTurn - ((4 * Real.pi ^ 2 : ℝ) : ℂ) / tipDifferencePeriod := by
    rw [hK_eq, mul_add, stripFrequency, div_mul_cancel₀ _ hD_ne]
    dsimp [fullTurn]
    have h2 : (2 * (Real.pi : ℂ) * I) / tipDifferencePeriod * (2 * (Real.pi : ℂ) * I) =
        -((4 * Real.pi ^ 2 : ℝ) : ℂ) / tipDifferencePeriod := by
      field_simp [hD_ne]
      push_cast
      linear_combination (4 * (Real.pi : ℂ) ^ 2) * I_sq
    rw [h2]; ring
  unfold defectComplexExp
  rw [add_mul, tipLambda_period, mul_assoc, hμK]
  simp only [add_re, fullTurn_re, zero_add, mul_re, natCast_re, natCast_im, zero_mul, sub_zero,
    sub_re, div_re, ofReal_re, ofReal_im, zero_div, add_zero]
  have hm0 : (1 : ℝ) ≤ (firstDefectOrder s : ℝ) := by exact_mod_cast one_le_firstDefectOrder s
  have hD_re : 0 < tipDifferencePeriod.re := by linarith only [tipDifferencePeriod_bounds.1.1]
  have hns : 0 < Complex.normSq tipDifferencePeriod := Complex.normSq_pos.mpr hD_ne
  have hpos : 0 < 4 * Real.pi ^ 2 * tipDifferencePeriod.re / Complex.normSq tipDifferencePeriod := by
    have hpi := Real.pi_pos
    positivity
  nlinarith only [hm0, hpos]

/-- Complex scaling factor `n^{λ + m₀ μ₁} = exp (defectComplexExp s * log n)`. -/
def zoomScale (s : WeldSystem) (n : ℕ) : ℂ :=
  Complex.exp (defectComplexExp s * (Real.log (n : ℝ) : ℂ))

theorem zoomScale_eq_cpow (s : WeldSystem) {n : ℕ} (hn : 1 ≤ n) :
    zoomScale s n = (n : ℂ) ^ defectComplexExp s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [zoomScale, Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn_pos.le, mul_comm]

theorem norm_zoomScale (s : WeldSystem) {n : ℕ} (hn : 1 ≤ n) :
    ‖zoomScale s n‖ = (n : ℝ) ^ defectExponent s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [zoomScale, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    defectComplexExp_re, Real.rpow_def_of_pos hn_pos, mul_comm]

theorem zoomScale_mul_exp (s : WeldSystem) (n : ℕ) (v : ℂ) :
    zoomScale s n * Complex.exp (defectComplexExp s * (-(Real.log (n : ℝ) : ℂ) + v)) =
      Complex.exp (defectComplexExp s * v) := by
  rw [zoomScale, ← Complex.exp_add]
  congr 1; ring

/-- Rescaled defect sequence in straightened tip coordinates:
`Δ_n(v) = n^{λ + m₀ μ₁} * (p_n - c₀ G_L)(d.flat (-log n + v))`. -/
def zoomDefectSeq (s : WeldSystem) (d : TipForm (stripLift upperFixedPoint s.F))
    (n : ℕ) (v : ℂ) : ℂ :=
  zoomScale s n *
    (juliaEval n (d.flat (-(Real.log (n : ℝ) : ℂ) + v)) -
      koenigsCoeff s * koenigsField (koenigsMap d) (d.flat (-(Real.log (n : ℝ) : ℂ) + v)))

/-- Rescaled Julia residual sequence:
`R_n(v) = Δ_n(v) - L⁻¹ * Δ_n(v - fullTurn)`. -/
def zoomResidualSeq (s : WeldSystem) (d : TipForm (stripLift upperFixedPoint s.F))
    (n : ℕ) (v : ℂ) : ℂ :=
  zoomDefectSeq s d n v - upperFixedPoint⁻¹ * zoomDefectSeq s d n (v - fullTurn)

theorem zoomDefectSeq_periodic (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (n : ℕ) (v : ℂ) :
    zoomDefectSeq s d n (v + tipPeriod) = zoomDefectSeq s d n v := by
  unfold zoomDefectSeq
  rw [← add_assoc, d.flat_periodic]

/-- Elementary helper: for any real sequence `c n → C`, `n * log (1 - c n / n) → -C`. -/
private theorem tendsto_nat_mul_log_one_sub_div {c : ℕ → ℝ} {C : ℝ}
    (hc : Tendsto c atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 - c n / (n : ℝ))) atTop (𝓝 (-C)) := by
  let g : ℝ → ℝ := fun t => if t = 0 then 1 else Real.log (1 + t) / t
  have hg_cont : ContinuousAt g 0 := by
    have hd : HasDerivAt (fun t : ℝ => Real.log (1 + t)) 1 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
      simpa using h1.log (by norm_num)
    have hg0 : g 0 = 1 := if_pos rfl
    rw [ContinuousAt, hg0, Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd) ε hε
    obtain ⟨δ, hδ, hball⟩ := h1
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    by_cases ht0 : t = 0
    · simpa [ht0, hg0] using hε
    · have hmem : t ∈ ({0}ᶜ : Set ℝ) := ht0
      have hb := hball hmem (mem_ball.mp ht)
      have hgt : g t = slope (fun u : ℝ => Real.log (1 + u)) 0 t := by
        simp [g, ht0, slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
      rwa [hgt]
  have ht_zero : Tendsto (fun n : ℕ => -(c n) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, zero_div] using hc.neg.div_atTop tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun n : ℕ => -(c n) * g (-(c n) / (n : ℝ))) atTop (𝓝 (-C)) := by
    have hg0 : g 0 = 1 := if_pos rfl
    have h1 := hc.neg.mul (hg_cont.tendsto.comp ht_zero)
    simpa only [hg0, mul_one, Function.comp_apply] using h1
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_eq : ∀ t : ℝ, Real.log (1 + t) = t * g t := fun t => by
    by_cases ht : t = 0
    · simp [ht]
    · simp [g, ht, mul_div_cancel₀]
  have hsub : (1 : ℝ) - c n / (n : ℝ) = 1 + -(c n) / (n : ℝ) := by ring
  rw [hsub, hlog_eq]
  field_simp [hn_ne]

/-- Exact Möbius power limit:
for every `δ ∈ (0, π)` and every `v : ℂ`,
`‖weldingMobius δ (exp (-log n + v))‖ ^ n → exp (-2 sin δ * exp v.re * sin v.im)`. -/
theorem norm_weldingMobius_exp_pow_tendsto {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) (v : ℂ) :
    Tendsto (fun n : ℕ =>
      ‖weldingMobius δ (Complex.exp (-(Real.log (n : ℝ) : ℂ) + v))‖ ^ n)
      atTop (𝓝 (Real.exp (-2 * Real.sin δ * Real.exp v.re * Real.sin v.im))) := by
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ hπ
  let s_n (n : ℕ) : ℂ := Complex.exp (-(Real.log (n : ℝ) : ℂ) + v)
  have hs_eq : ∀ n : ℕ, 1 ≤ n → s_n n = (((n : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp v := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp [s_n]
    rw [Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hn_pos,
      Complex.ofReal_inv]
  have hs_zero : Tendsto s_n atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.exp v.re) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.exp v.re)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hs_eq n hn, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
      Complex.norm_exp]
  have hW_tend : Tendsto (fun n : ℕ => weldingMobius δ (s_n n)) atTop (𝓝 (weldingUnit δ)) := by
    have hc := (weldingMobius_analyticAt hδ hπ (w := 0) le_rfl).continuousAt.tendsto
    rw [weldingMobius_at_zero] at hc
    exact hc.comp hs_zero
  have hdiff_norm : ‖weldingUnit δ - conj (weldingUnit δ)‖ = 2 * Real.sin δ := by
    have heq : weldingUnit δ - conj (weldingUnit δ) = ((2 * Real.sin δ : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp
      · simp only [sub_im, conj_im, weldingUnit_im, mul_I_im, ofReal_re]; ring
    rw [heq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by positivity)]
  let c_n (n : ℕ) : ℝ :=
    Real.exp v.re * Real.sin v.im * ‖weldingMobius δ (s_n n) - conj (weldingUnit δ)‖ ^ 2 / Real.sin δ
  have hc_tend : Tendsto c_n atTop (𝓝 (4 * Real.sin δ * Real.exp v.re * Real.sin v.im)) := by
    have h1 := ((hW_tend.sub_const (conj (weldingUnit δ))).norm.pow 2).const_mul
      (Real.exp v.re * Real.sin v.im) |>.div_const (Real.sin δ)
    rw [hdiff_norm] at h1
    have hlim_eq : Real.exp v.re * Real.sin v.im * (2 * Real.sin δ) ^ 2 / Real.sin δ =
        4 * Real.sin δ * Real.exp v.re * Real.sin v.im := by
      field_simp [hsinδ.ne']; ring
    rwa [hlim_eq] at h1
  have hlog_tend : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 - c_n n / (n : ℝ)) / 2) atTop
      (𝓝 (-2 * Real.sin δ * Real.exp v.re * Real.sin v.im)) := by
    have h1 := (tendsto_nat_mul_log_one_sub_div hc_tend).div_const 2
    have hlim_eq : -(4 * Real.sin δ * Real.exp v.re * Real.sin v.im) / 2 =
        -2 * Real.sin δ * Real.exp v.re * Real.sin v.im := by ring
    rwa [hlim_eq] at h1
  have hexp_tend := Real.continuous_exp.continuousAt.tendsto.comp hlog_tend
  refine hexp_tend.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hs_zero.eventually (tipWindow_nhds hδ hπ)] with n hn htw
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hW_pos : 0 < ‖weldingMobius δ (s_n n)‖ := norm_pos_iff.mpr htw.ne
  have hrad := htw.radial
  have hsim : (s_n n).im = (n : ℝ)⁻¹ * (Real.exp v.re * Real.sin v.im) := by
    rw [hs_eq n hn, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.exp_im]
  have hrad_eq : ‖weldingMobius δ (s_n n)‖ ^ 2 = 1 - c_n n / (n : ℝ) := by
    rw [hrad, hsim]
    dsimp [c_n]
    field_simp [hn_pos.ne', hsinδ.ne']
  dsimp only [Function.comp_apply]
  rw [← hrad_eq, Real.log_pow, Nat.cast_ofNat,
    show (n : ℝ) * (2 * Real.log ‖weldingMobius δ (s_n n)‖) / 2 =
      Real.log (‖weldingMobius δ (s_n n)‖ ^ n) by rw [Real.log_pow]; ring,
    Real.exp_log (pow_pos hW_pos n)]

/-- Elementary envelope conversion: for `c > 0` and `γ > 1/2`,
`(1 + c * Real.exp x) ^ (-γ) ≤ max 1 (c ^ (-γ)) * Real.exp (-x / 2)` for all `x : ℝ`. -/
private theorem zoom_rpow_le_exp_neg_half {c γ : ℝ} (hc : 0 < c) (hγ : 1 / 2 < γ) (x : ℝ) :
    (1 + c * Real.exp x) ^ (-γ) ≤ max 1 (c ^ (-γ)) * Real.exp (-x / 2) := by
  have hγ_pos : 0 < γ := by linarith only [hγ]
  rcases le_or_gt x 0 with hx | hx
  · have h1 : (1 + c * Real.exp x) ^ (-γ) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_nonpos (x := 1) (y := 1 + c * Real.exp x) (z := -γ) zero_lt_one
        (by linarith only [mul_pos hc (Real.exp_pos x)]) (by linarith only [hγ_pos])
      rwa [Real.one_rpow] at h
    have h2 : 1 ≤ Real.exp (-x / 2) := Real.one_le_exp (by linarith only [hx])
    have h3 : 1 ≤ max 1 (c ^ (-γ)) := le_max_left _ _
    exact h1.trans (by nlinarith only [h2, h3])
  · have h1 : (1 + c * Real.exp x) ^ (-γ) ≤ (c * Real.exp x) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hc (Real.exp_pos x)) (by linarith) (by linarith only [hγ_pos])
    rw [Real.mul_rpow hc.le (Real.exp_pos x).le, ← Real.exp_mul] at h1
    have h2 : Real.exp (x * -γ) ≤ Real.exp (-x / 2) :=
      Real.exp_le_exp.mpr (by nlinarith only [hγ, hx])
    have h3 : c ^ (-γ) * Real.exp (x * -γ) ≤ max 1 (c ^ (-γ)) * Real.exp (-x / 2) :=
      mul_le_mul (le_max_right _ _) h2 (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _))
    exact h1.trans h3

/-- Super-exponential beats any exponential on `[0, ∞)`:
for `c > 0` and `η > 0`, `∃ C > 0, ∀ x ≥ 0, exp (-c * exp x) ≤ C * exp (-η * x)`. -/
private theorem exp_neg_exp_le_exp_neg_mul {c η : ℝ} (hc : 0 < c) (_hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → Real.exp (-c * Real.exp x) ≤ C * Real.exp (-η * x) := by
  let k : ℕ := Nat.ceil η
  have hη_le : η ≤ (k : ℝ) := Nat.le_ceil η
  refine ⟨(k.factorial : ℝ) / c ^ k, div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos hc k),
    fun x hx => ?_⟩
  let y : ℝ := Real.exp x
  have hy1 : 1 ≤ y := Real.one_le_exp hx
  have hy_pos : 0 < y := Real.exp_pos x
  have h1 : Real.exp (η * x) ≤ y ^ k := by
    have heq : Real.exp (η * x) = y ^ η := by
      dsimp [y]; rw [← Real.exp_mul, mul_comm]
    rw [heq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy1 hη_le
  have h2 : (c * y) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * y) :=
    Real.pow_div_factorial_le_exp (c * y) (by positivity) k
  have h3 : y ^ k * Real.exp (-c * y) ≤ (k.factorial : ℝ) / c ^ k := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc k)]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_pow] at h2
    linarith only [h2]
  have h4 : Real.exp (η * x) * Real.exp (-c * y) ≤ (k.factorial : ℝ) / c ^ k :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3
  have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-η * x)).le
  rw [mul_right_comm, ← Real.exp_add, show η * x + -η * x = 0 by ring, Real.exp_zero, one_mul] at h5
  exact h5

/-! ## Section 2: Local Uniform Boundedness, Ultrafilter Subsequential Limits, and Uniqueness -/

/-- Local uniform boundedness and holomorphy of `zoomDefectSeq s d` at every point `v : ℂ`
along `atTop` (without passing to a subsequence!). -/
private theorem zoomDefectSeq_locally_bounded (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∀ v : ℂ, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      DifferentiableOn ℂ (zoomDefectSeq s d n) (ball v r) ∧
      ∀ z ∈ ball v r, ‖zoomDefectSeq s d n z‖ ≤ C := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hsinδ : 0 < Real.sin s.δ := Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hsep_pos : 0 < tipSep s.δ := tipSep_pos hδ hπ
  have hα2 : tipLambda.re < 1 := tipLambda_re.2
  have hβ_gt : 3 / 2 - tipLambda.re < beta upperFixedPoint - 1 - tipLambda.re := by
    linarith only [beta_upperFixedPoint_gt]
  have hD_re := tipDifferencePeriod_bounds.1
  have hD_im := tipDifferencePeriod_im_tight
  obtain ⟨T_core, C_core, hT_core, hC_core, hcore_bd⟩ := core_defect_bound s d
  obtain ⟨T_sub, C_sub, hT_sub, hC_sub, hsub_bd⟩ := juliaLimitField_sub_koenigs_bound s d
  obtain ⟨C_res, hC_res, hres_bd⟩ := residual_sharp_decay_bound s
  obtain ⟨t_ext, C_ext, ht_ext, hC_ext, hgt1_ex, hext_bd⟩ := exterior_defect_bound s d
  obtain ⟨T_tip, _, _, _, _, _, _, _, _, _, _, _, _, _, hstrip₀, _, _⟩ := s.tip_asymptotics d
  obtain ⟨hG_ana, _, _, hG_res⟩ := koenigsField_spec d
  obtain ⟨r_L, hr_L, hr_L_sub⟩ := Metric.mem_nhds_iff.mp (hG_ana.eventually_analyticAt.and hG_res)
  let near (v : ℂ) : Filter (ℕ × ℂ) := atTop ×ˢ 𝓝 v
  let a (n : ℕ) : ℝ := -Real.log (n : ℝ)
  have ha_left : Tendsto a atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ha_exp (n : ℕ) (hn : 1 ≤ n) : Real.exp (a n) = (n : ℝ)⁻¹ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp [a]; rw [Real.exp_neg, Real.exp_log hn_pos]
  let q_z (n : ℕ) (v : ℂ) : ℂ := (a n : ℂ) + v
  let s_z (n : ℕ) (v : ℂ) : ℂ := Complex.exp (q_z n v)
  let W_z (n : ℕ) (v : ℂ) : ℂ := weldingMobius s.δ (s_z n v)
  let U_z (n : ℕ) (v : ℂ) : ℂ := d.raw (q_z n v)
  let f_z (n : ℕ) (z : ℂ) : ℂ :=
    zoomScale s n * (juliaEval n z - koenigsCoeff s * koenigsField (koenigsMap d) z)
  let P_z (n : ℕ) (v : ℂ) : ℂ := f_z n (U_z n v)
  let Q_z (n : ℕ) (v : ℂ) : ℂ := zoomDefectSeq s d n v
  have hQ_eq (n : ℕ) (v : ℂ) : Q_z n v = f_z n (d.flat (q_z n v)) := by
    dsimp [Q_z, zoomDefectSeq, f_z, q_z, a]; simp
  have hQ_per (n : ℕ) (v : ℂ) : Q_z n (v + tipPeriod) = Q_z n v := zoomDefectSeq_periodic s d n v
  have hs_norm (n : ℕ) (hn : 1 ≤ n) (v : ℂ) : ‖s_z n v‖ = (n : ℝ)⁻¹ * Real.exp v.re := by
    dsimp [s_z, q_z]; rw [Complex.norm_exp, add_re, Complex.ofReal_re, Real.exp_add, ha_exp n hn]
  have hnear_left (v : ℂ) : Tendsto (fun p : ℕ × ℂ => (q_z p.1 p.2).re) (near v) atBot := by
    have heq : (fun p : ℕ × ℂ => (q_z p.1 p.2).re) = fun p => a p.1 + p.2.re := by ext p; simp [q_z]
    rw [heq]; exact (ha_left.comp tendsto_fst).atBot_add (Complex.continuous_re.continuousAt.tendsto.comp tendsto_snd)
  have hnear_s (v : ℂ) : Tendsto (fun p : ℕ × ℂ => s_z p.1 p.2) (near v) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [s_z, Complex.norm_exp] using Real.tendsto_exp_atBot.comp (hnear_left v)
  have hnear_pow (v : ℂ) : Tendsto (fun p : ℕ × ℂ => Complex.exp (tipLambda * q_z p.1 p.2)) (near v) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have heq : (fun p : ℕ × ℂ => ‖Complex.exp (tipLambda * q_z p.1 p.2)‖) =
        fun p => Real.exp (tipLambda.re * (q_z p.1 p.2).re + -(tipLambda.im * p.2.im)) := by
      ext p; rw [Complex.norm_exp, mul_re]; simp [q_z, sub_eq_add_neg]
    rw [heq]
    exact Real.tendsto_exp_atBot.comp
      (((hnear_left v).const_mul_atBot tipLambda_re_pos).atBot_add
        (((Complex.continuous_im.continuousAt (x := v)).tendsto.comp tendsto_snd).const_mul tipLambda.im).neg)
  have hnear_arg (v : ℂ) : Tendsto (fun p : ℕ × ℂ => Complex.exp (tipLambda * q_z p.1 p.2) * d.g (s_z p.1 p.2)) (near v) (𝓝 0) := by
    simpa only [zero_mul] using (hnear_pow v).mul (d.unitHol.continuousAt.tendsto.comp (hnear_s v))
  have hnear_U (v : ℂ) : Tendsto (fun p : ℕ × ℂ => U_z p.1 p.2) (near v) (𝓝 upperFixedPoint) := by
    rw [← d.base]; exact d.hol.continuousAt.tendsto.comp (hnear_arg v)
  have hf_ana (n : ℕ) {z : ℂ} (hz : z ∈ ball upperFixedPoint r_L) : AnalyticAt ℂ (f_z n) z :=
    analyticAt_const.fun_mul ((juliaEval_analyticAt n z).sub (analyticAt_const.fun_mul (hr_L_sub hz).1))
  have hnear_Q_diff (v : ℂ) : ∀ᶠ p in near v, DifferentiableAt ℂ (Q_z p.1) p.2 := by
    have hpow_g : Tendsto (fun p : ℕ × ℂ => Complex.exp (tipLambda * q_z p.1 p.2) * d.g 0) (near v) (𝓝 0) := by
      simpa only [zero_mul] using (hnear_pow v).mul_const (d.g 0)
    have hflat_L : Tendsto (fun p : ℕ × ℂ => d.flat (q_z p.1 p.2)) (near v) (𝓝 upperFixedPoint) := by
      simpa only [d.base] using d.hol.continuousAt.tendsto.comp hpow_g
    filter_upwards [hpow_g.eventually d.hol.eventually_analyticAt,
      hflat_L.eventually (Metric.ball_mem_nhds upperFixedPoint hr_L)] with p hψ hUL
    have hq_d : DifferentiableAt ℂ (q_z p.1) p.2 := by dsimp [q_z]; fun_prop
    have hfl_d : DifferentiableAt ℂ (fun x => d.flat (q_z p.1 x)) p.2 :=
      hψ.differentiableAt.comp p.2 (f := fun x => Complex.exp (tipLambda * q_z p.1 x) * d.g 0)
        ((hq_d.const_mul tipLambda).cexp.mul_const _)
    have hfd := (hf_ana p.1 hUL).differentiableAt.comp p.2 hfl_d
    exact hfd.congr_of_eventuallyEq (Eventually.of_forall fun x => hQ_eq p.1 x)
  have hnear_chart (v : ℂ) :
      ∀ᶠ p in near v,
        1 ≤ p.1 ∧
        TipWindow s.δ (s_z p.1 p.2) ∧
        ‖s_z p.1 p.2‖ ≤ t_ext ∧
        ‖d.corr (s_z p.1 p.2)‖ < 0.01 ∧
        d.g (s_z p.1 p.2) ≠ 0 ∧
        (p.2.im ∈ Icc (-Real.pi) 0 → s.Y (W_z p.1 p.2) = U_z p.1 p.2) ∧
        (p.2.im ∈ Icc 0 Real.pi → s.X (W_z p.1 p.2) = U_z p.1 p.2) ∧
        U_z p.1 (p.2 - fullTurn) = Complex.exp (U_z p.1 p.2) ∧
        residual (koenigsField (koenigsMap d)) (U_z p.1 p.2) = 0 := by
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop 1),
      (hnear_s v).eventually (tipWindow_nhds hδ hπ),
      (hnear_s v).eventually (Metric.ball_mem_nhds (0 : ℂ) ht_ext),
      (hnear_s v).eventually (d.corr_hol.continuousAt.eventually
        (by rw [d.corr_zero]; exact Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 0.01))),
      (hnear_s v).eventually (d.unitHol.continuousAt.eventually_ne d.unit),
      (hnear_left v).eventually (eventually_lt_atBot d.A),
      (hnear_left v).eventually (eventually_le_atBot 0),
      (hnear_arg v).eventually d.koenigs,
      (hnear_U v).eventually (Metric.ball_mem_nhds upperFixedPoint hr_L)] with p hn1 htw hs_ex hcorr hg_ne hA hle0 hkoen hUL
    have hq_im : (q_z p.1 p.2).im = p.2.im := by simp [q_z]
    refine ⟨hn1, htw, (mem_ball_zero_iff.mp hs_ex).le, mem_ball_zero_iff.mp hcorr, hg_ne, ?_, ?_, ?_, (hr_L_sub hUL).2⟩
    · intro him
      have h1 := htw.y_chart s.charts (hq_im.symm ▸ him)
      exact h1.trans (d.chart (q_z p.1 p.2) ⟨hle0, ⟨hq_im.symm ▸ him.1, by rw [hq_im]; linarith only [him.2, Real.pi_pos]⟩⟩ hA)
    · intro him
      have h1 := htw.x_chart s.charts (hq_im.symm ▸ him)
      exact h1.trans (d.chart (q_z p.1 p.2) ⟨hle0, ⟨by rw [hq_im]; linarith only [him.1, Real.pi_pos], hq_im.symm ▸ him.2⟩⟩ hA)
    · dsimp only [U_z]; rw [show q_z p.1 (p.2 - fullTurn) = q_z p.1 p.2 - fullTurn by dsimp [q_z]; ring]
      exact d.raw_step hkoen
  -- Majorants on `[0.70, 2.40]`, `[0, π]`, and `(-π, 0)`
  have hQ_int_near (v₀ : ℂ) : ∀ᶠ p in near v₀, p.2.im ∈ Icc (0.70 : ℝ) 2.40 →
      ‖Q_z p.1 p.2‖ ≤ C_core + C_sub * Real.exp (defectExponent s * p.2.re) := by
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop 1),
      (hnear_left v₀).eventually (eventually_le_atBot (-max T_core T_sub))] with p hn1 hre him
    have hn_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hn1
    have hq_im : (q_z p.1 p.2).im = p.2.im := by simp [q_z]
    have hq_re : (q_z p.1 p.2).re = a p.1 + p.2.re := by simp [q_z]
    have hcore := (hcore_bd p.1 hn1 (q_z p.1 p.2) (hre.trans (neg_le_neg (le_max_left _ _))) (hq_im.symm ▸ him)).1
    have hsub := hsub_bd (q_z p.1 p.2) (hre.trans (neg_le_neg (le_max_right _ _)))
      (by linarith only [hq_im, him.1]) (by linarith only [hq_im, him.2])
    have hM_eq : Real.exp (defectExponent s * (q_z p.1 p.2).re) =
        Real.exp (defectExponent s * p.2.re) * (p.1 : ℝ) ^ (-defectExponent s) := by
      rw [hq_re, mul_add, Real.exp_add, mul_comm (Real.exp _),
        show defectExponent s * a p.1 = (-defectExponent s) * Real.log (p.1 : ℝ) by dsimp [a]; ring,
        mul_comm (-defectExponent s), ← Real.rpow_def_of_pos hn_pos]
    have hpow_c : (p.1 : ℝ) ^ defectExponent s * (p.1 : ℝ) ^ (-defectExponent s) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    have hrp1 : (1 + (p.1 : ℝ) * Real.exp (q_z p.1 p.2).re) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_nonpos (x := 1) (y := 1 + (p.1 : ℝ) * Real.exp (q_z p.1 p.2).re)
        (z := -(beta upperFixedPoint - 1 - tipLambda.re)) zero_lt_one
        (by linarith only [mul_pos hn_pos (Real.exp_pos (q_z p.1 p.2).re)]) (by linarith only [hβ_gt, hα2])
      rwa [Real.one_rpow] at h
    rw [hQ_eq, norm_mul, norm_zoomScale s hn1]
    have htri : ‖juliaEval p.1 (d.flat (q_z p.1 p.2)) - koenigsCoeff s * koenigsField (koenigsMap d) (d.flat (q_z p.1 p.2))‖ ≤
        ‖juliaEval p.1 (d.flat (q_z p.1 p.2)) - juliaLimitField s (d.flat (q_z p.1 p.2))‖ +
        ‖juliaLimitField s (d.flat (q_z p.1 p.2)) - koenigsCoeff s * koenigsField (koenigsMap d) (d.flat (q_z p.1 p.2))‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (juliaEval p.1 (d.flat (q_z p.1 p.2)) - juliaLimitField s (d.flat (q_z p.1 p.2)))
        (juliaLimitField s (d.flat (q_z p.1 p.2)) - koenigsCoeff s * koenigsField (koenigsMap d) (d.flat (q_z p.1 p.2)))
    have h1 : ‖juliaEval p.1 (d.flat (q_z p.1 p.2)) - juliaLimitField s (d.flat (q_z p.1 p.2))‖ ≤
        C_core * (p.1 : ℝ) ^ (-defectExponent s) :=
      hcore.trans (mul_le_of_le_one_right (by positivity) hrp1)
    rw [hM_eq] at hsub
    have h2 := mul_le_mul_of_nonneg_left (htri.trans (add_le_add h1 hsub)) (Real.rpow_nonneg hn_pos.le (defectExponent s))
    calc
      (p.1 : ℝ) ^ defectExponent s * _ ≤ (p.1 : ℝ) ^ defectExponent s *
          (C_core * (p.1 : ℝ) ^ (-defectExponent s) +
            C_sub * (Real.exp (defectExponent s * p.2.re) * (p.1 : ℝ) ^ (-defectExponent s))) := h2
      _ = (C_core + C_sub * Real.exp (defectExponent s * p.2.re)) *
            ((p.1 : ℝ) ^ defectExponent s * (p.1 : ℝ) ^ (-defectExponent s)) := by ring
      _ = C_core + C_sub * Real.exp (defectExponent s * p.2.re) := by rw [hpow_c, mul_one]
  have hQ_exp_near (v₀ : ℂ) : ∀ᶠ p in near v₀, p.2.im ∈ Icc (0.70 : ℝ) 2.40 →
      ‖Q_z p.1 (p.2 - fullTurn)‖ ≤
        C_core + Real.exp (‖upperFixedPoint‖ + 1) * C_sub * Real.exp (defectExponent s * p.2.re) := by
    have hpow_g : Tendsto (fun p : ℕ × ℂ => Complex.exp (tipLambda * q_z p.1 p.2) * d.g 0) (near v₀) (𝓝 0) := by
      simpa only [zero_mul] using (hnear_pow v₀).mul_const (d.g 0)
    have hflat_L : Tendsto (fun p : ℕ × ℂ => d.flat (q_z p.1 p.2)) (near v₀) (𝓝 upperFixedPoint) := by
      simpa only [d.base] using d.hol.continuousAt.tendsto.comp hpow_g
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop 1),
      (hnear_left v₀).eventually (eventually_le_atBot (-max (max T_core T_sub) (T_tip + 1))),
      hpow_g.eventually d.koenigs,
      hflat_L.eventually (Metric.ball_mem_nhds upperFixedPoint (lt_min hr_L zero_lt_one))] with p hn1 hre hkoen hflL him
    have hn_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hn1
    have hq_im : (q_z p.1 p.2).im = p.2.im := by simp [q_z]
    have hq_re : (q_z p.1 p.2).re = a p.1 + p.2.re := by simp [q_z]
    have hfl_step : d.flat (q_z p.1 (p.2 - fullTurn)) = Complex.exp (d.flat (q_z p.1 p.2)) := by
      dsimp only [TipForm.flat, q_z]
      rw [show (a p.1 : ℂ) + (p.2 - fullTurn) = ((a p.1 : ℂ) + p.2) - fullTurn by ring,
        mul_sub, Complex.exp_sub, tipLambda_turn, Complex.exp_sub, exp_fullTurn, upperFixedPoint_spec.fixed]
      have hrew : Complex.exp (tipLambda * ((a p.1 : ℂ) + p.2)) / (1 / upperFixedPoint) * d.g 0 =
          upperFixedPoint * (Complex.exp (tipLambda * ((a p.1 : ℂ) + p.2)) * d.g 0) := by
        rw [div_div_eq_mul_div, div_one]; ring
      rw [hrew]; exact hkoen.symm
    have hcore := (hcore_bd p.1 hn1 (q_z p.1 p.2)
      (hre.trans (neg_le_neg ((le_max_left _ _).trans (le_max_left _ _)))) (hq_im.symm ▸ him)).2
    have hsub := hsub_bd (q_z p.1 p.2)
      (hre.trans (neg_le_neg ((le_max_right _ _).trans (le_max_left _ _))))
      (by linarith only [hq_im, him.1]) (by linarith only [hq_im, him.2])
    have hst := hstrip₀ (q_z p.1 p.2)
      (by have := le_max_right (max T_core T_sub) (T_tip + 1); linarith only [hre, this])
      (by linarith only [hq_im, him.1]) (by linarith only [hq_im, him.2])
    have hP_res : residual (juliaLimitField s) (d.flat (q_z p.1 p.2)) = 0 :=
      (juliaLimitField_spec s).2.2.1 _ ⟨s.flatW d (q_z p.1 p.2), mem_ball_zero_iff.mpr hst.1.2, hst.2.2.1⟩
    have hG_res_q : residual (koenigsField (koenigsMap d)) (d.flat (q_z p.1 p.2)) = 0 :=
      (hr_L_sub (mem_ball.mpr ((mem_ball.mp hflL).trans_le (min_le_left _ _)))).2
    have hsub_exp : juliaLimitField s (Complex.exp (d.flat (q_z p.1 p.2))) -
        koenigsCoeff s * koenigsField (koenigsMap d) (Complex.exp (d.flat (q_z p.1 p.2))) =
        Complex.exp (d.flat (q_z p.1 p.2)) *
          (juliaLimitField s (d.flat (q_z p.1 p.2)) - koenigsCoeff s * koenigsField (koenigsMap d) (d.flat (q_z p.1 p.2))) := by
      have hP1 : juliaLimitField s (Complex.exp (d.flat (q_z p.1 p.2))) =
          Complex.exp (d.flat (q_z p.1 p.2)) * juliaLimitField s (d.flat (q_z p.1 p.2)) := by
        have h1 : Complex.exp (-d.flat (q_z p.1 p.2)) * juliaLimitField s (Complex.exp (d.flat (q_z p.1 p.2))) =
            juliaLimitField s (d.flat (q_z p.1 p.2)) := sub_eq_zero.mp hP_res
        rw [← h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      have hG1 : koenigsField (koenigsMap d) (Complex.exp (d.flat (q_z p.1 p.2))) =
          Complex.exp (d.flat (q_z p.1 p.2)) * koenigsField (koenigsMap d) (d.flat (q_z p.1 p.2)) := by
        have h1 : Complex.exp (-d.flat (q_z p.1 p.2)) * koenigsField (koenigsMap d) (Complex.exp (d.flat (q_z p.1 p.2))) =
            koenigsField (koenigsMap d) (d.flat (q_z p.1 p.2)) := sub_eq_zero.mp hG_res_q
        rw [← h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      rw [hP1, hG1]; ring
    have hexp_fl : ‖Complex.exp (d.flat (q_z p.1 p.2))‖ ≤ Real.exp (‖upperFixedPoint‖ + 1) := by
      rw [Complex.norm_exp]
      have h1 : ‖d.flat (q_z p.1 p.2) - upperFixedPoint‖ < 1 :=
        (mem_ball_iff_norm.mp hflL).trans_le (min_le_right _ _)
      have h2 := norm_sub_norm_le (d.flat (q_z p.1 p.2)) upperFixedPoint
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by linarith only [h1, h2]))
    have hM_eq : Real.exp (defectExponent s * (q_z p.1 p.2).re) =
        Real.exp (defectExponent s * p.2.re) * (p.1 : ℝ) ^ (-defectExponent s) := by
      rw [hq_re, mul_add, Real.exp_add, mul_comm (Real.exp _),
        show defectExponent s * a p.1 = (-defectExponent s) * Real.log (p.1 : ℝ) by dsimp [a]; ring,
        mul_comm (-defectExponent s), ← Real.rpow_def_of_pos hn_pos]
    have hpow_c : (p.1 : ℝ) ^ defectExponent s * (p.1 : ℝ) ^ (-defectExponent s) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    have hrp1 : (1 + (p.1 : ℝ) * Real.exp (q_z p.1 p.2).re) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_nonpos (x := 1) (y := 1 + (p.1 : ℝ) * Real.exp (q_z p.1 p.2).re)
        (z := -(beta upperFixedPoint - 1 - tipLambda.re)) zero_lt_one
        (by linarith only [mul_pos hn_pos (Real.exp_pos (q_z p.1 p.2).re)]) (by linarith only [hβ_gt, hα2])
      rwa [Real.one_rpow] at h
    rw [hQ_eq, hfl_step, norm_mul, norm_zoomScale s hn1]
    have htri : ‖juliaEval p.1 (Complex.exp (d.flat (q_z p.1 p.2))) -
          koenigsCoeff s * koenigsField (koenigsMap d) (Complex.exp (d.flat (q_z p.1 p.2)))‖ ≤
        ‖juliaEval p.1 (Complex.exp (d.flat (q_z p.1 p.2))) - juliaLimitField s (Complex.exp (d.flat (q_z p.1 p.2)))‖ +
        ‖juliaLimitField s (Complex.exp (d.flat (q_z p.1 p.2))) -
          koenigsCoeff s * koenigsField (koenigsMap d) (Complex.exp (d.flat (q_z p.1 p.2)))‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (juliaEval p.1 (Complex.exp (d.flat (q_z p.1 p.2))) - juliaLimitField s (Complex.exp (d.flat (q_z p.1 p.2))))
        (juliaLimitField s (Complex.exp (d.flat (q_z p.1 p.2))) -
          koenigsCoeff s * koenigsField (koenigsMap d) (Complex.exp (d.flat (q_z p.1 p.2))))
    have h1 : ‖juliaEval p.1 (Complex.exp (d.flat (q_z p.1 p.2))) - juliaLimitField s (Complex.exp (d.flat (q_z p.1 p.2)))‖ ≤
        C_core * (p.1 : ℝ) ^ (-defectExponent s) :=
      hcore.trans (mul_le_of_le_one_right (by positivity) hrp1)
    rw [hM_eq] at hsub
    have h2 : ‖juliaLimitField s (Complex.exp (d.flat (q_z p.1 p.2))) -
          koenigsCoeff s * koenigsField (koenigsMap d) (Complex.exp (d.flat (q_z p.1 p.2)))‖ ≤
        Real.exp (‖upperFixedPoint‖ + 1) * C_sub *
          (Real.exp (defectExponent s * p.2.re) * (p.1 : ℝ) ^ (-defectExponent s)) := by
      rw [hsub_exp, norm_mul]
      exact (mul_le_mul hexp_fl hsub (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
    have h3 := mul_le_mul_of_nonneg_left (htri.trans (add_le_add h1 h2)) (Real.rpow_nonneg hn_pos.le (defectExponent s))
    calc
      (p.1 : ℝ) ^ defectExponent s * _ ≤ (p.1 : ℝ) ^ defectExponent s *
          (C_core * (p.1 : ℝ) ^ (-defectExponent s) +
            Real.exp (‖upperFixedPoint‖ + 1) * C_sub *
              (Real.exp (defectExponent s * p.2.re) * (p.1 : ℝ) ^ (-defectExponent s))) := h3
      _ = (C_core + Real.exp (‖upperFixedPoint‖ + 1) * C_sub * Real.exp (defectExponent s * p.2.re)) *
            ((p.1 : ℝ) ^ defectExponent s * (p.1 : ℝ) ^ (-defectExponent s)) := by ring
      _ = _ := by rw [hpow_c, mul_one]
  -- Continuous majorant on `[0, π]`
  let E_L : ℝ := Real.exp (‖upperFixedPoint‖ + 1)
  have hE_L_ge1 : 1 ≤ E_L := Real.one_le_exp (by positivity)
  let M_core (x : ℝ) : ℝ :=
    C_core + E_L * C_sub * Real.exp (defectExponent s * (x + 0.6))
  let M_band (x : ℝ) : ℝ := E_L * (M_core x + C_res) + M_core x + C_res
  have hM_band_pos (x : ℝ) : 0 < M_band x := by dsimp [M_band, M_core, E_L]; positivity
  have hP_band_near (v₀ : ℂ) : ∀ᶠ p in near v₀, p.2.im ∈ Icc (0 : ℝ) Real.pi →
      ‖P_z p.1 p.2‖ ≤ M_band p.2.re ∧ ‖P_z p.1 (p.2 - fullTurn)‖ ≤ M_band p.2.re := by
    have hcorr_tend : Tendsto (fun p : ℕ × ℂ => d.corr (s_z p.1 p.2)) (near v₀) (𝓝 0) := by
      simpa only [d.corr_zero] using d.corr_hol.continuousAt.tendsto.comp (hnear_s v₀)
    have hmap0 : Tendsto (fun p : ℕ × ℂ => (p.1, p.2 + d.corr (s_z p.1 p.2))) (near v₀) (near v₀) := by
      simpa only [add_zero] using tendsto_fst.prodMk (tendsto_snd.add hcorr_tend)
    have hmap_add : Tendsto (fun p : ℕ × ℂ => (p.1, p.2 + tipDifferencePeriod + d.corr (s_z p.1 p.2)))
        (near v₀) (near (v₀ + tipDifferencePeriod)) := by
      simpa only [add_zero] using tendsto_fst.prodMk ((tendsto_snd.add tendsto_const_nhds).add hcorr_tend)
    have hmap_sub : Tendsto (fun p : ℕ × ℂ => (p.1, p.2 - tipDifferencePeriod + d.corr (s_z p.1 p.2)))
        (near v₀) (near (v₀ - tipDifferencePeriod)) := by
      simpa only [add_zero] using tendsto_fst.prodMk ((tendsto_snd.sub tendsto_const_nhds).add hcorr_tend)
    filter_upwards [hnear_chart v₀,
      (hnear_U v₀).eventually (Metric.ball_mem_nhds upperFixedPoint zero_lt_one),
      hmap0.eventually (hQ_int_near v₀), hmap0.eventually (hQ_exp_near v₀),
      hmap_add.eventually (hQ_int_near (v₀ + tipDifferencePeriod)),
      hmap_sub.eventually (hQ_exp_near (v₀ - tipDifferencePeriod))] with p hc hUL hQ0_i hQ0_e hQadd_i hQsub_e him
    have hn1 := hc.1
    have hn_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hn1
    have htw := hc.2.1
    have hcorr_bd : ‖d.corr (s_z p.1 p.2)‖ < 0.01 := hc.2.2.2.1
    have hcre := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hcorr_bd)
    have hcim := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hcorr_bd)
    have hg_ne : d.g (s_z p.1 p.2) ≠ 0 := hc.2.2.2.2.1
    have hP_eq_Q : P_z p.1 p.2 = Q_z p.1 (p.2 + d.corr (s_z p.1 p.2)) := by
      rw [hQ_eq]; dsimp only [P_z, U_z]; rw [d.raw_flat hg_ne]; simp [s_z, q_z, add_assoc]
    have hP_sub_eq_Q : P_z p.1 (p.2 - fullTurn) = Q_z p.1 (p.2 + d.corr (s_z p.1 p.2) - fullTurn) := by
      have hs_sub : s_z p.1 (p.2 - fullTurn) = s_z p.1 p.2 := by
        dsimp [s_z, q_z]
        rw [show (a p.1 : ℂ) + (p.2 - fullTurn) = ((a p.1 : ℂ) + p.2) - fullTurn by ring,
          Complex.exp_sub, exp_fullTurn, div_one]
      have hg_sub : d.g (Complex.exp (q_z p.1 (p.2 - fullTurn))) ≠ 0 := by
        change d.g (s_z p.1 (p.2 - fullTurn)) ≠ 0; rwa [hs_sub]
      rw [hQ_eq]; dsimp only [P_z, U_z]
      rw [d.raw_flat hg_sub]
      change f_z p.1 (d.flat (q_z p.1 (p.2 - fullTurn) + d.corr (s_z p.1 (p.2 - fullTurn)))) = _
      rw [hs_sub]; congr 2; dsimp [q_z]; ring
    have hexp_U_bd : ‖Complex.exp (U_z p.1 p.2)‖ ≤ E_L ∧ ‖Complex.exp (-U_z p.1 p.2)‖ ≤ E_L := by
      have h1 : ‖U_z p.1 p.2 - upperFixedPoint‖ < 1 := mem_ball_iff_norm.mp hUL
      have h2 := norm_sub_norm_le (U_z p.1 p.2) upperFixedPoint
      have h3 : ‖U_z p.1 p.2‖ ≤ ‖upperFixedPoint‖ + 1 := by linarith only [h1, h2]
      have h4 := abs_le.mp ((Complex.abs_re_le_norm (U_z p.1 p.2)).trans h3)
      exact ⟨by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr h4.2,
        by rw [Complex.norm_exp, neg_re]; exact Real.exp_le_exp.mpr (by linarith only [h4.1])⟩
    have hq_im : (q_z p.1 p.2).im = p.2.im := by simp [q_z]
    have hW_in : ‖W_z p.1 p.2‖ ≤ 1 := htw.inside (hq_im.symm ▸ him)
    have hX_eq : s.X (W_z p.1 p.2) = U_z p.1 p.2 := hc.2.2.2.2.2.2.1 him
    have hstep : U_z p.1 (p.2 - fullTurn) = Complex.exp (U_z p.1 p.2) := hc.2.2.2.2.2.2.2.1
    have hGres : residual (koenigsField (koenigsMap d)) (U_z p.1 p.2) = 0 := hc.2.2.2.2.2.2.2.2
    have hres_bd_pt : ‖P_z p.1 p.2 - Complex.exp (-U_z p.1 p.2) * P_z p.1 (p.2 - fullTurn)‖ ≤ C_res := by
      have hres_id : P_z p.1 p.2 - Complex.exp (-U_z p.1 p.2) * P_z p.1 (p.2 - fullTurn) =
          -(zoomScale s p.1 * residual (juliaEval p.1) (s.X (W_z p.1 p.2))) := by
        dsimp only [P_z, f_z]; rw [hstep, ← hX_eq]
        rw [residual] at hGres ⊢
        have hG1 : Complex.exp (-s.X (W_z p.1 p.2)) * koenigsField (koenigsMap d) (Complex.exp (s.X (W_z p.1 p.2))) =
            koenigsField (koenigsMap d) (s.X (W_z p.1 p.2)) := by rw [hX_eq]; exact sub_eq_zero.mp hGres
        linear_combination (zoomScale s p.1 * koenigsCoeff s) * hG1
      have h1 := hres_bd p.1 hn1 (W_z p.1 p.2) (mem_closedBall_zero_iff.mpr hW_in)
      have hrp1 : (1 + (p.1 : ℝ) * min ‖W_z p.1 p.2 - s.u‖ ‖W_z p.1 p.2 - conj s.u‖) ^ (-(3 / 2 - tipLambda.re)) ≤ 1 := by
        have hmn : 0 ≤ (p.1 : ℝ) * min ‖W_z p.1 p.2 - s.u‖ ‖W_z p.1 p.2 - conj s.u‖ :=
          mul_nonneg hn_pos.le (le_min (norm_nonneg (W_z p.1 p.2 - s.u)) (norm_nonneg (W_z p.1 p.2 - conj s.u)))
        have h := Real.rpow_le_rpow_of_nonpos (x := 1)
          (y := 1 + (p.1 : ℝ) * min ‖W_z p.1 p.2 - s.u‖ ‖W_z p.1 p.2 - conj s.u‖)
          (z := -(3 / 2 - tipLambda.re)) zero_lt_one (by linarith only [hmn]) (by linarith only [hα2])
        rwa [Real.one_rpow] at h
      have h2 : ‖edgeResidual s.X p.1 1 (W_z p.1 p.2)‖ ≤ C_res * (p.1 : ℝ) ^ (-defectExponent s) :=
        h1.trans (mul_le_of_le_one_right (by positivity) hrp1)
      have her : edgeResidual s.X p.1 1 (W_z p.1 p.2) = residual (juliaEval p.1) (s.X (W_z p.1 p.2)) / W_z p.1 p.2 ^ p.1 := by
        have hres1 : residual (fun z => juliaEval p.1 z / ((1 : ℝ) : ℂ)) (s.X (W_z p.1 p.2)) =
            residual (juliaEval p.1) (s.X (W_z p.1 p.2)) := by simp [residual]
        rw [edgeResidual_eq htw.ne, hres1]
      rw [her, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr htw.ne) p.1)] at h2
      have h3 : ‖residual (juliaEval p.1) (s.X (W_z p.1 p.2))‖ ≤ C_res * (p.1 : ℝ) ^ (-defectExponent s) :=
        h2.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hW_in))
      rw [hres_id, norm_neg, norm_mul, norm_zoomScale s hn1]
      have hpow_c : (p.1 : ℝ) ^ defectExponent s * (p.1 : ℝ) ^ (-defectExponent s) = 1 := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      calc
        (p.1 : ℝ) ^ defectExponent s * ‖residual (juliaEval p.1) (s.X (W_z p.1 p.2))‖
          ≤ (p.1 : ℝ) ^ defectExponent s * (C_res * (p.1 : ℝ) ^ (-defectExponent s)) :=
            mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hn_pos.le _)
        _ = C_res * ((p.1 : ℝ) ^ defectExponent s * (p.1 : ℝ) ^ (-defectExponent s)) := by ring
        _ = C_res := by rw [hpow_c, mul_one]
    have hM_pos : 0 < defectExponent s := by linarith only [defectExponent_gt s]
    have hMc_le_Mb : M_core p.2.re ≤ M_band p.2.re := by
      have : 0 ≤ E_L * (M_core p.2.re + C_res) := by dsimp [M_core, E_L]; positivity
      dsimp [M_band]; linarith only [this, hC_res]
    have hE_Mc_le_Mb : E_L * M_core p.2.re + C_res ≤ M_band p.2.re := by
      have h1 : 0 ≤ M_core p.2.re := by dsimp [M_core, E_L]; positivity
      dsimp [M_band]; nlinarith only [h1, hC_res, hE_L_ge1]
    have hE_sum_le_Mb : E_L * (M_core p.2.re + C_res) ≤ M_band p.2.re := by
      have h1 : 0 ≤ M_core p.2.re := by dsimp [M_core, E_L]; positivity
      dsimp [M_band]; linarith only [h1, hC_res]
    rcases le_or_gt p.2.im 0.71 with hlo | hmid_gt
    · have him1 : (p.2 + tipDifferencePeriod + d.corr (s_z p.1 p.2)).im ∈ Icc (0.70 : ℝ) 2.40 :=
        ⟨by simp only [add_im]; linarith only [him.1, hD_im.1, hcim.1],
         by simp only [add_im]; linarith only [hlo, hD_im.2, hcim.2]⟩
      have hQ_sub : P_z p.1 (p.2 - fullTurn) = Q_z p.1 (p.2 + tipDifferencePeriod + d.corr (s_z p.1 p.2)) := by
        rw [hP_sub_eq_Q, ← hQ_per p.1]; congr 1; dsimp [tipDifferencePeriod]; ring
      have hbd_sub : ‖P_z p.1 (p.2 - fullTurn)‖ ≤ M_core p.2.re := by
        rw [hQ_sub]
        have h1 := hQadd_i him1
        have hre_le : Real.exp (defectExponent s * (p.2 + tipDifferencePeriod + d.corr (s_z p.1 p.2)).re) ≤
            Real.exp (defectExponent s * (p.2.re + 0.6)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by simp only [add_re]; linarith only [hD_re.2, hcre.2]) hM_pos.le)
        dsimp only [M_core]
        have h2 := mul_le_mul_of_nonneg_left hre_le hC_sub.le
        have h3 : C_sub * Real.exp (defectExponent s * (p.2.re + 0.6)) ≤
            E_L * C_sub * Real.exp (defectExponent s * (p.2.re + 0.6)) := by
          have hp : 0 ≤ C_sub * Real.exp (defectExponent s * (p.2.re + 0.6)) := by positivity
          have hm := le_mul_of_one_le_left hp hE_L_ge1
          linarith only [hm]
        linarith only [h1, h2, h3]
      have hbd_main : ‖P_z p.1 p.2‖ ≤ M_band p.2.re := by
        have hrew : P_z p.1 p.2 = Complex.exp (-U_z p.1 p.2) * P_z p.1 (p.2 - fullTurn) +
            (P_z p.1 p.2 - Complex.exp (-U_z p.1 p.2) * P_z p.1 (p.2 - fullTurn)) := by ring
        rw [hrew]
        have htri := norm_add_le (Complex.exp (-U_z p.1 p.2) * P_z p.1 (p.2 - fullTurn))
          (P_z p.1 p.2 - Complex.exp (-U_z p.1 p.2) * P_z p.1 (p.2 - fullTurn))
        rw [norm_mul] at htri
        have hm := mul_le_mul hexp_U_bd.2 hbd_sub (norm_nonneg _) (by positivity)
        linarith only [htri, hm, hres_bd_pt, hE_Mc_le_Mb]
      exact ⟨hbd_main, hbd_sub.trans hMc_le_Mb⟩
    · rcases le_or_gt p.2.im 2.39 with hmid_le | hhi
      · have him2 : (p.2 + d.corr (s_z p.1 p.2)).im ∈ Icc (0.70 : ℝ) 2.40 :=
          ⟨by simp only [add_im]; linarith only [hmid_gt, hcim.1],
           by simp only [add_im]; linarith only [hmid_le, hcim.2]⟩
        have hre_le : Real.exp (defectExponent s * (p.2 + d.corr (s_z p.1 p.2)).re) ≤
            Real.exp (defectExponent s * (p.2.re + 0.6)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by simp only [add_re]; linarith only [hcre.2]) hM_pos.le)
        have hbd1 : ‖P_z p.1 p.2‖ ≤ M_core p.2.re := by
          rw [hP_eq_Q]
          have h1 := hQ0_i him2
          have h2 := mul_le_mul_of_nonneg_left hre_le hC_sub.le
          have h3 : C_sub * Real.exp (defectExponent s * (p.2.re + 0.6)) ≤
              E_L * C_sub * Real.exp (defectExponent s * (p.2.re + 0.6)) := by
            have hp : 0 ≤ C_sub * Real.exp (defectExponent s * (p.2.re + 0.6)) := by positivity
            have hm := le_mul_of_one_le_left hp hE_L_ge1
            linarith only [hm]
          dsimp only [M_core]; linarith only [h1, h2, h3]
        have hbd2 : ‖P_z p.1 (p.2 - fullTurn)‖ ≤ M_core p.2.re := by
          rw [hP_sub_eq_Q]
          have h1 := hQ0_e him2
          have h2 := mul_le_mul_of_nonneg_left hre_le (by dsimp [E_L]; positivity : 0 ≤ E_L * C_sub)
          dsimp only [M_core, E_L] at h2 ⊢; linarith only [h1, h2]
        exact ⟨hbd1.trans hMc_le_Mb, hbd2.trans hMc_le_Mb⟩
      · have him3 : (p.2 - tipDifferencePeriod + d.corr (s_z p.1 p.2)).im ∈ Icc (0.70 : ℝ) 2.40 :=
          ⟨by simp only [add_im, sub_im]; linarith only [hhi, hD_im.2, hcim.1],
           by simp only [add_im, sub_im]; linarith only [him.2, hD_im.1, hcim.2, Real.pi_lt_d2]⟩
        have hQ_main : P_z p.1 p.2 = Q_z p.1 (p.2 - tipDifferencePeriod + d.corr (s_z p.1 p.2) - fullTurn) := by
          rw [hP_eq_Q, ← hQ_per p.1 (p.2 - tipDifferencePeriod + d.corr (s_z p.1 p.2) - fullTurn)]
          congr 1; dsimp [tipDifferencePeriod]; ring
        have hbd_main : ‖P_z p.1 p.2‖ ≤ M_core p.2.re := by
          rw [hQ_main]
          have h1 := hQsub_e him3
          have hre_le : Real.exp (defectExponent s * (p.2 - tipDifferencePeriod + d.corr (s_z p.1 p.2)).re) ≤
              Real.exp (defectExponent s * (p.2.re + 0.6)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by simp only [add_re, sub_re]; linarith only [hD_re.1, hcre.2]) hM_pos.le)
          have h2 := mul_le_mul_of_nonneg_left hre_le (by dsimp [E_L]; positivity : 0 ≤ E_L * C_sub)
          dsimp only [M_core, E_L] at h2 ⊢; linarith only [h1, h2]
        have hbd_sub : ‖P_z p.1 (p.2 - fullTurn)‖ ≤ M_band p.2.re := by
          have hrew : P_z p.1 (p.2 - fullTurn) = Complex.exp (U_z p.1 p.2) *
              (P_z p.1 p.2 - (P_z p.1 p.2 - Complex.exp (-U_z p.1 p.2) * P_z p.1 (p.2 - fullTurn))) := by
            rw [sub_sub_cancel, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
          rw [hrew, norm_mul]
          have htri := norm_sub_le (P_z p.1 p.2) (P_z p.1 p.2 - Complex.exp (-U_z p.1 p.2) * P_z p.1 (p.2 - fullTurn))
          have hm := mul_le_mul hexp_U_bd.1 (htri.trans (add_le_add hbd_main hres_bd_pt)) (norm_nonneg _) (by positivity)
          linarith only [hm, hE_sum_le_Mb]
        exact ⟨hbd_main.trans hMc_le_Mb, hbd_sub⟩
  -- Continuous majorant on `(-π, 0)`
  let M_ext (x : ℝ) : ℝ :=
    C_ext * (1 + Real.exp (defectExponent s * x)) * Real.exp (9 / (2 * Real.sin s.δ) * Real.exp x)
  have hExt_near (v₀ : ℂ) : ∀ᶠ p in near v₀, p.2.im ∈ Ioo (-Real.pi) 0 →
      ‖P_z p.1 p.2‖ ≤ M_ext p.2.re := by
    filter_upwards [hnear_chart v₀] with p hc him
    have hn1 := hc.1
    have hn_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hn1
    have htw := hc.2.1
    have hs_pos : 0 < ‖s_z p.1 p.2‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have hs_im : (s_z p.1 p.2).im < 0 := by
      dsimp [s_z]; rw [Complex.exp_im]
      have hqi : (q_z p.1 p.2).im = p.2.im := by simp [q_z]
      rw [hqi]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt him.2 him.1)
    have hY_eq : s.Y (W_z p.1 p.2) = U_z p.1 p.2 := hc.2.2.2.2.2.1 ⟨him.1.le, him.2.le⟩
    have hm_ex := (hext_bd p.1 hn1 (s_z p.1 p.2) hs_pos hc.2.2.1 hs_im).2
    have hgt1 : 1 < ‖W_z p.1 p.2‖ := hgt1_ex (s_z p.1 p.2) hs_pos hc.2.2.1 hs_im
    have hpow_ge1 : 1 ≤ ‖W_z p.1 p.2‖ ^ p.1 := one_le_pow₀ hgt1.le
    rw [hY_eq] at hm_ex
    have hpow_M : ‖s_z p.1 p.2‖ ^ defectExponent s =
        (p.1 : ℝ) ^ (-defectExponent s) * Real.exp (defectExponent s * p.2.re) := by
      rw [hs_norm p.1 hn1, Real.mul_rpow (inv_nonneg.mpr hn_pos.le) (Real.exp_pos _).le,
        Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le, ← Real.exp_mul, mul_comm p.2.re]
    have hpow_c : (p.1 : ℝ) ^ defectExponent s * (p.1 : ℝ) ^ (-defectExponent s) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    have hquot : ‖P_z p.1 p.2 / W_z p.1 p.2 ^ p.1‖ ≤ C_ext * (1 + Real.exp (defectExponent s * p.2.re)) := by
      have hrew : P_z p.1 p.2 / W_z p.1 p.2 ^ p.1 = zoomScale s p.1 *
          ((juliaEval p.1 (U_z p.1 p.2) - koenigsCoeff s * koenigsField (koenigsMap d) (U_z p.1 p.2)) / W_z p.1 p.2 ^ p.1) := by
        dsimp [P_z, f_z]; ring
      rw [hrew, norm_mul, norm_zoomScale s hn1]
      have hdiv_le : ‖s_z p.1 p.2‖ ^ defectExponent s / ‖W_z p.1 p.2‖ ^ p.1 ≤
          (p.1 : ℝ) ^ (-defectExponent s) * Real.exp (defectExponent s * p.2.re) := by
        rw [hpow_M]; exact div_le_self (by positivity) hpow_ge1
      have h1 := hm_ex.trans (mul_le_mul_of_nonneg_left (add_le_add_left hdiv_le _) hC_ext.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hn_pos.le (defectExponent s))
      calc
        (p.1 : ℝ) ^ defectExponent s * _ ≤ (p.1 : ℝ) ^ defectExponent s *
            (C_ext * ((p.1 : ℝ) ^ (-defectExponent s) + (p.1 : ℝ) ^ (-defectExponent s) * Real.exp (defectExponent s * p.2.re))) := h2
        _ = C_ext * (1 + Real.exp (defectExponent s * p.2.re)) *
              ((p.1 : ℝ) ^ defectExponent s * (p.1 : ℝ) ^ (-defectExponent s)) := by ring
        _ = C_ext * (1 + Real.exp (defectExponent s * p.2.re)) := by rw [hpow_c, mul_one]
    have hpow_hi : ‖W_z p.1 p.2 ^ p.1‖ ≤ Real.exp (9 / (2 * Real.sin s.δ) * Real.exp p.2.re) := by
      rw [norm_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) htw.large_factor p.1).trans ?_
      rw [← Real.exp_nat_mul, hs_norm p.1 hn1,
        show (p.1 : ℝ) * (9 / (2 * Real.sin s.δ) * ((p.1 : ℝ)⁻¹ * Real.exp p.2.re)) =
          9 / (2 * Real.sin s.δ) * Real.exp p.2.re by field_simp [hn_pos.ne'] ]
    have hmul_id : P_z p.1 p.2 = (P_z p.1 p.2 / W_z p.1 p.2 ^ p.1) * W_z p.1 p.2 ^ p.1 :=
      (div_mul_cancel₀ _ (pow_ne_zero _ htw.ne)).symm
    rw [hmul_id, norm_mul]
    exact mul_le_mul hquot hpow_hi (norm_nonneg _) (by positivity)
  -- Local uniform bound on `v₀.im ∈ Ioo (-2π) π`
  have hQ_loc_strip (v₀ : ℂ) (hv₀ : v₀.im ∈ Ioo (-2 * Real.pi) Real.pi) :
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        DifferentiableOn ℂ (Q_z n) (ball v₀ r) ∧ ∀ z ∈ ball v₀ r, ‖Q_z n z‖ ≤ C := by
    have hP_bd : ∃ C_p : ℝ, ∀ᶠ p : ℕ × ℂ in near v₀, ‖P_z p.1 p.2‖ ≤ C_p := by
      let b_maj (v : ℂ) : ℝ := max (M_band v.re) (M_ext v.re)
      have hb_cont : ContinuousAt b_maj v₀ := by
        dsimp [b_maj, M_band, M_core, M_ext]; fun_prop
      have hshift_up : Tendsto (fun p : ℕ × ℂ => (p.1, p.2 + fullTurn)) (near v₀) (near (v₀ + fullTurn)) :=
        tendsto_fst.prodMk (tendsto_snd.add tendsto_const_nhds)
      have hopen_strip : ∀ᶠ p : ℕ × ℂ in near v₀, p.2.im ∈ Ioo (-2 * Real.pi) Real.pi :=
        tendsto_snd.eventually (Complex.continuous_im.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hv₀))
      refine ⟨b_maj v₀ + 1, ?_⟩
      filter_upwards [hopen_strip, hP_band_near v₀, hExt_near v₀,
        hshift_up.eventually (hP_band_near (v₀ + fullTurn)),
        (hb_cont.tendsto.comp tendsto_snd).eventually (gt_mem_nhds (lt_add_one (b_maj v₀)))] with p hstr hB0 hE0 hBup hble
      have hle_b : ‖P_z p.1 p.2‖ ≤ b_maj p.2 := by
        rcases le_or_gt (0 : ℝ) p.2.im with hge0 | hlt0
        · exact (hB0 ⟨hge0, hstr.2.le⟩).1.trans (le_max_left _ _)
        · rcases lt_or_ge (-Real.pi) p.2.im with hgt_pi | hle_pi
          · exact (hE0 ⟨hgt_pi, hlt0⟩).trans (le_max_right _ _)
          · have hup_im : (p.2 + fullTurn).im ∈ Icc (0 : ℝ) Real.pi := by
              rw [add_im, fullTurn_im]; exact ⟨by linarith only [hstr.1], by linarith only [hle_pi]⟩
            have h1 := (hBup hup_im).2
            rw [add_sub_cancel_right, add_re, fullTurn_re, add_zero] at h1
            exact h1.trans (le_max_left _ _)
      exact hle_b.trans hble.le
    obtain ⟨C_p, hC_p⟩ := hP_bd
    have hb : Tendsto (fun p : ℕ × ℂ => d.back (s_z p.1 p.2)) (near v₀) (𝓝 0) := by
      simpa only [d.back_zero] using d.back_hol.continuousAt.tendsto.comp (hnear_s v₀)
    have ht : Tendsto (fun p : ℕ × ℂ => (p.1, p.2 + d.back (s_z p.1 p.2))) (near v₀) (near v₀) := by
      simpa only [add_zero] using tendsto_fst.prodMk (tendsto_snd.add hb)
    have hprod : ∀ᶠ p : ℕ × ℂ in near v₀, DifferentiableAt ℂ (Q_z p.1) p.2 ∧ ‖Q_z p.1 p.2‖ ≤ C_p := by
      filter_upwards [hnear_Q_diff v₀, ht.eventually hC_p, (hnear_s v₀).eventually d.flat_raw] with p hd hp he
      refine ⟨hd, ?_⟩
      change ‖P_z p.1 (p.2 + d.back (s_z p.1 p.2))‖ ≤ C_p at hp
      rw [hQ_eq, he (q_z p.1 p.2) rfl]
      simpa only [P_z, U_z, q_z, add_assoc] using hp
    rw [Filter.eventually_prod_iff] at hprod
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := hprod
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hQ
    refine ⟨r, hr, C_p, hP.mono fun n hn => ⟨fun z hz => (hPQ hn (hsub hz)).1.differentiableWithinAt,
      fun z hz => (hPQ hn (hsub hz)).2⟩⟩
  -- Extend from `Ioo (-2π) π` to all of `ℂ` by `tipPeriod`-periodicity
  intro v
  have hK_im_pos : 0 < tipPeriod.im := by
    have h1 : tipPeriod.im = 2 * Real.pi + tipDifferencePeriod.im := by
      dsimp [tipDifferencePeriod]; rw [fullTurn_im]; ring
    linarith only [h1, hD_im.1, Real.pi_pos]
  have hK_im_lt : tipPeriod.im < 3 * Real.pi := by
    have h1 : tipPeriod.im = 2 * Real.pi + tipDifferencePeriod.im := by
      dsimp [tipDifferencePeriod]; rw [fullTurn_im]; ring
    linarith only [h1, hD_im.2, Real.pi_gt_three]
  let k : ℤ := ⌈(Real.pi - v.im) / tipPeriod.im⌉ - 1
  let v' : ℂ := v + (k : ℂ) * tipPeriod
  have hv'_im : v'.im ∈ Ioo (-2 * Real.pi) Real.pi := by
    have h1 : v'.im = v.im + (k : ℝ) * tipPeriod.im := by simp [v']
    have hcl1 := Int.le_ceil ((Real.pi - v.im) / tipPeriod.im)
    have hcl2 := Int.ceil_lt_add_one ((Real.pi - v.im) / tipPeriod.im)
    have hk1 : (Real.pi - v.im) / tipPeriod.im - 1 ≤ (k : ℝ) := by dsimp [k]; push_cast; linarith only [hcl1]
    have hk2 : (k : ℝ) < (Real.pi - v.im) / tipPeriod.im := by dsimp [k]; push_cast; linarith only [hcl2]
    have hm1 := mul_le_mul_of_nonneg_right hk1 hK_im_pos.le
    have hm2 := mul_lt_mul_of_pos_right hk2 hK_im_pos
    rw [sub_mul, div_mul_cancel₀ _ hK_im_pos.ne', one_mul] at hm1
    rw [div_mul_cancel₀ _ hK_im_pos.ne'] at hm2
    exact ⟨by linarith only [h1, hm1, hK_im_lt], by linarith only [h1, hm2]⟩
  obtain ⟨r, hr, C, hC⟩ := hQ_loc_strip v' hv'_im
  refine ⟨r, hr, C, hC.mono fun n hn => ?_⟩
  have hper_k : ∀ z : ℂ, Q_z n (z + (k : ℂ) * tipPeriod) = Q_z n z := fun z => by
    have h1 : ∀ m : ℤ, Q_z n (z + (m : ℂ) * tipPeriod) = Q_z n z := fun m => by
      dsimp [Q_z, zoomDefectSeq, TipForm.flat]
      have harg : (-(Real.log (n : ℝ) : ℂ) + (z + (m : ℂ) * tipPeriod)) =
          (-(Real.log (n : ℝ) : ℂ) + z) + (m : ℂ) * tipPeriod := by ring
      rw [harg, mul_add, Complex.exp_add, show tipLambda * ((m : ℂ) * tipPeriod) = (m : ℂ) * (2 * Real.pi * I) by
        rw [mul_left_comm, tipLambda_period]; dsimp [fullTurn],
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact h1 k
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hmem : z + (k : ℂ) * tipPeriod ∈ ball v' r := by
      rw [mem_ball, dist_eq_norm, show z + (k : ℂ) * tipPeriod - v' = z - v by dsimp [v']; ring]
      exact mem_ball.mp hz
    have hd := (hn.1.differentiableAt (isOpen_ball.mem_nhds hmem)).comp z ((differentiableAt_id).add_const _)
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun u => (hper_k u).symm)).differentiableWithinAt
  · have hmem : z + (k : ℂ) * tipPeriod ∈ ball v' r := by
      rw [mem_ball, dist_eq_norm, show z + (k : ℂ) * tipPeriod - v' = z - v by dsimp [v']; ring]
      exact mem_ball.mp hz
    simpa only [hper_k z] using hn.2 _ hmem

/-- Every ultrafilter `l ≤ atTop` has a `GermBound` for `zoomDefectSeq s d` at every `v : ℂ`. -/
private theorem zoomDefectSeq_germBound (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
    (v : ℂ) : GermBound l (zoomDefectSeq s d) v := by
  obtain ⟨r, hr, C, hC⟩ := zoomDefectSeq_locally_bounded s d v
  exact ⟨r, hr, C, hC.filter_mono hl⟩

/-- For any ultrafilter `l ≤ atTop`, the subsequential limit `Δ := germLim l (zoomDefectSeq s d)`
satisfies all core, residual, exterior, left-strip, and holomorphy bounds. -/
private theorem zoom_subseq_limit_props (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ C_core C_res C_ext : ℝ, 0 < C_core ∧ 0 < C_res ∧ 0 < C_ext ∧
      ∀ (l : Ultrafilter ℕ), (l : Filter ℕ) ≤ atTop →
        let Δ : ℂ → ℂ := germLim l (zoomDefectSeq s d)
        Differentiable ℂ Δ ∧
        (∀ v : ℂ, Δ (v + tipPeriod) = Δ v) ∧
        (∀ R a b : ℝ, ∃ B : ℝ, ∀ v : ℂ, v.re ≤ R → v.im ∈ Icc a b → ‖Δ v‖ ≤ B) ∧
        (∀ v : ℂ, v.im ∈ Icc (0.70 : ℝ) 2.40 →
          ‖Δ v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)‖ ≤
            C_core * (1 + Real.exp v.re) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)) ∧
          ‖Δ (v - fullTurn) - upperFixedPoint * leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)‖ ≤
            C_core * (1 + Real.exp v.re) ^ (-(beta upperFixedPoint - 1 - tipLambda.re))) ∧
        (∀ v : ℂ, v.im ∈ Icc (0 : ℝ) Real.pi →
          ‖Δ v - upperFixedPoint⁻¹ * Δ (v - fullTurn)‖ ≤
            C_res * Real.exp (-2 * Real.sin s.δ * Real.exp v.re * Real.sin v.im) *
              (1 + tipSep s.δ * Real.exp v.re) ^ (-(3 / 2 - tipLambda.re))) ∧
        (∀ v : ℂ, v.im ∈ Icc (-Real.pi + 0.10) (-0.10) →
          ‖Δ v‖ ≤ C_ext * Real.exp (2 * Real.sin s.δ * Real.exp v.re * |Real.sin v.im|) *
            (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re))) ∧
        (∀ v : ℂ, v.im ∈ Ioo (-0.10 : ℝ) 0 →
          ‖Δ v - upperFixedPoint⁻¹ * Δ (v - fullTurn)‖ ≤
            C_ext * Real.exp (2 * Real.sin s.δ * Real.exp v.re * |Real.sin v.im|) *
              (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re))) ∧
        (∀ v : ℂ, v.im ∈ Ioo (-Real.pi) (-Real.pi + 0.10) →
          ‖Δ v - upperFixedPoint * Δ (v + fullTurn)‖ ≤
            C_ext * Real.exp (2 * Real.sin s.δ * Real.exp v.re * |Real.sin v.im|) *
              (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re))) := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  obtain ⟨T_core, C_core, hT_core, hC_core, hcore_bd⟩ := core_defect_bound s d
  obtain ⟨T_asy, C_asy, hT_asy, hC_asy, hasy_bd⟩ := juliaLimitField_sub_koenigs_asymptotics s d
  obtain ⟨C_res, hC_res, hres_bd⟩ := residual_sharp_decay_bound s
  obtain ⟨t_ext, C_ext, ht_ext, hC_ext, hgt1_ex, hext_bd⟩ := exterior_sharp_decay_bound s d
  obtain ⟨T_tip, _, _, _, _, _, _, _, _, _, _, _, _, _, hstrip₀, _, _⟩ := s.tip_asymptotics d
  obtain ⟨hG_ana, _, _, hG_res⟩ := koenigsField_spec d
  obtain ⟨r_L, hr_L, hr_L_sub⟩ := Metric.mem_nhds_iff.mp (hG_ana.eventually_analyticAt.and hG_res)
  refine ⟨C_core, C_res, C_ext, hC_core, hC_res, hC_ext, fun l hl => ?_⟩
  let Δ : ℂ → ℂ := germLim l (zoomDefectSeq s d)
  have hg (v : ℂ) : GermBound l (zoomDefectSeq s d) v := zoomDefectSeq_germBound s d l hl v
  have hhol : Differentiable ℂ Δ := fun v => (hg v).analyticAt.differentiableAt
  have hper : ∀ v : ℂ, Δ (v + tipPeriod) = Δ v := fun v => by
    dsimp [Δ, germLim]; simp only [zoomDefectSeq_periodic s d _ v]
  let a (n : ℕ) : ℝ := -Real.log (n : ℝ)
  have ha_left : Tendsto a (l : Filter ℕ) atBot :=
    (tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).mono_left hl
  let q_z (n : ℕ) (v : ℂ) : ℂ := (a n : ℂ) + v
  let s_z (n : ℕ) (v : ℂ) : ℂ := Complex.exp (q_z n v)
  let W_z (n : ℕ) (v : ℂ) : ℂ := weldingMobius s.δ (s_z n v)
  let U_z (n : ℕ) (v : ℂ) : ℂ := d.raw (q_z n v)
  let P_z (n : ℕ) (v : ℂ) : ℂ := zoomScale s n *
    (juliaEval n (U_z n v) - koenigsCoeff s * koenigsField (koenigsMap d) (U_z n v))
  have hs_zero (v : ℂ) : Tendsto (fun n => s_z n v) (l : Filter ℕ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have heq : (fun n : ℕ => ‖s_z n v‖) = fun n => Real.exp (a n + v.re) := by
      ext n; simp [s_z, q_z, Complex.norm_exp]
    rw [heq]; exact Real.tendsto_exp_atBot.comp (ha_left.atBot_add tendsto_const_nhds)
  have hpow_zero (v : ℂ) : Tendsto (fun n => Complex.exp (tipLambda * q_z n v)) (l : Filter ℕ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have heq : (fun n : ℕ => ‖Complex.exp (tipLambda * q_z n v)‖) =
        fun n => Real.exp (tipLambda.re * (a n + v.re) + -(tipLambda.im * v.im)) := by
      ext n; rw [Complex.norm_exp, mul_re]; simp [q_z, sub_eq_add_neg]
    rw [heq]
    exact Real.tendsto_exp_atBot.comp
      (((ha_left.atBot_add tendsto_const_nhds).const_mul_atBot tipLambda_re_pos).atBot_add tendsto_const_nhds)
  have harg_zero (v : ℂ) : Tendsto (fun n => Complex.exp (tipLambda * q_z n v) * d.g (s_z n v)) (l : Filter ℕ) (𝓝 0) := by
    simpa only [zero_mul] using (hpow_zero v).mul (d.unitHol.continuousAt.tendsto.comp (hs_zero v))
  have hU_L (v : ℂ) : Tendsto (fun n => U_z n v) (l : Filter ℕ) (𝓝 upperFixedPoint) := by
    rw [← d.base]; exact d.hol.continuousAt.tendsto.comp (harg_zero v)
  have hflat_L (v : ℂ) : Tendsto (fun n => d.flat (q_z n v)) (l : Filter ℕ) (𝓝 upperFixedPoint) := by
    have h1 : Tendsto (fun n => Complex.exp (tipLambda * q_z n v) * d.g 0) (l : Filter ℕ) (𝓝 0) := by
      simpa only [zero_mul] using (hpow_zero v).mul_const (d.g 0)
    simpa only [d.base] using d.hol.continuousAt.tendsto.comp h1
  have hlim_P (v : ℂ) : Tendsto (fun n => P_z n v) (l : Filter ℕ) (𝓝 (Δ v)) := by
    have hc0 : Tendsto (fun n => d.corr (s_z n v)) (l : Filter ℕ) (𝓝 0) := by
      simpa only [d.corr_zero] using d.corr_hol.continuousAt.tendsto.comp (hs_zero v)
    have hxc : Tendsto (fun n => v + d.corr (s_z n v)) (l : Filter ℕ) (𝓝 v) := by
      simpa only [add_zero] using tendsto_const_nhds.add hc0
    apply ((hg v).tendsto hxc).congr'
    filter_upwards [(hs_zero v).eventually (d.unitHol.continuousAt.eventually_ne d.unit)] with n hi
    dsimp only [P_z, U_z, zoomDefectSeq]
    rw [d.raw_flat hi]; simp [s_z, q_z, a, add_assoc]
  -- Left half-strip bound via `physical n z` + maximum modulus principle
  have hleft_strip : ∀ R a₀ b₀ : ℝ, ∃ B : ℝ, ∀ v : ℂ, v.re ≤ R → v.im ∈ Icc a₀ b₀ → ‖Δ v‖ ≤ B := by
    intro R a₀ b₀
    let r : ℝ := Real.exp (tipLambda.re * R + |tipLambda.im| * max |a₀| |b₀|)
    have hr : 0 < r := Real.exp_pos _
    let physical (n : ℕ) (z : ℂ) : ℂ :=
      zoomScale s n * (juliaEval n (d.ψ (Complex.exp (tipLambda * (a n : ℂ)) * d.g 0 * z)) -
        koenigsCoeff s * koenigsField (koenigsMap d) (d.ψ (Complex.exp (tipLambda * (a n : ℂ)) * d.g 0 * z)))
    have hQ_phys (n : ℕ) (v : ℂ) : zoomDefectSeq s d n v = physical n (Complex.exp (tipLambda * v)) := by
      dsimp [zoomDefectSeq, physical, TipForm.flat, a]; rw [mul_add, Complex.exp_add, mul_right_comm]; simp
    have hphys_hol : ∀ᶠ n in (l : Filter ℕ), DiffContOnCl ℂ (physical n) (ball (0 : ℂ) r) := by
      obtain ⟨ε_ψ, hε_ψ, hε_ψ_sub⟩ := Metric.mem_nhds_iff.mp
        (d.hol.eventually_analyticAt.and (d.hol.continuousAt.eventually (by rw [d.base]; exact Metric.ball_mem_nhds upperFixedPoint hr_L)))
      have ha0 : Tendsto (fun n => Complex.exp (tipLambda * (a n : ℂ))) (l : Filter ℕ) (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        simp only [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact Real.tendsto_exp_atBot.comp (ha_left.const_mul_atBot tipLambda_re_pos)
      have ht := (ha0.mul_const (d.g 0)).norm.mul_const (max r 1)
      rw [zero_mul, norm_zero, zero_mul] at ht
      filter_upwards [ht.eventually (gt_mem_nhds hε_ψ)] with n hi
      have hdiff : DifferentiableOn ℂ (physical n) (closedBall 0 r) := by
        intro z hz
        let c_n := Complex.exp (tipLambda * (a n : ℂ)) * d.g 0
        have hc_z : c_n * z ∈ ball (0 : ℂ) ε_ψ := by
          rw [mem_ball_zero_iff, norm_mul]
          exact (mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.mp hz).trans (le_max_left _ _)) (norm_nonneg _)).trans_lt hi
        have hψ_a := hε_ψ_sub hc_z
        have hlin : DifferentiableAt ℂ (fun u : ℂ => c_n * u) z := by fun_prop
        have hf_d : AnalyticAt ℂ (fun u => zoomScale s n * (juliaEval n u - koenigsCoeff s * koenigsField (koenigsMap d) u)) (d.ψ (c_n * z)) :=
          analyticAt_const.fun_mul ((juliaEval_analyticAt n _).sub (analyticAt_const.fun_mul (hr_L_sub hψ_a.2).1))
        exact (hf_d.differentiableAt.comp z (hψ_a.1.differentiableAt.comp z hlin)).differentiableWithinAt
      exact hdiff.diffContOnCl_ball Subset.rfl
    let logArc (y : ℝ) : ℂ := ((Real.log r : ℂ) + (y : ℂ) * I) / tipLambda
    have hk : IsCompact (logArc '' Icc (-Real.pi) Real.pi) := isCompact_Icc.image (by unfold logArc; fun_prop)
    obtain ⟨B, hB⟩ := germBound_compact hk (fun v _ => hg v)
    have hphys_bd : ∀ᶠ n in (l : Filter ℕ), ∀ z : ℂ, ‖z‖ ≤ r → ‖physical n z‖ ≤ B := by
      filter_upwards [hphys_hol, hB] with n ha hb z hz
      apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ha
      · intro ζ hζ
        rw [frontier_ball _ hr.ne', mem_sphere_zero_iff_norm] at hζ
        have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (hζ.symm ▸ hr)
        have he : Complex.exp (tipLambda * logArc (Complex.arg ζ)) = ζ := by
          dsimp only [logArc]; rw [mul_div_cancel₀ _ tipLambda_ne, ← hζ]; exact Complex.exp_log hζ0
        have hn := hb _ (mem_image_of_mem logArc ⟨(Complex.neg_pi_lt_arg ζ).le, Complex.arg_le_pi ζ⟩)
        rwa [hQ_phys, he] at hn
      · rw [closure_ball _ hr.ne']; exact mem_closedBall_zero_iff.mpr hz
    refine ⟨B, fun v hv hy => ?_⟩
    apply le_of_tendsto (hg v).tendsto_const.norm
    filter_upwards [hphys_bd] with n hn
    rw [hQ_phys]; apply hn
    rw [Complex.norm_exp, Real.exp_le_exp, mul_re]
    have h1 : tipLambda.re * v.re ≤ tipLambda.re * R := mul_le_mul_of_nonneg_left hv tipLambda_re_pos.le
    have h2 : |v.im| ≤ max |a₀| |b₀| := abs_le.mpr
      ⟨by linarith only [hy.1, neg_abs_le a₀, le_max_left |a₀| |b₀|],
       by linarith only [hy.2, le_abs_self b₀, le_max_right |a₀| |b₀|]⟩
    have h3 : -(tipLambda.im * v.im) ≤ |tipLambda.im| * max |a₀| |b₀| :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    linarith only [h1, h3]
  -- Core asymptotics on `v.im ∈ [0.70, 2.40]`
  have hcore_lim : ∀ v : ℂ, v.im ∈ Icc (0.70 : ℝ) 2.40 →
      ‖Δ v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)‖ ≤
        C_core * (1 + Real.exp v.re) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)) ∧
      ‖Δ (v - fullTurn) - upperFixedPoint * leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)‖ ≤
        C_core * (1 + Real.exp v.re) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)) := by
    intro v hv
    have hn_rpow_zero : Tendsto (fun n : ℕ => (n : ℝ) ^ (-tipLambda.re)) (l : Filter ℕ) (𝓝 0) :=
      ((tendsto_rpow_neg_atTop tipLambda_re_pos).comp tendsto_natCast_atTop_atTop).mono_left hl
    have hq_re (n : ℕ) : (q_z n v).re = a n + v.re := by simp [q_z]
    have hq_im (n : ℕ) : (q_z n v).im = v.im := by simp [q_z]
    have hq_left : Tendsto (fun n : ℕ => (q_z n v).re) (l : Filter ℕ) atBot := by
      simpa only [hq_re] using ha_left.atBot_add tendsto_const_nhds
    have hpow_g : Tendsto (fun n : ℕ => Complex.exp (tipLambda * q_z n v) * d.g 0) (l : Filter ℕ) (𝓝 0) := by
      simpa only [zero_mul] using (hpow_zero v).mul_const (d.g 0)
    constructor
    · have ht_lhs := ((hg v).tendsto_const.sub_const (leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v))).norm
      have ht_rhs : Tendsto (fun n : ℕ => C_core * (1 + Real.exp v.re) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)) +
          C_asy * Real.exp ((defectExponent s + tipLambda.re) * v.re) * (n : ℝ) ^ (-tipLambda.re)) (l : Filter ℕ)
          (𝓝 (C_core * (1 + Real.exp v.re) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)))) := by
        simpa only [mul_zero, add_zero] using
          tendsto_const_nhds.add (hn_rpow_zero.const_mul (C_asy * Real.exp ((defectExponent s + tipLambda.re) * v.re)))
      refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
      filter_upwards [(eventually_ge_atTop 1).filter_mono hl,
        hq_left.eventually (eventually_le_atBot (-max T_core T_asy))] with n hn1 hre
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hcore := (hcore_bd n hn1 (q_z n v) (hre.trans (neg_le_neg (le_max_left _ _))) (hq_im n ▸ hv)).1
      have hasy := hasy_bd (q_z n v) (hre.trans (neg_le_neg (le_max_right _ _)))
        (by linarith only [hq_im n, hv.1]) (by linarith only [hq_im n, hv.2])
      have hexp_n : (n : ℝ) * Real.exp (q_z n v).re = Real.exp v.re := by
        rw [hq_re n, Real.exp_add, show Real.exp (a n) = (n : ℝ)⁻¹ by dsimp [a]; rw [Real.exp_neg, Real.exp_log hn_pos],
          mul_inv_cancel_left₀ hn_pos.ne']
      rw [hexp_n] at hcore
      have hscale_exp : zoomScale s n * (leadingDefectCoeff s d * Complex.exp (defectComplexExp s * q_z n v)) =
          leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v) := by
        have hq_eq' : q_z n v = -(Real.log (n : ℝ) : ℂ) + v := by dsimp [q_z, a]; simp
        rw [hq_eq', mul_left_comm, zoomScale_mul_exp]
      have hdiff_eq : zoomDefectSeq s d n v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v) =
          zoomScale s n * ((juliaEval n (d.flat (q_z n v)) - juliaLimitField s (d.flat (q_z n v))) +
            ((juliaLimitField s (d.flat (q_z n v)) - koenigsCoeff s * koenigsField (koenigsMap d) (d.flat (q_z n v))) -
              leadingDefectCoeff s d * Complex.exp (defectComplexExp s * q_z n v))) := by
        rw [← hscale_exp]; dsimp [zoomDefectSeq, q_z, a]; simp; ring
      rw [hdiff_eq, norm_mul, norm_zoomScale s hn1]
      have hpow_c : (n : ℝ) ^ defectExponent s * (n : ℝ) ^ (-defectExponent s) = 1 := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      have hpow_asy : (n : ℝ) ^ defectExponent s * Real.exp ((defectExponent s + tipLambda.re) * (q_z n v).re) =
          Real.exp ((defectExponent s + tipLambda.re) * v.re) * (n : ℝ) ^ (-tipLambda.re) := by
        calc
          (n : ℝ) ^ defectExponent s * Real.exp ((defectExponent s + tipLambda.re) * (q_z n v).re)
            = (n : ℝ) ^ defectExponent s * (Real.exp ((defectExponent s + tipLambda.re) * a n) *
                Real.exp ((defectExponent s + tipLambda.re) * v.re)) := by rw [hq_re n, mul_add, Real.exp_add]
          _ = ((n : ℝ) ^ defectExponent s * (n : ℝ) ^ (-(defectExponent s + tipLambda.re))) *
                Real.exp ((defectExponent s + tipLambda.re) * v.re) := by
              rw [show (defectExponent s + tipLambda.re) * a n = Real.log (n : ℝ) * -(defectExponent s + tipLambda.re) by dsimp [a]; ring,
                ← Real.rpow_def_of_pos hn_pos]; ring
          _ = Real.exp ((defectExponent s + tipLambda.re) * v.re) * (n : ℝ) ^ (-tipLambda.re) := by
              rw [← Real.rpow_add hn_pos, show defectExponent s + -(defectExponent s + tipLambda.re) = -tipLambda.re by ring, mul_comm]
      have htri := (norm_add_le _ _).trans (add_le_add hcore hasy)
      have hmul := mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg hn_pos.le (defectExponent s))
      refine hmul.trans_eq ?_
      linear_combination (C_core * (1 + Real.exp v.re) ^ (-(beta upperFixedPoint - 1 - tipLambda.re))) * hpow_c + C_asy * hpow_asy
    · have ht_lhs := ((hg (v - fullTurn)).tendsto_const.sub_const
        (upperFixedPoint * leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v))).norm
      have ht_err : Tendsto (fun n : ℕ =>
          ‖Complex.exp (d.flat (q_z n v)) - upperFixedPoint‖ *
            ‖leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)‖ +
          ‖Complex.exp (d.flat (q_z n v))‖ *
            (C_asy * Real.exp ((defectExponent s + tipLambda.re) * v.re) * (n : ℝ) ^ (-tipLambda.re)))
          (l : Filter ℕ) (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ‖Complex.exp (d.flat (q_z n v)) - upperFixedPoint‖) (l : Filter ℕ) (𝓝 0) := by
          have hc := (hflat_L v).cexp.sub_const upperFixedPoint
          rw [upperFixedPoint_spec.fixed, sub_self] at hc
          simpa only [norm_zero] using hc.norm
        have h2 : Tendsto (fun n : ℕ => ‖Complex.exp (d.flat (q_z n v))‖) (l : Filter ℕ) (𝓝 ‖upperFixedPoint‖) := by
          simpa only [upperFixedPoint_spec.fixed] using (hflat_L v).cexp.norm
        simpa only [zero_mul, mul_zero, add_zero] using
          (h1.mul_const _).add (h2.mul (hn_rpow_zero.const_mul (C_asy * Real.exp ((defectExponent s + tipLambda.re) * v.re))))
      have ht_rhs : Tendsto (fun n : ℕ =>
          C_core * (1 + Real.exp v.re) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)) +
          (‖Complex.exp (d.flat (q_z n v)) - upperFixedPoint‖ *
            ‖leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)‖ +
          ‖Complex.exp (d.flat (q_z n v))‖ *
            (C_asy * Real.exp ((defectExponent s + tipLambda.re) * v.re) * (n : ℝ) ^ (-tipLambda.re))))
          (l : Filter ℕ) (𝓝 (C_core * (1 + Real.exp v.re) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)))) := by
        simpa only [add_zero] using tendsto_const_nhds.add ht_err
      refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
      filter_upwards [(eventually_ge_atTop 1).filter_mono hl,
        hq_left.eventually (eventually_le_atBot (-max (max T_core T_asy) (T_tip + 1))),
        hpow_g.eventually d.koenigs,
        (hflat_L v).eventually (Metric.ball_mem_nhds upperFixedPoint hr_L)] with n hn1 hre hkoen hflL
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hfl_step : d.flat (-(Real.log (n : ℝ) : ℂ) + (v - fullTurn)) = Complex.exp (d.flat (q_z n v)) := by
        dsimp only [TipForm.flat, q_z, a]
        rw [show -(Real.log (n : ℝ) : ℂ) + (v - fullTurn) = ((-(Real.log (n : ℝ) : ℂ) + v) - fullTurn) by ring,
          mul_sub, Complex.exp_sub, tipLambda_turn, Complex.exp_sub, exp_fullTurn, upperFixedPoint_spec.fixed]
        have hrew : Complex.exp (tipLambda * (-(Real.log (n : ℝ) : ℂ) + v)) / (1 / upperFixedPoint) * d.g 0 =
            upperFixedPoint * (Complex.exp (tipLambda * (((-Real.log (n : ℝ) : ℝ) : ℂ) + v)) * d.g 0) := by
          rw [div_div_eq_mul_div, div_one]; simp; ring
        rw [hrew]; exact hkoen.symm
      have hcore := (hcore_bd n hn1 (q_z n v)
        (hre.trans (neg_le_neg ((le_max_left _ _).trans (le_max_left _ _)))) (hq_im n ▸ hv)).2
      have hasy := hasy_bd (q_z n v)
        (hre.trans (neg_le_neg ((le_max_right _ _).trans (le_max_left _ _))))
        (by linarith only [hq_im n, hv.1]) (by linarith only [hq_im n, hv.2])
      have hst := hstrip₀ (q_z n v)
        (by have := le_max_right (max T_core T_asy) (T_tip + 1); linarith only [hre, this])
        (by linarith only [hq_im n, hv.1]) (by linarith only [hq_im n, hv.2])
      have hP_res : residual (juliaLimitField s) (d.flat (q_z n v)) = 0 :=
        (juliaLimitField_spec s).2.2.1 _ ⟨s.flatW d (q_z n v), mem_ball_zero_iff.mpr hst.1.2, hst.2.2.1⟩
      have hG_res_q : residual (koenigsField (koenigsMap d)) (d.flat (q_z n v)) = 0 := (hr_L_sub hflL).2
      have hsub_exp : juliaLimitField s (Complex.exp (d.flat (q_z n v))) -
          koenigsCoeff s * koenigsField (koenigsMap d) (Complex.exp (d.flat (q_z n v))) =
          Complex.exp (d.flat (q_z n v)) *
            (juliaLimitField s (d.flat (q_z n v)) - koenigsCoeff s * koenigsField (koenigsMap d) (d.flat (q_z n v))) := by
        have hP1 : juliaLimitField s (Complex.exp (d.flat (q_z n v))) =
            Complex.exp (d.flat (q_z n v)) * juliaLimitField s (d.flat (q_z n v)) := by
          have h1 : Complex.exp (-d.flat (q_z n v)) * juliaLimitField s (Complex.exp (d.flat (q_z n v))) =
              juliaLimitField s (d.flat (q_z n v)) := sub_eq_zero.mp hP_res
          rw [← h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
        have hG1 : koenigsField (koenigsMap d) (Complex.exp (d.flat (q_z n v))) =
            Complex.exp (d.flat (q_z n v)) * koenigsField (koenigsMap d) (d.flat (q_z n v)) := by
          have h1 : Complex.exp (-d.flat (q_z n v)) * koenigsField (koenigsMap d) (Complex.exp (d.flat (q_z n v))) =
              koenigsField (koenigsMap d) (d.flat (q_z n v)) := sub_eq_zero.mp hG_res_q
          rw [← h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
        rw [hP1, hG1]; ring
      have hexp_n : (n : ℝ) * Real.exp (q_z n v).re = Real.exp v.re := by
        rw [hq_re n, Real.exp_add, show Real.exp (a n) = (n : ℝ)⁻¹ by dsimp [a]; rw [Real.exp_neg, Real.exp_log hn_pos],
          mul_inv_cancel_left₀ hn_pos.ne']
      rw [hexp_n] at hcore
      have hscale_exp : zoomScale s n * (leadingDefectCoeff s d * Complex.exp (defectComplexExp s * q_z n v)) =
          leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v) := by
        have hq_eq' : q_z n v = -(Real.log (n : ℝ) : ℂ) + v := by dsimp [q_z, a]; simp
        rw [hq_eq', mul_left_comm, zoomScale_mul_exp]
      have hdiff_eq : zoomDefectSeq s d n (v - fullTurn) -
            upperFixedPoint * leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v) =
          zoomScale s n * (juliaEval n (Complex.exp (d.flat (q_z n v))) - juliaLimitField s (Complex.exp (d.flat (q_z n v)))) +
          ((Complex.exp (d.flat (q_z n v)) - upperFixedPoint) * (leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)) +
            Complex.exp (d.flat (q_z n v)) * (zoomScale s n *
              ((juliaLimitField s (d.flat (q_z n v)) - koenigsCoeff s * koenigsField (koenigsMap d) (d.flat (q_z n v))) -
                leadingDefectCoeff s d * Complex.exp (defectComplexExp s * q_z n v)))) := by
        dsimp only [zoomDefectSeq]; rw [hfl_step]
        have h1 : zoomScale s n * (juliaEval n (Complex.exp (d.flat (q_z n v))) -
              koenigsCoeff s * koenigsField (koenigsMap d) (Complex.exp (d.flat (q_z n v)))) =
            zoomScale s n * (juliaEval n (Complex.exp (d.flat (q_z n v))) - juliaLimitField s (Complex.exp (d.flat (q_z n v)))) +
            zoomScale s n * (juliaLimitField s (Complex.exp (d.flat (q_z n v))) -
              koenigsCoeff s * koenigsField (koenigsMap d) (Complex.exp (d.flat (q_z n v)))) := by ring
        rw [h1, hsub_exp]
        linear_combination Complex.exp (d.flat (q_z n v)) * hscale_exp
      rw [hdiff_eq]
      have hpow_c : (n : ℝ) ^ defectExponent s * (n : ℝ) ^ (-defectExponent s) = 1 := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      have hpow_asy : (n : ℝ) ^ defectExponent s * Real.exp ((defectExponent s + tipLambda.re) * (q_z n v).re) =
          Real.exp ((defectExponent s + tipLambda.re) * v.re) * (n : ℝ) ^ (-tipLambda.re) := by
        calc
          (n : ℝ) ^ defectExponent s * Real.exp ((defectExponent s + tipLambda.re) * (q_z n v).re)
            = (n : ℝ) ^ defectExponent s * (Real.exp ((defectExponent s + tipLambda.re) * a n) *
                Real.exp ((defectExponent s + tipLambda.re) * v.re)) := by rw [hq_re n, mul_add, Real.exp_add]
          _ = ((n : ℝ) ^ defectExponent s * (n : ℝ) ^ (-(defectExponent s + tipLambda.re))) *
                Real.exp ((defectExponent s + tipLambda.re) * v.re) := by
              rw [show (defectExponent s + tipLambda.re) * a n = Real.log (n : ℝ) * -(defectExponent s + tipLambda.re) by dsimp [a]; ring,
                ← Real.rpow_def_of_pos hn_pos]; ring
          _ = Real.exp ((defectExponent s + tipLambda.re) * v.re) * (n : ℝ) ^ (-tipLambda.re) := by
              rw [← Real.rpow_add hn_pos, show defectExponent s + -(defectExponent s + tipLambda.re) = -tipLambda.re by ring, mul_comm]
      have hterm1 : ‖zoomScale s n * (juliaEval n (Complex.exp (d.flat (q_z n v))) -
            juliaLimitField s (Complex.exp (d.flat (q_z n v))))‖ ≤
          C_core * (1 + Real.exp v.re) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)) := by
        rw [norm_mul, norm_zoomScale s hn1]
        refine (mul_le_mul_of_nonneg_left hcore (Real.rpow_nonneg hn_pos.le _)).trans_eq ?_
        rw [← mul_assoc, ← mul_assoc, mul_comm ((n : ℝ) ^ defectExponent s) C_core, mul_assoc C_core, hpow_c, mul_one]
      have hterm3 : ‖Complex.exp (d.flat (q_z n v)) * (zoomScale s n *
            ((juliaLimitField s (d.flat (q_z n v)) - koenigsCoeff s * koenigsField (koenigsMap d) (d.flat (q_z n v))) -
              leadingDefectCoeff s d * Complex.exp (defectComplexExp s * q_z n v)))‖ ≤
          ‖Complex.exp (d.flat (q_z n v))‖ *
            (C_asy * Real.exp ((defectExponent s + tipLambda.re) * v.re) * (n : ℝ) ^ (-tipLambda.re)) := by
        rw [norm_mul, norm_mul, norm_zoomScale s hn1]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        refine (mul_le_mul_of_nonneg_left hasy (Real.rpow_nonneg hn_pos.le _)).trans_eq ?_
        rw [← mul_assoc, mul_comm ((n : ℝ) ^ defectExponent s) C_asy, mul_assoc C_asy, hpow_asy]; ring
      have htri1 := norm_add_le
        (zoomScale s n * (juliaEval n (Complex.exp (d.flat (q_z n v))) - juliaLimitField s (Complex.exp (d.flat (q_z n v)))))
        ((Complex.exp (d.flat (q_z n v)) - upperFixedPoint) * (leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)) +
          Complex.exp (d.flat (q_z n v)) * (zoomScale s n *
            ((juliaLimitField s (d.flat (q_z n v)) - koenigsCoeff s * koenigsField (koenigsMap d) (d.flat (q_z n v))) -
              leadingDefectCoeff s d * Complex.exp (defectComplexExp s * q_z n v))))
      have htri2 := norm_add_le
        ((Complex.exp (d.flat (q_z n v)) - upperFixedPoint) * (leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)))
        (Complex.exp (d.flat (q_z n v)) * (zoomScale s n *
          ((juliaLimitField s (d.flat (q_z n v)) - koenigsCoeff s * koenigsField (koenigsMap d) (d.flat (q_z n v))) -
            leadingDefectCoeff s d * Complex.exp (defectComplexExp s * q_z n v))))
      rw [norm_mul] at htri2
      linarith only [htri1, htri2, hterm1, hterm3]
  -- Sharp residual decay on `v.im ∈ [0, π]`
  have hres_lim : ∀ v : ℂ, v.im ∈ Icc (0 : ℝ) Real.pi →
      ‖Δ v - upperFixedPoint⁻¹ * Δ (v - fullTurn)‖ ≤
        C_res * Real.exp (-2 * Real.sin s.δ * Real.exp v.re * Real.sin v.im) *
          (1 + tipSep s.δ * Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) := by
    intro v hv
    have hA_lim : Tendsto (fun n => Complex.exp (-U_z n v)) (l : Filter ℕ) (𝓝 upperFixedPoint⁻¹) := by
      simpa only [Complex.exp_neg, upperFixedPoint_spec.fixed] using (hU_L v).neg.cexp
    have hlhs := ((hlim_P v).sub (hA_lim.mul (hlim_P (v - fullTurn)))).norm
    have hW_pow := (norm_weldingMobius_exp_pow_tendsto hδ hπ v).mono_left hl
    have hrhs : Tendsto (fun n : ℕ =>
        C_res * ‖W_z n v‖ ^ n * (1 + tipSep s.δ * Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)))
        (l : Filter ℕ)
        (𝓝 (C_res * Real.exp (-2 * Real.sin s.δ * Real.exp v.re * Real.sin v.im) *
          (1 + tipSep s.δ * Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)))) := by
      have h1 := (hW_pow.const_mul C_res).mul_const ((1 + tipSep s.δ * Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)))
      refine h1.congr fun n => ?_
      have hq_eq' : q_z n v = -(Real.log (n : ℝ) : ℂ) + v := by dsimp [q_z, a]; simp
      dsimp [W_z, s_z]; rw [hq_eq']
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    have hq_re (n : ℕ) : (q_z n v).re = a n + v.re := by simp [q_z]
    have hq_im (n : ℕ) : (q_z n v).im = v.im := by simp [q_z]
    have hq_left : Tendsto (fun n : ℕ => (q_z n v).re) (l : Filter ℕ) atBot := by
      simpa only [hq_re] using ha_left.atBot_add tendsto_const_nhds
    filter_upwards [(eventually_ge_atTop 1).filter_mono hl,
      (hs_zero v).eventually (tipWindow_nhds hδ hπ),
      hq_left.eventually (eventually_lt_atBot d.A),
      hq_left.eventually (eventually_le_atBot 0),
      (harg_zero v).eventually d.koenigs,
      (hU_L v).eventually (Metric.ball_mem_nhds upperFixedPoint hr_L)] with n hn1 htw hA hle0 hkoen hUL
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hW_in : ‖W_z n v‖ ≤ 1 := htw.inside (hq_im n ▸ hv)
    have hX_eq : s.X (W_z n v) = U_z n v :=
      (htw.x_chart s.charts (hq_im n ▸ hv)).trans
        (d.chart (q_z n v) ⟨hle0, ⟨by linarith only [hq_im n, hv.1, Real.pi_pos], hq_im n ▸ hv.2⟩⟩ hA)
    have hstep : U_z n (v - fullTurn) = Complex.exp (U_z n v) := by
      dsimp only [U_z]; rw [show q_z n (v - fullTurn) = q_z n v - fullTurn by dsimp [q_z]; ring]
      exact d.raw_step hkoen
    have hGres : residual (koenigsField (koenigsMap d)) (U_z n v) = 0 := (hr_L_sub hUL).2
    have hres_id : P_z n v - Complex.exp (-U_z n v) * P_z n (v - fullTurn) =
        -(zoomScale s n * residual (juliaEval n) (s.X (W_z n v))) := by
      dsimp only [P_z]; rw [hstep, ← hX_eq]
      rw [residual] at hGres ⊢
      have hG1 : Complex.exp (-s.X (W_z n v)) * koenigsField (koenigsMap d) (Complex.exp (s.X (W_z n v))) =
          koenigsField (koenigsMap d) (s.X (W_z n v)) := by rw [hX_eq]; exact sub_eq_zero.mp hGres
      linear_combination (zoomScale s n * koenigsCoeff s) * hG1
    have hWu_ge : tipSep s.δ * ‖s_z n v‖ ≤ min ‖W_z n v - s.u‖ ‖W_z n v - conj s.u‖ := by
      have hW_im : 0 ≤ (W_z n v).im := htw.upper.le
      have hle_c : ‖W_z n v - s.u‖ ≤ ‖W_z n v - conj s.u‖ := by
        apply le_of_sq_le_sq _ (norm_nonneg _)
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [sub_re, sub_im, conj_re, conj_im]; nlinarith only [hW_im, s.height]
      rw [min_eq_left hle_c]
      have hwnorm := weldingMobius_norm s.δ (W_z n v)
      rw [htw.invol] at hwnorm
      have h1 : ‖s_z n v‖ * ‖W_z n v - conj s.u‖ = ‖W_z n v - s.u‖ := by
        rw [hwnorm, div_mul_cancel₀ _ htw.den.ne']
      rw [← h1, mul_comm (tipSep s.δ)]
      exact mul_le_mul_of_nonneg_left htw.sep.le (norm_nonneg _)
    have hs_n : (n : ℝ) * ‖s_z n v‖ = Real.exp v.re := by
      dsimp [s_z, q_z, a]
      rw [Complex.norm_exp, add_re, ofReal_re, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos,
        mul_inv_cancel_left₀ hn_pos.ne']
    have hbase_ge : 1 + tipSep s.δ * Real.exp v.re ≤
        1 + (n : ℝ) * min ‖W_z n v - s.u‖ ‖W_z n v - conj s.u‖ := by
      have h1 := mul_le_mul_of_nonneg_left hWu_ge hn_pos.le
      rw [← mul_assoc, mul_comm (n : ℝ) (tipSep s.δ), mul_assoc, hs_n] at h1
      linarith only [h1]
    have hrpow_le : (1 + (n : ℝ) * min ‖W_z n v - s.u‖ ‖W_z n v - conj s.u‖) ^ (-(3 / 2 - tipLambda.re)) ≤
        (1 + tipSep s.δ * Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) :=
      Real.rpow_le_rpow_of_nonpos (by have := tipSep_pos hδ hπ; positivity) hbase_ge (by linarith only [tipLambda_re.2])
    have hrb := hres_bd n hn1 (W_z n v) (mem_closedBall_zero_iff.mpr hW_in)
    have her : edgeResidual s.X n 1 (W_z n v) = residual (juliaEval n) (s.X (W_z n v)) / W_z n v ^ n := by
      have hres1 : residual (fun z => juliaEval n z / ((1 : ℝ) : ℂ)) (s.X (W_z n v)) =
          residual (juliaEval n) (s.X (W_z n v)) := by simp [residual]
      rw [edgeResidual_eq htw.ne, hres1]
    rw [her, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr htw.ne) n)] at hrb
    have hpow_c : (n : ℝ) ^ defectExponent s * (n : ℝ) ^ (-defectExponent s) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    rw [hres_id, norm_neg, norm_mul, norm_zoomScale s hn1]
    calc
      (n : ℝ) ^ defectExponent s * ‖residual (juliaEval n) (s.X (W_z n v))‖
        ≤ (n : ℝ) ^ defectExponent s * (C_res * (n : ℝ) ^ (-defectExponent s) *
            (1 + (n : ℝ) * min ‖W_z n v - s.u‖ ‖W_z n v - conj s.u‖) ^ (-(3 / 2 - tipLambda.re)) * ‖W_z n v‖ ^ n) :=
          mul_le_mul_of_nonneg_left hrb (Real.rpow_nonneg hn_pos.le _)
      _ = C_res * ((n : ℝ) ^ defectExponent s * (n : ℝ) ^ (-defectExponent s)) * ‖W_z n v‖ ^ n *
            (1 + (n : ℝ) * min ‖W_z n v - s.u‖ ‖W_z n v - conj s.u‖) ^ (-(3 / 2 - tipLambda.re)) := by ring
      _ = C_res * ‖W_z n v‖ ^ n * (1 + (n : ℝ) * min ‖W_z n v - s.u‖ ‖W_z n v - conj s.u‖) ^ (-(3 / 2 - tipLambda.re)) := by
          rw [hpow_c, mul_one]
      _ ≤ C_res * ‖W_z n v‖ ^ n * (1 + tipSep s.δ * Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  -- Helper: `s_z n v` arg and log on `v.im ∈ Ioo (-π) 0`
  have hext_setup (v : ℂ) (hv : v.im ∈ Ioo (-Real.pi) 0) :
      ∀ᶠ n : ℕ in (l : Filter ℕ),
        1 ≤ n ∧ TipWindow s.δ (s_z n v) ∧ 0 < ‖s_z n v‖ ∧ ‖s_z n v‖ ≤ t_ext ∧
        (s_z n v).im < 0 ∧ (s_z n v).arg = v.im ∧ Complex.log (s_z n v) = q_z n v ∧
        s.Y (W_z n v) = U_z n v ∧ (n : ℝ) * ‖s_z n v‖ = Real.exp v.re := by
    have hq_re (n : ℕ) : (q_z n v).re = a n + v.re := by simp [q_z]
    have hq_im (n : ℕ) : (q_z n v).im = v.im := by simp [q_z]
    have hq_left : Tendsto (fun n : ℕ => (q_z n v).re) (l : Filter ℕ) atBot := by
      simpa only [hq_re] using ha_left.atBot_add tendsto_const_nhds
    filter_upwards [(eventually_ge_atTop 1).filter_mono hl,
      (hs_zero v).eventually (tipWindow_nhds hδ hπ),
      (hs_zero v).eventually (Metric.ball_mem_nhds (0 : ℂ) ht_ext),
      hq_left.eventually (eventually_lt_atBot d.A),
      hq_left.eventually (eventually_le_atBot 0)] with n hn1 htw hst hA hle0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hs_pos : 0 < ‖s_z n v‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have hs_im : (s_z n v).im < 0 := by
      dsimp [s_z]; rw [Complex.exp_im, hq_im n]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt hv.2 hv.1)
    have hlog : Complex.log (s_z n v) = q_z n v :=
      Complex.log_exp (hq_im n ▸ hv.1) (by linarith only [hq_im n, hv.2, Real.pi_pos])
    have harg : (s_z n v).arg = v.im := by
      rw [← Complex.log_im, hlog, hq_im n]
    have hY_eq : s.Y (W_z n v) = U_z n v :=
      (htw.y_chart s.charts ⟨hq_im n ▸ hv.1.le, hq_im n ▸ hv.2.le⟩).trans
        (d.chart (q_z n v) ⟨hle0, ⟨hq_im n ▸ hv.1.le, by linarith only [hq_im n, hv.2, Real.pi_pos]⟩⟩ hA)
    have hns : (n : ℝ) * ‖s_z n v‖ = Real.exp v.re := by
      dsimp [s_z, q_z, a]
      rw [Complex.norm_exp, add_re, ofReal_re, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos,
        mul_inv_cancel_left₀ hn_pos.ne']
    exact ⟨hn1, htw, hs_pos, (mem_ball_zero_iff.mp hst).le, hs_im, harg, hlog, hY_eq, hns⟩
  -- Note: for `v.im ∈ (-π, 0)`, `-Real.sin v.im = |Real.sin v.im|`
  have hW_pow_neg (v : ℂ) (hv : v.im ∈ Ioo (-Real.pi) 0) :
      Tendsto (fun n : ℕ => ‖W_z n v‖ ^ n) (l : Filter ℕ)
        (𝓝 (Real.exp (2 * Real.sin s.δ * Real.exp v.re * |Real.sin v.im|))) := by
    have hsin_neg : Real.sin v.im < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hv.2 hv.1
    have heq : -2 * Real.sin s.δ * Real.exp v.re * Real.sin v.im =
        2 * Real.sin s.δ * Real.exp v.re * |Real.sin v.im| := by
      rw [abs_of_neg hsin_neg]; ring
    have h1 := (norm_weldingMobius_exp_pow_tendsto hδ hπ v).mono_left hl
    rw [heq] at h1
    refine h1.congr fun n => ?_
    have hq_eq' : q_z n v = -(Real.log (n : ℝ) : ℂ) + v := by dsimp [q_z, a]; simp
    dsimp [W_z, s_z]; rw [hq_eq']
  -- Three exterior sector sharp bounds
  have hext_mid : ∀ v : ℂ, v.im ∈ Icc (-Real.pi + 0.10) (-0.10) →
      ‖Δ v‖ ≤ C_ext * Real.exp (2 * Real.sin s.δ * Real.exp v.re * |Real.sin v.im|) *
        (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) := by
    intro v hv
    have hv_open : v.im ∈ Ioo (-Real.pi) 0 := ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
    have hrhs := ((hW_pow_neg v hv_open).const_mul C_ext).mul_const ((1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)))
    refine le_of_tendsto_of_tendsto (hlim_P v).norm hrhs ?_
    filter_upwards [hext_setup v hv_open] with n h
    obtain ⟨hn1, htw, hs_pos, hs_le, hs_im, harg, _, hY_eq, hns⟩ := h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hbd := (hext_bd n hn1 (s_z n v) hs_pos hs_le hs_im).1 (harg.symm ▸ hv)
    rw [hY_eq, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr htw.ne) n), hns] at hbd
    have hpow_c : (n : ℝ) ^ defectExponent s * (n : ℝ) ^ (-defectExponent s) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    dsimp only [P_z]; rw [norm_mul, norm_zoomScale s hn1]
    calc
      (n : ℝ) ^ defectExponent s * ‖juliaEval n (U_z n v) - koenigsCoeff s * koenigsField (koenigsMap d) (U_z n v)‖
        ≤ (n : ℝ) ^ defectExponent s * (C_ext * (n : ℝ) ^ (-defectExponent s) *
            (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) * ‖W_z n v‖ ^ n) :=
          mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hn_pos.le _)
      _ = C_ext * ((n : ℝ) ^ defectExponent s * (n : ℝ) ^ (-defectExponent s)) *
            ‖W_z n v‖ ^ n * (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) := by ring
      _ = C_ext * ‖W_z n v‖ ^ n * (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) := by rw [hpow_c, mul_one]
  have hext_right : ∀ v : ℂ, v.im ∈ Ioo (-0.10 : ℝ) 0 →
      ‖Δ v - upperFixedPoint⁻¹ * Δ (v - fullTurn)‖ ≤
        C_ext * Real.exp (2 * Real.sin s.δ * Real.exp v.re * |Real.sin v.im|) *
          (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) := by
    intro v hv
    have hv_open : v.im ∈ Ioo (-Real.pi) 0 := ⟨by linarith only [hv.1, Real.pi_gt_three], hv.2⟩
    have hA_lim : Tendsto (fun n => Complex.exp (-U_z n v)) (l : Filter ℕ) (𝓝 upperFixedPoint⁻¹) := by
      simpa only [Complex.exp_neg, upperFixedPoint_spec.fixed] using (hU_L v).neg.cexp
    have hlhs := ((hlim_P v).sub (hA_lim.mul (hlim_P (v - fullTurn)))).norm
    have hrhs := ((hW_pow_neg v hv_open).const_mul C_ext).mul_const ((1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)))
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [hext_setup v hv_open, (harg_zero v).eventually d.koenigs,
      (hU_L v).eventually (Metric.ball_mem_nhds upperFixedPoint hr_L)] with n h hkoen hUL
    obtain ⟨hn1, htw, hs_pos, hs_le, hs_im, harg, _, hY_eq, hns⟩ := h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hstep : U_z n (v - fullTurn) = Complex.exp (U_z n v) := by
      dsimp only [U_z]; rw [show q_z n (v - fullTurn) = q_z n v - fullTurn by dsimp [q_z]; ring]
      exact d.raw_step hkoen
    have hGres : residual (koenigsField (koenigsMap d)) (U_z n v) = 0 := (hr_L_sub hUL).2
    have hres_id : P_z n v - Complex.exp (-U_z n v) * P_z n (v - fullTurn) =
        -(zoomScale s n * residual (juliaEval n) (s.Y (W_z n v))) := by
      dsimp only [P_z]; rw [hstep, ← hY_eq]
      rw [residual] at hGres ⊢
      have hG1 : Complex.exp (-s.Y (W_z n v)) * koenigsField (koenigsMap d) (Complex.exp (s.Y (W_z n v))) =
          koenigsField (koenigsMap d) (s.Y (W_z n v)) := by rw [hY_eq]; exact sub_eq_zero.mp hGres
      linear_combination (zoomScale s n * koenigsCoeff s) * hG1
    have hbd := (hext_bd n hn1 (s_z n v) hs_pos hs_le hs_im).2.1 (harg.symm ▸ hv)
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr htw.ne) n), hns] at hbd
    have hpow_c : (n : ℝ) ^ defectExponent s * (n : ℝ) ^ (-defectExponent s) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    rw [hres_id, norm_neg, norm_mul, norm_zoomScale s hn1]
    calc
      (n : ℝ) ^ defectExponent s * ‖residual (juliaEval n) (s.Y (W_z n v))‖
        ≤ (n : ℝ) ^ defectExponent s * (C_ext * (n : ℝ) ^ (-defectExponent s) *
            (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) * ‖W_z n v‖ ^ n) :=
          mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hn_pos.le _)
      _ = C_ext * ((n : ℝ) ^ defectExponent s * (n : ℝ) ^ (-defectExponent s)) *
            ‖W_z n v‖ ^ n * (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) := by ring
      _ = C_ext * ‖W_z n v‖ ^ n * (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) := by rw [hpow_c, mul_one]
  have hext_left : ∀ v : ℂ, v.im ∈ Ioo (-Real.pi) (-Real.pi + 0.10) →
      ‖Δ v - upperFixedPoint * Δ (v + fullTurn)‖ ≤
        C_ext * Real.exp (2 * Real.sin s.δ * Real.exp v.re * |Real.sin v.im|) *
          (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) := by
    intro v hv
    have hv_open : v.im ∈ Ioo (-Real.pi) 0 := ⟨hv.1, by linarith only [hv.2, Real.pi_gt_three]⟩
    have hE_lim : Tendsto (fun n => Complex.exp (U_z n (v + fullTurn))) (l : Filter ℕ) (𝓝 upperFixedPoint) := by
      simpa only [upperFixedPoint_spec.fixed] using (hU_L (v + fullTurn)).cexp
    have hlhs := ((hlim_P v).sub (hE_lim.mul (hlim_P (v + fullTurn)))).norm
    have hrhs := ((hW_pow_neg v hv_open).const_mul C_ext).mul_const ((1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)))
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [hext_setup v hv_open, (harg_zero (v + fullTurn)).eventually d.koenigs,
      (hU_L (v + fullTurn)).eventually (Metric.ball_mem_nhds upperFixedPoint hr_L)] with n h hkoen hUL
    obtain ⟨hn1, htw, hs_pos, hs_le, hs_im, harg, hlog, _, hns⟩ := h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hq_plus : q_z n v + fullTurn = q_z n (v + fullTurn) := by dsimp [q_z]; ring
    have hstep : U_z n v = Complex.exp (U_z n (v + fullTurn)) := by
      have h1 := d.raw_step hkoen
      rw [show q_z n (v + fullTurn) - fullTurn = q_z n v by dsimp [q_z]; ring] at h1
      exact h1
    have hGres : residual (koenigsField (koenigsMap d)) (U_z n (v + fullTurn)) = 0 := (hr_L_sub hUL).2
    have hres_id : P_z n v - Complex.exp (U_z n (v + fullTurn)) * P_z n (v + fullTurn) =
        zoomScale s n * (Complex.exp (U_z n (v + fullTurn)) * residual (juliaEval n) (U_z n (v + fullTurn))) := by
      dsimp only [P_z]; rw [hstep, residual]
      have hG1 : koenigsField (koenigsMap d) (Complex.exp (U_z n (v + fullTurn))) =
          Complex.exp (U_z n (v + fullTurn)) * koenigsField (koenigsMap d) (U_z n (v + fullTurn)) := by
        have h1 : Complex.exp (-U_z n (v + fullTurn)) * koenigsField (koenigsMap d) (Complex.exp (U_z n (v + fullTurn))) =
            koenigsField (koenigsMap d) (U_z n (v + fullTurn)) := sub_eq_zero.mp hGres
        rw [← h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      have h2 : Complex.exp (U_z n (v + fullTurn)) *
            (Complex.exp (-U_z n (v + fullTurn)) * juliaEval n (Complex.exp (U_z n (v + fullTurn))) -
              juliaEval n (U_z n (v + fullTurn))) =
          juliaEval n (Complex.exp (U_z n (v + fullTurn))) -
            Complex.exp (U_z n (v + fullTurn)) * juliaEval n (U_z n (v + fullTurn)) := by
        rw [mul_sub, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      rw [hG1, h2]; ring
    have hbd := (hext_bd n hn1 (s_z n v) hs_pos hs_le hs_im).2.2 (harg.symm ▸ hv)
    rw [hlog, hq_plus, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr htw.ne) n), hns] at hbd
    have hpow_c : (n : ℝ) ^ defectExponent s * (n : ℝ) ^ (-defectExponent s) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    rw [hres_id, norm_mul, norm_zoomScale s hn1]
    calc
      (n : ℝ) ^ defectExponent s *
          ‖Complex.exp (U_z n (v + fullTurn)) * residual (juliaEval n) (U_z n (v + fullTurn))‖
        ≤ (n : ℝ) ^ defectExponent s * (C_ext * (n : ℝ) ^ (-defectExponent s) *
            (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) * ‖W_z n v‖ ^ n) :=
          mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hn_pos.le _)
      _ = C_ext * ((n : ℝ) ^ defectExponent s * (n : ℝ) ^ (-defectExponent s)) *
            ‖W_z n v‖ ^ n * (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) := by ring
      _ = C_ext * ‖W_z n v‖ ^ n * (1 + Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) := by rw [hpow_c, mul_one]
  exact ⟨hhol, hper, hleft_strip, hcore_lim, hres_lim, hext_mid, hext_right, hext_left⟩

/-- **Uniqueness of Subsequential Zoom Limits:**
Any two ultrafilter limits `l₁, l₂ ≤ atTop` of `zoomDefectSeq s d` coincide identically on `ℂ`,
proved via `flatProfile_zero` applied to `Q = Δ₁ - Δ₂`. -/
private theorem zoom_subseq_unique (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F))
    (l₁ l₂ : Ultrafilter ℕ) (hl₁ : (l₁ : Filter ℕ) ≤ atTop) (hl₂ : (l₂ : Filter ℕ) ≤ atTop)
    (v : ℂ) :
    germLim l₁ (zoomDefectSeq s d) v = germLim l₂ (zoomDefectSeq s d) v := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hsinδ : 0 < Real.sin s.δ := Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hsep_pos : 0 < tipSep s.δ := tipSep_pos hδ hπ
  have hα2 : tipLambda.re < 1 := tipLambda_re.2
  have hβ_half : 1 / 2 < beta upperFixedPoint - 1 - tipLambda.re := by
    linarith only [beta_upperFixedPoint_gt, hα2]
  have hγ_half : 1 / 2 < 3 / 2 - tipLambda.re := by linarith only [hα2]
  have hD_re := tipDifferencePeriod_bounds.1
  have hD_im := tipDifferencePeriod_im_tight
  obtain ⟨C_core, C_res, C_ext, hC_core, hC_res, hC_ext, hprops⟩ := zoom_subseq_limit_props s d
  obtain ⟨hhol₁, hper₁, hleft₁, hcore₁, hres₁, hext_m₁, hext_r₁, hext_l₁⟩ := hprops l₁ hl₁
  obtain ⟨hhol₂, hper₂, hleft₂, hcore₂, hres₂, hext_m₂, hext_r₂, hext_l₂⟩ := hprops l₂ hl₂
  let Δ₁ := germLim l₁ (zoomDefectSeq s d)
  let Δ₂ := germLim l₂ (zoomDefectSeq s d)
  let Q (z : ℂ) : ℂ := Δ₁ z - Δ₂ z
  have hQ_hol : Differentiable ℂ Q := hhol₁.sub hhol₂
  have hQ_per : ∀ z : ℂ, Q (z + tipPeriod) = Q z := fun z => by
    dsimp [Q, Δ₁, Δ₂]; rw [hper₁, hper₂]
  have hQ_left : ∃ B : ℝ, ∀ z : ℂ, z.re ≤ 0 → z.im ∈ Icc (-2 * Real.pi) Real.pi → ‖Q z‖ ≤ B := by
    obtain ⟨B₁, hB₁⟩ := hleft₁ 0 (-2 * Real.pi) Real.pi
    obtain ⟨B₂, hB₂⟩ := hleft₂ 0 (-2 * Real.pi) Real.pi
    refine ⟨B₁ + B₂, fun z hz hy => (norm_sub_le (Δ₁ z) (Δ₂ z)).trans (add_le_add (hB₁ z hz hy) (hB₂ z hz hy))⟩
  -- Core cancellation on `z.im ∈ [0.70, 2.40]`
  have hQ_core (z : ℂ) (hz : z.im ∈ Icc (0.70 : ℝ) 2.40) :
      ‖Q z‖ ≤ 2 * C_core * Real.exp (-z.re / 2) ∧
      ‖Q (z - fullTurn)‖ ≤ 2 * C_core * Real.exp (-z.re / 2) := by
    have hrp : (1 + Real.exp z.re) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)) ≤ Real.exp (-z.re / 2) := by
      have h := zoom_rpow_le_exp_neg_half (c := 1) (γ := beta upperFixedPoint - 1 - tipLambda.re) zero_lt_one hβ_half z.re
      simpa only [one_mul, Real.one_rpow, max_self] using h
    constructor
    · have h1 := (hcore₁ z hz).1
      have h2 := (hcore₂ z hz).1
      have htri : ‖Q z‖ ≤ ‖Δ₁ z - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * z)‖ +
          ‖Δ₂ z - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * z)‖ := by
        simpa only [sub_sub_sub_cancel_right] using
          norm_sub_le (Δ₁ z - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * z))
            (Δ₂ z - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * z))
      linarith only [htri, h1, h2, mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ 2 * C_core)]
    · have h1 := (hcore₁ z hz).2
      have h2 := (hcore₂ z hz).2
      have htri : ‖Q (z - fullTurn)‖ ≤
          ‖Δ₁ (z - fullTurn) - upperFixedPoint * leadingDefectCoeff s d * Complex.exp (defectComplexExp s * z)‖ +
          ‖Δ₂ (z - fullTurn) - upperFixedPoint * leadingDefectCoeff s d * Complex.exp (defectComplexExp s * z)‖ := by
        simpa only [sub_sub_sub_cancel_right] using
          norm_sub_le (Δ₁ (z - fullTurn) - upperFixedPoint * leadingDefectCoeff s d * Complex.exp (defectComplexExp s * z))
            (Δ₂ (z - fullTurn) - upperFixedPoint * leadingDefectCoeff s d * Complex.exp (defectComplexExp s * z))
      linarith only [htri, h1, h2, mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ 2 * C_core)]
  -- Residual decay for `Q` on `z.im ∈ [0, π]`
  let K_sep : ℝ := max 1 (tipSep s.δ ^ (-(3 / 2 - tipLambda.re)))
  have hK_sep : 0 < K_sep := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hQ_res (z : ℂ) (hz : z.im ∈ Icc (0 : ℝ) Real.pi) :
      ‖Q z - upperFixedPoint⁻¹ * Q (z - fullTurn)‖ ≤
        2 * C_res * K_sep * Real.exp (-2 * Real.sin s.δ * Real.exp z.re * Real.sin z.im) * Real.exp (-z.re / 2) := by
    have hrew : Q z - upperFixedPoint⁻¹ * Q (z - fullTurn) =
        (Δ₁ z - upperFixedPoint⁻¹ * Δ₁ (z - fullTurn)) - (Δ₂ z - upperFixedPoint⁻¹ * Δ₂ (z - fullTurn)) := by
      dsimp [Q]; ring
    rw [hrew]
    have htri := (norm_sub_le _ _).trans (add_le_add (hres₁ z hz) (hres₂ z hz))
    have hrp := zoom_rpow_le_exp_neg_half hsep_pos hγ_half z.re
    have h2 : 2 * C_res * Real.exp (-2 * Real.sin s.δ * Real.exp z.re * Real.sin z.im) *
          (1 + tipSep s.δ * Real.exp z.re) ^ (-(3 / 2 - tipLambda.re)) ≤
        2 * C_res * K_sep * Real.exp (-2 * Real.sin s.δ * Real.exp z.re * Real.sin z.im) * Real.exp (-z.re / 2) := by
      have hm := mul_le_mul_of_nonneg_left hrp
        (show 0 ≤ 2 * C_res * Real.exp (-2 * Real.sin s.δ * Real.exp z.re * Real.sin z.im) by positivity)
      dsimp [K_sep]; linarith only [hm]
    linarith only [htri, h2]
  -- Band bound on `z.im ∈ [0, π]`
  let C_c1 : ℝ := 2 * C_core * Real.exp 0.5
  let C_r1 : ℝ := 2 * C_res * K_sep
  let C_band : ℝ := max (C_c1) (max (‖upperFixedPoint⁻¹‖ * C_c1 + C_r1) (‖upperFixedPoint‖ * (C_c1 + C_r1)))
  have hC_band : 0 < C_band := lt_of_lt_of_le (by dsimp [C_c1]; positivity) (le_max_left _ _)
  have hQ_band (z : ℂ) (hz : z.im ∈ Icc (0 : ℝ) Real.pi) :
      ‖Q z‖ ≤ C_band * Real.exp (-z.re / 2) ∧ ‖Q (z - fullTurn)‖ ≤ C_band * Real.exp (-z.re / 2) := by
    have hres_le1 : ‖Q z - upperFixedPoint⁻¹ * Q (z - fullTurn)‖ ≤ C_r1 * Real.exp (-z.re / 2) := by
      have hsin_nn : 0 ≤ Real.sin z.im := Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2
      have hse_nn : 0 ≤ Real.sin s.δ * Real.exp z.re := by positivity
      have hexp_le1 : Real.exp (-2 * Real.sin s.δ * Real.exp z.re * Real.sin z.im) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have : 0 ≤ Real.sin s.δ * Real.exp z.re * Real.sin z.im := mul_nonneg hse_nn hsin_nn; linarith only [this])
      have h1 := hQ_res z hz
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le1 (by positivity : 0 ≤ 2 * C_res * K_sep))
        (Real.exp_pos (-z.re / 2)).le
      dsimp [C_r1]; linarith only [h1, h2]
    rcases le_or_gt z.im 0.70 with hlo | hmid_gt
    · -- `[0, 0.70]`: `z + D` has `Im ∈ [1.656, 2.377] ⊆ [0.70, 2.40]`
      have himD : (z + tipDifferencePeriod).im ∈ Icc (0.70 : ℝ) 2.40 :=
        ⟨by simp only [add_im]; linarith only [hz.1, hD_im.1], by simp only [add_im]; linarith only [hlo, hD_im.2]⟩
      have hsub_eq : Q (z - fullTurn) = Q (z + tipDifferencePeriod) := by
        rw [← hQ_per (z - fullTurn)]; congr 1; dsimp [tipDifferencePeriod]; ring
      have hreD : Real.exp (-(z + tipDifferencePeriod).re / 2) ≤ Real.exp 0.5 * Real.exp (-z.re / 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by simp only [add_re]; linarith only [hD_re.1])
      have hbd_sub : ‖Q (z - fullTurn)‖ ≤ C_c1 * Real.exp (-z.re / 2) := by
        rw [hsub_eq]
        exact (hQ_core _ himD).1.trans ((mul_le_mul_of_nonneg_left hreD (by positivity : 0 ≤ 2 * C_core)).trans_eq
          (by dsimp [C_c1]; ring))
      have hbd_main : ‖Q z‖ ≤ (‖upperFixedPoint⁻¹‖ * C_c1 + C_r1) * Real.exp (-z.re / 2) := by
        have hrew : Q z = upperFixedPoint⁻¹ * Q (z - fullTurn) + (Q z - upperFixedPoint⁻¹ * Q (z - fullTurn)) := by ring
        rw [hrew]
        have htri := norm_add_le (upperFixedPoint⁻¹ * Q (z - fullTurn)) (Q z - upperFixedPoint⁻¹ * Q (z - fullTurn))
        rw [norm_mul] at htri
        have hm := mul_le_mul_of_nonneg_left hbd_sub (norm_nonneg upperFixedPoint⁻¹)
        linarith only [htri, hm, hres_le1]
      exact ⟨hbd_main.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le),
        hbd_sub.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
    · rcases le_or_gt z.im 2.40 with hmid_le | hhi
      · have h1 := hQ_core z ⟨hmid_gt.le, hmid_le⟩
        have he1 : 1 ≤ Real.exp (0.5 : ℝ) := Real.one_le_exp (by norm_num)
        have hle : 2 * C_core ≤ C_band :=
          (le_mul_of_one_le_right (by positivity) he1).trans (le_max_left _ _)
        exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le),
          h1.2.trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)⟩
      · -- `(2.40, π]`: `z - D` has `Im ∈ [0.72, 1.49] ⊆ [0.70, 2.40]`
        have himD : (z - tipDifferencePeriod).im ∈ Icc (0.70 : ℝ) 2.40 :=
          ⟨by simp only [sub_im]; linarith only [hhi, hD_im.2],
           by simp only [sub_im]; linarith only [hz.2, hD_im.1, Real.pi_lt_d2]⟩
        have hmain_eq : Q z = Q ((z - tipDifferencePeriod) - fullTurn) := by
          rw [← hQ_per ((z - tipDifferencePeriod) - fullTurn)]; congr 1; dsimp [tipDifferencePeriod]; ring
        have hreD : Real.exp (-(z - tipDifferencePeriod).re / 2) ≤ Real.exp 0.5 * Real.exp (-z.re / 2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by simp only [sub_re]; linarith only [hD_re.2])
        have hbd_main : ‖Q z‖ ≤ C_c1 * Real.exp (-z.re / 2) := by
          rw [hmain_eq]
          exact (hQ_core _ himD).2.trans ((mul_le_mul_of_nonneg_left hreD (by positivity : 0 ≤ 2 * C_core)).trans_eq
            (by dsimp [C_c1]; ring))
        have hbd_sub : ‖Q (z - fullTurn)‖ ≤ (‖upperFixedPoint‖ * (C_c1 + C_r1)) * Real.exp (-z.re / 2) := by
          have hL_ne : upperFixedPoint ≠ 0 := upperFixedPoint_spec.ne_zero'
          have hrew : Q (z - fullTurn) = upperFixedPoint * (Q z - (Q z - upperFixedPoint⁻¹ * Q (z - fullTurn))) := by
            field_simp [hL_ne]; ring
          rw [hrew, norm_mul]
          have htri := (norm_sub_le _ _).trans (add_le_add hbd_main hres_le1)
          have hm := mul_le_mul_of_nonneg_left htri (norm_nonneg upperFixedPoint)
          linarith only [hm]
        exact ⟨hbd_main.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
          hbd_sub.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)⟩
  -- Exterior bound on `Q w` for `w.im ∈ Ioo (-π) 0` (cancelling the inhomogeneous term on both edge sectors!)
  let C_e1 : ℝ := max (2 * C_ext) (max (‖upperFixedPoint⁻¹‖ * C_c1 + 2 * C_ext) (‖upperFixedPoint‖ * C_c1 + 2 * C_ext))
  have hC_e1 : 0 < C_e1 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hQ_ext (w : ℂ) (hw : w.im ∈ Ioo (-Real.pi) 0) :
      ‖Q w‖ ≤ C_e1 * Real.exp (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|) * Real.exp (-w.re / 2) := by
    have hrp1 : (1 + Real.exp w.re) ^ (-(3 / 2 - tipLambda.re)) ≤ Real.exp (-w.re / 2) := by
      have h := zoom_rpow_le_exp_neg_half (c := 1) (γ := 3 / 2 - tipLambda.re) zero_lt_one hγ_half w.re
      simpa only [one_mul, Real.one_rpow, max_self] using h
    have hexp_ge1 : 1 ≤ Real.exp (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|) :=
      Real.one_le_exp (by positivity)
    rcases le_or_gt w.im (-Real.pi + 0.10) with hleft_le | hnot_left
    · rcases lt_or_eq_of_le hleft_le with hleft | heq_l
      · -- `w.im ∈ (-π, -π + 0.10)`: `w + fullTurn - D` has `Im ∈ (1.46, 1.59) ⊆ [0.70, 2.40]`
        have himD : (w + fullTurn - tipDifferencePeriod).im ∈ Icc (0.70 : ℝ) 2.40 := by
          rw [sub_im, add_im, fullTurn_im]
          exact ⟨by linarith only [hw.1, hD_im.2, Real.pi_gt_three], by linarith only [hleft, hD_im.1, Real.pi_lt_d2]⟩
        have hplus_eq : Q (w + fullTurn) = Q ((w + fullTurn - tipDifferencePeriod) - fullTurn) := by
          rw [← hQ_per ((w + fullTurn - tipDifferencePeriod) - fullTurn)]
          congr 1; dsimp [tipDifferencePeriod]; ring
        have hreD : Real.exp (-(w + fullTurn - tipDifferencePeriod).re / 2) ≤ Real.exp 0.5 * Real.exp (-w.re / 2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by simp only [sub_re, add_re, fullTurn_re]; linarith only [hD_re.2])
        have hbd_plus : ‖Q (w + fullTurn)‖ ≤ C_c1 * Real.exp (-w.re / 2) := by
          rw [hplus_eq]
          exact (hQ_core _ himD).2.trans ((mul_le_mul_of_nonneg_left hreD (by positivity : 0 ≤ 2 * C_core)).trans_eq
            (by dsimp [C_c1]; ring))
        have hbd_jump : ‖Q w - upperFixedPoint * Q (w + fullTurn)‖ ≤
            2 * C_ext * Real.exp (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|) * Real.exp (-w.re / 2) := by
          have hrew : Q w - upperFixedPoint * Q (w + fullTurn) =
              (Δ₁ w - upperFixedPoint * Δ₁ (w + fullTurn)) - (Δ₂ w - upperFixedPoint * Δ₂ (w + fullTurn)) := by
            dsimp [Q]; ring
          rw [hrew]
          have htri := (norm_sub_le _ _).trans (add_le_add (hext_l₁ w ⟨hw.1, hleft⟩) (hext_l₂ w ⟨hw.1, hleft⟩))
          have hm := mul_le_mul_of_nonneg_left hrp1
            (show 0 ≤ 2 * C_ext * Real.exp (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|) by positivity)
          linarith only [htri, hm]
        have hrew : Q w = upperFixedPoint * Q (w + fullTurn) + (Q w - upperFixedPoint * Q (w + fullTurn)) := by ring
        rw [hrew]
        have htri := norm_add_le (upperFixedPoint * Q (w + fullTurn)) (Q w - upperFixedPoint * Q (w + fullTurn))
        rw [norm_mul] at htri
        have h1 : ‖upperFixedPoint‖ * ‖Q (w + fullTurn)‖ ≤
            ‖upperFixedPoint‖ * C_c1 * Real.exp (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|) * Real.exp (-w.re / 2) := by
          have ha := mul_le_mul_of_nonneg_left hbd_plus (norm_nonneg upperFixedPoint)
          have hb := le_mul_of_one_le_right (by positivity : 0 ≤ ‖upperFixedPoint‖ * C_c1) hexp_ge1
          have hc := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-w.re / 2)).le
          linarith only [ha, hc]
        have hle_c : ‖upperFixedPoint‖ * C_c1 + 2 * C_ext ≤ C_e1 :=
          (le_max_right _ _).trans (le_max_right _ _)
        have hcomb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_c
          (Real.exp_pos (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|)).le) (Real.exp_pos (-w.re / 2)).le
        linarith only [htri, h1, hbd_jump, hcomb]
      · -- `w.im = -π + 0.10` lies in central sector
        have hmid : w.im ∈ Icc (-Real.pi + 0.10) (-0.10) := ⟨heq_l.ge, by linarith only [heq_l, Real.pi_gt_three]⟩
        have htri := (norm_sub_le (Δ₁ w) (Δ₂ w)).trans (add_le_add (hext_m₁ w hmid) (hext_m₂ w hmid))
        have hm := mul_le_mul_of_nonneg_left hrp1
          (show 0 ≤ 2 * C_ext * Real.exp (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|) by positivity)
        have hle_c : 2 * C_ext ≤ C_e1 := le_max_left _ _
        have hcomb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_c
          (Real.exp_pos (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|)).le) (Real.exp_pos (-w.re / 2)).le
        linarith only [htri, hm, hcomb]
    · rcases le_or_gt w.im (-0.10) with hmid_le | hright
      · have hmid : w.im ∈ Icc (-Real.pi + 0.10) (-0.10) := ⟨hnot_left.le, hmid_le⟩
        have htri := (norm_sub_le (Δ₁ w) (Δ₂ w)).trans (add_le_add (hext_m₁ w hmid) (hext_m₂ w hmid))
        have hm := mul_le_mul_of_nonneg_left hrp1
          (show 0 ≤ 2 * C_ext * Real.exp (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|) by positivity)
        have hle_c : 2 * C_ext ≤ C_e1 := le_max_left _ _
        have hcomb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_c
          (Real.exp_pos (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|)).le) (Real.exp_pos (-w.re / 2)).le
        linarith only [htri, hm, hcomb]
      · -- `w.im ∈ (-0.10, 0)`: `w + D` has `Im ∈ (1.55, 1.68) ⊆ [0.70, 2.40]`
        have himD : (w + tipDifferencePeriod).im ∈ Icc (0.70 : ℝ) 2.40 :=
          ⟨by simp only [add_im]; linarith only [hright, hD_im.1], by simp only [add_im]; linarith only [hw.2, hD_im.2]⟩
        have hsub_eq : Q (w - fullTurn) = Q (w + tipDifferencePeriod) := by
          rw [← hQ_per (w - fullTurn)]; congr 1; dsimp [tipDifferencePeriod]; ring
        have hreD : Real.exp (-(w + tipDifferencePeriod).re / 2) ≤ Real.exp 0.5 * Real.exp (-w.re / 2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by simp only [add_re]; linarith only [hD_re.1])
        have hbd_sub : ‖Q (w - fullTurn)‖ ≤ C_c1 * Real.exp (-w.re / 2) := by
          rw [hsub_eq]
          exact (hQ_core _ himD).1.trans ((mul_le_mul_of_nonneg_left hreD (by positivity : 0 ≤ 2 * C_core)).trans_eq
            (by dsimp [C_c1]; ring))
        have hbd_jump : ‖Q w - upperFixedPoint⁻¹ * Q (w - fullTurn)‖ ≤
            2 * C_ext * Real.exp (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|) * Real.exp (-w.re / 2) := by
          have hrew : Q w - upperFixedPoint⁻¹ * Q (w - fullTurn) =
              (Δ₁ w - upperFixedPoint⁻¹ * Δ₁ (w - fullTurn)) - (Δ₂ w - upperFixedPoint⁻¹ * Δ₂ (w - fullTurn)) := by
            dsimp [Q]; ring
          rw [hrew]
          have htri := (norm_sub_le _ _).trans (add_le_add (hext_r₁ w ⟨hright, hw.2⟩) (hext_r₂ w ⟨hright, hw.2⟩))
          have hm := mul_le_mul_of_nonneg_left hrp1
            (show 0 ≤ 2 * C_ext * Real.exp (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|) by positivity)
          linarith only [htri, hm]
        have hrew : Q w = upperFixedPoint⁻¹ * Q (w - fullTurn) + (Q w - upperFixedPoint⁻¹ * Q (w - fullTurn)) := by ring
        rw [hrew]
        have htri := norm_add_le (upperFixedPoint⁻¹ * Q (w - fullTurn)) (Q w - upperFixedPoint⁻¹ * Q (w - fullTurn))
        rw [norm_mul] at htri
        have h1 : ‖upperFixedPoint⁻¹‖ * ‖Q (w - fullTurn)‖ ≤
            ‖upperFixedPoint⁻¹‖ * C_c1 * Real.exp (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|) * Real.exp (-w.re / 2) := by
          have ha := mul_le_mul_of_nonneg_left hbd_sub (norm_nonneg upperFixedPoint⁻¹)
          have hb := le_mul_of_one_le_right (by positivity : 0 ≤ ‖upperFixedPoint⁻¹‖ * C_c1) hexp_ge1
          have hc := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-w.re / 2)).le
          linarith only [ha, hc]
        have hle_c : ‖upperFixedPoint⁻¹‖ * C_c1 + 2 * C_ext ≤ C_e1 :=
          (le_max_left _ _).trans (le_max_right _ _)
        have hcomb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_c
          (Real.exp_pos (2 * Real.sin s.δ * Real.exp w.re * |Real.sin w.im|)).le) (Real.exp_pos (-w.re / 2)).le
        linarith only [htri, h1, hbd_jump, hcomb]
  -- Apply `flatProfile_zero` to `Q`
  let C_fp : ℝ := max C_band (max C_r1 C_e1)
  have hC_fp : 0 < C_fp := lt_of_lt_of_le hC_band (le_max_left _ _)
  have hQz : Q v = 0 := by
    apply flatProfile_zero hC_fp hQ_hol hQ_per hQ_left (z := v)
    · intro z hz
      exact ⟨(hQ_band z hz).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
        (hQ_band z hz).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
    · intro z hz
      have hjump_open (z' : ℂ) (hz' : z'.im ∈ Ioo (0 : ℝ) Real.pi) :
          ‖Q z' - upperFixedPoint⁻¹ * Q (z' - fullTurn)‖ * ‖Q (conj z')‖ ≤
            (C_fp * Real.exp (-z'.re / 2)) ^ 2 := by
        have hcz_in : (conj z').im ∈ Ioo (-Real.pi) 0 := by
          rw [conj_im]; exact ⟨by linarith only [hz'.2], by linarith only [hz'.1]⟩
        have h1 := hQ_res z' ⟨hz'.1.le, hz'.2.le⟩
        have h2 := hQ_ext (conj z') hcz_in
        rw [conj_re, conj_im, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hz'.1.le hz'.2.le)] at h2
        have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        have hcancel : Real.exp (-2 * Real.sin s.δ * Real.exp z'.re * Real.sin z'.im) *
            Real.exp (2 * Real.sin s.δ * Real.exp z'.re * Real.sin z'.im) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have hprod_eq : (2 * C_res * K_sep * Real.exp (-2 * Real.sin s.δ * Real.exp z'.re * Real.sin z'.im) * Real.exp (-z'.re / 2)) *
            (C_e1 * Real.exp (2 * Real.sin s.δ * Real.exp z'.re * Real.sin z'.im) * Real.exp (-z'.re / 2)) =
            (C_r1 * Real.exp (-z'.re / 2)) * (C_e1 * Real.exp (-z'.re / 2)) := by
          dsimp [C_r1]
          calc
            _ = (2 * C_res * K_sep * Real.exp (-z'.re / 2)) * (C_e1 * Real.exp (-z'.re / 2)) *
                  (Real.exp (-2 * Real.sin s.δ * Real.exp z'.re * Real.sin z'.im) *
                    Real.exp (2 * Real.sin s.δ * Real.exp z'.re * Real.sin z'.im)) := by ring
            _ = _ := by rw [hcancel, mul_one]
        rw [hprod_eq] at hmul
        rw [sq]
        have hr1_le : C_r1 * Real.exp (-z'.re / 2) ≤ C_fp * Real.exp (-z'.re / 2) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
        have he1_le : C_e1 * Real.exp (-z'.re / 2) ≤ C_fp * Real.exp (-z'.re / 2) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
        exact hmul.trans (mul_le_mul hr1_le he1_le (by positivity) (by positivity))
      -- Extend from `Ioo 0 π` to `Icc 0 π` by continuity
      let zk (k : ℕ) : ℂ := ((z.re : ℂ) +
        (((1 - 1 / ((k : ℝ) + 2)) * z.im + (1 / ((k : ℝ) + 2)) * (Real.pi / 2) : ℝ) : ℂ) * I)
      have hzk_in (k : ℕ) : (zk k).im ∈ Ioo (0 : ℝ) Real.pi := by
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        have hk1 : 1 / ((k : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith only [Nat.cast_nonneg (α := ℝ) k]
        simp only [zk, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
        exact ⟨by nlinarith only [hk, hk1, hz.1, Real.pi_pos], by nlinarith only [hk, hk1, hz.2, Real.pi_pos]⟩
      have hzk_tend : Tendsto zk atTop (𝓝 z) := by
        have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            (fun k => by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring)
        have him_t : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 2)) * z.im + (1 / ((k : ℝ) + 2)) * (Real.pi / 2))
            atTop (𝓝 z.im) := by
          simpa only [sub_zero, one_mul, zero_mul, add_zero] using
            (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const z.im).add (h0.mul_const (Real.pi / 2))
        simpa only [Complex.re_add_im] using
          (tendsto_const_nhds (x := (z.re : ℂ))).add ((Complex.continuous_ofReal.continuousAt.tendsto.comp him_t).mul_const I)
      have hQ_cont : Continuous Q := hQ_hol.continuous
      have hlhs_t : Tendsto (fun k => ‖Q (zk k) - upperFixedPoint⁻¹ * Q (zk k - fullTurn)‖ * ‖Q (conj (zk k))‖) atTop
          (𝓝 (‖Q z - upperFixedPoint⁻¹ * Q (z - fullTurn)‖ * ‖Q (conj z)‖)) :=
        (((hQ_cont.continuousAt.tendsto.comp hzk_tend).sub
          ((hQ_cont.continuousAt.tendsto.comp (hzk_tend.sub tendsto_const_nhds)).const_mul _)).norm).mul
          ((hQ_cont.continuousAt.tendsto.comp (Complex.continuous_conj.continuousAt.tendsto.comp hzk_tend)).norm)
      exact le_of_tendsto hlhs_t (Eventually.of_forall fun k => by
        have h := hjump_open (zk k) (hzk_in k)
        have hre : (zk k).re = z.re := by simp [zk]
        rwa [hre] at h)
  exact sub_eq_zero.mp hQz

/-! ## Section 3: Canonical `zoomLimit` (`Δ`), `zoomResidual` (`R`), Full-Sequence Convergence, and All Structural Properties -/

/-- Canonical unique entire `tipPeriod`-periodic zoom limit `Δ : ℂ → ℂ` of `zoomDefectSeq s d`. -/
def zoomLimit (s : WeldSystem) (d : TipForm (stripLift upperFixedPoint s.F)) : ℂ → ℂ :=
  germLim (Ultrafilter.of atTop) (zoomDefectSeq s d)

/-- Canonical zoom residual `R(v) := Δ(v) - L⁻¹ * Δ(v - fullTurn)`. -/
def zoomResidual (s : WeldSystem) (d : TipForm (stripLift upperFixedPoint s.F)) (v : ℂ) : ℂ :=
  zoomLimit s d v - upperFixedPoint⁻¹ * zoomLimit s d (v - fullTurn)

theorem zoomLimit_differentiable (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    Differentiable ℂ (zoomLimit s d) := by
  obtain ⟨_, _, _, _, _, _, hprops⟩ := zoom_subseq_limit_props s d
  exact (hprops (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)).1

theorem zoomLimit_periodic (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (v : ℂ) :
    zoomLimit s d (v + tipPeriod) = zoomLimit s d v := by
  obtain ⟨_, _, _, _, _, _, hprops⟩ := zoom_subseq_limit_props s d
  exact (hprops (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)).2.1 v

theorem zoomResidual_differentiable (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    Differentiable ℂ (zoomResidual s d) :=
  (zoomLimit_differentiable s d).sub
    (((zoomLimit_differentiable s d).comp (differentiable_id.sub (differentiable_const fullTurn))).const_mul _)

theorem zoomResidual_periodic (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (v : ℂ) :
    zoomResidual s d (v + tipPeriod) = zoomResidual s d v := by
  unfold zoomResidual
  rw [zoomLimit_periodic, show v + tipPeriod - fullTurn = (v - fullTurn) + tipPeriod by ring,
    zoomLimit_periodic]

/-- Uniform boundedness of `zoomLimit s d` on every left half-strip `{v | v.re ≤ R ∧ v.im ∈ [a, b]}`. -/
theorem zoomLimit_left_strip_bounded (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (R a b : ℝ) :
    ∃ B : ℝ, ∀ v : ℂ, v.re ≤ R → v.im ∈ Icc a b → ‖zoomLimit s d v‖ ≤ B := by
  obtain ⟨_, _, _, _, _, _, hprops⟩ := zoom_subseq_limit_props s d
  exact (hprops (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)).2.2.1 R a b

/-- Uniform boundedness of `zoomLimit s d` on `{v | v.re ≤ 0 ∧ v.im ∈ [a, b]}`. -/
theorem zoomLimit_left_bounded (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (a b : ℝ) :
    ∃ B : ℝ, ∀ v : ℂ, v.re ≤ 0 → v.im ∈ Icc a b → ‖zoomLimit s d v‖ ≤ B :=
  zoomLimit_left_strip_bounded s d 0 a b

/-- Pointwise convergence along the FULL sequence `atTop`:
`zoomDefectSeq s d n v → zoomLimit s d v` for every `v : ℂ`. -/
theorem zoomDefectSeq_tendsto_pointwise (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (v : ℂ) :
    Tendsto (fun n : ℕ => zoomDefectSeq s d n v) atTop (𝓝 (zoomLimit s d v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ n : ℕ in atTop, ε ≤ dist (zoomDefectSeq s d n v) (zoomLimit s d v) := by
    rw [Filter.Frequently]
    intro hev
    exact hnot (hev.mono fun n hn => not_le.mp hn)
  have hne : (atTop ⊓ 𝓟 {n : ℕ | ε ≤ dist (zoomDefectSeq s d n v) (zoomLimit s d v)}).NeBot := by
    rwa [← Filter.frequently_iff_neBot]
  let l : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {n : ℕ | ε ≤ dist (zoomDefectSeq s d n v) (zoomLimit s d v)})
  have hl_top : (l : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hl_far : ∀ᶠ n : ℕ in (l : Filter ℕ), ε ≤ dist (zoomDefectSeq s d n v) (zoomLimit s d v) :=
    (Ultrafilter.of_le _).trans inf_le_right (Filter.mem_principal_self _)
  have hlim_l : Tendsto (fun n : ℕ => zoomDefectSeq s d n v) (l : Filter ℕ) (𝓝 (zoomLimit s d v)) := by
    have h1 := (zoomDefectSeq_germBound s d l hl_top v).tendsto_const
    rwa [zoom_subseq_unique s d l (Ultrafilter.of atTop) hl_top (Ultrafilter.of_le atTop) v] at h1
  have hnear : ∀ᶠ n : ℕ in (l : Filter ℕ), dist (zoomDefectSeq s d n v) (zoomLimit s d v) < ε :=
    Metric.tendsto_nhds.mp hlim_l ε hε
  obtain ⟨n, h1, h2⟩ := (hl_far.and hnear).exists
  linarith only [h1, h2]

/-- **Full-Sequence Locally Uniform Convergence (`zoomDefectSeq_tendsto`):**
`zoomDefectSeq s d n` converges locally uniformly on all of `ℂ` to `zoomLimit s d`. -/
theorem zoomDefectSeq_tendsto (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    TendstoLocallyUniformly (fun n v => zoomDefectSeq s d n v) (zoomLimit s d) atTop := by
  rw [← tendstoLocallyUniformlyOn_univ, Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _
  obtain ⟨r, hr, C, hC⟩ := zoomDefectSeq_locally_bounded s d x
  let s_r : ℝ := r / 2
  have hs_r : 0 < s_r := half_pos hr
  have hsub : ball x s_r ⊆ ball x r := ball_subset_ball (half_le_self hr.le)
  let K : ℝ := max C 1 / s_r
  have hK : 0 < K := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hs_r
  have hLip_n : ∀ᶠ n : ℕ in atTop, ∀ z ∈ ball x s_r, ∀ w ∈ ball x s_r,
      dist (zoomDefectSeq s d n z) (zoomDefectSeq s d n w) ≤ K * dist z w := by
    filter_upwards [hC] with n hn z hz w hw
    have hderiv (u : ℂ) (hu : u ∈ ball x s_r) : ‖deriv (zoomDefectSeq s d n) u‖ ≤ K := by
      have hcb : closedBall u s_r ⊆ ball x r := closedBall_subset_ball' (by dsimp [s_r] at hu ⊢; linarith only [mem_ball.mp hu])
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs_r (hn.1.diffContOnCl_ball hcb)
        (fun ζ hζ => (hn.2 ζ (hcb (sphere_subset_closedBall hζ))).trans (le_max_left _ _))
    have hL := (convex_ball x s_r).norm_image_sub_le_of_norm_deriv_le
      (fun a ha => hn.1.differentiableAt (isOpen_ball.mem_nhds (hsub ha))) hderiv hw hz
    simpa only [dist_eq_norm] using hL
  have hLip_lim (z : ℂ) (hz : z ∈ ball x s_r) (w : ℂ) (hw : w ∈ ball x s_r) :
      dist (zoomLimit s d z) (zoomLimit s d w) ≤ K * dist z w :=
    le_of_tendsto ((zoomDefectSeq_tendsto_pointwise s d z).dist (zoomDefectSeq_tendsto_pointwise s d w))
      (hLip_n.mono fun _ hn => hn z hz w hw)
  let δ : ℝ := min s_r (ε / (3 * K))
  have hδ : 0 < δ := lt_min hs_r (div_pos hε (by positivity))
  refine ⟨ball x δ, nhdsWithin_le_nhds (ball_mem_nhds x hδ), ?_⟩
  filter_upwards [hLip_n, Metric.tendsto_nhds.mp (zoomDefectSeq_tendsto_pointwise s d x) (ε / 3) (by positivity)]
    with n hn hx y hy
  have hy_s : y ∈ ball x s_r := ball_subset_ball (min_le_left _ _) hy
  have hKy : K * dist y x < ε / 3 := by
    have h1 : dist y x < ε / (3 * K) := (mem_ball.mp hy).trans_le (min_le_right _ _)
    calc
      K * dist y x < K * (ε / (3 * K)) := mul_lt_mul_of_pos_left h1 hK
      _ = ε / 3 := by field_simp [hK.ne']
  have h1 := hLip_lim y hy_s x (mem_ball_self hs_r)
  have h2 := hn y hy_s x (mem_ball_self hs_r)
  have h3 := dist_triangle (zoomLimit s d y) (zoomLimit s d x) (zoomDefectSeq s d n y)
  have h4 := dist_triangle (zoomLimit s d x) (zoomDefectSeq s d n x) (zoomDefectSeq s d n y)
  rw [dist_comm (zoomLimit s d x) (zoomDefectSeq s d n x), dist_comm (zoomDefectSeq s d n x) (zoomDefectSeq s d n y)] at h4
  linarith only [hKy, hx, h1, h2, h3, h4]

/-- Full-sequence locally uniform convergence of `zoomResidualSeq s d` to `zoomResidual s d`. -/
theorem zoomResidualSeq_tendsto (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    TendstoLocallyUniformly (fun n v => zoomResidualSeq s d n v) (zoomResidual s d) atTop := by
  rw [← tendstoLocallyUniformlyOn_univ, Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _
  have hmain := (Metric.tendstoLocallyUniformlyOn_iff.mp (tendstoLocallyUniformlyOn_univ.mpr (zoomDefectSeq_tendsto s d)))
  obtain ⟨t₁, ht₁, h1⟩ := hmain (ε / 2) (half_pos hε) x (mem_univ x)
  let c_L : ℝ := ‖upperFixedPoint⁻¹‖ + 1
  have hc_L : 0 < c_L := by dsimp [c_L]; positivity
  obtain ⟨t₂, ht₂, h2⟩ := hmain (ε / (2 * c_L)) (div_pos hε (by positivity)) (x - fullTurn) (mem_univ _)
  have ht₂' : (fun v : ℂ => v - fullTurn) ⁻¹' t₂ ∈ 𝓝[univ] x := by
    rw [nhdsWithin_univ] at ht₂ ⊢
    exact ((continuous_id.sub continuous_const).continuousAt (x := x)).preimage_mem_nhds ht₂
  refine ⟨t₁ ∩ ((fun v : ℂ => v - fullTurn) ⁻¹' t₂), inter_mem ht₁ ht₂', ?_⟩
  filter_upwards [h1, h2] with n hn1 hn2 y hy
  have ha := hn1 y hy.1
  have hb := hn2 (y - fullTurn) hy.2
  rw [dist_eq_norm] at ha hb ⊢
  have hrew : zoomResidual s d y - zoomResidualSeq s d n y =
      (zoomLimit s d y - zoomDefectSeq s d n y) -
        upperFixedPoint⁻¹ * (zoomLimit s d (y - fullTurn) - zoomDefectSeq s d n (y - fullTurn)) := by
    dsimp [zoomResidual, zoomResidualSeq]; ring
  rw [hrew]
  have htri := norm_sub_le (zoomLimit s d y - zoomDefectSeq s d n y)
    (upperFixedPoint⁻¹ * (zoomLimit s d (y - fullTurn) - zoomDefectSeq s d n (y - fullTurn)))
  rw [norm_mul] at htri
  have hmul : ‖upperFixedPoint⁻¹‖ * ‖zoomLimit s d (y - fullTurn) - zoomDefectSeq s d n (y - fullTurn)‖ < ε / 2 := by
    have hL_le : ‖upperFixedPoint⁻¹‖ ≤ c_L := by dsimp [c_L]; linarith
    calc
      ‖upperFixedPoint⁻¹‖ * ‖zoomLimit s d (y - fullTurn) - zoomDefectSeq s d n (y - fullTurn)‖
        ≤ c_L * ‖zoomLimit s d (y - fullTurn) - zoomDefectSeq s d n (y - fullTurn)‖ :=
          mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)
      _ < c_L * (ε / (2 * c_L)) := mul_lt_mul_of_pos_left hb hc_L
      _ = ε / 2 := by field_simp [hc_L.ne']
  linarith only [htri, ha, hmul]

/-- Full-sequence convergence in raw tip coordinates `d.raw (-log n + v)` (used in
`ExactGrowthRate.lean` Step 3 to identify `n^{λ + m₀ μ₁} f_n(Y(W(s/n))) → Δ(log s)`). -/
theorem zoomDefectSeq_raw_tendsto (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (v : ℂ) :
    Tendsto (fun n : ℕ => zoomScale s n *
        (juliaEval n (d.raw (-(Real.log (n : ℝ) : ℂ) + v)) -
          koenigsCoeff s * koenigsField (koenigsMap d) (d.raw (-(Real.log (n : ℝ) : ℂ) + v))))
      atTop (𝓝 (zoomLimit s d v)) := by
  let s_n (n : ℕ) : ℂ := Complex.exp (-(Real.log (n : ℝ) : ℂ) + v)
  have hs_zero : Tendsto s_n atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h1 : Tendsto (fun n : ℕ => Real.exp (-Real.log (n : ℝ) + v.re)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atBot_add tendsto_const_nhds)
    refine h1.congr fun n => ?_
    dsimp [s_n]; rw [Complex.norm_exp, add_re, neg_re, ofReal_re]
  have hc0 : Tendsto (fun n : ℕ => d.corr (s_n n)) atTop (𝓝 0) := by
    simpa only [d.corr_zero] using d.corr_hol.continuousAt.tendsto.comp hs_zero
  have hxc : Tendsto (fun n : ℕ => v + d.corr (s_n n)) atTop (𝓝 v) := by
    simpa only [add_zero] using tendsto_const_nhds.add hc0
  have hlim := (zoomDefectSeq_tendsto s d).tendsto_comp
    ((zoomLimit_differentiable s d).continuous.continuousAt) hxc
  refine hlim.congr' ?_
  filter_upwards [hs_zero.eventually (d.unitHol.continuousAt.eventually_ne d.unit)] with n hn
  dsimp only [zoomDefectSeq]
  rw [d.raw_flat hn, add_assoc]

/-- Full-sequence convergence of the rescaled Julia residual in straightened coordinates:
`-(zoomScale s n * residual (juliaEval n) (d.flat (-log n + v))) → zoomResidual s d v`
(used in `HarmonicOscillation.lean` Step 4A). -/
theorem zoom_neg_residual_flat_tendsto (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (v : ℂ) :
    Tendsto (fun n : ℕ => -(zoomScale s n * residual (juliaEval n) (d.flat (-(Real.log (n : ℝ) : ℂ) + v))))
      atTop (𝓝 (zoomResidual s d v)) := by
  obtain ⟨hG_ana, _, _, hG_res⟩ := koenigsField_spec d
  obtain ⟨r_L, hr_L, hr_L_sub⟩ := Metric.mem_nhds_iff.mp (hG_ana.eventually_analyticAt.and hG_res)
  have hq_left : Tendsto (fun n : ℕ => -Real.log (n : ℝ) + v.re) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atBot_add tendsto_const_nhds
  have hpow_g : Tendsto (fun n : ℕ => Complex.exp (tipLambda * (-(Real.log (n : ℝ) : ℂ) + v)) * d.g 0) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => Complex.exp (tipLambda * (-(Real.log (n : ℝ) : ℂ) + v))) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have heq : (fun n : ℕ => ‖Complex.exp (tipLambda * (-(Real.log (n : ℝ) : ℂ) + v))‖) =
          fun n : ℕ => Real.exp (tipLambda.re * (-Real.log (n : ℝ) + v.re) + -(tipLambda.im * v.im)) := by
        ext n; rw [Complex.norm_exp, mul_re]; simp only [add_re, neg_re, ofReal_re, add_im, neg_im, ofReal_im, neg_zero, zero_add, sub_eq_add_neg]
      rw [heq]; exact Real.tendsto_exp_atBot.comp ((hq_left.const_mul_atBot tipLambda_re_pos).atBot_add tendsto_const_nhds)
    simpa only [zero_mul] using h0.mul_const (d.g 0)
  have hflat_L : Tendsto (fun n : ℕ => d.flat (-(Real.log (n : ℝ) : ℂ) + v)) atTop (𝓝 upperFixedPoint) := by
    simpa only [d.base] using d.hol.continuousAt.tendsto.comp hpow_g
  have hA_lim : Tendsto (fun n : ℕ => Complex.exp (-d.flat (-(Real.log (n : ℝ) : ℂ) + v))) atTop (𝓝 upperFixedPoint⁻¹) := by
    simpa only [Complex.exp_neg, upperFixedPoint_spec.fixed] using hflat_L.neg.cexp
  have hlim := (zoomDefectSeq_tendsto_pointwise s d v).sub (hA_lim.mul (zoomDefectSeq_tendsto_pointwise s d (v - fullTurn)))
  refine hlim.congr' ?_
  filter_upwards [hpow_g.eventually d.koenigs, hflat_L.eventually (Metric.ball_mem_nhds upperFixedPoint hr_L)] with n hkoen hflL
  have hfl_step : d.flat (-(Real.log (n : ℝ) : ℂ) + (v - fullTurn)) =
      Complex.exp (d.flat (-(Real.log (n : ℝ) : ℂ) + v)) := by
    dsimp only [TipForm.flat]
    rw [show -(Real.log (n : ℝ) : ℂ) + (v - fullTurn) = (-(Real.log (n : ℝ) : ℂ) + v) - fullTurn by ring,
      mul_sub, Complex.exp_sub, tipLambda_turn, Complex.exp_sub, exp_fullTurn, upperFixedPoint_spec.fixed]
    have hrew : Complex.exp (tipLambda * (-(Real.log (n : ℝ) : ℂ) + v)) / (1 / upperFixedPoint) * d.g 0 =
        upperFixedPoint * (Complex.exp (tipLambda * (-(Real.log (n : ℝ) : ℂ) + v)) * d.g 0) := by
      rw [div_div_eq_mul_div, div_one]; ring
    rw [hrew]; exact hkoen.symm
  have hGres : residual (koenigsField (koenigsMap d)) (d.flat (-(Real.log (n : ℝ) : ℂ) + v)) = 0 :=
    (hr_L_sub hflL).2
  dsimp only [zoomDefectSeq]; rw [hfl_step]
  rw [residual] at hGres ⊢
  have hG1 : Complex.exp (-d.flat (-(Real.log (n : ℝ) : ℂ) + v)) *
        koenigsField (koenigsMap d) (Complex.exp (d.flat (-(Real.log (n : ℝ) : ℂ) + v))) =
      koenigsField (koenigsMap d) (d.flat (-(Real.log (n : ℝ) : ℂ) + v)) := sub_eq_zero.mp hGres
  linear_combination (zoomScale s n * koenigsCoeff s) * hG1

/-- Full-sequence convergence of the rescaled Julia residual in raw tip coordinates:
`-(zoomScale s n * residual (juliaEval n) (d.raw (-log n + v))) → zoomResidual s d v`. -/
theorem zoom_neg_residual_raw_tendsto (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) (v : ℂ) :
    Tendsto (fun n : ℕ => -(zoomScale s n * residual (juliaEval n) (d.raw (-(Real.log (n : ℝ) : ℂ) + v))))
      atTop (𝓝 (zoomResidual s d v)) := by
  obtain ⟨hG_ana, _, _, hG_res⟩ := koenigsField_spec d
  obtain ⟨r_L, hr_L, hr_L_sub⟩ := Metric.mem_nhds_iff.mp (hG_ana.eventually_analyticAt.and hG_res)
  let s_n (n : ℕ) : ℂ := Complex.exp (-(Real.log (n : ℝ) : ℂ) + v)
  have hq_left : Tendsto (fun n : ℕ => -Real.log (n : ℝ) + v.re) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atBot_add tendsto_const_nhds
  have hs_zero : Tendsto s_n atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (Real.tendsto_exp_atBot.comp hq_left).congr fun n => ?_
    dsimp [s_n]; rw [Complex.norm_exp, add_re, neg_re, ofReal_re]
  have harg : Tendsto (fun n : ℕ => Complex.exp (tipLambda * (-(Real.log (n : ℝ) : ℂ) + v)) * d.g (s_n n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => Complex.exp (tipLambda * (-(Real.log (n : ℝ) : ℂ) + v))) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have heq : (fun n : ℕ => ‖Complex.exp (tipLambda * (-(Real.log (n : ℝ) : ℂ) + v))‖) =
          fun n : ℕ => Real.exp (tipLambda.re * (-Real.log (n : ℝ) + v.re) + -(tipLambda.im * v.im)) := by
        ext n; rw [Complex.norm_exp, mul_re]; simp only [add_re, neg_re, ofReal_re, add_im, neg_im, ofReal_im, neg_zero, zero_add, sub_eq_add_neg]
      rw [heq]; exact Real.tendsto_exp_atBot.comp ((hq_left.const_mul_atBot tipLambda_re_pos).atBot_add tendsto_const_nhds)
    simpa only [zero_mul] using h0.mul (d.unitHol.continuousAt.tendsto.comp hs_zero)
  have hraw_L : Tendsto (fun n : ℕ => d.raw (-(Real.log (n : ℝ) : ℂ) + v)) atTop (𝓝 upperFixedPoint) := by
    simpa only [d.base] using d.hol.continuousAt.tendsto.comp harg
  have hA_lim : Tendsto (fun n : ℕ => Complex.exp (-d.raw (-(Real.log (n : ℝ) : ℂ) + v))) atTop (𝓝 upperFixedPoint⁻¹) := by
    simpa only [Complex.exp_neg, upperFixedPoint_spec.fixed] using hraw_L.neg.cexp
  have hlim := (zoomDefectSeq_raw_tendsto s d v).sub (hA_lim.mul (zoomDefectSeq_raw_tendsto s d (v - fullTurn)))
  refine hlim.congr' ?_
  filter_upwards [harg.eventually d.koenigs, hraw_L.eventually (Metric.ball_mem_nhds upperFixedPoint hr_L)] with n hkoen hUL
  have hstep : d.raw (-(Real.log (n : ℝ) : ℂ) + (v - fullTurn)) = Complex.exp (d.raw (-(Real.log (n : ℝ) : ℂ) + v)) := by
    rw [show -(Real.log (n : ℝ) : ℂ) + (v - fullTurn) = (-(Real.log (n : ℝ) : ℂ) + v) - fullTurn by ring]
    exact d.raw_step hkoen
  have hGres : residual (koenigsField (koenigsMap d)) (d.raw (-(Real.log (n : ℝ) : ℂ) + v)) = 0 :=
    (hr_L_sub hUL).2
  rw [hstep]
  rw [residual] at hGres ⊢
  have hG1 : Complex.exp (-d.raw (-(Real.log (n : ℝ) : ℂ) + v)) *
        koenigsField (koenigsMap d) (Complex.exp (d.raw (-(Real.log (n : ℝ) : ℂ) + v))) =
      koenigsField (koenigsMap d) (d.raw (-(Real.log (n : ℝ) : ℂ) + v)) := sub_eq_zero.mp hGres
  linear_combination (zoomScale s n * koenigsCoeff s) * hG1

/-- Sharp interior residual decay on `v.im ∈ [0, π]` with exact constant `2 * Real.sin s.δ`
and `(1 + tipSep s.δ * exp v.re)^(-(3/2 - α))` factor. -/
theorem zoomResidual_interior_sharp_decay (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ, v.im ∈ Icc (0 : ℝ) Real.pi →
      ‖zoomResidual s d v‖ ≤
        C * Real.exp (-2 * Real.sin s.δ * Real.exp v.re * Real.sin v.im) *
          (1 + tipSep s.δ * Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) := by
  obtain ⟨_, C_res, _, _, hC_res, _, hprops⟩ := zoom_subseq_limit_props s d
  exact ⟨C_res, hC_res, (hprops (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)).2.2.2.2.1⟩

/-- Exact interior residual decay on `0 ≤ v.im ≤ π`:
`‖zoomResidual s d v‖ ≤ C * Real.exp (-2 * Real.sin s.δ * Real.exp v.re * Real.sin v.im)`. -/
theorem zoomResidual_interior_decay (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ, 0 ≤ v.im → v.im ≤ Real.pi →
      ‖zoomResidual s d v‖ ≤ C * Real.exp (-2 * Real.sin s.δ * Real.exp v.re * Real.sin v.im) := by
  have hsep_pos : 0 < tipSep s.δ := tipSep_pos s.charts.lift.pos s.charts.lift.lt
  obtain ⟨C, hC, hbd⟩ := zoomResidual_interior_sharp_decay s d
  refine ⟨C, hC, fun v h1 h2 => (hbd v ⟨h1, h2⟩).trans ?_⟩
  have hrp1 : (1 + tipSep s.δ * Real.exp v.re) ^ (-(3 / 2 - tipLambda.re)) ≤ 1 := by
    have h := Real.rpow_le_rpow_of_nonpos (x := 1) (y := 1 + tipSep s.δ * Real.exp v.re)
      (z := -(3 / 2 - tipLambda.re)) zero_lt_one (by linarith only [mul_pos hsep_pos (Real.exp_pos v.re)])
      (by linarith only [tipLambda_re.2])
    rwa [Real.one_rpow] at h
  exact mul_le_of_le_one_right (by positivity) hrp1

/-- **Wide-Strip Asymptotic Expansion (`zoomLimit_asymptotic_wide`):**
For every `ε ∈ (0, 0.5]`, on the wide strip `0 ≤ v.re`, `v.im ∈ [ε, tipPeriod.im - π - ε]`,
`‖zoomLimit s d v - leadingDefectCoeff s d * exp (defectComplexExp s * v)‖ ≤ C * exp (-(β - 1 - α) * v.re)`. -/
theorem zoomLimit_asymptotic_wide (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 0.5) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ, 0 ≤ v.re → v.im ∈ Icc ε (tipPeriod.im - Real.pi - ε) →
      ‖zoomLimit s d v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)‖ ≤
        C * Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re) := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hsinδ : 0 < Real.sin s.δ := Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hη : 0 < beta upperFixedPoint - 1 - tipLambda.re := by
    linarith only [beta_upperFixedPoint_gt, tipLambda_re.2]
  have hD_re := tipDifferencePeriod_bounds.1
  have hD_im := tipDifferencePeriod_im_tight
  have hK_im : tipPeriod.im - Real.pi = Real.pi + tipDifferencePeriod.im := by
    dsimp [tipDifferencePeriod]; rw [fullTurn_im]; ring
  have hsinε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith only [hε_le, Real.pi_gt_three])
  obtain ⟨C_core, _, _, hC_core, _, _, hprops⟩ := zoom_subseq_limit_props s d
  have hcore := (hprops (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)).2.2.2.1
  obtain ⟨C_res, hC_res, hres_dec⟩ := zoomResidual_interior_decay s d
  obtain ⟨C_e1, hC_e1, he1⟩ := exp_neg_exp_le_exp_neg_mul (c := 2 * Real.sin s.δ * Real.sin ε) (η := beta upperFixedPoint - 1 - tipLambda.re)
    (by positivity) hη
  have hD_exp_pos : 0 < Real.exp (-tipDifferencePeriod.re) := Real.exp_pos _
  obtain ⟨C_e2, hC_e2, he2⟩ := exp_neg_exp_le_exp_neg_mul
    (c := 2 * Real.sin s.δ * Real.sin ε * Real.exp (-tipDifferencePeriod.re))
    (η := beta upperFixedPoint - 1 - tipLambda.re) (by positivity) hη
  have hL_ne : upperFixedPoint ≠ 0 := upperFixedPoint_spec.ne_zero'
  have hexp_D : Complex.exp (defectComplexExp s * tipDifferencePeriod) = upperFixedPoint :=
    exp_defectComplexExp_mul_tipDifferencePeriod s
  -- Helper: `(1 + exp x)^(-η) ≤ exp (-η * x)` for all `x : ℝ`
  have hrp_le (x : ℝ) : (1 + Real.exp x) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)) ≤
      Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * x) := by
    have h1 : (1 + Real.exp x) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)) ≤
        (Real.exp x) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos x) (by linarith) (by linarith only [hη])
    rw [← Real.exp_mul, mul_comm x] at h1
    exact h1
  -- Step 1: On `[0.70, 4.05]` (covering `[0.70, 2.40]` directly and `[2.40, 4.05]` via `v - D`)
  let C_mid : ℝ := C_core * Real.exp (0.6 * (beta upperFixedPoint - 1 - tipLambda.re))
  have hC_mid : 0 < C_mid := by dsimp [C_mid]; positivity
  have hmid (v : ℂ) (hv : v.im ∈ Icc (0.70 : ℝ) 4.05) :
      ‖zoomLimit s d v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)‖ ≤
        C_mid * Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re) := by
    rcases le_or_gt v.im 2.40 with hle | hgt
    · have h1 := (hcore v ⟨hv.1, hle⟩).1.trans (mul_le_mul_of_nonneg_left (hrp_le v.re) hC_core.le)
      have he : C_core ≤ C_mid := le_mul_of_one_le_right hC_core.le (Real.one_le_exp (by positivity))
      exact h1.trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    · have himD : (v - tipDifferencePeriod).im ∈ Icc (0.70 : ℝ) 2.40 :=
        ⟨by simp only [sub_im]; linarith only [hgt, hD_im.2], by simp only [sub_im]; linarith only [hv.2, hD_im.1]⟩
      have hper_eq : zoomLimit s d v = zoomLimit s d ((v - tipDifferencePeriod) - fullTurn) := by
        rw [← zoomLimit_periodic s d ((v - tipDifferencePeriod) - fullTurn)]
        congr 1; dsimp [tipDifferencePeriod]; ring
      have hexp_eq : upperFixedPoint * leadingDefectCoeff s d * Complex.exp (defectComplexExp s * (v - tipDifferencePeriod)) =
          leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v) := by
        rw [mul_sub, Complex.exp_sub, hexp_D]
        field_simp [hL_ne]
      rw [hper_eq, ← hexp_eq]
      have h1 := (hcore (v - tipDifferencePeriod) himD).2.trans
        (mul_le_mul_of_nonneg_left (hrp_le (v - tipDifferencePeriod).re) hC_core.le)
      have hre : Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * (v - tipDifferencePeriod).re) ≤
          Real.exp (0.6 * (beta upperFixedPoint - 1 - tipLambda.re)) *
            Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; simp only [sub_re]; nlinarith only [hη, hD_re.2]
      refine h1.trans ?_
      exact (mul_le_mul_of_nonneg_left hre hC_core.le).trans_eq (by dsimp [C_mid]; ring)
  -- Step 2: Combine `[ε, 0.70]`, `[0.70, 4.05]`, and `[4.05, tipPeriod.im - π - ε]`
  let C_lo : ℝ := ‖upperFixedPoint⁻¹‖ * C_core + C_res * C_e1
  let C_hi : ℝ := ‖upperFixedPoint‖ * C_mid * Real.exp (0.6 * (beta upperFixedPoint - 1 - tipLambda.re)) +
    ‖upperFixedPoint‖ * C_res * C_e2
  let C_all : ℝ := max C_mid (max C_lo C_hi)
  have hC_all : 0 < C_all := lt_of_lt_of_le hC_mid (le_max_left _ _)
  refine ⟨C_all, hC_all, fun v hv_re hv_im => ?_⟩
  rcases lt_or_ge v.im 0.70 with hlo | hge70
  · -- `[ε, 0.70)`: `v + D ∈ [1.656, 2.38] ⊆ [0.70, 2.40]`, `Δ v = L⁻¹ Δ(v + D) + R v`
    have himD : (v + tipDifferencePeriod).im ∈ Icc (0.70 : ℝ) 2.40 :=
      ⟨by simp only [add_im]; linarith only [hv_im.1, hε, hD_im.1],
       by simp only [add_im]; linarith only [hlo, hD_im.2]⟩
    have hsplit : zoomLimit s d v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v) =
        upperFixedPoint⁻¹ * (zoomLimit s d (v + tipDifferencePeriod) -
          leadingDefectCoeff s d * Complex.exp (defectComplexExp s * (v + tipDifferencePeriod))) +
        zoomResidual s d v := by
      have hper_eq : zoomLimit s d (v - fullTurn) = zoomLimit s d (v + tipDifferencePeriod) := by
        rw [← zoomLimit_periodic s d (v - fullTurn)]; congr 1; dsimp [tipDifferencePeriod]; ring
      have hexp_eq : upperFixedPoint⁻¹ * (leadingDefectCoeff s d * Complex.exp (defectComplexExp s * (v + tipDifferencePeriod))) =
          leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v) := by
        rw [mul_add, Complex.exp_add, hexp_D]; field_simp [hL_ne]
      dsimp [zoomResidual]; rw [hper_eq]; linear_combination hexp_eq
    rw [hsplit]
    have h1 : ‖zoomLimit s d (v + tipDifferencePeriod) -
          leadingDefectCoeff s d * Complex.exp (defectComplexExp s * (v + tipDifferencePeriod))‖ ≤
        C_core * Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re) := by
      have ha := (hcore (v + tipDifferencePeriod) himD).1.trans (mul_le_mul_of_nonneg_left (hrp_le _) hC_core.le)
      have hb : Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * (v + tipDifferencePeriod).re) ≤
          Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re) :=
        Real.exp_le_exp.mpr (by simp only [add_re]; nlinarith only [hη, hD_re.1])
      exact ha.trans (mul_le_mul_of_nonneg_left hb hC_core.le)
    have hsin_ge : Real.sin ε ≤ Real.sin v.im :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hε, Real.pi_pos]) (by linarith only [hlo, Real.pi_gt_three]) hv_im.1
    have h2 : ‖zoomResidual s d v‖ ≤ C_res * C_e1 * Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re) := by
      have ha := hres_dec v (by linarith only [hv_im.1, hε]) (by linarith only [hlo, Real.pi_gt_three])
      have hb : Real.exp (-2 * Real.sin s.δ * Real.exp v.re * Real.sin v.im) ≤
          Real.exp (-(2 * Real.sin s.δ * Real.sin ε) * Real.exp v.re) := by
        apply Real.exp_le_exp.mpr
        have hse : 0 ≤ 2 * Real.sin s.δ * Real.exp v.re := by positivity
        have hm := mul_le_mul_of_nonneg_left hsin_ge hse
        linarith only [hm]
      exact ha.trans ((mul_le_mul_of_nonneg_left (hb.trans (he1 v.re hv_re)) hC_res.le).trans_eq (by ring))
    have h1' : ‖upperFixedPoint⁻¹ * (zoomLimit s d (v + tipDifferencePeriod) -
          leadingDefectCoeff s d * Complex.exp (defectComplexExp s * (v + tipDifferencePeriod)))‖ ≤
        ‖upperFixedPoint⁻¹‖ * (C_core * Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re)) := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg upperFixedPoint⁻¹)
    have htri := (norm_add_le
      (upperFixedPoint⁻¹ * (zoomLimit s d (v + tipDifferencePeriod) -
        leadingDefectCoeff s d * Complex.exp (defectComplexExp s * (v + tipDifferencePeriod))))
      (zoomResidual s d v)).trans (add_le_add h1' h2)
    have hle_c : C_lo ≤ C_all := (le_max_left _ _).trans (le_max_right _ _)
    have hcomb := mul_le_mul_of_nonneg_right hle_c
      (Real.exp_pos (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re)).le
    dsimp [C_lo] at hcomb; linarith only [htri, hcomb]
  · rcases le_or_gt v.im 4.05 with hle405 | hhi
    · exact (hmid v ⟨hge70, hle405⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · -- `(4.05, tipPeriod.im - π - ε]`: `v - D` has `Im ∈ [2.37, π - ε] ⊆ [0.70, 4.05]`
      let u : ℂ := v - tipDifferencePeriod
      have hu_im : u.im ∈ Icc (0.70 : ℝ) 4.05 :=
        ⟨by simp only [u, sub_im]; linarith only [hhi, hD_im.2],
         by simp only [u, sub_im]; linarith only [hv_im.2, hK_im, hε, Real.pi_lt_d2]⟩
      have hu_pi : u.im ∈ Icc (0 : ℝ) Real.pi :=
        ⟨by linarith only [hu_im.1], by simp only [u, sub_im]; linarith only [hv_im.2, hK_im, hε]⟩
      have hsplit : zoomLimit s d v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v) =
          upperFixedPoint * (zoomLimit s d u - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * u)) -
          upperFixedPoint * zoomResidual s d u := by
        have hper_eq : zoomLimit s d v = zoomLimit s d (u - fullTurn) := by
          rw [← zoomLimit_periodic s d (u - fullTurn)]; congr 1; dsimp [u, tipDifferencePeriod]; ring
        have hexp_eq : upperFixedPoint * (leadingDefectCoeff s d * Complex.exp (defectComplexExp s * u)) =
            leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v) := by
          dsimp [u]; rw [mul_sub, Complex.exp_sub, hexp_D]; field_simp [hL_ne]
        dsimp [zoomResidual]; rw [hper_eq, ← hexp_eq]; field_simp [hL_ne]; ring
      rw [hsplit]
      have h1 : ‖zoomLimit s d u - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * u)‖ ≤
          C_mid * Real.exp (0.6 * (beta upperFixedPoint - 1 - tipLambda.re)) *
            Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re) := by
        have ha := hmid u hu_im
        have hb : Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * u.re) ≤
            Real.exp (0.6 * (beta upperFixedPoint - 1 - tipLambda.re)) *
              Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by simp only [u, sub_re]; nlinarith only [hη, hD_re.2])
        exact ha.trans ((mul_le_mul_of_nonneg_left hb hC_mid.le).trans_eq (by ring))
      have hsin_ge : Real.sin ε ≤ Real.sin u.im := by
        have h1' : Real.pi - u.im ∈ Icc ε (Real.pi / 2) := by
          have hu_lo : 2.37 ≤ u.im := by simp only [u, sub_im]; linarith only [hhi, hD_im.2]
          have hu_hi : u.im ≤ Real.pi - ε := by simp only [u, sub_im]; linarith only [hv_im.2, hK_im]
          exact ⟨by linarith only [hu_hi], by linarith only [hu_lo, Real.pi_lt_d2]⟩
        rw [← Real.sin_pi_sub u.im]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hε, Real.pi_pos]) h1'.2 h1'.1
      have h2 : ‖zoomResidual s d u‖ ≤ C_res * C_e2 * Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re) := by
        have ha := hres_dec u hu_pi.1 hu_pi.2
        have hre_u : Real.exp u.re = Real.exp (-tipDifferencePeriod.re) * Real.exp v.re := by
          dsimp [u]; rw [Real.exp_sub, div_eq_inv_mul, ← Real.exp_neg]
        have hb : Real.exp (-2 * Real.sin s.δ * Real.exp u.re * Real.sin u.im) ≤
            Real.exp (-(2 * Real.sin s.δ * Real.sin ε * Real.exp (-tipDifferencePeriod.re)) * Real.exp v.re) := by
          rw [hre_u]
          apply Real.exp_le_exp.mpr
          have hse : 0 ≤ 2 * Real.sin s.δ * (Real.exp (-tipDifferencePeriod.re) * Real.exp v.re) := by positivity
          have hm := mul_le_mul_of_nonneg_left hsin_ge hse
          linarith only [hm]
        exact ha.trans ((mul_le_mul_of_nonneg_left (hb.trans (he2 v.re hv_re)) hC_res.le).trans_eq (by ring))
      have htri := norm_sub_le
        (upperFixedPoint * (zoomLimit s d u - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * u)))
        (upperFixedPoint * zoomResidual s d u)
      rw [norm_mul, norm_mul] at htri
      have hm1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg upperFixedPoint)
      have hm2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg upperFixedPoint)
      have hle_c : C_hi ≤ C_all := (le_max_right _ _).trans (le_max_right _ _)
      have hcomb := mul_le_mul_of_nonneg_right hle_c
        (Real.exp_pos (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re)).le
      dsimp [C_hi] at hcomb; linarith only [htri, hm1, hm2, hcomb]

/-- Specialization of `zoomLimit_asymptotic_wide` to `[0.05, tipPeriod.im - π - 0.05]`
(which contains `[0.05, 4.74]`), needed by `HarmonicOscillation.lean`. -/
theorem zoomLimit_asymptotic_core (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ, 0 ≤ v.re → v.im ∈ Icc (0.05 : ℝ) (tipPeriod.im - Real.pi - 0.05) →
      ‖zoomLimit s d v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)‖ ≤
        C * Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * v.re) :=
  zoomLimit_asymptotic_wide s d (by norm_num) (by norm_num)

/-- **Polynomial Upper Bound on `v.im ∈ [0, π]` (`zoomLimit_poly_upper`):**
For all `v : ℂ` with `v.im ∈ [0, π]`,
`‖zoomLimit s d v‖ ≤ C * (1 + Real.exp v.re) ^ defectExponent s`
(needed by `ExactGrowthRate.lean` Step 4 on `Q₄`). -/
theorem zoomLimit_poly_upper (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ, v.im ∈ Icc (0 : ℝ) Real.pi →
      ‖zoomLimit s d v‖ ≤ C * (1 + Real.exp v.re) ^ defectExponent s := by
  have hM_pos : 0 < defectExponent s := by linarith only [defectExponent_gt s]
  have hD_re := tipDifferencePeriod_bounds.1
  have hD_im := tipDifferencePeriod_im_tight
  obtain ⟨B_left, hB_left⟩ := zoomLimit_left_bounded s d 0 Real.pi
  obtain ⟨C_core, _, _, hC_core, _, _, hprops⟩ := zoom_subseq_limit_props s d
  have hcore := (hprops (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)).2.2.2.1
  obtain ⟨C_res, hC_res, hres_dec⟩ := zoomResidual_interior_decay s d
  let K_im : ℝ := Real.exp (|(defectComplexExp s).im| * (2 * Real.pi))
  have hK_im : 0 < K_im := Real.exp_pos _
  let C_1 : ℝ := (‖leadingDefectCoeff s d‖ * K_im * Real.exp (defectExponent s * 0.6) + C_core)
  let C_2 : ℝ := max C_1 (max (‖upperFixedPoint⁻¹‖ * C_1 + C_res) (‖upperFixedPoint‖ * C_1))
  let C : ℝ := max (max B_left 1) C_2
  have hC : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_left _ _)
  refine ⟨C, hC, fun v hv => ?_⟩
  have hpow_ge1 : 1 ≤ (1 + Real.exp v.re) ^ defectExponent s :=
    Real.one_le_rpow (by linarith only [Real.exp_pos v.re]) hM_pos.le
  rcases le_or_gt v.re 0 with hre_le | hre_pos
  · exact (hB_left v hre_le hv).trans
      ((le_mul_of_one_le_right (by positivity) hpow_ge1).trans'
        (by
          have h1 : B_left ≤ C := (le_max_left _ _).trans (le_max_left _ _)
          nlinarith only [h1, hpow_ge1]))
  · -- `v.re > 0`
    have hexp_bound (u : ℂ) (hu_im : |u.im| ≤ 2 * Real.pi) (hu_re : u.re ≤ v.re + 0.6) :
        ‖leadingDefectCoeff s d * Complex.exp (defectComplexExp s * u)‖ ≤
          ‖leadingDefectCoeff s d‖ * K_im * Real.exp (defectExponent s * 0.6) * (1 + Real.exp v.re) ^ defectExponent s := by
      rw [norm_mul, Complex.norm_exp, mul_re, defectComplexExp_re]
      have ha : -((defectComplexExp s).im * u.im) ≤ |(defectComplexExp s).im| * (2 * Real.pi) :=
        (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu_im (abs_nonneg _))
      have hre_e : Real.exp (defectExponent s * u.re - (defectComplexExp s).im * u.im) ≤
          K_im * Real.exp (defectExponent s * 0.6) * Real.exp (defectExponent s * v.re) := by
        dsimp [K_im]; rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [ha, hu_re, hM_pos])
      have hev : Real.exp (defectExponent s * v.re) ≤ (1 + Real.exp v.re) ^ defectExponent s := by
        rw [show Real.exp (defectExponent s * v.re) = (Real.exp v.re) ^ defectExponent s by
          rw [← Real.exp_mul, mul_comm]]
        exact Real.rpow_le_rpow (Real.exp_pos _).le (by linarith) hM_pos.le
      calc
        ‖leadingDefectCoeff s d‖ * Real.exp (defectExponent s * u.re - (defectComplexExp s).im * u.im)
          ≤ ‖leadingDefectCoeff s d‖ * (K_im * Real.exp (defectExponent s * 0.6) * Real.exp (defectExponent s * v.re)) :=
            mul_le_mul_of_nonneg_left hre_e (norm_nonneg _)
        _ ≤ ‖leadingDefectCoeff s d‖ * (K_im * Real.exp (defectExponent s * 0.6) * (1 + Real.exp v.re) ^ defectExponent s) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hev (by positivity)) (norm_nonneg _)
        _ = _ := by ring
    have hrp1 (x : ℝ) : (1 + Real.exp x) ^ (-(beta upperFixedPoint - 1 - tipLambda.re)) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_nonpos (x := 1) (y := 1 + Real.exp x)
        (z := -(beta upperFixedPoint - 1 - tipLambda.re)) zero_lt_one
        (by linarith only [Real.exp_pos x]) (by linarith only [beta_upperFixedPoint_gt, tipLambda_re.2])
      rwa [Real.one_rpow] at h
    have hcore_u1 (u : ℂ) (hu : u.im ∈ Icc (0.70 : ℝ) 2.40) (hu_re : u.re ≤ v.re + 0.6) :
        ‖zoomLimit s d u‖ ≤ C_1 * (1 + Real.exp v.re) ^ defectExponent s := by
      have h1 : ‖zoomLimit s d u - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * u)‖ ≤ C_core :=
        (hcore u hu).1.trans (mul_le_of_le_one_right hC_core.le (hrp1 u.re))
      have h2 := hexp_bound u (abs_le.mpr ⟨by linarith only [hu.1, Real.pi_pos], by linarith only [hu.2, Real.pi_gt_three]⟩) hu_re
      have htri := norm_le_norm_sub_add (zoomLimit s d u) (leadingDefectCoeff s d * Complex.exp (defectComplexExp s * u))
      have hc : C_core ≤ C_core * (1 + Real.exp v.re) ^ defectExponent s := le_mul_of_one_le_right hC_core.le hpow_ge1
      dsimp [C_1]; linarith only [htri, h1, h2, hc]
    have hcore_u2 (u : ℂ) (hu : u.im ∈ Icc (0.70 : ℝ) 2.40) (hu_re : u.re ≤ v.re + 0.6) :
        ‖zoomLimit s d (u - fullTurn)‖ ≤ (‖upperFixedPoint‖ * C_1) * (1 + Real.exp v.re) ^ defectExponent s := by
      have h1 : ‖zoomLimit s d (u - fullTurn) - upperFixedPoint * leadingDefectCoeff s d * Complex.exp (defectComplexExp s * u)‖ ≤ C_core :=
        (hcore u hu).2.trans (mul_le_of_le_one_right hC_core.le (hrp1 u.re))
      have h2 := hexp_bound u (abs_le.mpr ⟨by linarith only [hu.1, Real.pi_pos], by linarith only [hu.2, Real.pi_gt_three]⟩) hu_re
      have htri := norm_le_norm_sub_add (zoomLimit s d (u - fullTurn))
        (upperFixedPoint * (leadingDefectCoeff s d * Complex.exp (defectComplexExp s * u)))
      rw [← mul_assoc] at htri
      have h2' : ‖upperFixedPoint * leadingDefectCoeff s d * Complex.exp (defectComplexExp s * u)‖ ≤
          ‖upperFixedPoint‖ * (‖leadingDefectCoeff s d‖ * K_im * Real.exp (defectExponent s * 0.6) *
            (1 + Real.exp v.re) ^ defectExponent s) := by
        rw [mul_assoc, norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      have hL_ge1 : 1 ≤ ‖upperFixedPoint‖ := by
        have hre := upperFixedPoint_spec.precise_bounds.1
        have him := upperFixedPoint_spec.precise_bounds.2.2.1
        have hsq : 1 ≤ ‖upperFixedPoint‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith only [hre, him]
        nlinarith only [hsq, norm_nonneg upperFixedPoint]
      have hc1 : C_core ≤ ‖upperFixedPoint‖ * C_core := le_mul_of_one_le_left hC_core.le hL_ge1
      have hc2 : ‖upperFixedPoint‖ * C_core ≤ ‖upperFixedPoint‖ * C_core * (1 + Real.exp v.re) ^ defectExponent s :=
        le_mul_of_one_le_right (by positivity) hpow_ge1
      dsimp [C_1]; linarith only [htri, h1, h2', hc1, hc2]
    have hC2_le : C_2 ≤ C := le_max_right _ _
    rcases lt_or_ge v.im 0.70 with hlo | hge70
    · have himD : (v + tipDifferencePeriod).im ∈ Icc (0.70 : ℝ) 2.40 :=
        ⟨by simp only [add_im]; linarith only [hv.1, hD_im.1], by simp only [add_im]; linarith only [hlo, hD_im.2]⟩
      have hper_eq : zoomLimit s d (v - fullTurn) = zoomLimit s d (v + tipDifferencePeriod) := by
        rw [← zoomLimit_periodic s d (v - fullTurn)]; congr 1; dsimp [tipDifferencePeriod]; ring
      have hrew : zoomLimit s d v = upperFixedPoint⁻¹ * zoomLimit s d (v + tipDifferencePeriod) + zoomResidual s d v := by
        dsimp [zoomResidual]; rw [hper_eq]; ring
      rw [hrew]
      have h1 := hcore_u1 (v + tipDifferencePeriod) himD (by simp only [add_re]; linarith only [hD_re.2])
      have h2 : ‖zoomResidual s d v‖ ≤ C_res := by
        have hsin_nn : 0 ≤ Real.sin v.im := Real.sin_nonneg_of_nonneg_of_le_pi hv.1 hv.2
        have hsinδ := Real.sin_pos_of_pos_of_lt_pi s.charts.lift.pos s.charts.lift.lt
        have hse : 0 ≤ 2 * Real.sin s.δ * Real.exp v.re := by positivity
        have hexp1 : Real.exp (-2 * Real.sin s.δ * Real.exp v.re * Real.sin v.im) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := mul_nonneg hse hsin_nn; linarith only [this])
        exact (hres_dec v hv.1 hv.2).trans (mul_le_of_le_one_right hC_res.le hexp1)
      have htri := norm_add_le (upperFixedPoint⁻¹ * zoomLimit s d (v + tipDifferencePeriod)) (zoomResidual s d v)
      rw [norm_mul] at htri
      have hm1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg upperFixedPoint⁻¹)
      have hle : ‖upperFixedPoint⁻¹‖ * C_1 + C_res ≤ C :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hC2_le
      nlinarith only [htri, hm1, h2, hle, hpow_ge1, hC_res]
    · rcases le_or_gt v.im 2.40 with hle240 | hhi
      · exact (hcore_u1 v ⟨hge70, hle240⟩ (by linarith)).trans
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC2_le) (by positivity))
      · have himD : (v - tipDifferencePeriod).im ∈ Icc (0.70 : ℝ) 2.40 :=
          ⟨by simp only [sub_im]; linarith only [hhi, hD_im.2],
           by simp only [sub_im]; linarith only [hv.2, hD_im.1, Real.pi_lt_d2]⟩
        have hper_eq : zoomLimit s d v = zoomLimit s d ((v - tipDifferencePeriod) - fullTurn) := by
          rw [← zoomLimit_periodic s d ((v - tipDifferencePeriod) - fullTurn)]
          congr 1; dsimp [tipDifferencePeriod]; ring
        rw [hper_eq]
        exact (hcore_u2 (v - tipDifferencePeriod) himD (by simp only [sub_re]; linarith only [hD_re.1])).trans
          (mul_le_mul_of_nonneg_right (((le_max_right _ _).trans (le_max_right _ _)).trans hC2_le) (by positivity))

/-- **Nonvanishing of the Zoom Residual (`zoomResidual_ne_zero` — Liouville Proof):**
`∃ v : ℂ, zoomResidual s d v ≠ 0`. -/
theorem zoomResidual_ne_zero (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ v : ℂ, zoomResidual s d v ≠ 0 := by
  by_contra hall
  push_neg at hall
  have hL_ne : upperFixedPoint ≠ 0 := upperFixedPoint_spec.ne_zero'
  -- Step 1: `Δ(v + D) = L * Δ(v)` for all `v : ℂ`
  have hD_step : ∀ v : ℂ, zoomLimit s d (v + tipDifferencePeriod) = upperFixedPoint * zoomLimit s d v := fun v => by
    have h0 : zoomLimit s d v - upperFixedPoint⁻¹ * zoomLimit s d (v - fullTurn) = 0 := hall v
    have hper : zoomLimit s d (v - fullTurn) = zoomLimit s d (v + tipDifferencePeriod) := by
      rw [← zoomLimit_periodic s d (v - fullTurn)]; congr 1; dsimp [tipDifferencePeriod]; ring
    rw [hper, sub_eq_zero] at h0
    have h1 := congrArg (fun z => upperFixedPoint * z) h0
    dsimp only at h1
    rw [← mul_assoc, mul_inv_cancel₀ hL_ne, one_mul] at h1
    exact h1.symm
  -- Step 2: `F(v) := exp (-tipLambda * v) * Δ(v)` is entire and doubly periodic (`tipPeriod` and `fullTurn`)!
  let F (v : ℂ) : ℂ := Complex.exp (-tipLambda * v) * zoomLimit s d v
  have hF_hol : Differentiable ℂ F :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul (-tipLambda))).mul (zoomLimit_differentiable s d)
  have hF_perK : ∀ v : ℂ, F (v + tipPeriod) = F v := fun v => by
    dsimp [F]
    rw [mul_add, Complex.exp_add, neg_mul tipLambda tipPeriod, tipLambda_period, Complex.exp_neg, exp_fullTurn, inv_one,
      mul_one, zoomLimit_periodic]
  have hF_perD : ∀ v : ℂ, F (v + tipDifferencePeriod) = F v := fun v => by
    dsimp [F]
    rw [mul_add, Complex.exp_add, neg_mul tipLambda tipDifferencePeriod, tipLambda_differencePeriod, Complex.exp_neg,
      upperFixedPoint_spec.fixed, hD_step]
    field_simp [hL_ne]
  have hF_perJ : ∀ v : ℂ, F (v + fullTurn) = F v := fun v => by
    have h1 := hF_perK v
    have h2 := hF_perD (v + fullTurn)
    rw [show v + fullTurn + tipDifferencePeriod = v + tipPeriod by dsimp [tipDifferencePeriod]; ring] at h2
    exact h2.symm.trans h1
  -- Step 3: Double periodicity in `tipPeriod` (`Re > 0`) and `fullTurn = 2πi` (`Re = 0, Im = 2π`) implies `F` is bounded!
  have hF_perK_int : ∀ m : ℤ, ∀ v : ℂ, F (v + (m : ℂ) * tipPeriod) = F v := fun m => by
    refine Int.induction_on m (fun v => by simp) (fun k ih v => ?_) (fun k ih v => ?_)
    · rw [show v + (((k : ℤ) + 1 : ℤ) : ℂ) * tipPeriod = (v + ((k : ℤ) : ℂ) * tipPeriod) + tipPeriod by push_cast; ring,
        hF_perK, ih]
    · have h1 := hF_perK (v + ((-(k : ℤ) - 1 : ℤ) : ℂ) * tipPeriod)
      rw [show v + ((-(k : ℤ) - 1 : ℤ) : ℂ) * tipPeriod + tipPeriod = v + ((-(k : ℤ) : ℤ) : ℂ) * tipPeriod by push_cast; ring] at h1
      exact h1.symm.trans (ih v)
  have hF_perJ_int : ∀ k : ℤ, ∀ v : ℂ, F (v + (k : ℂ) * fullTurn) = F v := fun k => by
    refine Int.induction_on k (fun v => by simp) (fun m ih v => ?_) (fun m ih v => ?_)
    · rw [show v + (((m : ℤ) + 1 : ℤ) : ℂ) * fullTurn = (v + ((m : ℤ) : ℂ) * fullTurn) + fullTurn by push_cast; ring,
        hF_perJ, ih]
    · have h1 := hF_perJ (v + ((-(m : ℤ) - 1 : ℤ) : ℂ) * fullTurn)
      rw [show v + ((-(m : ℤ) - 1 : ℤ) : ℂ) * fullTurn + fullTurn = v + ((-(m : ℤ) : ℤ) : ℂ) * fullTurn by push_cast; ring] at h1
      exact h1.symm.trans (ih v)
  have hK_re_pos : 0 < tipPeriod.re := by linarith only [tipPeriod_bounds.1.1]
  let R_box : Set ℂ := Icc (0 : ℝ) tipPeriod.re ×ℂ Icc (0 : ℝ) (2 * Real.pi)
  have hR_comp : IsCompact R_box := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hR_comp.exists_bound_of_continuousOn hF_hol.continuous.continuousOn
  have hF_bdd : ∀ v : ℂ, ‖F v‖ ≤ M := by
    intro v
    let m : ℤ := ⌊v.re / tipPeriod.re⌋
    let w₁ : ℂ := v + ((-m : ℤ) : ℂ) * tipPeriod
    have hw₁_re : w₁.re ∈ Icc (0 : ℝ) tipPeriod.re := by
      have h1 : w₁.re = v.re - (m : ℝ) * tipPeriod.re := by simp [w₁, sub_eq_add_neg]
      have hf1 : (m : ℝ) ≤ v.re / tipPeriod.re := Int.floor_le _
      have hf2 : v.re / tipPeriod.re < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hm1 := mul_le_mul_of_nonneg_right hf1 hK_re_pos.le
      have hm2 := mul_lt_mul_of_pos_right hf2 hK_re_pos
      rw [div_mul_cancel₀ _ hK_re_pos.ne'] at hm1 hm2
      exact ⟨by linarith only [h1, hm1], by linarith only [h1, hm2]⟩
    let k : ℤ := ⌊w₁.im / (2 * Real.pi)⌋
    let w₂ : ℂ := w₁ + ((-k : ℤ) : ℂ) * fullTurn
    have hw₂_mem : w₂ ∈ R_box := by
      refine ⟨?_, ?_⟩
      · change w₂.re ∈ Icc (0 : ℝ) tipPeriod.re
        have hre : w₂.re = w₁.re := by simp [w₂, fullTurn_re]
        rwa [hre]
      · change w₂.im ∈ Icc (0 : ℝ) (2 * Real.pi)
        have h1 : w₂.im = w₁.im - (k : ℝ) * (2 * Real.pi) := by simp [w₂, fullTurn_im, sub_eq_add_neg]
        have hf1 : (k : ℝ) ≤ w₁.im / (2 * Real.pi) := Int.floor_le _
        have hf2 : w₁.im / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have hm1 := mul_le_mul_of_nonneg_right hf1 Real.two_pi_pos.le
        have hm2 := mul_lt_mul_of_pos_right hf2 Real.two_pi_pos
        rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hm1 hm2
        exact ⟨by linarith only [h1, hm1], by linarith only [h1, hm2]⟩
    have hFw : F w₂ = F v := by
      dsimp [w₂, w₁]; rw [hF_perJ_int, hF_perK_int]
    rw [← hFw]; exact hM w₂ hw₂_mem
  -- Step 4: Liouville's theorem forces `F` constant, contradicting exponential growth of `F(x + I)`!
  have hF_const : ∀ v : ℂ, F v = F 0 := fun v =>
    hF_hol.apply_eq_apply_of_bounded (Metric.isBounded_iff_subset_closedBall 0 |>.mpr
      ⟨M, fun _ ⟨w, hw⟩ => hw ▸ mem_closedBall_zero_iff.mpr (hF_bdd w)⟩) v 0
  obtain ⟨C_asy, hC_asy, hasy⟩ := zoomLimit_asymptotic_core s d
  have h1_in : (1 : ℝ) ∈ Icc (0.05 : ℝ) (tipPeriod.im - Real.pi - 0.05) :=
    ⟨by norm_num, by linarith only [tipPeriod_bounds.2.1, Real.pi_lt_d2]⟩
  have hβ_pos : 0 < (firstDefectOrder s : ℝ) * (beta upperFixedPoint - 1) := by
    have hm : (1 : ℝ) ≤ (firstDefectOrder s : ℝ) := by exact_mod_cast one_le_firstDefectOrder s
    have hb : 0 < beta upperFixedPoint - 1 := by linarith only [beta_upperFixedPoint_gt]
    positivity
  let c_d : ℝ := ‖leadingDefectCoeff s d‖ *
    Real.exp (-((firstDefectOrder s : ℝ) * (rotationFrequency upperFixedPoint / 2)))
  have hc_d : 0 < c_d := mul_pos (norm_pos_iff.mpr (leadingDefectCoeff_ne_zero s d)) (Real.exp_pos _)
  let K_l : ℝ := Real.exp (|tipLambda.im|)
  have hgrowth : ∀ x : ℝ, 0 ≤ x →
      c_d * Real.exp ((firstDefectOrder s : ℝ) * (beta upperFixedPoint - 1) * x) ≤
        ‖F 0‖ + K_l * C_asy := by
    intro x hx
    let v : ℂ := (x : ℂ) + I
    have hv_re : v.re = x := by simp [v]
    have hv_im : v.im = 1 := by simp [v]
    have hA := hasy v (hv_re ▸ hx) (hv_im ▸ h1_in)
    rw [hv_re] at hA
    have hmain_eq : Complex.exp (-tipLambda * v) * (leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)) =
        leadingDefectCoeff s d * Complex.exp (((firstDefectOrder s : ℂ) * stripFrequency tipDifferencePeriod) * v) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; unfold defectComplexExp; ring
    have hmain_norm : ‖leadingDefectCoeff s d * Complex.exp (((firstDefectOrder s : ℂ) * stripFrequency tipDifferencePeriod) * v)‖ =
        c_d * Real.exp ((firstDefectOrder s : ℝ) * (beta upperFixedPoint - 1) * x) := by
      rw [norm_mul, Complex.norm_exp, stripFrequency_tipDifferencePeriod_eq]
      dsimp [c_d, v]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      simp only [zero_mul, mul_zero, sub_zero, add_zero, mul_one, zero_add]
      ring
    have hexp_lam : ‖Complex.exp (-tipLambda * v)‖ ≤ K_l * Real.exp (-tipLambda.re * x) := by
      rw [Complex.norm_exp, mul_re, neg_re, neg_im, hv_re, hv_im, mul_one, sub_neg_eq_add]
      dsimp [K_l]; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [le_abs_self tipLambda.im])
    have herr : ‖Complex.exp (-tipLambda * v) *
          (zoomLimit s d v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v))‖ ≤
        K_l * C_asy := by
      rw [norm_mul]
      have h1 := mul_le_mul hexp_lam hA (norm_nonneg _) (by positivity)
      have h2 : Real.exp (-tipLambda.re * x) * Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * x) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have hb : 0 < beta upperFixedPoint - 1 := by linarith only [beta_upperFixedPoint_gt]
        nlinarith only [hb, hx]
      calc
        _ ≤ K_l * Real.exp (-tipLambda.re * x) * (C_asy * Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * x)) := h1
        _ = (K_l * C_asy) * (Real.exp (-tipLambda.re * x) * Real.exp (-(beta upperFixedPoint - 1 - tipLambda.re) * x)) := by ring
        _ ≤ K_l * C_asy := mul_le_of_le_one_right (by positivity) h2
    have htri : ‖Complex.exp (-tipLambda * v) * (leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v))‖ ≤
        ‖F v‖ + ‖Complex.exp (-tipLambda * v) *
          (zoomLimit s d v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v))‖ := by
      have hrew : Complex.exp (-tipLambda * v) * (leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)) =
          F v - Complex.exp (-tipLambda * v) *
            (zoomLimit s d v - leadingDefectCoeff s d * Complex.exp (defectComplexExp s * v)) := by
        dsimp [F]; ring
      rw [hrew]; exact norm_sub_le _ _
    rw [hmain_eq, hmain_norm, hF_const v] at htri
    linarith only [htri, herr]
  -- Pick `x` large enough to contradict `c_d * exp (m₀ (β - 1) * x) ≤ ‖F 0‖ + K_l * C_asy`
  let B_rhs : ℝ := ‖F 0‖ + K_l * C_asy + 1
  let x₀ : ℝ := max 0 (Real.log (B_rhs / c_d) / ((firstDefectOrder s : ℝ) * (beta upperFixedPoint - 1)) + 1)
  have hx₀ : 0 ≤ x₀ := le_max_left _ _
  have h1 := hgrowth x₀ hx₀
  have h2 : Real.log (B_rhs / c_d) < (firstDefectOrder s : ℝ) * (beta upperFixedPoint - 1) * x₀ := by
    have hle : Real.log (B_rhs / c_d) / ((firstDefectOrder s : ℝ) * (beta upperFixedPoint - 1)) + 1 ≤ x₀ :=
      le_max_right _ _
    have hm := mul_le_mul_of_nonneg_left hle hβ_pos.le
    rw [mul_add, mul_div_cancel₀ _ hβ_pos.ne', mul_one] at hm
    linarith only [hm, hβ_pos]
  have h3 : B_rhs / c_d < Real.exp ((firstDefectOrder s : ℝ) * (beta upperFixedPoint - 1) * x₀) := by
    have hpos : 0 < B_rhs / c_d := div_pos (by dsimp [B_rhs]; positivity) hc_d
    rw [← Real.exp_log hpos]
    exact Real.exp_lt_exp.mpr h2
  have h4 := mul_lt_mul_of_pos_left h3 hc_d
  rw [mul_div_cancel₀ _ hc_d.ne'] at h4
  dsimp [B_rhs] at h4
  linarith only [h1, h4]

end
end FiniteJulia
