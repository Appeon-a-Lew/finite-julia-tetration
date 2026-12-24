import FiniteJulia.OpenQuestions.AngularEndpoint
import FiniteJulia.OpenQuestions.ExteriorVanishing
import FiniteJulia.OpenQuestions.RotatedTipCoercivity
import FiniteJulia.OpenQuestions.CauchyAbelRate

/-!
# Sharpened Polynomial Convergence Rates & Complete Angular Endpoint Dichotomy

This file synthesizes the four OpenQuestions tracks into the sharpened headline results:

1. **Arbitrary-Weight Residual Edge Bound (`residual_uniform_edge_bound_rpow`):**
   Upgrades the square-root edge penalty `‖edgePoly δ w‖^(-1/2)` to `‖edgePoly δ w‖^(-γ)`
   for every `γ > 0`, using `LiftedCharts.uniform_edge_bound_pow` from
   `RotatedTipCoercivity.lean`.

2. **Sharpened Harmonic Decay & Polynomial Convergence Rates (`> 2.65`):**
   Eliminates the `1/2` edge-weight loss from `CauchyAbelRate.lean`: for every `ε > 0`,
   - `sharpHarmonicRate k ε = k * (beta upperFixedPoint - 1) - tipLambda.re - ε`,
   - `sharpCauchyAbelRate ε = beta upperFixedPoint - 1 - tipLambda.re - ε`,
   with the exact limit `beta upperFixedPoint - 1 - tipLambda.re > 2.65`.
   We prove the sharpened rate `O(n^(-sharpHarmonicRate k ε))` for `harmonicError k n`
   and `O(n^(-sharpCauchyAbelRate ε))` for:
   - `juliaEval n - P` uniformly on a connected open complex neighborhood of `[0, 1]`,
   - `juliaEval n - P` uniformly on `[0, 1]`,
   - every fixed Taylor coefficient `(juliaPoly n).coeff j`,
   - `Reconstruction.root (Reconstruction.coord (Reconstruction.poly n))` on `[0, 1]`,
   - `Reconstruction.Tn n - Reconstruction.T` uniformly on every compact `H ⊆ (-2, ∞)`.

3. **Complete `AngularRate` Endpoint Dichotomy (`angular_endpoint_dichotomy`):**
   Combines `AngularEndpoint.lean` and `ExteriorVanishing.lean` into a single sharp
   dichotomy: positive recurring angular measure on small circles `0 < r ≤ r₀ < R`
   versus eventual emptiness and zero recurring angular measure at the exterior-radius
   threshold `G_v(r) = exteriorRadius s r` for `r ≥ R`.
-/

namespace FiniteJulia
open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real
noncomputable section

/-! ## Section 1: Arbitrary-Weight Residual Edge Bound -/

/-- **Upgraded Residual Edge Bound (Arbitrary Exponent `γ > 0`):**
for every `γ > 0`, there exists `C > 0` such that
`‖residual (juliaEval n) (s.X w)‖ ≤ C * ‖w‖ ^ n / ‖edgePoly s.δ w‖ ^ γ`
for all `n ≥ 1` and all `w ∈ ball 0 1`. -/
theorem residual_uniform_edge_bound_rpow (s : WeldSystem) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ w ∈ ball (0 : ℂ) 1,
      ‖residual (juliaEval n) (s.X w)‖ ≤ C * ‖w‖ ^ n / ‖edgePoly s.δ w‖ ^ γ := by
  let m : ℕ := max 2 ⌈γ⁻¹⌉₊
  have hm : 2 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : m ≠ 0 := by omega
  have h1m : 1 / (m : ℝ) ≤ γ := by
    have hceil : γ⁻¹ ≤ (m : ℝ) :=
      (Nat.le_ceil γ⁻¹).trans (by exact_mod_cast le_max_right 2 ⌈γ⁻¹⌉₊)
    rw [div_le_iff₀ hm_pos, ← inv_le_iff_one_le_mul₀' hγ]
    exact hceil
  obtain ⟨B, hB, hbound⟩ := s.charts.uniform_edge_bound_pow s.strip hm
  obtain ⟨C₀, hC₀, hres⟩ := edge_residual_bound_pow (δ := s.δ) s.charts.inside s.charts.zero m
  let C : ℝ := (4 : ℝ) ^ (γ - 1 / (m : ℝ)) * B * C₀ ^ (1 / (m : ℝ))
  have hC : 0 < C := by
    have h4 : 0 < (4 : ℝ) ^ (γ - 1 / (m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hC₀p : 0 < C₀ ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hC₀ _
    dsimp [C]; positivity
  refine ⟨C, hC, fun n hn w hw => ?_⟩
  have hwn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hwu : w ≠ s.u := fun he => hwn.ne (he ▸ s.unit)
  have hwuc : w ≠ conj s.u := fun he => hwn.ne (he ▸ (norm_conj _).trans s.unit)
  have hep_pos : 0 < ‖edgePoly s.δ w‖ := norm_pos_iff.mpr (edgePoly_ne_zero hwu hwuc)
  have hep_le4 : ‖edgePoly s.δ w‖ ≤ 4 := by
    rw [edgePoly, norm_mul]
    have h1 : ‖w - weldingUnit s.δ‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [weldingUnit_norm]; linarith)
    have h2 : ‖w - conj (weldingUnit s.δ)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_conj, weldingUnit_norm]; linarith)
    nlinarith [norm_nonneg (w - weldingUnit s.δ), norm_nonneg (w - conj (weldingUnit s.δ))]
  have hep_γ_pos : 0 < ‖edgePoly s.δ w‖ ^ γ := Real.rpow_pos_of_pos hep_pos γ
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
    have hwpow : 0 < ‖w‖ ^ n := pow_pos (norm_pos_iff.mpr hw0) n
    have hden : 0 < B ^ m * (‖w‖ ^ n) ^ m := mul_pos (pow_pos hB m) (pow_pos hwpow m)
    have hpow_le : (‖residual (juliaEval n) (s.X w)‖ * ‖edgePoly s.δ w‖ ^ (1 / (m : ℝ))) ^ m ≤
        (B * C₀ ^ (1 / (m : ℝ)) * ‖w‖ ^ n) ^ m := by
      rw [mul_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast (‖edgePoly s.δ w‖ ^ (1 / (m : ℝ))),
        ← Real.rpow_mul hep_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one,
        ← Real.rpow_natCast (C₀ ^ (1 / (m : ℝ))),
        ← Real.rpow_mul hC₀.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      rw [div_pow, div_pow, div_div, mul_div_assoc', div_le_iff₀ hden] at hstep
      nlinarith only [hstep]
    have hroot : ‖residual (juliaEval n) (s.X w)‖ * ‖edgePoly s.δ w‖ ^ (1 / (m : ℝ)) ≤
        B * C₀ ^ (1 / (m : ℝ)) * ‖w‖ ^ n :=
      le_of_pow_le_pow_left₀ hm_ne (by positivity) hpow_le
    have hsplit : ‖edgePoly s.δ w‖ ^ γ =
        ‖edgePoly s.δ w‖ ^ (γ - 1 / (m : ℝ)) * ‖edgePoly s.δ w‖ ^ (1 / (m : ℝ)) := by
      rw [← Real.rpow_add hep_pos, sub_add_cancel]
    have hmul_le : ‖residual (juliaEval n) (s.X w)‖ * ‖edgePoly s.δ w‖ ^ γ ≤ C * ‖w‖ ^ n := by
      rw [hsplit]
      calc
        ‖residual (juliaEval n) (s.X w)‖ *
            (‖edgePoly s.δ w‖ ^ (γ - 1 / (m : ℝ)) * ‖edgePoly s.δ w‖ ^ (1 / (m : ℝ)))
            = ‖edgePoly s.δ w‖ ^ (γ - 1 / (m : ℝ)) *
                (‖residual (juliaEval n) (s.X w)‖ * ‖edgePoly s.δ w‖ ^ (1 / (m : ℝ))) := by ring
        _ ≤ (4 : ℝ) ^ (γ - 1 / (m : ℝ)) * (B * C₀ ^ (1 / (m : ℝ)) * ‖w‖ ^ n) :=
            mul_le_mul (Real.rpow_le_rpow hep_pos.le hep_le4 (by linarith)) hroot
              (by positivity) (Real.rpow_nonneg (by norm_num) _)
        _ = C * ‖w‖ ^ n := by dsimp [C]; ring
    exact (le_div_iff₀ hep_γ_pos).mpr hmul_le

/-! ## Section 2: Sharpened Rate Exponents and Master Cauchy–Abel Bound -/

/-- Sharpened polynomial decay exponent for the `k`-th Kneser harmonic error mode. -/
def sharpHarmonicRate (k : ℕ) (ε : ℝ) : ℝ :=
  (k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re - ε

/-- Sharpened unconditional polynomial convergence exponent (`k = 1`). -/
def sharpCauchyAbelRate (ε : ℝ) : ℝ := sharpHarmonicRate 1 ε

theorem sharpCauchyAbelRate_eq (ε : ℝ) :
    sharpCauchyAbelRate ε = beta upperFixedPoint - 1 - tipLambda.re - ε := by
  simp [sharpCauchyAbelRate, sharpHarmonicRate]

/-- The limiting exponent `beta upperFixedPoint - 1 - tipLambda.re` exceeds `2.65`. -/
theorem sharpCauchyAbelRate_gt : (2.65 : ℝ) < beta upperFixedPoint - 1 - tipLambda.re := by
  have hβ := beta_upperFixedPoint_gt
  have hα := tipLambda_re_lt
  linarith

theorem sharpHarmonicRate_pos_of_le_half {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : γ ≤ 1 / 2) :
    0 < sharpHarmonicRate k γ := by
  have h := harmonicRate_pos hk
  unfold harmonicRate at h
  unfold sharpHarmonicRate
  linarith

namespace WeldSystem
variable (s : WeldSystem)

/-- Upgraded residual bound along `s.flatRay d t` with arbitrary edge penalty `exp (γ * t)`. -/
theorem flatRay_residual_bound_rpow (d : TipForm (stripLift upperFixedPoint s.F))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ T_ray c₀ C_r : ℝ, 2 ≤ T_ray ∧ 0 < c₀ ∧ 0 < C_r ∧
      ∀ t : ℝ, T_ray ≤ t → ∀ n : ℕ, 1 ≤ n →
        ‖residual (juliaEval n) (s.X (s.flatRay d t))‖ ≤
          C_r * Real.exp (γ * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by
  obtain ⟨C_res, hC_res, hres⟩ := residual_uniform_edge_bound_rpow s hγ
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hsinδ : 0 < Real.sin s.δ := Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hsep : 0 < tipSep s.δ := tipSep_pos hδ hπ
  have hs110 : 0 < Real.sin (1 / 10 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hback_small : ∀ᶠ w in 𝓝 (0 : ℂ), ‖d.back w‖ < 1 / 10 :=
    d.back_hol.continuousAt.norm.eventually
      (gt_mem_nhds (by simp [d.back_zero] : ‖d.back 0‖ < 1 / 10))
  obtain ⟨r_b, hr_b, hrb⟩ := Metric.mem_nhds_iff.mp hback_small
  obtain ⟨r_tw, hr_tw, htw_ball⟩ := Metric.mem_nhds_iff.mp (tipWindow_nhds hδ hπ)
  let r_min : ℝ := min r_b r_tw
  have hr_min : 0 < r_min := lt_min hr_b hr_tw
  let T_ray : ℝ := max 2 (-Real.log r_min + 2)
  let c₀ : ℝ := tipSep s.δ ^ 2 / (2 * Real.sin s.δ) * Real.sin (1 / 10 : ℝ) * Real.exp (-1 / 10)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let C_r : ℝ := C_res * Real.exp (γ / 10) / (tipSep s.δ ^ 2) ^ γ
  have hC_r : 0 < C_r := by
    have hsep_p : 0 < (tipSep s.δ ^ 2) ^ γ := Real.rpow_pos_of_pos (sq_pos_of_pos hsep) γ
    dsimp [C_r]; positivity
  refine ⟨T_ray, c₀, C_r, le_max_left _ _, hc₀_pos, hC_r, fun t ht n hn => ?_⟩
  have ht_log : -Real.log r_min + 2 ≤ t := (le_max_right _ _).trans ht
  let q : ℂ := -(t : ℂ) + (1 / 2 : ℂ) * I
  have hq_exp : ‖exp q‖ < r_b := by
    rw [norm_exp, show q.re = -t by simp [q]]
    exact ((Real.lt_log_iff_exp_lt hr_min).mp (by linarith)).trans_le (min_le_left _ _)
  have hb_norm : ‖d.back (exp q)‖ < 1 / 10 := hrb (mem_ball_zero_iff.mpr hq_exp)
  let v : ℂ := q + d.back (exp q)
  have hre_abs : |(d.back (exp q)).re| < 1 / 10 := (abs_re_le_norm _).trans_lt hb_norm
  have him_abs : |(d.back (exp q)).im| < 1 / 10 := (abs_im_le_norm _).trans_lt hb_norm
  have hv_re1 : -t - 1 / 10 < v.re := by
    dsimp only [v, q]; rw [add_re, add_re]; simp; linarith [(abs_lt.mp hre_abs).1]
  have hv_re2 : v.re < -t + 1 / 10 := by
    dsimp only [v, q]; rw [add_re, add_re]; simp; linarith [(abs_lt.mp hre_abs).2]
  have hv_im1 : (1 / 10 : ℝ) < v.im := by
    dsimp only [v, q]; rw [add_im, add_im]; simp; linarith [(abs_lt.mp him_abs).1]
  have hv_im2 : v.im < 3 / 5 := by
    dsimp only [v, q]; rw [add_im, add_im]; simp; linarith [(abs_lt.mp him_abs).2]
  have hv_exp : ‖exp v‖ < r_tw := by
    rw [norm_exp]
    exact ((Real.lt_log_iff_exp_lt hr_min).mp (by linarith)).trans_le (min_le_right _ _)
  have htw : TipWindow s.δ (exp v) := htw_ball (mem_ball_zero_iff.mpr hv_exp)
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
  have hnorm_lt : ‖s.flatRay d t‖ < 1 :=
    hsmall.trans_lt (Real.exp_lt_one_iff.mpr (by nlinarith [Real.exp_pos (-t)]))
  have hpow : ‖s.flatRay d t‖ ^ n ≤ Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hsmall n
    rw [← Real.exp_nat_mul] at hp
    convert hp using 2; ring
  have hedge : Real.exp (-t - 1 / 10) * tipSep s.δ ^ 2 ≤ ‖edgePoly s.δ (s.flatRay d t)‖ := by
    have hw := htw.sep_weight
    rw [norm_exp] at hw
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv_re1.le) (sq_nonneg _)).trans hw
  have hedge_rpow :
      Real.exp (γ * (-t - 1 / 10)) * (tipSep s.δ ^ 2) ^ γ ≤ ‖edgePoly s.δ (s.flatRay d t)‖ ^ γ := by
    have h1 := Real.rpow_le_rpow (by positivity) hedge hγ.le
    rw [Real.mul_rpow (Real.exp_pos _).le (sq_nonneg _), ← Real.exp_mul, mul_comm (-t - 1 / 10) γ] at h1
    exact h1
  have hres_pt := hres n hn (s.flatRay d t) (mem_ball_zero_iff.mpr hnorm_lt)
  have hden_pos : 0 < Real.exp (γ * (-t - 1 / 10)) * (tipSep s.δ ^ 2) ^ γ :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (sq_pos_of_pos hsep) γ)
  calc
    ‖residual (juliaEval n) (s.X (s.flatRay d t))‖
        ≤ C_res * ‖s.flatRay d t‖ ^ n / ‖edgePoly s.δ (s.flatRay d t)‖ ^ γ := hres_pt
    _ ≤ C_res * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) /
          (Real.exp (γ * (-t - 1 / 10)) * (tipSep s.δ ^ 2) ^ γ) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow hC_res.le) hden_pos hedge_rpow
    _ = C_r * Real.exp (γ * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by
        have hexp_inv : (Real.exp (γ * (-t - 1 / 10)))⁻¹ = Real.exp (γ * t) * Real.exp (γ / 10) := by
          rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        dsimp only [C_r]
        rw [div_mul_eq_div_div, div_eq_mul_inv (C_res * _), hexp_inv]; ring

/-- Helper: the top cap integral vanishes exponentially as `M → ∞`. -/
private theorem upper_cauchy_abel_cap_tendsto_sharp {d : TipForm (stripLift upperFixedPoint s.F)}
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

/-- **Sharpened Master Upper-Half-Plane Cauchy–Abel Integral Bound:**
replaces `harmonicRate k` by `sharpHarmonicRate k ε` for every `ε > 0`. -/
theorem upper_cauchy_abel_bound_sharp (w_star : ℂ) (hw_star : w_star ∈ weldInterior)
    {ε : ℝ} (hε : 0 < ε) :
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
              C_m * C_W * (n : ℝ) ^ (-sharpHarmonicRate k ε) := by
  let γ : ℝ := min ε (1 / 2)
  have hγ_pos : 0 < γ := lt_min hε (by norm_num)
  have hγ_le_half : γ ≤ 1 / 2 := min_le_right _ _
  have hγ_le_ε : γ ≤ ε := min_le_left _ _
  obtain ⟨d⟩ := s.strip.tipForm
  obtain ⟨T_tip₀, _, _, C_Λ, C_J, C_v, R_x, _, _, _, hC_Λ, hC_J, hC_v, _,
    hstrip₀, hper₀, _⟩ := s.tip_asymptotics d
  obtain ⟨T_ray, c₀, C_r, _, hc₀, hC_r, hres_ray₀⟩ := s.flatRay_residual_bound_rpow d hγ_pos
  let T_tip : ℝ := max T_tip₀ T_ray
  have hstrip : ∀ q : ℂ, q.re ≤ -T_tip + 1 → (1 / 4 : ℝ) ≤ q.im → q.im ≤ 2.7 →
      s.flatW d q ∈ weldInterior ∧ AnalyticAt ℂ (s.flatW d) q ∧
      s.X (s.flatW d q) = d.flat q ∧ ‖s.X (s.flatW d q)‖ ≤ R_x ∧
      ‖s.Λ (s.flatW d q)‖ ≤ C_Λ * Real.exp ((beta upperFixedPoint - 1) * q.re) ∧
      ‖(deriv tetration (s.weldTau (s.flatW d q)))⁻¹‖ ≤ C_J * Real.exp (-tipLambda.re * q.re) ∧
      ‖deriv (fun z => s.weldTau (s.flatW d z)) q‖ ≤ C_v := fun q hre h1 h2 =>
    hstrip₀ q (by linarith [le_max_left T_tip₀ T_ray]) h1 h2
  have hper : ∀ t : ℝ, T_tip ≤ t →
      s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I + tipDifferencePeriod)) =
        s.weldTau (s.flatW d (-(t : ℂ) + (1 / 2 : ℂ) * I)) + 1 := fun t ht =>
    hper₀ t ((le_max_left _ _).trans ht)
  have hres_ray : ∀ t : ℝ, T_tip ≤ t → ∀ n : ℕ, 1 ≤ n →
      ‖residual (juliaEval n) (s.X (s.flatRay d t))‖ ≤
        C_r * Real.exp (γ * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := fun t ht =>
    hres_ray₀ t ((le_max_right _ _).trans ht)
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
  have hη_pos : 0 < sharpHarmonicRate k γ := sharpHarmonicRate_pos_of_le_half hk hγ_le_half
  obtain ⟨C_geom, hC_geom, hgeom⟩ := geom_decay_le_rpow hr_seg0 hr_seg1 (η := sharpHarmonicRate k γ)
  let C_A := C_seg * B_JA * B_DA * C_geom
  let C_B := (C_r * C_J * C_Λ ^ k * C_v) *
    (c₀ ^ (-sharpHarmonicRate k γ) * Real.Gamma (sharpHarmonicRate k γ))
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
  have hPieceA : ‖G (s.weldTau w_end) - G (s.weldTau w_star)‖ ≤
      C_A * C_W * (n : ℝ) ^ (-sharpHarmonicRate k γ) := by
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
      _ ≤ C_seg * (C_geom * (n : ℝ) ^ (-sharpHarmonicRate k γ)) * B_JA * C_W * B_DA := by
          have hB1 : 0 ≤ B_JA := le_trans zero_le_one (le_max_right _ _)
          have hB2 : 0 ≤ B_DA := le_trans zero_le_one (le_max_right _ _)
          have hgr := hgeom n hn
          gcongr
      _ = C_A * C_W * (n : ℝ) ^ (-sharpHarmonicRate k γ) := by dsimp [C_A]; ring
  have hPieceB (M : ℝ) (hM : T_tip ≤ M) :
      ‖G (s.weldTau (s.flatRay d M)) - G (s.weldTau w_end)‖ ≤
        C_B * C_W * (n : ℝ) ^ (-sharpHarmonicRate k γ) := by
    let φB : ℝ → ℂ := fun t => G (s.weldTau (s.flatRay d t))
    let gB : ℝ → ℝ := fun t =>
      (C_r * C_J * C_Λ ^ k * C_v * C_W) *
        (Real.exp (-sharpHarmonicRate k γ * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)))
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
              ≤ (C_r * Real.exp (γ * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t))) *
                  (C_J * Real.exp (tipLambda.re * t)) *
                  (C_W * C_Λ ^ k * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t)) * C_v := by
            exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
              h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity)
          _ = gB t := by
            dsimp only [gB, sharpHarmonicRate]
            have hexp_comb :
                Real.exp (γ * t) * Real.exp (tipLambda.re * t) *
                  Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t) =
                Real.exp (-((k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re - γ) * t) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc
              _ = (C_r * C_J * C_Λ ^ k * C_v * C_W) *
                    (Real.exp (γ * t) * Real.exp (tipLambda.re * t) *
                      Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t)) *
                    Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by ring
              _ = _ := by rw [hexp_comb]; ring)
    have ⟨hfull_int, hint_tail⟩ :=
      integral_exp_neg_mul_exp_neg_exp_le hη_pos hc₀ (by omega : 0 < n) T_tip
    have hmono_int : ∫ t in Ioo T_tip M,
        Real.exp (-sharpHarmonicRate k γ * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) ≤
        ∫ t in Ioi T_tip,
        Real.exp (-sharpHarmonicRate k γ * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) :=
      setIntegral_mono_set hfull_int (ae_of_all _ fun t => by positivity)
        (Eventually.of_forall fun t ht => ht.1)
    have hconst_pos : 0 ≤ C_r * C_J * C_Λ ^ k * C_v * C_W := by positivity
    calc
      ‖G (s.weldTau (s.flatRay d M)) - G (s.weldTau w_end)‖
          ≤ ∫ t in Ioo T_tip M, gB t := hle
      _ = (C_r * C_J * C_Λ ^ k * C_v * C_W) *
            ∫ t in Ioo T_tip M,
              Real.exp (-sharpHarmonicRate k γ * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by
            dsimp only [gB]; rw [integral_const_mul]
      _ ≤ (C_r * C_J * C_Λ ^ k * C_v * C_W) *
            ((c₀ ^ (-sharpHarmonicRate k γ) * Real.Gamma (sharpHarmonicRate k γ)) *
              (n : ℝ) ^ (-sharpHarmonicRate k γ)) :=
            mul_le_mul_of_nonneg_left (hmono_int.trans hint_tail) hconst_pos
      _ = C_B * C_W * (n : ℝ) ^ (-sharpHarmonicRate k γ) := by dsimp only [C_B]; ring
  have hCap_tendsto : Tendsto (fun M : ℝ => ‖G (s.weldTau (s.flatRay d M))‖) atTop (𝓝 0) :=
    s.upper_cauchy_abel_cap_tendsto_sharp hT_hi_ge hδ₀_lt1 hC_Λ hC_J hC_W hk
      hstrip hper hray_im_large hW_bound hF_deriv
  rw [hInt_eq]
  have hbound_M : ∀ᶠ M : ℝ in atTop,
      ‖G (s.weldTau w_star)‖ ≤
        (C_A + C_B) * C_W * (n : ℝ) ^ (-sharpHarmonicRate k γ) + ‖G (s.weldTau (s.flatRay d M))‖ := by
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
  have hlim := hCap_tendsto.const_add ((C_A + C_B) * C_W * (n : ℝ) ^ (-sharpHarmonicRate k γ))
  rw [add_zero] at hlim
  have hγ_res : ‖G (s.weldTau w_star)‖ ≤ (C_A + C_B) * C_W * (n : ℝ) ^ (-sharpHarmonicRate k γ) :=
    ge_of_tendsto hlim hbound_M
  have hexp_mono : (n : ℝ) ^ (-sharpHarmonicRate k γ) ≤ (n : ℝ) ^ (-sharpHarmonicRate k ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by unfold sharpHarmonicRate; linarith)
  exact hγ_res.trans (mul_le_mul_of_nonneg_left hexp_mono (mul_pos (add_pos hC_A_pos hC_B_pos) hC_W).le)

end WeldSystem

/-! ## Section 3: Sharpened Harmonic Mode Decay -/

private theorem rect_bottom_eq_top_sub_vert_sharp {f : ℂ → ℂ} {a c d : ℝ}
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

/-- **Sharpened Harmonic Mode Decay:**
For every `k ≥ 1` and every `ε > 0`, `‖harmonicError k n‖ ≤ C * n ^ (-sharpHarmonicRate k ε)`
for all `n ≥ 1`. -/
theorem harmonic_coeff_decay_sharp (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖harmonicError k n‖ ≤ C * (n : ℝ) ^ (-sharpHarmonicRate k ε) := by
  obtain ⟨s, _⟩ := Preprint.geometry
  obtain ⟨ρ₀, r_b, hρ₀, _, hr_b0, hr_b1, g, hg⟩ := s.exists_local_abel_inverse
  obtain ⟨δ_s, hδ_s, hstrip⟩ := exists_tetration_strip (a := -1) (b := 0)
    (fun t ht => kneser_real_image_covers_Icc ht)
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
  obtain ⟨δ₀, hδ₀, _, _, hmaster⟩ := s.upper_cauchy_abel_bound_sharp w_star hw_star hε
  obtain ⟨C_m, hC_m, hbound_top⟩ := hmaster k hk
  obtain ⟨C_b, hC_b, hres_b⟩ := s.residual_bound_of_norm_le hr_b0.le hr_b1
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
  obtain ⟨C_g, hC_g, hgeom⟩ := geom_decay_le_rpow hr_b0.le hr_b1 (η := sharpHarmonicRate k ε)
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
    have hr := rect_bottom_eq_top_sub_vert_sharp hdiff' hi_r hi_l
    simpa only [neg_add_cancel, ofReal_zero, zero_mul, add_zero, ofReal_neg, ofReal_one] using hr
  have hvert_bound : ‖∫ y in (0 : ℝ)..δ₁,
      (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I))‖ ≤
      δ₁ * C_b * B_Jv * C_g * (n : ℝ) ^ (-sharpHarmonicRate k ε) := by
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
      _ ≤ C_b * (C_g * (n : ℝ) ^ (-sharpHarmonicRate k ε)) * B_Jv * δ₁ := by
          have hgr := hgeom n hn; gcongr
      _ = δ₁ * C_b * B_Jv * C_g * (n : ℝ) ^ (-sharpHarmonicRate k ε) := by ring
  rw [harmonicError_eq_integral_of_pos hk n, norm_mul, norm_inv]
  change ‖deriv kneser 1‖⁻¹ * ‖∫ x in (-1 : ℝ)..0, f (x : ℂ)‖ ≤ _
  rw [hbot_eq]
  have htri : ‖(∫ u in (0 : ℝ)..1, f (((-1 : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ))) -
      I * ∫ y in (0 : ℝ)..δ₁, (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I))‖ ≤
      (C_m + δ₁ * C_b * B_Jv * C_g) * (n : ℝ) ^ (-sharpHarmonicRate k ε) := by
    calc
      _ ≤ ‖∫ u in (0 : ℝ)..1, f (((-1 : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ))‖ +
          ‖I * ∫ y in (0 : ℝ)..δ₁, (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I))‖ :=
          norm_sub_le _ _
      _ = ‖∫ u in (0 : ℝ)..1, f (((-1 : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ))‖ +
          ‖∫ y in (0 : ℝ)..δ₁, (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I))‖ := by
          rw [norm_mul, norm_I, one_mul]
      _ ≤ C_m * (n : ℝ) ^ (-sharpHarmonicRate k ε) +
          δ₁ * C_b * B_Jv * C_g * (n : ℝ) ^ (-sharpHarmonicRate k ε) :=
          add_le_add htop_bound hvert_bound
      _ = (C_m + δ₁ * C_b * B_Jv * C_g) * (n : ℝ) ^ (-sharpHarmonicRate k ε) := by ring
  calc
    ‖deriv kneser 1‖⁻¹ * _ ≤
        ‖deriv kneser 1‖⁻¹ * ((C_m + δ₁ * C_b * B_Jv * C_g) * (n : ℝ) ^ (-sharpHarmonicRate k ε)) :=
      mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (norm_nonneg _))
    _ = C_tot * (n : ℝ) ^ (-sharpHarmonicRate k ε) := by dsimp [C_tot]; ring

/-! ## Section 4: Sharpened Pointwise, Interval, and Taylor Coefficient Rates -/

private theorem rect_pole_integral_sharp {a b δ : ℝ} {z₀ : ℂ}
    (ha : a < z₀.re) (hb : z₀.re < b) (him : |z₀.im| < δ) :
    (∫ x in a..b, (((x : ℂ) + ((-δ : ℝ) : ℂ) * I) - z₀)⁻¹) -
      (∫ x in a..b, (((x : ℂ) + (δ : ℂ) * I) - z₀)⁻¹) +
      I * (∫ y in (-δ)..δ, (((b : ℂ) + (y : ℂ) * I) - z₀)⁻¹) -
      I * (∫ y in (-δ)..δ, (((a : ℂ) + (y : ℂ) * I) - z₀)⁻¹) = fullTurn := by
  have him1 : -δ < z₀.im := (abs_lt.mp him).1
  have him2 : z₀.im < δ := (abs_lt.mp him).2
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

private theorem rect_pairedKernel_residue_sharp {H : ℂ → ℂ} {a δ : ℝ} {m : ℤ} {τ₀ : ℂ}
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
      have hdE_a : AnalyticAt ℂ (dslope E τ₀) τ := by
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
  have hpole0 := rect_pole_integral_sharp ha_0 hb_0 him_0
  have hpolem := rect_pole_integral_sharp (δ := δ) (z₀ := (m : ℂ)) (by simpa using ha_m)
    (by simpa using hb_m) (by simp [hδ])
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

private theorem juliaAbel_rate_on_box_sharp (s : WeldSystem) {a η δ₁ ε : ℝ} {m : ℤ}
    {ρ₀ r_b : ℝ} {g : ℂ → ℂ}
    (hη : 0 < η) (hδ₁ : 0 < δ₁) (hε : 0 < ε) (hr_b0 : 0 < r_b) (hr_b1 : r_b < 1)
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
        τ₀.re ∈ Icc (a + η / 2) (a + 1 - η / 2) → |τ₀.im| ≤ δ₀ / 2 →
          ‖juliaAbel n τ₀ - deriv kneser 1‖ ≤ C * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by
  have htop_ball : (a : ℂ) + (δ₁ : ℂ) * I ∈ ball (-1 : ℂ) ρ₀ :=
    hvert_ball δ₁ (by rw [abs_of_pos hδ₁])
  have htop_im : 0 < ((a : ℂ) + (δ₁ : ℂ) * I).im := by simpa using hδ₁
  let w_star := g ((a : ℂ) + (δ₁ : ℂ) * I)
  have hw_star : w_star ∈ weldInterior := ((hg _ htop_ball).2.2.2 htop_im).1
  have hτ_star : s.weldTau w_star = (a : ℂ) + (δ₁ : ℂ) * I := ((hg _ htop_ball).2.2.2 htop_im).2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, _, hmaster⟩ := s.upper_cauchy_abel_bound_sharp w_star hw_star hε
  have hδ₀_lt1 : δ₀ < δ₁ := by simpa [hτ_star] using hδ₀_lt
  obtain ⟨C_m, hC_m, hbound_top⟩ := hmaster 1 le_rfl
  obtain ⟨C_K, hC_K, hK_props⟩ := pairedKernel_upper_props hδ₀_pos
  obtain ⟨C_b, hC_b, hres_b⟩ := s.residual_bound_of_norm_le hr_b0.le hr_b1
  obtain ⟨C_g, hC_g, hgeom⟩ := geom_decay_le_rpow hr_b0.le hr_b1 (η := sharpCauchyAbelRate ε)
  have hJv_cont : ContinuousOn (fun y : ℝ => ‖(deriv tetration ((a : ℂ) + (y : ℂ) * I))⁻¹‖)
      (Icc (-δ₁) δ₁) := by
    intro y hy
    have h1 := hstrip ((a : ℂ) + (y : ℂ) * I) (by simp) (abs_le.mpr (by simpa using hy))
    have hline : ContinuousAt (fun r : ℝ => (a : ℂ) + (r : ℂ) * I) y := by fun_prop
    exact ((h1.1.deriv.continuousAt.inv₀ h1.2.1).comp_of_eq hline rfl).norm.continuousWithinAt
  obtain ⟨M_Jv, hM_Jv⟩ := isCompact_Icc.bddAbove_image hJv_cont
  let B_Jv := max M_Jv 1
  have hB_Jv : 0 < B_Jv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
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
  let Ku : Set ℂ := Icc (-1 + η / 2) (-η / 2) ×ℂ Icc (-(2 * δ₁)) (2 * δ₁)
  have hKu_comp : IsCompact Ku := isCompact_Icc.reProdIm isCompact_Icc
  have hKu_cont : ContinuousOn (fun u : ℂ => ‖exp (fullTurn * u) - 1‖) Ku :=
    ((continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).norm.continuousOn
  have hKu_pos : ∀ u ∈ Ku, 0 < ‖exp (fullTurn * u) - 1‖ := fun u hu => by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr (hexp_ne_one_of_re ?_ ?_))
    · linarith [hu.1.1]
    · linarith [hu.1.2]
  obtain ⟨c_u, hc_u, hc_u_le⟩ := hKu_comp.exists_forall_le' hKu_cont hKu_pos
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
  have hKv_bound (τ₀ : ℂ) (hτ₀_re : τ₀.re ∈ Icc (a + η / 2) (a + 1 - η / 2))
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
  have hres_id := rect_pairedKernel_residue_sharp (H := juliaAbel n) (a := a) (δ := δ₁) (m := m) (τ₀ := τ₀)
    hδ₁ hm_lo hm_hi (by linarith [hτ₀_re.1]) (by linarith [hτ₀_re.2]) hτ₀_im_lt hH_ana
  rw [hm_val n hn] at hres_id
  have hK_τ₀ := hK_props τ₀ hτ₀_im
  have htop_b := hbound_top (pairedKernel τ₀) C_K hC_K hK_τ₀.1
    (fun τ _ => pairedKernel_periodic τ₀ τ) (fun τ hτ => by simpa only [pow_one] using (hK_τ₀.2 τ hτ).2.2) n hn
  rw [hτ_star] at htop_b
  have hcτ₀_im : |(conj τ₀).im| ≤ δ₀ / 2 := by simpa using hτ₀_im
  have hK_cτ₀ := hK_props (conj τ₀) hcτ₀_im
  have hbot_conj_b := hbound_top (pairedKernel (conj τ₀)) C_K hC_K hK_cτ₀.1
    (fun τ _ => pairedKernel_periodic (conj τ₀) τ) (fun τ hτ => by simpa only [pow_one] using (hK_cτ₀.2 τ hτ).2.2) n hn
  rw [hτ_star] at hbot_conj_b
  have hbot_b : ‖∫ u in (0 : ℝ)..1,
      juliaAbel n (((a : ℂ) + ((-δ₁ : ℝ) : ℂ) * I) + (u : ℂ)) *
        pairedKernel τ₀ (((a : ℂ) + ((-δ₁ : ℝ) : ℂ) * I) + (u : ℂ))‖ ≤
      C_m * C_K * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by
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
      have hτu_conj : conj τu = ((a : ℂ) + ((-δ₁ : ℝ) : ℂ) * I) + (u : ℂ) := by simp [τu]
      have hτu_im : δ₀ < τu.im := by simpa [τu] using hδ₀_lt1
      have hτu_ne : τu.im ≠ 0 := (hδ₀_pos.trans hτu_im).ne'
      have hKc := hK_cτ₀.2 τu hτu_im
      rw [← hτu_conj, map_mul, ← juliaAbel_conj n hτu_ne,
        pairedKernel_conj hKc.1 hKc.2.1, Complex.conj_conj]
    rw [heq_conj, norm_conj]
    exact hbot_conj_b
  have hvert_b : ‖∫ y in (-δ₁)..δ₁,
      (juliaAbel n ((a : ℂ) + (y : ℂ) * I + 1) - juliaAbel n ((a : ℂ) + (y : ℂ) * I)) *
        pairedKernel τ₀ ((a : ℂ) + (y : ℂ) * I)‖ ≤
      (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g) * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ =>
        (juliaAbel n ((a : ℂ) + (y : ℂ) * I + 1) - juliaAbel n ((a : ℂ) + (y : ℂ) * I)) *
          pairedKernel τ₀ ((a : ℂ) + (y : ℂ) * I))
      (a := -δ₁) (b := δ₁) (C := C_b * r_b ^ n * B_Jv * B_Kv) (by
        intro y hy
        rw [uIoc_of_le (by linarith : -δ₁ ≤ δ₁)] at hy
        have hyc : y ∈ Icc (-δ₁) δ₁ := ⟨hy.1.le, hy.2⟩
        have h1 := hstrip ((a : ℂ) + (y : ℂ) * I) (by simp) (abs_le.mpr (by simpa using hyc))
        have h2 := hstrip ((a : ℂ) + (y : ℂ) * I + 1) (by simp) (abs_le.mpr (by simpa using hyc))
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
      _ ≤ C_b * (C_g * (n : ℝ) ^ (-sharpCauchyAbelRate ε)) * B_Jv * B_Kv * (2 * δ₁) := by
          have hgr := hgeom n hn; gcongr
      _ = (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g) * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by ring
  have hnorm_id := congrArg norm hres_id
  have hft : ‖fullTurn‖ = 2 * Real.pi := by
    dsimp [fullTurn]
    rw [norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hft] at hnorm_id
  have hrhs_le : (2 * Real.pi) * ‖juliaAbel n τ₀ - deriv kneser 1‖ ≤
      (2 * (C_m * C_K) + (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g)) * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by
    rw [hnorm_id]
    calc
      ‖_ - _ + I * _‖ ≤ ‖_ - _‖ + ‖I * _‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := by rw [norm_mul, norm_I, one_mul]; gcongr; exact norm_sub_le _ _
      _ ≤ (C_m * C_K * (n : ℝ) ^ (-sharpCauchyAbelRate ε) + C_m * C_K * (n : ℝ) ^ (-sharpCauchyAbelRate ε)) +
          (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g) * (n : ℝ) ^ (-sharpCauchyAbelRate ε) :=
          add_le_add (add_le_add hbot_b htop_b) hvert_b
      _ = _ := by ring
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  calc
    ‖juliaAbel n τ₀ - deriv kneser 1‖
        = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ‖juliaAbel n τ₀ - deriv kneser 1‖) := by
          field_simp [h2pi.ne']
    _ ≤ (2 * Real.pi)⁻¹ *
          ((2 * (C_m * C_K) + (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g)) * (n : ℝ) ^ (-sharpCauchyAbelRate ε)) :=
        mul_le_mul_of_nonneg_left hrhs_le (inv_nonneg.mpr h2pi.le)
    _ = C_box * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by dsimp [C_box]; ring

/-- **Sharpened Complex-Neighborhood Polynomial Convergence Rate:**
For every `ε > 0`, there exists a connected open complex neighborhood `U ⊆ ball 0 R` of `[0, 1]`
and `C > 0` such that `‖juliaEval n z - P z‖ ≤ C * n ^ (-sharpCauchyAbelRate ε)` uniformly on `U`. -/
theorem julia_polynomial_rate_sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ U) ∧ U ⊆ ball (0 : ℂ) R ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ U,
        ‖juliaEval n z - P z‖ ≤ C * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by
  obtain ⟨s, _⟩ := Preprint.geometry
  obtain ⟨ρ₀, r_b, hρ₀, _, hr_b0, hr_b1, g, hg⟩ := s.exists_local_abel_inverse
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
  let η : ℝ := min (min (ρ₀ / 4) (1 / 8 : ℝ))
    (min ((-1 - (kneser ((-R / 2 : ℝ) : ℂ)).re) / 2) ((kneser (((1 + R) / 2 : ℝ) : ℂ)).re / 2))
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by norm_num))
    (lt_min (by linarith) (by linarith))
  have hη_ρ : η ≤ ρ₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_8 : η ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hcov_ext : ∀ t ∈ Icc (-1 - η) η, ∃ x : ℝ, x ∈ Ioo (-R) R ∧ (kneser (x : ℂ)).re = t := by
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
      have : η ≤ (-1 - (kneser ((-R / 2 : ℝ) : ℂ)).re) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [ht.1]
    have h2 : t ≤ (kneser (((1 + R) / 2 : ℝ) : ℂ)).re := by
      have : η ≤ (kneser (((1 + R) / 2 : ℝ) : ℂ)).re / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [ht.2]
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc (by linarith : (-R / 2 : ℝ) ≤ (1 + R) / 2)
      hcont ⟨h1, h2⟩
    exact ⟨x, hsub hx, hxe⟩
  obtain ⟨δ_s, hδ_s, hstrip⟩ := exists_tetration_strip hcov_ext
  let δ₁ : ℝ := min (ρ₀ / 4) (δ_s / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (half_pos hδ_s)
  have hδ₁_ρ : δ₁ ≤ ρ₀ / 4 := min_le_left _ _
  have hδ₁_s : δ₁ ≤ δ_s := (min_le_right _ _).trans (half_lt_self hδ_s).le
  obtain ⟨δ₀₁, C₁, hδ₀₁, hδ₀₁_lt, hC₁, hbox1⟩ := juliaAbel_rate_on_box_sharp s
    (a := -1 - η) (η := η) (δ₁ := δ₁) (ε := ε) (m := -1) (ρ₀ := ρ₀) (r_b := r_b) (g := g)
    hη_pos hδ₁_pos hε hr_b0 hr_b1 (by push_cast; linarith) (by push_cast; linarith)
    (fun n _ => by simpa using juliaAbel_neg_one n)
    (fun y hy => by
      rw [mem_ball, Complex.dist_eq]
      have hsub : ((-1 - η : ℝ) : ℂ) + (y : ℂ) * I - (-1 : ℂ) = (-(η : ℂ)) + (y : ℂ) * I := by
        push_cast; ring
      rw [hsub]
      calc
        ‖-(η : ℂ) + (y : ℂ) * I‖ ≤ ‖-(η : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
        _ = η + |y| := by
            rw [norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη_pos]
        _ < ρ₀ := by linarith)
    hg
    (fun τ hre him => hstrip τ ⟨hre.1, by linarith [hre.2]⟩ (him.trans hδ₁_s))
  obtain ⟨δ₀₂, C₂, hδ₀₂, _, _, hbox2⟩ := juliaAbel_rate_on_box_sharp s
    (a := -1 + η) (η := η) (δ₁ := δ₁) (ε := ε) (m := 0) (ρ₀ := ρ₀) (r_b := r_b) (g := g)
    hη_pos hδ₁_pos hε hr_b0 hr_b1 (by push_cast; linarith) (by push_cast; linarith)
    (fun n hn => by simpa using juliaAbel_zero hn)
    (fun y hy => by
      rw [mem_ball, Complex.dist_eq]
      have hsub : ((-1 + η : ℝ) : ℂ) + (y : ℂ) * I - (-1 : ℂ) = (η : ℂ) + (y : ℂ) * I := by
        push_cast; ring
      rw [hsub]
      calc
        ‖(η : ℂ) + (y : ℂ) * I‖ ≤ ‖(η : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
        _ = η + |y| := by
            rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη_pos]
        _ < ρ₀ := by linarith)
    hg
    (fun τ hre him => hstrip τ ⟨by linarith [hre.1], by linarith [hre.2]⟩ (him.trans hδ₁_s))
  let δ₀ := min δ₀₁ δ₀₂
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₀₁ hδ₀₂
  have hδ₀_lt : δ₀ < δ₁ := (min_le_left _ _).trans_lt hδ₀₁_lt
  let B_open : Set ℂ := Ioo (-1 - η / 2) (η / 2) ×ℂ Ioo (-(δ₀ / 2)) (δ₀ / 2)
  let B_cl : Set ℂ := Icc (-1 - η / 2) (η / 2) ×ℂ Icc (-(δ₀ / 2)) (δ₀ / 2)
  have hB_sub : B_open ⊆ B_cl := fun τ hτ => ⟨Ioo_subset_Icc_self hτ.1, Ioo_subset_Icc_self hτ.2⟩
  have hB_strip (τ : ℂ) (hτ : τ ∈ B_cl) :
      AnalyticAt ℂ tetration τ ∧ deriv tetration τ ≠ 0 ∧ tetration τ ∈ ball (0 : ℂ) R :=
    hstrip τ ⟨by linarith [hτ.1.1], by linarith [hτ.1.2]⟩
      ((abs_le.mpr hτ.2).trans (by linarith))
  have habel_cl (n : ℕ) (hn : 1 ≤ n) (τ : ℂ) (hτ : τ ∈ B_cl) :
      ‖juliaAbel n τ - deriv kneser 1‖ ≤ max C₁ C₂ * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by
    have him : |τ.im| ≤ δ₀ / 2 := abs_le.mpr hτ.2
    by_cases hre : τ.re ≤ -3 * η / 2
    · have h1 := hbox1 n hn τ ⟨by linarith [hτ.1.1], by linarith⟩
        (him.trans (by linarith [min_le_left δ₀₁ δ₀₂]))
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have h2 := hbox2 n hn τ ⟨by linarith, by linarith [hτ.1.2]⟩
        (him.trans (by linarith [min_le_right δ₀₁ δ₀₂]))
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hB_open_isOpen : IsOpen B_open := isOpen_Ioo.reProdIm isOpen_Ioo
  have hB_open_conv : Convex ℝ B_open := by
    intro x hx y hy a b ha hb hab
    exact ⟨by change (a • x + b • y).re ∈ Ioo (-1 - η / 2) (η / 2)
              simpa only [add_re, smul_re, smul_eq_mul] using
                convex_Ioo (-1 - η / 2) (η / 2) hx.1 hy.1 ha hb hab,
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
  have hDT_cont : ContinuousOn (fun τ => ‖deriv tetration τ‖) B_cl := fun τ hτ =>
    (hB_strip τ hτ).1.deriv.continuousAt.norm.continuousWithinAt
  obtain ⟨M_T, hM_T⟩ := (isCompact_Icc.reProdIm isCompact_Icc).bddAbove_image hDT_cont
  let B_T := max M_T 1
  have hB_T : 0 < B_T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let U : Set ℂ := tetration '' B_open
  refine ⟨U, ?_, ?_, ?_, ?_, B_T * max C₁ C₂, mul_pos hB_T (lt_of_lt_of_le hC₁ (le_max_left _ _)),
    fun n hn z hz => ?_⟩
  · rw [isOpen_iff_mem_nhds]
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
  · exact hB_open_conv.isPreconnected.image tetration
      (fun τ hτ => (hB_strip τ (hB_sub hτ)).1.continuousAt.continuousWithinAt)
  · intro x hx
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
  · rintro z ⟨τ, hτ, rfl⟩
    exact (hB_strip τ (hB_sub hτ)).2.2
  · obtain ⟨τ, hτ, rfl⟩ := hz
    have hTa := (hB_strip τ (hB_sub hτ)).1
    have hTd := (hB_strip τ (hB_sub hτ)).2.1
    have hTz := (hB_strip τ (hB_sub hτ)).2.2
    have hchain : deriv kneser (tetration τ) * deriv tetration τ = 1 := by
      have hev : (fun u => kneser (tetration u)) =ᶠ[𝓝 τ] id := by
        filter_upwards [hB_open_isOpen.mem_nhds hτ] with u hu using hkT_eq hu
      have hc := ((kneser_chart.holo _ (mem_ball_zero_iff.mp hTz)).differentiableAt.hasDerivAt.comp
        τ hTa.differentiableAt.hasDerivAt).congr_of_eventuallyEq hev.symm
      simpa [deriv_id] using hc.deriv.symm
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
          ≤ B_T * (max C₁ C₂ * (n : ℝ) ^ (-sharpCauchyAbelRate ε)) :=
          mul_le_mul h1 h2 (norm_nonneg _) hB_T.le
      _ = (B_T * max C₁ C₂) * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by ring

/-- **Sharpened Uniform Polynomial Convergence Rate on `[0, 1]`:** -/
theorem julia_interval_polynomial_rate_sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖juliaEval n (x : ℂ) - P (x : ℂ)‖ ≤ C * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by
  obtain ⟨U, _, _, hIcc, _, C, hC, hbound⟩ := julia_polynomial_rate_sharp hε
  exact ⟨C, hC, fun n hn x hx => hbound n hn (x : ℂ) (hIcc x hx)⟩

/-- **Sharpened Polynomial Convergence Rate for Every Fixed Taylor Coefficient:** -/
theorem julia_coeff_polynomial_rate_sharp (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(juliaPoly n).coeff j - iteratedDeriv j P 0 / (j.factorial : ℂ)‖ ≤
        C * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by
  obtain ⟨U, hU_open, _, hIcc, hU_ball, C, hC, hbound⟩ := julia_polynomial_rate_sharp hε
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
  have hf_bound : ∀ w ∈ sphere (0 : ℂ) 1, ‖f w‖ ≤ C * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by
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

/-! ## Section 5: Sharpened Reconstructed Kneser Real Tetration Rate -/

private theorem abs_log_sub_log_le_sharp {m u v : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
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

private theorem abs_exp_sub_exp_le_sharp {M a b : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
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

private theorem iterate_exp_lipschitz_sharp (K : ℕ) :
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
            abs_exp_sub_exp_le_sharp hu_le hv_le
        _ ≤ Real.exp (Real.exp^[K] 1) * (L * |u - v|) :=
            mul_le_mul_of_nonneg_left (hL_bound K le_rfl u hu v hv) (Real.exp_pos _).le
        _ = L' * |u - v| := by dsimp [L']; ring

/-- Sharpened polynomial convergence rate for the inverse coordinate `root (coord (poly n))`
uniformly on `[0, 1]`. -/
theorem root_polynomial_rate_sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ h ∈ Icc (0 : ℝ) 1,
      |Reconstruction.root (Reconstruction.coord (Reconstruction.poly n)) h -
        Reconstruction.root (fun x => Reconstruction.abel x + 1) h| ≤
        C * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by
  let γ : ℝ := min ε (1 / 2)
  have hγ_pos : 0 < γ := lt_min hε (by norm_num)
  have hγ_le_half : γ ≤ 1 / 2 := min_le_right _ _
  have hγ_le_ε : γ ≤ ε := min_le_left _ _
  obtain ⟨C₀, hC₀, hrate⟩ := julia_interval_polynomial_rate_sharp hγ_pos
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
  have htend0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-sharpCauchyAbelRate γ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sharpHarmonicRate_pos_of_le_half le_rfl hγ_le_half)).comp
      tendsto_natCast_atTop_atTop
  have hev_f : ∀ᶠ n : ℕ in atTop, C₀ * (n : ℝ) ^ (-sharpCauchyAbelRate γ) ≤ m_f / 2 := by
    have h := (htend0.const_mul C₀).eventually (Iio_mem_nhds (by rw [mul_zero]; exact half_pos hm_f))
    exact h.mono fun n hn => hn.le
  have hev_M : ∀ᶠ n : ℕ in atTop, C_mass * (n : ℝ) ^ (-sharpCauchyAbelRate γ) ≤ M₁ / 2 := by
    have h := (htend0.const_mul C_mass).eventually (Iio_mem_nhds (by rw [mul_zero]; exact half_pos hM1_pos))
    exact h.mono fun n hn => hn.le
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
      |Reconstruction.poly n x - Reconstruction.field x| ≤ C₀ * (n : ℝ) ^ (-sharpCauchyAbelRate γ) := by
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
        C_mass * (n : ℝ) ^ (-sharpCauchyAbelRate γ) := by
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
          ≤ (C₀ * (n : ℝ) ^ (-sharpCauchyAbelRate γ)) / (m_f ^ 2 / 2) :=
          div_le_div₀ (by positivity) (hpoly_diff x hx) (by positivity) hden
      _ = C_mass * (n : ℝ) ^ (-sharpCauchyAbelRate γ) := by dsimp [C_mass]; ring
  have hmass_diff (x : ℝ) (hx : x ∈ Reconstruction.J) :
      |Reconstruction.mass (Reconstruction.poly n) x -
        Reconstruction.mass Reconstruction.field x| ≤ C_mass * (n : ℝ) ^ (-sharpCauchyAbelRate γ) := by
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
      (a := 0) (b := x) (C := C_mass * (n : ℝ) ^ (-sharpCauchyAbelRate γ)) (by
        intro t ht
        rw [uIoc_of_le hx.1] at ht
        simpa only [Real.norm_eq_abs] using hinv_diff t ⟨ht.1.le, ht.2.trans hx.2⟩)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hle
    exact hle.trans (mul_le_of_le_one_right (by positivity) hx.2)
  have hmass_field_le (x : ℝ) (hx : x ∈ Reconstruction.J) :
      |Reconstruction.mass Reconstruction.field x| ≤ M₁ := by
    have hme := Reconstruction.mass_exact x hx
    have hax : Reconstruction.abel x + 1 ∈ Reconstruction.J := by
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
        C_coord * (n : ℝ) ^ (-sharpCauchyAbelRate γ) := by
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
        2 * M₁ * (C_mass * (n : ℝ) ^ (-sharpCauchyAbelRate γ)) := by
      calc
        _ ≤ |(Reconstruction.mass (Reconstruction.poly n) x - Reconstruction.mass Reconstruction.field x) * M₁| +
            |Reconstruction.mass Reconstruction.field x * (M₁ - Reconstruction.mass (Reconstruction.poly n) 1)| :=
            abs_add_le _ _
        _ = |Reconstruction.mass (Reconstruction.poly n) x - Reconstruction.mass Reconstruction.field x| * M₁ +
            |Reconstruction.mass Reconstruction.field x| *
              |Reconstruction.mass (Reconstruction.poly n) 1 - M₁| := by
            rw [abs_mul, abs_mul, abs_of_pos hM1_pos, abs_sub_comm M₁]
        _ ≤ (C_mass * (n : ℝ) ^ (-sharpCauchyAbelRate γ)) * M₁ +
            M₁ * (C_mass * (n : ℝ) ^ (-sharpCauchyAbelRate γ)) :=
            add_le_add (mul_le_mul_of_nonneg_right (hmass_diff x hx) hM1_pos.le)
              (mul_le_mul (hmass_field_le x hx) hm1_diff (abs_nonneg _) hM1_pos.le)
        _ = 2 * M₁ * (C_mass * (n : ℝ) ^ (-sharpCauchyAbelRate γ)) := by ring
    have hden : M₁ ^ 2 / 2 ≤ Reconstruction.mass (Reconstruction.poly n) 1 * M₁ := by
      have := mul_le_mul_of_nonneg_right hm1_lo hM1_pos.le
      linarith [sq M₁]
    calc
      _ ≤ (2 * M₁ * (C_mass * (n : ℝ) ^ (-sharpCauchyAbelRate γ))) / (M₁ ^ 2 / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = C_coord * (n : ℝ) ^ (-sharpCauchyAbelRate γ) := by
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
  have hle : s₀ * |xn - x0| ≤ C_coord * (n : ℝ) ^ (-sharpCauchyAbelRate γ) :=
    hlip.trans (hcoord_diff xn hxn_mem)
  have hγ_bound : |xn - x0| ≤ C_root * (n : ℝ) ^ (-sharpCauchyAbelRate γ) := by
    rw [show C_root * (n : ℝ) ^ (-sharpCauchyAbelRate γ) = (C_coord * (n : ℝ) ^ (-sharpCauchyAbelRate γ)) / s₀ by
      dsimp [C_root]; ring, le_div_iff₀ hs₀, mul_comm]
    exact hle
  have hexp_mono : (n : ℝ) ^ (-sharpCauchyAbelRate γ) ≤ (n : ℝ) ^ (-sharpCauchyAbelRate ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (by unfold sharpCauchyAbelRate sharpHarmonicRate; linarith)
  exact hγ_bound.trans (mul_le_mul_of_nonneg_left hexp_mono hC_root.le)

/-- **Sharpened Kneser Real Tetration Polynomial Convergence Rate:**
For every compact subset `H ⊆ (-2, ∞)` and every `ε > 0`, there exists `C > 0` such that
eventually `|Reconstruction.Tn n h - Reconstruction.T h| ≤ C * n ^ (-sharpCauchyAbelRate ε)`
uniformly for all `h ∈ H`. -/
theorem tetration_polynomial_rate_sharp (H : Set ℝ) (hH_comp : IsCompact H)
    (hH_sub : H ⊆ Ioi (-2 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ h ∈ H,
      |Reconstruction.Tn n h - Reconstruction.T h| ≤ C * (n : ℝ) ^ (-sharpCauchyAbelRate ε) := by
  let γ : ℝ := min ε (1 / 2)
  have hγ_pos : 0 < γ := lt_min hε (by norm_num)
  have hγ_le_half : γ ≤ 1 / 2 := min_le_right _ _
  have hγ_le_ε : γ ≤ ε := min_le_left _ _
  obtain ⟨C_r, hC_r, hroot_rate⟩ := root_polynomial_rate_sharp hγ_pos
  by_cases hH_emp : H = ∅
  · subst hH_emp
    exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ hh => hh.elim⟩
  obtain ⟨a, ha, ha_le⟩ := hH_comp.exists_forall_le' continuousOn_id
    (show ∀ x ∈ H, -2 < id x from fun x hx => hH_sub hx)
  obtain ⟨b, hb_ge⟩ := hH_comp.bddAbove
  let d : ℝ := min (a + 2) 1
  have hd_pos : 0 < d := lt_min (by linarith) zero_lt_one
  have hd_J : d ∈ Reconstruction.J := ⟨hd_pos.le, min_le_right _ _⟩
  let m : ℝ := Reconstruction.root (fun x => Reconstruction.abel x + 1) d / 2
  have hm_pos : 0 < m := half_pos (Reconstruction.exact_coord.root_pos hd_J hd_pos)
  let K_max : ℕ := ⌊b + 1⌋₊
  obtain ⟨L_exp, hL_exp, hL_bound⟩ := iterate_exp_lipschitz_sharp K_max
  let C_H : ℝ := max (m⁻¹ * C_r) (L_exp * C_r)
  have hC_H : 0 < C_H := lt_of_lt_of_le (mul_pos (inv_pos.mpr hm_pos) hC_r) (le_max_left _ _)
  have htend0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-sharpCauchyAbelRate γ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sharpHarmonicRate_pos_of_le_half le_rfl hγ_le_half)).comp
      tendsto_natCast_atTop_atTop
  have hev_m : ∀ᶠ n : ℕ in atTop, C_r * (n : ℝ) ^ (-sharpCauchyAbelRate γ) ≤ m := by
    have h := (htend0.const_mul C_r).eventually (Iio_mem_nhds (by rw [mul_zero]; exact hm_pos))
    exact h.mono fun n hn => hn.le
  refine ⟨C_H, hC_H, ?_⟩
  filter_upwards [eventually_ge_atTop 1, Reconstruction.eventual_coord, hroot_rate, hev_m]
    with n hn hcoord_n hrr hm_n y hy
  have hexp_mono : (n : ℝ) ^ (-sharpCauchyAbelRate γ) ≤ (n : ℝ) ^ (-sharpCauchyAbelRate ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (by unfold sharpCauchyAbelRate sharpHarmonicRate; linarith)
  suffices hγ_bd : |Reconstruction.Tn n y - Reconstruction.T y| ≤ C_H * (n : ℝ) ^ (-sharpCauchyAbelRate γ) from
    hγ_bd.trans (mul_le_mul_of_nonneg_left hexp_mono hC_H.le)
  unfold Reconstruction.Tn Reconstruction.T Reconstruction.extend
  by_cases hlt : y < -1
  · rw [if_pos hlt, if_pos hlt]
    have hay : a ≤ y := ha_le y hy
    have hy2_J : y + 2 ∈ Reconstruction.J := ⟨by linarith, by linarith⟩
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
          abs_log_sub_log_le_sharp hm_pos hr_n_ge (by linarith)
      _ ≤ m⁻¹ * (C_r * (n : ℝ) ^ (-sharpCauchyAbelRate γ)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hm_pos.le)
      _ = (m⁻¹ * C_r) * (n : ℝ) ^ (-sharpCauchyAbelRate γ) := by ring
      _ ≤ C_H * (n : ℝ) ^ (-sharpCauchyAbelRate γ) :=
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
      _ ≤ L_exp * (C_r * (n : ℝ) ^ (-sharpCauchyAbelRate γ)) :=
          mul_le_mul_of_nonneg_left (hrr _ hfrac_J) hL_exp.le
      _ = (L_exp * C_r) * (n : ℝ) ^ (-sharpCauchyAbelRate γ) := by ring
      _ ≤ C_H * (n : ℝ) ^ (-sharpCauchyAbelRate γ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ## Section 6: Complete `AngularRate` Endpoint Dichotomy -/

/-- At any radius `r ≥ R`, if a subsequence `v` attains the sharp exterior-radius threshold
`limsup (juliaRoot r ∘ v) atTop = exteriorRadius s r`, then the endpoint peak-angle sets
`peakAngles r (G_v(r)) (v k)` are eventually empty and have recurring angular measure `0`. -/
theorem angular_endpoint_empty_at_exteriorRadius (s : WeldSystem) {r : ℝ} (hr : R ≤ r)
    {v : ℕ → ℕ} (hv : StrictMono v)
    (hlim : limsup (juliaRoot r ∘ v) atTop = exteriorRadius s r) :
    (∀ᶠ k in atTop, peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k) = ∅) ∧
    angularMeasure {θ : ℝ | ∃ᶠ k in atTop,
      θ ∈ peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k)} = 0 := by
  have hG : 0 < exteriorRadius s r := zero_lt_one.trans (one_lt_exteriorRadius_of_crit_le s hr)
  have ho := circleMax_div_exteriorRadius_pow_tendsto_zero s hr
  exact ⟨angular_endpoint_empty_of_littleO hv hG ho hlim,
    angularMeasure_endpoint_zero_of_littleO hv hG ho hlim⟩

/-- **Complete `AngularRate` Endpoint Dichotomy:**
Combines the unconditional small-radius positive-measure regime (`0 < r ≤ r₀ < R`)
with the exterior-radius eventual-emptiness regime (`R ≤ r`, `G_v(r) = exteriorRadius s r`). -/
theorem angular_endpoint_dichotomy :
    (∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ v : ℕ → ℕ, StrictMono v →
        limsup (juliaRoot r ∘ v) atTop = 1 ∧
        0 < angularMeasure {θ : ℝ | ∃ᶠ k in atTop,
          θ ∈ peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k)}) ∧
    (∃ s : WeldSystem, 1 < exteriorRadius s R ∧
      ∀ r : ℝ, R ≤ r → ∀ v : ℕ → ℕ, StrictMono v →
        limsup (juliaRoot r ∘ v) atTop ≤ exteriorRadius s r ∧
        (limsup (juliaRoot r ∘ v) atTop = exteriorRadius s r →
          (∀ᶠ k in atTop, peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k) = ∅) ∧
          angularMeasure {θ : ℝ | ∃ᶠ k in atTop,
            θ ∈ peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k)} = 0)) := by
  refine ⟨angular_endpoint_pos_small_radius, ?_⟩
  obtain ⟨s, _⟩ := Preprint.geometry
  refine ⟨s, one_lt_exteriorRadius_of_crit_le s le_rfl, fun r hr v hv => ?_⟩
  have hr0 : 0 ≤ r := (zero_lt_one.trans upperFixedPoint_spec.one_lt).le.trans hr
  exact ⟨juliaRoot_limsup_le_exteriorRadius s hr0 v hv,
    fun hlim => angular_endpoint_empty_at_exteriorRadius s hr hv hlim⟩

end
end FiniteJulia
