import FiniteJulia.OpenQuestions.SharpRate
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Shifted-Weight Tip Rigidity, Quantitative Tip Decay, and Upgraded `β - 1 - 1/2` Rates

This file breaks past the `γ₀ > 0` (singular `edgePoly` blow-up) barrier of
`RotatedTipCoercivity.lean` and `SharpRate.lean` by replacing `edgePoly δ w` with
holomorphic shifted edge weights `shiftedEdgeIn δ n w` (zeros pushed outside the
unit disk to radius `1 + 1/(n+1)`) and `shiftedEdgeOut δ n w` (zeros pushed inside
to radius `(1 + 1/(n+1))⁻¹`).

1. **Shifted Holomorphic Edge Weights (`shiftedEdgeIn`, `shiftedEdgeOut`):**
   Non-vanishing on `closedBall 0 1` and `{w | 1 ≤ ‖w‖}` respectively, satisfying
   exact reciprocal and conjugation identities, Maximum-Modulus interior/residual
   bounds, and exterior bounds with uniform constant `4^p`.

2. **Negative-Weight Coarse Twisted-Strip Descent (`difference_period_twist_neg`,
   `full_turn_twist_neg`):**
   For every `γ₀ ∈ (1/2 - tipLambda.re, 0)` (i.e. `γ = -γ₀ ∈ (0, tipLambda.re - 1/2)`),
   both coarse-scale twisted periods at the upper fixed point remain non-degenerate.

3. **Tip-Layer Profile Rigidity (`tipLayer_profile_zero`):**
   For every `γ ∈ (0, tipLambda.re - 1/2)`, any entire `tipPeriod`-periodic
   profile `Q(v) = f(exp(tipLambda * v))` obeying the `(1 + exp v.re)^γ` interior,
   exterior, and jump bounds at the tip scale `a_n = -log n` vanishes identically.
   The proof upgrades `(1 + exp x)^γ` growth to exponential decay `exp(-0.2 x)` via
   two Mellin/Fourier contour shifts (first in the `D`-twisted strip past the
   removable `s = 0` pole to `Re s = 2.5 < β - 1 - α`, then in the `2πi`-twisted
   `C/H` strip to `Re s = 0.2`, crossing zero poles of `1 + L⁻¹ exp(2πi s)` because
   `-γ > 1/2 - α`), and concludes by `flatProfile_zero_of_gamma`.

4. **Uniform Shifted-Weight Bounds & Quantitative Tip Decay (`p_n(L) → 0`):**
   For every `γ ∈ (0, tipLambda.re - 1/2)`,
   `‖juliaEval n (X w)‖ ≤ B * ‖shiftedEdgeIn δ n w‖ ^ γ` uniformly in `n` and
   `‖w‖ ≤ 1`, yielding the first quantitative decay at the upper fixed point:
   `‖juliaEval n upperFixedPoint‖ ≤ C * n ^ (-(tipLambda.re - 1/2 - ε))`
   (exponent `> 0.287`, upgrading `+n^ε` growth to polynomial decay).

5. **Upgraded Polynomial Convergence Rates (`> 2.946`):**
   For every `k ≥ 1` and every `ε > 0`,
   - `betaHarmonicRate k ε = k * (beta upperFixedPoint - 1) - 1/2 - ε`,
   - `betaCauchyAbelRate ε = beta upperFixedPoint - 1 - 1/2 - ε > 2.946`,
   upgrading `harmonic_coeff_decay`, `julia_polynomial_rate`,
   `julia_interval_polynomial_rate`, `julia_coeff_polynomial_rate`,
   `root_polynomial_rate`, and `tetration_polynomial_rate` from `2.65` to `2.946`.
-/

namespace FiniteJulia
open Filter Set MeasureTheory Complex Metric
open scoped Topology FourierTransform ComplexConjugate Real
noncomputable section

/-! ## Section 1: Shifted Holomorphic Edge Weights and Maximum-Modulus Bounds -/

/-- Interior shifted radius `1 + 1 / (n + 1) > 1`. -/
def shiftedRadiusIn (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

/-- Exterior shifted radius `(1 + 1 / (n + 1))⁻¹ < 1`. -/
def shiftedRadiusOut (n : ℕ) : ℝ := (shiftedRadiusIn n)⁻¹

/-- Holomorphic shifted edge weight with zeros at `shiftedRadiusIn n * u` and
`shiftedRadiusIn n * conj u`, strictly non-vanishing on `closedBall 0 1`. -/
def shiftedEdgeIn (δ : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  (w - (shiftedRadiusIn n : ℂ) * weldingUnit δ) *
    (w - (shiftedRadiusIn n : ℂ) * conj (weldingUnit δ))

/-- Holomorphic shifted edge weight with zeros at `shiftedRadiusOut n * u` and
`shiftedRadiusOut n * conj u`, strictly non-vanishing on `{w | 1 ≤ ‖w‖}`. -/
def shiftedEdgeOut (δ : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  (w - (shiftedRadiusOut n : ℂ) * weldingUnit δ) *
    (w - (shiftedRadiusOut n : ℂ) * conj (weldingUnit δ))

theorem shiftedRadiusIn_gt_one (n : ℕ) : 1 < shiftedRadiusIn n := by
  unfold shiftedRadiusIn
  have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem shiftedRadiusIn_le_two (n : ℕ) : shiftedRadiusIn n ≤ 2 := by
  unfold shiftedRadiusIn
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
  linarith

theorem shiftedRadiusIn_pos (n : ℕ) : 0 < shiftedRadiusIn n :=
  zero_lt_one.trans (shiftedRadiusIn_gt_one n)

theorem shiftedRadiusOut_pos (n : ℕ) : 0 < shiftedRadiusOut n :=
  inv_pos.mpr (shiftedRadiusIn_pos n)

theorem shiftedRadiusOut_lt_one (n : ℕ) : shiftedRadiusOut n < 1 :=
  inv_lt_one_of_one_lt₀ (shiftedRadiusIn_gt_one n)

theorem shiftedRadiusOut_ge_half (n : ℕ) : (1 / 2 : ℝ) ≤ shiftedRadiusOut n := by
  rw [shiftedRadiusOut, one_div]
  exact inv_anti₀ (shiftedRadiusIn_pos n) (shiftedRadiusIn_le_two n)

theorem shiftedEdgeIn_factor_lower (δ : ℝ) (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 / ((n : ℝ) + 1) ≤ ‖w - (shiftedRadiusIn n : ℂ) * weldingUnit δ‖ ∧
    1 / ((n : ℝ) + 1) ≤ ‖w - (shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)‖ := by
  have hr : 0 ≤ shiftedRadiusIn n := (shiftedRadiusIn_pos n).le
  have h1 : ‖(shiftedRadiusIn n : ℂ) * weldingUnit δ‖ = shiftedRadiusIn n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, weldingUnit_norm, mul_one]
  have h2 : ‖(shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)‖ = shiftedRadiusIn n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, norm_conj, weldingUnit_norm, mul_one]
  constructor
  · have hsub := norm_sub_norm_le ((shiftedRadiusIn n : ℂ) * weldingUnit δ) w
    rw [norm_sub_rev, h1] at hsub
    have hrdef : shiftedRadiusIn n = 1 + 1 / ((n : ℝ) + 1) := rfl
    linarith
  · have hsub := norm_sub_norm_le ((shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)) w
    rw [norm_sub_rev, h2] at hsub
    have hrdef : shiftedRadiusIn n = 1 + 1 / ((n : ℝ) + 1) := rfl
    linarith

theorem shiftedEdgeIn_ne_zero (δ : ℝ) (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    shiftedEdgeIn δ n w ≠ 0 := by
  obtain ⟨h1, h2⟩ := shiftedEdgeIn_factor_lower δ n hw
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact mul_ne_zero (norm_pos_iff.mp (hpos.trans_le h1)) (norm_pos_iff.mp (hpos.trans_le h2))

theorem shiftedEdgeIn_norm_pos (δ : ℝ) (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    0 < ‖shiftedEdgeIn δ n w‖ :=
  norm_pos_iff.mpr (shiftedEdgeIn_ne_zero δ n hw)

theorem shiftedEdgeOut_norm_pos (δ : ℝ) (n : ℕ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    0 < ‖shiftedEdgeOut δ n w‖ := by
  have hro := shiftedRadiusOut_lt_one n
  have hro0 := (shiftedRadiusOut_pos n).le
  have h1 : 0 < ‖w - (shiftedRadiusOut n : ℂ) * weldingUnit δ‖ := by
    have hsub := norm_sub_norm_le w ((shiftedRadiusOut n : ℂ) * weldingUnit δ)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hro0, weldingUnit_norm, mul_one] at hsub
    linarith
  have h2 : 0 < ‖w - (shiftedRadiusOut n : ℂ) * conj (weldingUnit δ)‖ := by
    have hsub := norm_sub_norm_le w ((shiftedRadiusOut n : ℂ) * conj (weldingUnit δ))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hro0, norm_conj, weldingUnit_norm, mul_one] at hsub
    linarith
  rw [shiftedEdgeOut, norm_mul]
  exact mul_pos h1 h2

theorem shiftedEdgeIn_norm_le (δ : ℝ) (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖shiftedEdgeIn δ n w‖ ≤ 9 := by
  have hr := shiftedRadiusIn_le_two n
  have hr0 := (shiftedRadiusIn_pos n).le
  have h1 : ‖w - (shiftedRadiusIn n : ℂ) * weldingUnit δ‖ ≤ 3 := by
    calc
      ‖w - (shiftedRadiusIn n : ℂ) * weldingUnit δ‖ ≤
          ‖w‖ + ‖(shiftedRadiusIn n : ℂ) * weldingUnit δ‖ := norm_sub_le _ _
      _ = ‖w‖ + shiftedRadiusIn n := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, weldingUnit_norm, mul_one]
      _ ≤ 3 := by linarith
  have h2 : ‖w - (shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)‖ ≤ 3 := by
    calc
      ‖w - (shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)‖ ≤
          ‖w‖ + ‖(shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)‖ := norm_sub_le _ _
      _ = ‖w‖ + shiftedRadiusIn n := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_conj, weldingUnit_norm,
            mul_one]
      _ ≤ 3 := by linarith
  rw [shiftedEdgeIn, norm_mul]
  nlinarith [norm_nonneg (w - (shiftedRadiusIn n : ℂ) * weldingUnit δ),
    norm_nonneg (w - (shiftedRadiusIn n : ℂ) * conj (weldingUnit δ))]

theorem shiftedEdgeIn_conj (δ : ℝ) (n : ℕ) (w : ℂ) :
    shiftedEdgeIn δ n (conj w) = conj (shiftedEdgeIn δ n w) := by
  simp only [shiftedEdgeIn, map_mul, map_sub, conj_ofReal, conj_conj]
  exact mul_comm _ _

theorem shiftedEdgeIn_reciprocal (δ : ℝ) (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    shiftedEdgeIn δ n w⁻¹ =
      ((shiftedRadiusIn n : ℂ) ^ 2 / w ^ 2) * shiftedEdgeOut δ n w := by
  let r : ℂ := (shiftedRadiusIn n : ℂ)
  let u : ℂ := weldingUnit δ
  have hr : r ≠ 0 := ofReal_ne_zero.mpr (shiftedRadiusIn_pos n).ne'
  have hu : u * conj u = 1 := by
    rw [Complex.mul_conj', weldingUnit_norm, ofReal_one, one_pow]
  have h1 : w⁻¹ - r * u = -(r * u / w) * (w - r⁻¹ * conj u) := by
    field_simp [hw, hr]
    linear_combination -hu
  have h2 : w⁻¹ - r * conj u = -(r * conj u / w) * (w - r⁻¹ * u) := by
    field_simp [hw, hr]
    linear_combination -hu
  rw [shiftedEdgeIn, shiftedEdgeOut, shiftedRadiusOut, Complex.ofReal_inv]
  change (w⁻¹ - r * u) * (w⁻¹ - r * conj u) = (r ^ 2 / w ^ 2) * ((w - r⁻¹ * u) * (w - r⁻¹ * conj u))
  rw [h1, h2]
  have hprod : (-(r * u / w)) * (-(r * conj u / w)) = r ^ 2 / w ^ 2 := by
    rw [show (-(r * u / w)) * (-(r * conj u / w)) = r ^ 2 * (u * conj u) / w ^ 2 by ring, hu,
      mul_one]
  calc
    -(r * u / w) * (w - r⁻¹ * conj u) * (-(r * conj u / w) * (w - r⁻¹ * u)) =
        (-(r * u / w) * -(r * conj u / w)) * ((w - r⁻¹ * u) * (w - r⁻¹ * conj u)) := by ring
    _ = _ := by rw [hprod]

theorem shiftedEdgeIn_unit_inv_norm (δ : ℝ) (n : ℕ) {v : ℂ} (hv : ‖v‖ = 1) :
    ‖shiftedEdgeIn δ n v⁻¹‖ = ‖shiftedEdgeIn δ n v‖ := by
  have hinv : v⁻¹ = conj v := by
    have hmul : v * conj v = 1 := by rw [Complex.mul_conj', hv, ofReal_one, one_pow]
    have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
    exact inv_eq_of_mul_eq_one_right hmul
  rw [hinv, shiftedEdgeIn_conj, norm_conj]

theorem shiftedEdgeIn_differentiable (δ : ℝ) (n : ℕ) : Differentiable ℂ (shiftedEdgeIn δ n) := by
  unfold shiftedEdgeIn; fun_prop

/-- Shifted-weight interior residual bound via the Maximum Modulus Principle on `ball 0 1`. -/
theorem shifted_edge_residual_bound {δ : ℝ} {X : ℂ → ℂ}
    (hX : DiffContOnCl ℂ X (ball 0 1)) (hX0 : X 0 = 0) (p q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (B : ℝ),
      (∀ w : ℂ, ‖w‖ ≤ 1 →
        ‖juliaEval n (X w) / (B : ℂ)‖ ^ q / ‖shiftedEdgeIn δ n w‖ ^ p ≤ 1 ∧
        ‖juliaEval n (exp (X w)) / (B : ℂ)‖ ^ q / ‖shiftedEdgeIn δ n w‖ ^ p ≤ 1) →
      ∀ w : ℂ, ‖w‖ ≤ 1 →
        ‖edgeResidual X n B w‖ ^ q / ‖shiftedEdgeIn δ n w‖ ^ p ≤ C := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_exp.continuousOn.comp hX.continuousOn_ball.neg (mapsTo_univ _ _))
  let C := 2 ^ q * (A ^ q + 1)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (mem_closedBall_self zero_le_one))
  refine ⟨C, by dsimp [C]; positivity, fun n B hb w hw => ?_⟩
  let G (z : ℂ) := edgeResidual X n B z ^ q / shiftedEdgeIn δ n z ^ p
  have hE := shiftedEdgeIn_differentiable δ n
  have hd := edgeResidual_diffCont hX hX0 n B
  have hG : DiffContOnCl ℂ G (ball 0 1) := by
    apply DiffContOnCl.mk_ball
    · exact (hd.differentiableOn.pow q).div (hE.differentiableOn.pow p) fun z hz =>
        pow_ne_zero p (shiftedEdgeIn_ne_zero δ n (mem_ball_zero_iff.mp hz).le)
    · exact (hd.continuousOn_ball.pow q).div (hE.continuous.continuousOn.pow p) fun z hz =>
        pow_ne_zero p (shiftedEdgeIn_ne_zero δ n (mem_closedBall_zero_iff.mp hz))
  have hGz : ‖G w‖ ≤ C := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG ?_ ?_
    · intro z hz
      have hzn := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz)
      have hz0 := norm_ne_zero_iff.mp (hzn.trans_ne one_ne_zero)
      obtain ⟨h1, h2⟩ := hb z hzn.le
      have hA' := hA z (mem_closedBall_zero_iff.mpr hzn.le)
      have hEp : 0 < ‖shiftedEdgeIn δ n z‖ ^ p := pow_pos (shiftedEdgeIn_norm_pos δ n hzn.le) p
      rw [show G z = edgeResidual X n B z ^ q / shiftedEdgeIn δ n z ^ p from rfl, norm_div,
        norm_pow, norm_pow, edgeResidual_eq hz0, norm_div, norm_pow, hzn, one_pow, div_one]
      let fn (u : ℂ) := juliaEval n u / (B : ℂ)
      let a := ‖exp (-X z)‖ * ‖fn (exp (X z))‖
      let b := ‖fn (X z)‖
      have hab : ‖residual fn (X z)‖ ≤ a + b :=
        (norm_sub_le _ _).trans_eq (by rw [norm_mul])
      have hsum : (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
        have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
        calc
          (a + b) ^ q ≤ (2 * max a b) ^ q := pow_le_pow_left₀ (by positivity) hmax q
          _ = 2 ^ q * (max a b) ^ q := mul_pow _ _ _
          _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rcases le_total a b with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg (by positivity : 0 ≤ a) q]
            · rw [max_eq_left h]; linarith [pow_nonneg (by positivity : 0 ≤ b) q]
      have ha : a ^ q / ‖shiftedEdgeIn δ n z‖ ^ p ≤ A ^ q := by
        dsimp only [a]
        rw [mul_pow, mul_div_assoc]
        calc
          ‖exp (-X z)‖ ^ q * (‖fn (exp (X z))‖ ^ q / ‖shiftedEdgeIn δ n z‖ ^ p) ≤ A ^ q * 1 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA' q) h2 (by positivity) (pow_nonneg hA0 q)
          _ = A ^ q := mul_one _
      calc
        ‖residual fn (X z)‖ ^ q / ‖shiftedEdgeIn δ n z‖ ^ p
            ≤ (a + b) ^ q / ‖shiftedEdgeIn δ n z‖ ^ p :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hab q) hEp.le
        _ ≤ (2 ^ q * (a ^ q + b ^ q)) / ‖shiftedEdgeIn δ n z‖ ^ p :=
          div_le_div_of_nonneg_right hsum hEp.le
        _ = 2 ^ q * (a ^ q / ‖shiftedEdgeIn δ n z‖ ^ p + b ^ q / ‖shiftedEdgeIn δ n z‖ ^ p) := by
          rw [mul_div_assoc, add_div]
        _ ≤ C := mul_le_mul_of_nonneg_left (add_le_add ha h1) (by positivity)
    · rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.mpr hw
  simpa only [G, norm_div, norm_pow] using hGz

/-- Shifted-weight exterior bound via the Maximum Modulus Principle on `ball 0 1`
and the exact reciprocal identity `shiftedEdgeIn_reciprocal`. -/
theorem shifted_edge_exterior_bound {δ : ℝ} {Y : ℂ → ℂ} (hY : ExteriorChart Y)
    {n p q : ℕ} {B : ℝ}
    (hb : ∀ w : ℂ, ‖w‖ = 1 →
      ‖edgeExterior Y n B w‖ ^ q / ‖shiftedEdgeIn δ n w‖ ^ p ≤ 1)
    {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖edgeExterior Y n B w‖ ^ q / ‖shiftedEdgeOut δ n w‖ ^ p ≤ (4 : ℝ) ^ p := by
  obtain ⟨g, hg, he⟩ := hY
  let poly := juliaPoly n
  let F (v : ℂ) := (∑ k ∈ Finset.range (n + 1), poly.coeff k * v ^ (n - k) * g v ^ k) / (B : ℂ)
  have hF : DiffContOnCl ℂ F (ball 0 1) := by
    apply DiffContOnCl.mk_ball
    · apply DifferentiableOn.div_const
      apply DifferentiableOn.fun_sum
      intro k _
      exact ((differentiableOn_const _).mul (differentiableOn_id.pow _)).mul
        (hg.differentiableOn.pow _)
    · apply ContinuousOn.div_const
      apply continuousOn_finset_sum
      intro k _
      exact (continuousOn_const.mul (continuous_id.continuousOn.pow _)).mul
        (hg.continuousOn_ball.pow _)
  have hFeq {v : ℂ} (hv : v ≠ 0) (hvinv : 1 ≤ ‖v⁻¹‖) : F v = edgeExterior Y n B v⁻¹ := by
    change (∑ k ∈ Finset.range (n + 1), poly.coeff k * v ^ (n - k) * g v ^ k) / (B : ℂ) =
      poly.eval (Y v⁻¹) / ((B : ℂ) * v⁻¹ ^ n)
    rw [he _ hvinv, inv_inv,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1),
      inv_pow, div_mul_eq_div_div, div_inv_eq_mul, div_mul_eq_mul_div, mul_comm _ (v ^ n),
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hpow : v ^ n * v⁻¹ ^ k = v ^ (n - k) := by
      calc
        _ = (v ^ (n - k) * v ^ k) * v⁻¹ ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
        _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, mul_one]
    rw [mul_pow, ← hpow]
    ring
  let G (v : ℂ) := F v ^ q / shiftedEdgeIn δ n v ^ p
  have hE := shiftedEdgeIn_differentiable δ n
  have hG : DiffContOnCl ℂ G (ball 0 1) := by
    apply DiffContOnCl.mk_ball
    · exact (hF.differentiableOn.pow q).div (hE.differentiableOn.pow p) fun v hv =>
        pow_ne_zero p (shiftedEdgeIn_ne_zero δ n (mem_ball_zero_iff.mp hv).le)
    · exact (hF.continuousOn_ball.pow q).div (hE.continuous.continuousOn.pow p) fun v hv =>
        pow_ne_zero p (shiftedEdgeIn_ne_zero δ n (mem_closedBall_zero_iff.mp hv))
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
  have hwi : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw
  have hGmax : ‖G w⁻¹‖ ≤ 1 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG
    · intro v hv
      have hvn := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hv)
      have hv0 := norm_ne_zero_iff.mp (hvn.trans_ne one_ne_zero)
      have hvi : ‖v⁻¹‖ = 1 := by rw [norm_inv, hvn, inv_one]
      have hEeq : ‖shiftedEdgeIn δ n v‖ = ‖shiftedEdgeIn δ n v⁻¹‖ :=
        (shiftedEdgeIn_unit_inv_norm δ n hvn).symm
      simpa only [G, norm_div, norm_pow, hEeq, hFeq hv0 hvi.ge] using hb v⁻¹ hvi
    · rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.mpr hwi
  have hF' := hFeq (inv_ne_zero hw0) (by rwa [inv_inv])
  rw [inv_inv] at hF'
  have hrec := shiftedEdgeIn_reciprocal δ n hw0
  have hnorm_rec : ‖shiftedEdgeIn δ n w⁻¹‖ =
      (shiftedRadiusIn n ^ 2 / ‖w‖ ^ 2) * ‖shiftedEdgeOut δ n w‖ := by
    rw [hrec, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (shiftedRadiusIn_pos n).le]
  have hpos_ratio : 0 < (shiftedRadiusIn n ^ 2 / ‖w‖ ^ 2) ^ p :=
    pow_pos (div_pos (sq_pos_of_pos (shiftedRadiusIn_pos n)) (sq_pos_of_pos (zero_lt_one.trans_le hw))) p
  have hratio_le : (shiftedRadiusIn n ^ 2 / ‖w‖ ^ 2) ^ p ≤ (4 : ℝ) ^ p := by
    apply pow_le_pow_left₀ (by positivity)
    have h1 : shiftedRadiusIn n ^ 2 ≤ 4 := by
      have := shiftedRadiusIn_le_two n
      have := (shiftedRadiusIn_pos n).le
      nlinarith
    have h2 : 1 ≤ ‖w‖ ^ 2 := one_le_pow₀ hw
    exact (div_le_self (by positivity) h2).trans h1
  rw [show G w⁻¹ = F w⁻¹ ^ q / shiftedEdgeIn δ n w⁻¹ ^ p from rfl, norm_div, norm_pow, norm_pow,
    hF', hnorm_rec, mul_pow, mul_comm ((shiftedRadiusIn n ^ 2 / ‖w‖ ^ 2) ^ p), div_mul_eq_div_div,
    div_le_one hpos_ratio] at hGmax
  exact hGmax.trans hratio_le

/-- Upper bound on `‖shiftedEdgeIn δ n (weldingMobius δ s)‖` in a `TipWindow`. -/
theorem shiftedEdgeIn_tipWindow_upper {δ : ℝ} {s : ℂ} (hw : TipWindow δ s) (n : ℕ) :
    ‖shiftedEdgeIn δ n (weldingMobius δ s)‖ ≤ 12 * (‖s‖ + 1 / ((n : ℝ) + 1)) := by
  let w := weldingMobius δ s
  let d := 1 / ((n : ℝ) + 1)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp [d]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hwu : ‖w - weldingUnit δ‖ ≤ 3 * ‖s‖ := by
    have he := weldingMobius_norm δ w
    rw [hw.invol, eq_div_iff hw.den.ne'] at he
    rw [← he]
    have hwc : ‖w - conj (weldingUnit δ)‖ ≤ 3 :=
      (norm_sub_le _ _).trans (by rw [norm_conj, weldingUnit_norm]; linarith [hw.bound])
    exact mul_le_mul_of_nonneg_left hwc (norm_nonneg s) |>.trans_eq (mul_comm _ _)
  have h1 : ‖w - (shiftedRadiusIn n : ℂ) * weldingUnit δ‖ ≤ 3 * ‖s‖ + d := by
    have heq : w - (shiftedRadiusIn n : ℂ) * weldingUnit δ =
        (w - weldingUnit δ) - (d : ℂ) * weldingUnit δ := by
      unfold shiftedRadiusIn; dsimp only [d]; push_cast; ring
    rw [heq]
    calc
      ‖(w - weldingUnit δ) - (d : ℂ) * weldingUnit δ‖ ≤
          ‖w - weldingUnit δ‖ + ‖(d : ℂ) * weldingUnit δ‖ := norm_sub_le _ _
      _ = ‖w - weldingUnit δ‖ + d := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd0, weldingUnit_norm, mul_one]
      _ ≤ 3 * ‖s‖ + d := by linarith
  have h2 : ‖w - (shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)‖ ≤ 4 := by
    have heq : w - (shiftedRadiusIn n : ℂ) * conj (weldingUnit δ) =
        w - ((shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)) := rfl
    calc
      ‖w - (shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)‖ ≤
          ‖w‖ + ‖(shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)‖ := norm_sub_le _ _
      _ = ‖w‖ + shiftedRadiusIn n := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (shiftedRadiusIn_pos n).le,
            norm_conj, weldingUnit_norm, mul_one]
      _ ≤ 4 := by linarith [hw.bound, shiftedRadiusIn_le_two n]
  rw [shiftedEdgeIn, norm_mul]
  calc
    ‖w - (shiftedRadiusIn n : ℂ) * weldingUnit δ‖ *
        ‖w - (shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)‖
        ≤ (3 * ‖s‖ + d) * 4 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ 12 * (‖s‖ + d) := by linarith

/-- Upper bound on `‖shiftedEdgeOut δ n (weldingMobius δ s)‖` in a `TipWindow`. -/
theorem shiftedEdgeOut_tipWindow_upper {δ : ℝ} {s : ℂ} (hw : TipWindow δ s) (n : ℕ) :
    ‖shiftedEdgeOut δ n (weldingMobius δ s)‖ ≤ 12 * (‖s‖ + 1 / ((n : ℝ) + 1)) := by
  let w := weldingMobius δ s
  let d := 1 / ((n : ℝ) + 1)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have h1r : 1 - shiftedRadiusOut n ≤ d := by
    rw [shiftedRadiusOut, shiftedRadiusIn]
    have hpos : (0 : ℝ) < 1 + d := by linarith
    rw [show 1 - (1 + d)⁻¹ = d / (1 + d) by field_simp [hpos.ne']; ring]
    exact div_le_self hd0 (by linarith)
  have h1r_nn : 0 ≤ 1 - shiftedRadiusOut n := sub_nonneg.mpr (shiftedRadiusOut_lt_one n).le
  have hwu : ‖w - weldingUnit δ‖ ≤ 3 * ‖s‖ := by
    have he := weldingMobius_norm δ w
    rw [hw.invol, eq_div_iff hw.den.ne'] at he
    rw [← he]
    have hwc : ‖w - conj (weldingUnit δ)‖ ≤ 3 :=
      (norm_sub_le _ _).trans (by rw [norm_conj, weldingUnit_norm]; linarith [hw.bound])
    exact mul_le_mul_of_nonneg_left hwc (norm_nonneg s) |>.trans_eq (mul_comm _ _)
  have h1 : ‖w - (shiftedRadiusOut n : ℂ) * weldingUnit δ‖ ≤ 3 * ‖s‖ + d := by
    have heq : w - (shiftedRadiusOut n : ℂ) * weldingUnit δ =
        (w - weldingUnit δ) + ((1 - shiftedRadiusOut n : ℝ) : ℂ) * weldingUnit δ := by
      push_cast; ring
    rw [heq]
    calc
      ‖(w - weldingUnit δ) + ((1 - shiftedRadiusOut n : ℝ) : ℂ) * weldingUnit δ‖ ≤
          ‖w - weldingUnit δ‖ + ‖((1 - shiftedRadiusOut n : ℝ) : ℂ) * weldingUnit δ‖ := norm_add_le _ _
      _ = ‖w - weldingUnit δ‖ + (1 - shiftedRadiusOut n) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r_nn, weldingUnit_norm, mul_one]
      _ ≤ 3 * ‖s‖ + d := by linarith
  have h2 : ‖w - (shiftedRadiusOut n : ℂ) * conj (weldingUnit δ)‖ ≤ 4 := by
    calc
      ‖w - (shiftedRadiusOut n : ℂ) * conj (weldingUnit δ)‖ ≤
          ‖w‖ + ‖(shiftedRadiusOut n : ℂ) * conj (weldingUnit δ)‖ := norm_sub_le _ _
      _ = ‖w‖ + shiftedRadiusOut n := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (shiftedRadiusOut_pos n).le,
            norm_conj, weldingUnit_norm, mul_one]
      _ ≤ 4 := by linarith [hw.bound, shiftedRadiusOut_lt_one n]
  rw [shiftedEdgeOut, norm_mul]
  calc
    ‖w - (shiftedRadiusOut n : ℂ) * weldingUnit δ‖ *
        ‖w - (shiftedRadiusOut n : ℂ) * conj (weldingUnit δ)‖
        ≤ (3 * ‖s‖ + d) * 4 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ 12 * (‖s‖ + d) := by linarith

/-- Lower bound on `‖shiftedEdgeIn δ n w‖` on the unit circle `‖w‖ = 1` near `weldingUnit δ`. -/
theorem shiftedEdgeIn_unit_lower (δ : ℝ) (n : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    (‖w - weldingUnit δ‖ + 1 / ((n : ℝ) + 1)) / 4 ≤
      ‖w - (shiftedRadiusIn n : ℂ) * weldingUnit δ‖ := by
  let d := 1 / ((n : ℝ) + 1)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have h1 : d ≤ ‖w - (shiftedRadiusIn n : ℂ) * weldingUnit δ‖ :=
    (shiftedEdgeIn_factor_lower δ n hw.le).1
  have htri : ‖w - weldingUnit δ‖ ≤ ‖w - (shiftedRadiusIn n : ℂ) * weldingUnit δ‖ + d := by
    have heq : w - weldingUnit δ =
        (w - (shiftedRadiusIn n : ℂ) * weldingUnit δ) + (d : ℂ) * weldingUnit δ := by
      unfold shiftedRadiusIn; dsimp only [d]; push_cast; ring
    rw [heq]
    calc
      ‖(w - (shiftedRadiusIn n : ℂ) * weldingUnit δ) + (d : ℂ) * weldingUnit δ‖ ≤
          ‖w - (shiftedRadiusIn n : ℂ) * weldingUnit δ‖ + ‖(d : ℂ) * weldingUnit δ‖ := norm_add_le _ _
      _ = ‖w - (shiftedRadiusIn n : ℂ) * weldingUnit δ‖ + d := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd0, weldingUnit_norm, mul_one]
  linarith

/-! ## Section 2: Negative-Weight Coarse Twisted-Strip Descent -/

/-- Exact numerical enclosure for the tip decay threshold `tipLambda.re - 1 / 2`. -/
theorem tipDecayExp_bounds :
    (0.287 : ℝ) < tipLambda.re - 1 / 2 ∧ tipLambda.re - 1 / 2 < 0.288 := by
  have hre : tipLambda.re = 1 - upperFixedPoint.im / (2 * Real.pi) := by
    rw [tipLambda, stripGamma_inv_re]
  have hL := upperFixedPoint_spec.precise_bounds
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [hre]
  constructor
  · have hdiv : upperFixedPoint.im / (2 * Real.pi) < 0.213 := by
      rw [div_lt_iff₀ h2pi]; nlinarith [hL.2.2.2, hpi1]
    linarith
  · have hdiv : (0.212 : ℝ) < upperFixedPoint.im / (2 * Real.pi) := by
      rw [lt_div_iff₀ h2pi]; nlinarith [hL.2.2.1, hpi2]
    linarith

private theorem upperFixedPoint_log_norm' : Real.log ‖upperFixedPoint‖ = upperFixedPoint.re := by
  nth_rw 1 [← upperFixedPoint_spec.fixed]
  rw [norm_exp, Real.log_exp]

/-- For every negative strip exponent `γ₀ ∈ (1/2 - tipLambda.re, 0)`, the difference
period `tipPeriod - fullTurn` has a nontrivial twist multiplier. -/
theorem difference_period_twist_neg {γ₀ : ℝ} (hγ : γ₀ ∈ Ioo (1 / 2 - tipLambda.re) 0) :
    let D := tipPeriod - fullTurn
    0 < D.im ∧ exp (stripTwistGamma γ₀ D upperFixedPoint * D) * upperFixedPoint ≠ 1 := by
  let D := tipPeriod - fullTurn
  have hK := tipPeriod_bounds
  have hL := upperFixedPoint_spec.precise_bounds
  have htd := tipDecayExp_bounds
  have hγ_lo : -0.288 < γ₀ := by linarith [hγ.1, htd.2]
  have hc : 0.51 ≤ D.re ∧ D.re ≤ 0.513 := by
    dsimp only [D]; rw [sub_re, fullTurn_re, sub_zero]; exact hK.1
  have hd : 1.65 ≤ D.im ∧ D.im ≤ 1.68 := by
    dsimp only [D]; rw [sub_im, fullTurn_im]
    constructor <;> linarith [hK.2.1, hK.2.2, Real.pi_gt_d6, Real.pi_lt_d6]
  have hd0 : 0 < D.im := by linarith [hd.1]
  let κ := stripTwistGamma γ₀ D upperFixedPoint
  have hκ1 : κ.re = γ₀ := stripTwistGamma_re _ _ _
  have hκ2 : 0 < κ.im ∧ κ.im < 1 := by
    dsimp only [κ]
    rw [stripTwistGamma_im, upperFixedPoint_log_norm']
    refine ⟨div_pos (by nlinarith [hc.1, hc.2, hL.1, hγ_lo]) hd0, (div_lt_one hd0).mpr ?_⟩
    nlinarith [hc.1, hc.2, hd.1, hL.2.1, hγ.2]
  have hθ0 : 0 < (κ * D + upperFixedPoint).im := by
    rw [add_im, mul_im, hκ1]
    have hm := mul_pos hκ2.1 (by linarith [hc.1] : 0 < D.re)
    nlinarith [hL.2.2.1, hd.2, hγ_lo]
  have hθ1 : (κ * D + upperFixedPoint).im < Real.pi := by
    rw [add_im, mul_im, hκ1]
    have hm := mul_lt_mul_of_pos_right hκ2.2 (by linarith [hc.1] : 0 < D.re)
    nlinarith [hc.2, hd.1, hL.2.2.2, Real.pi_gt_three, hγ.2]
  refine ⟨hd0, ?_⟩
  change exp (κ * D) * upperFixedPoint ≠ 1
  rw [← upperFixedPoint_spec.fixed, ← exp_add]
  intro he
  have hi : 0 < (exp (κ * D + upperFixedPoint)).im := by
    rw [exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1)
  rw [he, one_im] at hi
  exact hi.false

/-- For every negative strip exponent `γ₀ ∈ (1/2 - tipLambda.re, 0)`, the full turn
`2πi` with multiplier `-L⁻¹` has a nontrivial twist multiplier. -/
theorem full_turn_twist_neg {γ₀ : ℝ} (hγ : γ₀ ∈ Ioo (1 / 2 - tipLambda.re) 0) :
    0 < fullTurn.im ∧
      exp (stripTwistGamma γ₀ fullTurn (-upperFixedPoint⁻¹) * fullTurn) *
        (-upperFixedPoint⁻¹) ≠ 1 := by
  let L := upperFixedPoint
  let m := -L⁻¹
  let κ := stripTwistGamma γ₀ fullTurn m
  have hn : Real.log ‖m‖ = -L.re := by
    dsimp only [m, L]
    rw [norm_neg, norm_inv, Real.log_inv, upperFixedPoint_log_norm']
  have hκ0 : κ.re = γ₀ := stripTwistGamma_re _ _ _
  have hκ1 : κ.im = -L.re / (2 * Real.pi) := by
    rw [show κ.im = _ from stripTwistGamma_im _ _ _, fullTurn_im, fullTurn_re, hn]
    ring
  have hprod : κ * fullTurn = (L.re : ℂ) + ((2 * Real.pi * γ₀ : ℝ) : ℂ) * I := by
    apply Complex.ext
    · rw [mul_re, fullTurn_re, fullTurn_im, mul_zero, zero_sub, hκ1,
        div_mul_cancel₀ _ Real.two_pi_pos.ne', neg_neg, add_re, ofReal_re, mul_I_re, ofReal_im,
        neg_zero, add_zero]
    · rw [mul_im, fullTurn_im, fullTurn_re, mul_zero, add_zero, hκ0, add_im, ofReal_im,
        mul_I_im, ofReal_re, zero_add]
      ring
  have hex : exp (κ * fullTurn) * m =
      exp (((Real.pi + 2 * Real.pi * γ₀ - L.im : ℝ) : ℂ) * I) := by
    have hL : (L.re : ℂ) - L = -((L.im : ℂ) * I) := by
      have := Complex.re_add_im L; linear_combination this
    rw [hprod, show m = exp ((Real.pi : ℂ) * I) * exp (-L) by
      rw [exp_pi_mul_I, exp_neg]; dsimp only [m, L]; rw [upperFixedPoint_spec.fixed]; ring,
      ← mul_assoc, ← exp_add, ← exp_add]
    congr 1
    have h1 : (L.re : ℂ) + ((2 * Real.pi * γ₀ : ℝ) : ℂ) * I + (Real.pi : ℂ) * I + -L =
        ((L.re : ℂ) - L) + (((Real.pi + 2 * Real.pi * γ₀ : ℝ) : ℂ) * I) := by push_cast; ring
    rw [h1, hL]
    push_cast; ring
  refine ⟨by simpa only [fullTurn_im] using Real.two_pi_pos, ?_⟩
  change exp (κ * fullTurn) * m ≠ 1
  rw [hex]
  intro he
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
  have him := congrArg Complex.im hk
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero, zero_mul,
    intCast_re, intCast_im, show (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi by simp] at him
  have hre : tipLambda.re = 1 - L.im / (2 * Real.pi) := by
    rw [tipLambda, stripGamma_inv_re]
  have h2pi_γ : L.im - Real.pi < 2 * Real.pi * γ₀ := by
    have h1 : 1 / 2 - tipLambda.re < γ₀ := hγ.1
    rw [hre] at h1
    have hmul := mul_lt_mul_of_pos_left h1 Real.two_pi_pos
    field_simp [Real.two_pi_pos.ne'] at hmul
    linarith
  have hL := upperFixedPoint_spec.precise_bounds
  have hlo : 0 < Real.pi + 2 * Real.pi * γ₀ - L.im := by linarith
  have hhi : Real.pi + 2 * Real.pi * γ₀ - L.im < 2 * Real.pi := by
    nlinarith [hL.2.2.1, Real.pi_gt_three, hγ.2]
  have hk0 : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.two_pi_pos, him]
  have hk1 : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos, him]
  have : (0 : ℤ) < k := by exact_mod_cast hk0
  have : k < (1 : ℤ) := by exact_mod_cast hk1
  omega

/-! ## Section 3: Tip-Layer Profile Rigidity via Two-Step Mellin Contour Shifts -/

/-- Vertical-strip Cauchy shift: if `F` is holomorphic on `Icc σ₁ σ₂ ×ℂ univ`
and decays like `C / (1 + y^2)` uniformly in `σ ∈ Icc σ₁ σ₂`, then the
vertical line integrals at `σ₁` and `σ₂` coincide. -/
private theorem vertical_line_integrals_equal {σ₁ σ₂ C : ℝ} {F : ℂ → ℂ}
    (hσ : σ₁ ≤ σ₂)
    (hF : DifferentiableOn ℂ F (Icc σ₁ σ₂ ×ℂ univ))
    (hbd : ∀ σ ∈ Icc σ₁ σ₂, ∀ y : ℝ, ‖F ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + y ^ 2)) :
    (∫ y : ℝ, F ((σ₁ : ℂ) + (y : ℂ) * I)) = ∫ y : ℝ, F ((σ₂ : ℂ) + (y : ℂ) * I) := by
  have hinv_int : Integrable (fun y : ℝ => C / (1 + y ^ 2)) := by
    have h1 : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) := integrable_inv_one_add_sq
    simpa only [div_eq_mul_inv] using h1.const_mul C
  have hint (σ : ℝ) (hσm : σ ∈ Icc σ₁ σ₂) :
      Integrable (fun y : ℝ => F ((σ : ℂ) + (y : ℂ) * I)) := by
    have hcont : Continuous (fun y : ℝ => F ((σ : ℂ) + (y : ℂ) * I)) := by
      refine hF.continuousOn.comp_continuous (by fun_prop) fun y => ?_
      exact ⟨by simp [hσm], trivial⟩
    exact hinv_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall (hbd σ hσm))
  have h1 := hint σ₁ (left_mem_Icc.mpr hσ)
  have h2 := hint σ₂ (right_mem_Icc.mpr hσ)
  let H (T : ℝ) := ∫ x in σ₁..σ₂, F ((x : ℂ) + (T : ℂ) * I)
  have hH (T : ℝ) : ‖H T‖ ≤ C / (1 + T ^ 2) * |σ₂ - σ₁| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hσ] at hx
    exact hbd x ⟨hx.1.le, hx.2⟩ T
  have hlim : Tendsto (fun T : ℝ => C / (1 + T ^ 2) * |σ₂ - σ₁|) atTop (𝓝 0) := by
    have ht : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hd : Tendsto (fun T : ℝ => C / (1 + T ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    simpa only [zero_mul] using hd.mul_const |σ₂ - σ₁|
  have hT_pos : Tendsto H atTop (𝓝 0) := squeeze_zero_norm hH hlim
  have hT_neg : Tendsto (fun T : ℝ => H (-T)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun T => by simpa only [neg_sq] using hH (-T)) hlim
  have hV1 : Tendsto (fun T : ℝ => ∫ y in (-T)..T, F ((σ₁ : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, F ((σ₁ : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral h1 tendsto_neg_atTop_atBot tendsto_id
  have hV2 : Tendsto (fun T : ℝ => ∫ y in (-T)..T, F ((σ₂ : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, F ((σ₂ : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral h2 tendsto_neg_atTop_atBot tendsto_id
  have hrect (T : ℝ) (hT : 0 ≤ T) :
      H (-T) - H T + I • (∫ y in (-T)..T, F ((σ₂ : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (-T)..T, F ((σ₁ : ℂ) + (y : ℂ) * I)) = 0 := by
    have hd : DifferentiableOn ℂ F (uIcc σ₁ σ₂ ×ℂ uIcc (-T) T) :=
      hF.mono fun z hz => ⟨by rw [uIcc_of_le hσ] at hz; exact hz.1, trivial⟩
    have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨σ₁, -T⟩ ⟨σ₂, T⟩ hd
    simpa only [H] using hr
  have hcomb := ((hT_neg.sub hT_pos).add (hV2.const_smul I)).sub (hV1.const_smul I)
  rw [sub_zero, zero_add] at hcomb
  have hzero : I • (∫ y : ℝ, F ((σ₂ : ℂ) + (y : ℂ) * I)) -
      I • (∫ y : ℝ, F ((σ₁ : ℂ) + (y : ℂ) * I)) = 0 :=
    tendsto_nhds_unique hcomb
      (tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun T hT => (hrect T hT).symm))
  have hsmul := sub_eq_zero.mp hzero
  simp only [smul_eq_mul] at hsmul
  exact (mul_left_cancel₀ Complex.I_ne_zero hsmul).symm

/-- Elementary pole-subtraction kernel `a / s - a / (s - 10)` whose vertical
integrals evaluate explicitly via `arctan`. -/
private def poleKernel (a s : ℂ) : ℂ := a / s - a / (s - 10)

private theorem poleKernel_eq (a : ℂ) {s : ℂ} (hs0 : s ≠ 0) (hs10 : s - 10 ≠ 0) :
    poleKernel a s = (-10 * a) / (s * (s - 10)) := by
  unfold poleKernel
  field_simp [hs0, hs10]
  ring

private theorem inv_complex_vertical_integral {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    ∫ y in (-T)..T, ((c : ℂ) + (y : ℂ) * I)⁻¹ =
      (((Real.arctan (T / c) - Real.arctan (-T / c)) : ℝ) : ℂ) := by
  have hinv (y : ℝ) : ((c : ℂ) + (y : ℂ) * I)⁻¹ =
      ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
    have hden : (c : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; exact hc this
    have hdenR : c ^ 2 + y ^ 2 ≠ 0 := by positivity
    symm
    apply eq_inv_of_mul_eq_one_left
    have hmul : (((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * I) *
        ((c : ℂ) + (y : ℂ) * I) =
        (((c ^ 2 + y ^ 2) / (c ^ 2 + y ^ 2) : ℝ) : ℂ) := by
      have hdenC : (c : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hdenR
      push_cast
      field_simp [hdenC]
      linear_combination -(y : ℂ) ^ 2 * Complex.I_mul_I
    rw [hmul, div_self hdenR, ofReal_one]
  simp_rw [hinv]
  have hc1 : Continuous (fun y : ℝ => ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ)) := by
    apply continuous_ofReal.comp
    exact continuous_const.div (continuous_const.add (continuous_pow 2)) (fun y => by positivity)
  have hc2 : Continuous (fun y : ℝ => ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * I) := by
    refine (continuous_ofReal.comp ?_).mul continuous_const
    exact continuous_id.div (continuous_const.add (continuous_pow 2)) (fun y => by positivity)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-T) T) (hc2.intervalIntegrable (-T) T)]
  have hodd : ∫ y in (-T)..T, ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * I = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    have h0 : ∫ y in (-T)..T, y / (c ^ 2 + y ^ 2) = 0 := by
      have := intervalIntegral.integral_comp_neg (f := fun y : ℝ => y / (c ^ 2 + y ^ 2)) (a := -T) (b := T)
      simp only [neg_neg, neg_sq, neg_div] at this
      rw [intervalIntegral.integral_neg] at this
      linarith
    rw [h0, ofReal_zero, zero_mul]
  rw [hodd, sub_zero, intervalIntegral.integral_ofReal]
  congr 1
  have hd : ∀ y ∈ uIcc (-T) T,
      HasDerivAt (fun t : ℝ => Real.arctan (t / c)) (c / (c ^ 2 + y ^ 2)) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => t / c) c⁻¹ y := by
      simpa using (hasDerivAt_id y).div_const c
    have h2 := h1.arctan
    convert h2 using 1
    have hpos : c ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hc, hpos]
  have hint : IntervalIntegrable (fun y : ℝ => c / (c ^ 2 + y ^ 2)) volume (-T) T :=
    (continuous_const.div (continuous_const.add (continuous_pow 2)) (fun y => by positivity)).intervalIntegrable _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

private theorem poleKernel_integral_neg (a : ℂ) {σ : ℝ} (hσ : σ < 0) :
    ∫ y : ℝ, poleKernel a ((σ : ℂ) + (y : ℂ) * I) = 0 := by
  have hσne : σ ≠ 0 := hσ.ne
  have hσ10 : σ - 10 < 0 := by linarith
  have hσ10ne : σ - 10 ≠ 0 := hσ10.ne
  have hint : Integrable (fun y : ℝ => poleKernel a ((σ : ℂ) + (y : ℂ) * I)) := by
    have hcont : Continuous (fun y : ℝ => poleKernel a ((σ : ℂ) + (y : ℂ) * I)) := by
      unfold poleKernel
      refine (continuous_const.div (by fun_prop) fun y => ?_).sub
        (continuous_const.div (by fun_prop) fun y => ?_)
      · intro h; exact hσne (by simpa using congrArg Complex.re h)
      · intro h; exact hσ10ne (by simpa using congrArg Complex.re h)
    let m := min (σ ^ 2) 1
    have hm : 0 < m := lt_min (sq_pos_of_ne_zero hσne) zero_lt_one
    apply ((integrable_inv_one_add_sq.const_mul (10 * ‖a‖ / m))).mono' hcont.aestronglyMeasurable
    filter_upwards with y
    have hs0 : (σ : ℂ) + (y : ℂ) * I ≠ 0 := fun h => hσne (by simpa using congrArg Complex.re h)
    have hs10 : (σ : ℂ) + (y : ℂ) * I - 10 ≠ 0 := fun h => hσ10ne (by simpa using congrArg Complex.re h)
    rw [poleKernel_eq a hs0 hs10, norm_div, norm_mul, norm_neg, norm_ofNat, norm_mul]
    have hsq1 : m * (1 + y ^ 2) ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im, zero_add]
      nlinarith [min_le_left (σ ^ 2) 1, min_le_right (σ ^ 2) 1, sq_nonneg y]
    have hsq2 : m * (1 + y ^ 2) ≤ ‖(σ : ℂ) + (y : ℂ) * I - 10‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, re_ofNat,
        sub_im, add_im, mul_I_im, zero_add, im_ofNat, sub_zero]
      have h10 : σ ^ 2 ≤ (σ - 10) ^ 2 := by nlinarith
      nlinarith [min_le_left (σ ^ 2) 1, min_le_right (σ ^ 2) 1, sq_nonneg y]
    have hden : m * (1 + y ^ 2) ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ * ‖(σ : ℂ) + (y : ℂ) * I - 10‖ := by
      have hprod := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
      rw [← mul_pow, ← sq] at hprod
      exact le_of_sq_le_sq hprod (by positivity)
    calc
      10 * ‖a‖ / (‖(σ : ℂ) + (y : ℂ) * I‖ * ‖(σ : ℂ) + (y : ℂ) * I - 10‖)
          ≤ 10 * ‖a‖ / (m * (1 + y ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 10 * ‖a‖ / m * (1 + y ^ 2)⁻¹ := by
        rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hT := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have heval (T : ℝ) : ∫ y in (-T)..T, poleKernel a ((σ : ℂ) + (y : ℂ) * I) =
      a * (((Real.arctan (T / σ) - Real.arctan (-T / σ)) -
            (Real.arctan (T / (σ - 10)) - Real.arctan (-T / (σ - 10))) : ℝ) : ℂ) := by
    have h1 : Continuous (fun y : ℝ => a / ((σ : ℂ) + (y : ℂ) * I)) :=
      continuous_const.div (by fun_prop) fun y h => hσne (by simpa using congrArg Complex.re h)
    have h2 : Continuous (fun y : ℝ => a / ((σ : ℂ) + (y : ℂ) * I - 10)) :=
      continuous_const.div (by fun_prop) fun y h => hσ10ne (by simpa using congrArg Complex.re h)
    rw [show (fun y : ℝ => poleKernel a ((σ : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ => a / ((σ : ℂ) + (y : ℂ) * I) - a / ((σ : ℂ) + (y : ℂ) * I - 10) from rfl,
      intervalIntegral.integral_sub (h1.intervalIntegrable (-T) T) (h2.intervalIntegrable (-T) T)]
    have ha1 : ∫ y in (-T)..T, a / ((σ : ℂ) + (y : ℂ) * I) =
        a * (((Real.arctan (T / σ) - Real.arctan (-T / σ)) : ℝ) : ℂ) := by
      simp_rw [div_eq_mul_inv a, intervalIntegral.integral_const_mul]
      rw [inv_complex_vertical_integral hσne T]
    have ha2 : ∫ y in (-T)..T, a / ((σ : ℂ) + (y : ℂ) * I - 10) =
        a * (((Real.arctan (T / (σ - 10)) - Real.arctan (-T / (σ - 10))) : ℝ) : ℂ) := by
      have heq : ∀ y : ℝ, (σ : ℂ) + (y : ℂ) * I - 10 = ((σ - 10 : ℝ) : ℂ) + (y : ℂ) * I := by
        intro y; push_cast; ring
      simp_rw [heq, div_eq_mul_inv a, intervalIntegral.integral_const_mul]
      rw [inv_complex_vertical_integral hσ10ne T]
    rw [ha1, ha2, ← mul_sub, ← ofReal_sub]
  have hlim_neg {c : ℝ} (hc : c < 0) :
      Tendsto (fun T : ℝ => Real.arctan (T / c) - Real.arctan (-T / c)) atTop (𝓝 (-Real.pi)) := by
    have h1 : Tendsto (fun T : ℝ => T / c) atTop atBot :=
      Tendsto.atTop_div_const_of_neg hc tendsto_id
    have h2 : Tendsto (fun T : ℝ => -T / c) atTop atTop := by
      have : (fun T : ℝ => -T / c) = fun T => T / (-c) := by ext T; ring
      rw [this]; exact Tendsto.atTop_div_const (neg_pos.mpr hc) tendsto_id
    have ht1 := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1
    have ht2 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2
    have hsub := ht1.sub ht2
    rwa [show -(Real.pi / 2) - Real.pi / 2 = -Real.pi by ring] at hsub
  have hlim := ((hlim_neg hσ).sub (hlim_neg hσ10)).ofReal.const_mul a
  simp only [sub_self, ofReal_zero, mul_zero] at hlim
  exact tendsto_nhds_unique hT (hlim.congr' (Eventually.of_forall fun T => (heval T).symm))

private theorem poleKernel_integral_pos (a : ℂ) {σ : ℝ} (hσ0 : 0 < σ) (hσ10 : σ < 10) :
    ∫ y : ℝ, poleKernel a ((σ : ℂ) + (y : ℂ) * I) = (2 * Real.pi : ℂ) * a := by
  have hσne : σ ≠ 0 := hσ0.ne'
  have hσ10' : σ - 10 < 0 := by linarith
  have hσ10ne : σ - 10 ≠ 0 := hσ10'.ne
  have hint : Integrable (fun y : ℝ => poleKernel a ((σ : ℂ) + (y : ℂ) * I)) := by
    have hcont : Continuous (fun y : ℝ => poleKernel a ((σ : ℂ) + (y : ℂ) * I)) := by
      unfold poleKernel
      refine (continuous_const.div (by fun_prop) fun y => ?_).sub
        (continuous_const.div (by fun_prop) fun y => ?_)
      · intro h; exact hσne (by simpa using congrArg Complex.re h)
      · intro h; exact hσ10ne (by simpa using congrArg Complex.re h)
    let m := min (min (σ ^ 2) ((σ - 10) ^ 2)) 1
    have hm : 0 < m := lt_min (lt_min (sq_pos_of_ne_zero hσne) (sq_pos_of_ne_zero hσ10ne)) zero_lt_one
    apply ((integrable_inv_one_add_sq.const_mul (10 * ‖a‖ / m))).mono' hcont.aestronglyMeasurable
    filter_upwards with y
    have hs0 : (σ : ℂ) + (y : ℂ) * I ≠ 0 := fun h => hσne (by simpa using congrArg Complex.re h)
    have hs10 : (σ : ℂ) + (y : ℂ) * I - 10 ≠ 0 := fun h => hσ10ne (by simpa using congrArg Complex.re h)
    rw [poleKernel_eq a hs0 hs10, norm_div, norm_mul, norm_neg, norm_ofNat, norm_mul]
    have hsq1 : m * (1 + y ^ 2) ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im, zero_add]
      have hm1 : m ≤ σ ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hm2 : m ≤ 1 := min_le_right _ _
      nlinarith [sq_nonneg y]
    have hsq2 : m * (1 + y ^ 2) ≤ ‖(σ : ℂ) + (y : ℂ) * I - 10‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, re_ofNat,
        sub_im, add_im, mul_I_im, zero_add, im_ofNat, sub_zero]
      have hm1 : m ≤ (σ - 10) ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hm2 : m ≤ 1 := min_le_right _ _
      nlinarith [sq_nonneg y]
    have hden : m * (1 + y ^ 2) ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ * ‖(σ : ℂ) + (y : ℂ) * I - 10‖ := by
      have hprod := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
      rw [← mul_pow, ← sq] at hprod
      exact le_of_sq_le_sq hprod (by positivity)
    calc
      10 * ‖a‖ / (‖(σ : ℂ) + (y : ℂ) * I‖ * ‖(σ : ℂ) + (y : ℂ) * I - 10‖)
          ≤ 10 * ‖a‖ / (m * (1 + y ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 10 * ‖a‖ / m * (1 + y ^ 2)⁻¹ := by
        rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hT := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have heval (T : ℝ) : ∫ y in (-T)..T, poleKernel a ((σ : ℂ) + (y : ℂ) * I) =
      a * (((Real.arctan (T / σ) - Real.arctan (-T / σ)) -
            (Real.arctan (T / (σ - 10)) - Real.arctan (-T / (σ - 10))) : ℝ) : ℂ) := by
    have h1 : Continuous (fun y : ℝ => a / ((σ : ℂ) + (y : ℂ) * I)) :=
      continuous_const.div (by fun_prop) fun y h => hσne (by simpa using congrArg Complex.re h)
    have h2 : Continuous (fun y : ℝ => a / ((σ : ℂ) + (y : ℂ) * I - 10)) :=
      continuous_const.div (by fun_prop) fun y h => hσ10ne (by simpa using congrArg Complex.re h)
    rw [show (fun y : ℝ => poleKernel a ((σ : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ => a / ((σ : ℂ) + (y : ℂ) * I) - a / ((σ : ℂ) + (y : ℂ) * I - 10) from rfl,
      intervalIntegral.integral_sub (h1.intervalIntegrable (-T) T) (h2.intervalIntegrable (-T) T)]
    have ha1 : ∫ y in (-T)..T, a / ((σ : ℂ) + (y : ℂ) * I) =
        a * (((Real.arctan (T / σ) - Real.arctan (-T / σ)) : ℝ) : ℂ) := by
      simp_rw [div_eq_mul_inv a, intervalIntegral.integral_const_mul]
      rw [inv_complex_vertical_integral hσne T]
    have ha2 : ∫ y in (-T)..T, a / ((σ : ℂ) + (y : ℂ) * I - 10) =
        a * (((Real.arctan (T / (σ - 10)) - Real.arctan (-T / (σ - 10))) : ℝ) : ℂ) := by
      have heq : ∀ y : ℝ, (σ : ℂ) + (y : ℂ) * I - 10 = ((σ - 10 : ℝ) : ℂ) + (y : ℂ) * I := by
        intro y; push_cast; ring
      simp_rw [heq, div_eq_mul_inv a, intervalIntegral.integral_const_mul]
      rw [inv_complex_vertical_integral hσ10ne T]
    rw [ha1, ha2, ← mul_sub, ← ofReal_sub]
  have hlim_pos :
      Tendsto (fun T : ℝ => Real.arctan (T / σ) - Real.arctan (-T / σ)) atTop (𝓝 Real.pi) := by
    have h1 : Tendsto (fun T : ℝ => T / σ) atTop atTop :=
      Tendsto.atTop_div_const hσ0 tendsto_id
    have h2 : Tendsto (fun T : ℝ => -T / σ) atTop atBot := by
      have : (fun T : ℝ => -T / σ) = fun T => -(T / σ) := by ext T; ring
      rw [this]; exact tendsto_neg_atTop_atBot.comp h1
    have ht1 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
    have ht2 := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h2
    simpa [sub_neg_eq_add, add_halves] using ht1.sub ht2
  have hlim_neg :
      Tendsto (fun T : ℝ => Real.arctan (T / (σ - 10)) - Real.arctan (-T / (σ - 10))) atTop (𝓝 (-Real.pi)) := by
    have h1 : Tendsto (fun T : ℝ => T / (σ - 10)) atTop atBot :=
      Tendsto.atTop_div_const_of_neg hσ10' tendsto_id
    have h2 : Tendsto (fun T : ℝ => -T / (σ - 10)) atTop atTop := by
      have : (fun T : ℝ => -T / (σ - 10)) = fun T => T / (-(σ - 10)) := by
        ext T; rw [div_neg, neg_div]
      rw [this]; exact Tendsto.atTop_div_const (neg_pos.mpr hσ10') tendsto_id
    have ht1 := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1
    have ht2 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2
    have hsub := ht1.sub ht2
    rwa [show -(Real.pi / 2) - Real.pi / 2 = -Real.pi by ring] at hsub
  have hlim := (hlim_pos.sub hlim_neg).ofReal.const_mul a
  have hrhs : a * (((Real.pi - -Real.pi : ℝ) : ℂ)) = (2 * Real.pi : ℂ) * a := by
    push_cast; ring
  rw [hrhs] at hlim
  exact tendsto_nhds_unique hT (hlim.congr' (Eventually.of_forall fun T => (heval T).symm))

/-- Elementary half-strip Phragmén–Lindelöf: an entire function of at most
exponential growth on `[0, ∞) × [a, b]` with `b - a ≤ π` that decays like
`C * exp (-r * x)` on both horizontal boundary rays `y = a` and `y = b`
decays like `M * exp (-r * x)` throughout the half-strip. -/
private theorem half_strip_exp_decay {Q : ℂ → ℂ} {a b r γ C : ℝ}
    (hQ : Differentiable ℂ Q) (hab : a < b) (hwidth : b - a ≤ Real.pi)
    (hC : 0 < C)
    (hgrow : ∀ z : ℂ, 0 ≤ z.re → z.im ∈ Icc a b → ‖Q z‖ ≤ C * Real.exp (γ * z.re))
    (hbot : ∀ x : ℝ, 0 ≤ x → ‖Q ((x : ℂ) + (a : ℂ) * I)‖ ≤ C * Real.exp (-r * x))
    (htop : ∀ x : ℝ, 0 ≤ x → ‖Q ((x : ℂ) + (b : ℂ) * I)‖ ≤ C * Real.exp (-r * x)) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, 0 ≤ z.re → z.im ∈ Icc a b →
      ‖Q z‖ ≤ M * Real.exp (-r * z.re) := by
  let mid : ℝ := (a + b) / 2
  have hcos_ge (y : ℝ) (hy : y ∈ Icc a b) : (1 / 2 : ℝ) ≤ Real.cos ((y - mid) / 2) := by
    have h1 : -(Real.pi / 4) ≤ (y - mid) / 2 := by dsimp [mid]; linarith [hy.1, hwidth]
    have h2 : (y - mid) / 2 ≤ Real.pi / 4 := by dsimp [mid]; linarith [hy.2, hwidth]
    have hpi3 : Real.pi / 4 ≤ Real.pi / 3 := by linarith [Real.pi_pos]
    have hcos_eq : (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
    rw [hcos_eq]
    rcases le_total 0 ((y - mid) / 2) with hnn | hnp
    · exact Real.strictAntiOn_cos.antitoneOn ⟨hnn, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (h2.trans hpi3)
    · rw [← Real.cos_neg ((y - mid) / 2)]
      exact Real.strictAntiOn_cos.antitoneOn ⟨neg_nonneg.mpr hnp, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  refine ⟨C, hC, fun z hzre hzim => ?_⟩
  have hbd_eps (ε : ℝ) (hε : 0 < ε) :
      ‖exp ((r : ℂ) * z) * Q z * exp (-(ε : ℂ) * exp ((z - (mid : ℂ) * I) / 2))‖ ≤ C := by
    let F (w : ℂ) := exp ((r : ℂ) * w) * Q w * exp (-(ε : ℂ) * exp ((w - (mid : ℂ) * I) / 2))
    have hF : Differentiable ℂ F := by unfold F; fun_prop
    have hexp_dom : ∀ w : ℂ, 0 ≤ w.re → w.im ∈ Icc a b →
        ‖exp (-(ε : ℂ) * exp ((w - (mid : ℂ) * I) / 2))‖ ≤
          Real.exp (-(ε / 2) * Real.exp (w.re / 2)) := by
      intro w _ hwi
      rw [norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-(ε : ℂ) * exp ((w - (mid : ℂ) * I) / 2)).re =
          -ε * (Real.exp (w.re / 2) * Real.cos ((w.im - mid) / 2)) := by
        rw [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_re]
        simp only [div_ofNat_re, sub_re, mul_I_re, ofReal_im, neg_zero, sub_zero,
          div_ofNat_im, sub_im, mul_I_im, ofReal_re]
        ring
      rw [hre]
      have hc := hcos_ge w.im hwi
      have hmul : (ε / 2) * Real.exp (w.re / 2) ≤
          ε * (Real.exp (w.re / 2) * Real.cos ((w.im - mid) / 2)) := by
        have := mul_le_mul_of_nonneg_left hc (Real.exp_pos (w.re / 2)).le
        have := mul_le_mul_of_nonneg_left this hε.le
        linarith
      linarith
    have hlim_right : Tendsto (fun X : ℝ =>
        C * Real.exp ((r + γ) * X) * Real.exp (-(ε / 2) * Real.exp (X / 2))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun X : ℝ => (r + γ) * X - (ε / 2) * Real.exp (X / 2)) atTop atBot := by
        have hdom : Tendsto (fun X : ℝ => (ε / 2) * Real.exp (X / 2) - (r + γ) * X) atTop atTop := by
          have hexp_ge (X : ℝ) (hX : 0 ≤ X) :
              (X / 2) ^ 2 / 2 ≤ Real.exp (X / 2) := by
            have := Real.sum_le_exp_of_nonneg (x := X / 2) (by linarith) 3
            simp [Finset.sum_range_succ, Nat.factorial] at this
            linarith
          apply tendsto_atTop_mono' atTop (f₁ := fun X : ℝ => (ε / 16) * X ^ 2 - (r + γ) * X)
          · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
            have := hexp_ge X hX
            nlinarith
          · have hq : Tendsto (fun X : ℝ => X * ((ε / 16) * X - (r + γ))) atTop atTop :=
              Tendsto.atTop_mul_atTop₀ tendsto_id
                ((Tendsto.const_mul_atTop (by positivity) tendsto_id).atTop_add tendsto_const_nhds)
            exact hq.congr fun X => by ring
        exact (tendsto_neg_atTop_atBot.comp hdom).congr fun X => by
          dsimp only [Function.comp_def]; ring
      have he := Real.tendsto_exp_atBot.comp hsub
      simpa only [mul_zero] using (he.const_mul C).congr fun X => by
        dsimp only [Function.comp_def]
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    obtain ⟨X0, hX0⟩ := eventually_atTop.mp (hlim_right.eventually (Iio_mem_nhds hC))
    let X : ℝ := max (max X0 (z.re + 1)) 1
    have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hX_z : z.re ≤ X := by
      have : z.re + 1 ≤ X := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have hX_ge : X0 ≤ X := (le_max_left _ _).trans (le_max_left _ _)
    let U : Set ℂ := Ioo 0 X ×ℂ Ioo a b
    have hU_bdd : Bornology.IsBounded U :=
      (isBounded_Ioo 0 X).reProdIm (isBounded_Ioo a b)
    have hF_dc : DiffContOnCl ℂ F U := hF.diffContOnCl
    have hcl_eq : closure U = Icc 0 X ×ℂ Icc a b := by
      dsimp only [U]
      rw [closure_reProdIm, closure_Ioo hX_pos.ne, closure_Ioo hab.ne]
    have hz_cl : z ∈ closure U := by rw [hcl_eq]; exact ⟨⟨hzre, hX_z⟩, hzim⟩
    apply Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hF_dc _ hz_cl
    intro w hw
    have hw_cl : w ∈ Icc 0 X ×ℂ Icc a b := hcl_eq ▸ hw.1
    have hfactor_le1 : ‖exp (-(ε : ℂ) * exp ((w - (mid : ℂ) * I) / 2))‖ ≤ 1 :=
      (hexp_dom w hw_cl.1.1 hw_cl.2).trans
        (Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (w.re / 2)]))
    have hopen : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
    have hnot : w ∉ U := by
      have h2 := hw.2
      rwa [hopen.interior_eq] at h2
    have hcase : w.re = 0 ∨ w.re = X ∨ w.im = a ∨ w.im = b := by
      by_contra h
      push_neg at h
      exact hnot ⟨⟨lt_of_le_of_ne hw_cl.1.1 (Ne.symm h.1),
        lt_of_le_of_ne hw_cl.1.2 h.2.1⟩,
        ⟨lt_of_le_of_ne hw_cl.2.1 (Ne.symm h.2.2.1),
        lt_of_le_of_ne hw_cl.2.2 h.2.2.2⟩⟩
    change ‖exp ((r : ℂ) * w) * Q w * exp (-(ε : ℂ) * exp ((w - (mid : ℂ) * I) / 2))‖ ≤ C
    rw [norm_mul, norm_mul, norm_exp, show ((r : ℂ) * w).re = r * w.re by simp]
    rcases hcase with h0 | hX' | ha' | hb'
    · have hQ0 := hgrow w hw_cl.1.1 hw_cl.2
      rw [h0, mul_zero, Real.exp_zero, mul_one] at hQ0
      rw [h0, mul_zero, Real.exp_zero, one_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hfactor_le1).trans hQ0
    · have hQX := hgrow w hw_cl.1.1 hw_cl.2
      have hdom := hexp_dom w hw_cl.1.1 hw_cl.2
      rw [hX'] at hQX hdom ⊢
      calc
        Real.exp (r * X) * ‖Q w‖ * ‖exp (-(ε : ℂ) * exp ((w - (mid : ℂ) * I) / 2))‖
            ≤ Real.exp (r * X) * (C * Real.exp (γ * X)) *
                Real.exp (-(ε / 2) * Real.exp (X / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQX (Real.exp_pos _).le) hdom (norm_nonneg _)
            (by positivity)
        _ = C * Real.exp ((r + γ) * X) * Real.exp (-(ε / 2) * Real.exp (X / 2)) := by
          have he : Real.exp (r * X) * Real.exp (γ * X) = Real.exp ((r + γ) * X) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            Real.exp (r * X) * (C * Real.exp (γ * X)) * Real.exp (-(ε / 2) * Real.exp (X / 2))
                = C * (Real.exp (r * X) * Real.exp (γ * X)) *
                    Real.exp (-(ε / 2) * Real.exp (X / 2)) := by ring
            _ = C * Real.exp ((r + γ) * X) * Real.exp (-(ε / 2) * Real.exp (X / 2)) := by rw [he]
        _ ≤ C := (hX0 X hX_ge).le
    · have hw_eq : w = (w.re : ℂ) + (a : ℂ) * I := by
        apply Complex.ext <;> simp [ha']
      have hb := hbot w.re hw_cl.1.1
      rw [← hw_eq] at hb
      calc
        Real.exp (r * w.re) * ‖Q w‖ * ‖exp (-(ε : ℂ) * exp ((w - (mid : ℂ) * I) / 2))‖
            ≤ Real.exp (r * w.re) * (C * Real.exp (-r * w.re)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) hfactor_le1 (norm_nonneg _)
            (by positivity)
        _ = C := by rw [mul_one, mul_left_comm, ← Real.exp_add]; simp
    · have hw_eq : w = (w.re : ℂ) + (b : ℂ) * I := by
        apply Complex.ext <;> simp [hb']
      have ht := htop w.re hw_cl.1.1
      rw [← hw_eq] at ht
      calc
        Real.exp (r * w.re) * ‖Q w‖ * ‖exp (-(ε : ℂ) * exp ((w - (mid : ℂ) * I) / 2))‖
            ≤ Real.exp (r * w.re) * (C * Real.exp (-r * w.re)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le) hfactor_le1 (norm_nonneg _)
            (by positivity)
        _ = C := by rw [mul_one, mul_left_comm, ← Real.exp_add]; simp
  have htend : Tendsto (fun ε : ℝ =>
      ‖exp ((r : ℂ) * z) * Q z * exp (-(ε : ℂ) * exp ((z - (mid : ℂ) * I) / 2))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖exp ((r : ℂ) * z) * Q z‖) := by
    let g_eps (ε : ℝ) :=
      ‖exp ((r : ℂ) * z) * Q z * exp (-(ε : ℂ) * exp ((z - (mid : ℂ) * I) / 2))‖
    have hc : Continuous g_eps :=
      (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_ofReal.neg).mul continuous_const))).norm
    have h0 : g_eps 0 = ‖exp ((r : ℂ) * z) * Q z‖ := by
      dsimp only [g_eps]
      rw [ofReal_zero, neg_zero, zero_mul, exp_zero, mul_one]
    rw [← h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : ‖exp ((r : ℂ) * z) * Q z‖ ≤ C :=
    le_of_tendsto htend (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono fun ε hε => hbd_eps ε hε)
  rw [norm_mul, norm_exp, show ((r : ℂ) * z).re = r * z.re by simp] at hle
  calc
    ‖Q z‖ = Real.exp (-r * z.re) * (Real.exp (r * z.re) * ‖Q z‖) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-r * z.re) * C := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = C * Real.exp (-r * z.re) := mul_comm _ _

/-- Cauchy first-derivative bound on a closed disk of radius `r > 0`. -/
private theorem cauchy_deriv_bound {f : ℂ → ℂ} {c : ℂ} {r M : ℝ}
    (hf : Differentiable ℂ f) (hr : 0 < r)
    (hbd : ∀ z ∈ sphere c r, ‖f z‖ ≤ M) : ‖deriv f c‖ ≤ M / r := by
  have hform := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    (U := univ) isOpen_univ (c := c) (w₀ := c) (R := r) (f := f)
    (subset_univ _) hf.differentiableOn (mem_ball_self hr)
  rw [← hform, norm_smul, norm_inv, norm_mul, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]
  have hci : ‖∮ z in C(c, r), ((z - c) ^ 2)⁻¹ • f z‖ ≤ 2 * Real.pi * r * (M / r ^ 2) := by
    apply circleIntegral.norm_integral_le_of_norm_le_const hr.le
    intro z hz
    have hzr : ‖z - c‖ = r := by simpa [mem_sphere, Complex.dist_eq] using hz
    rw [norm_smul, norm_inv, norm_pow, hzr, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hbd z hz) (inv_nonneg.mpr (sq_nonneg r))
  calc
    (2 * Real.pi)⁻¹ * ‖∮ z in C(c, r), ((z - c) ^ 2)⁻¹ • f z‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (M / r ^ 2)) :=
      mul_le_mul_of_nonneg_left hci (by positivity)
    _ = M / r := by field_simp [Real.pi_pos.ne', hr.ne']

set_option maxHeartbeats 400000 in
/-- Non-vanishing and uniform lower bound for the `D`-twisted denominator
`1 - L⁻¹ * exp (-s * (tipPeriod - fullTurn))` on `Icc g 2.5 ×ℂ univ` (`g > -tipLambda.re`). -/
private theorem D_denom_lower {g : ℝ} (hg : -tipLambda.re < g) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ s : ℂ, s.re ∈ Icc g 2.5 →
        c₀ ≤ ‖(1 : ℂ) - upperFixedPoint⁻¹ * exp (-s * (tipPeriod - fullTurn))‖ ∧
        (0 ≤ s.im →
          c₁ * Real.exp (s.im * (tipPeriod - fullTurn).im) ≤
            ‖(1 : ℂ) - upperFixedPoint⁻¹ * exp (-s * (tipPeriod - fullTurn))‖) := by
  let D := tipPeriod - fullTurn
  let L := upperFixedPoint
  have hK := tipPeriod_bounds
  have htd := tipDecayExp_bounds
  have hDre : 0.51 ≤ D.re ∧ D.re ≤ 0.513 := by
    dsimp only [D]; rw [sub_re, fullTurn_re, sub_zero]; exact hK.1
  have hDim : 1.65 ≤ D.im ∧ D.im ≤ 1.68 := by
    dsimp only [D]; rw [sub_im, fullTurn_im]
    constructor <;> linarith [hK.2.1, hK.2.2, Real.pi_gt_d6, Real.pi_lt_d6]
  have hDim_pos : 0 < D.im := by linarith
  have hDne : D ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
  have hLne : L ≠ 0 := upperFixedPoint_spec.ne_zero'
  have hlamD : tipLambda * D = L := by
    dsimp only [D, L]
    rw [mul_sub, tipLambda_period, tipLambda_turn, sub_sub_cancel]
  have hstep_re : (3.3 : ℝ) < (fullTurn / D).re := by
    rw [Complex.div_re, fullTurn_re, fullTurn_im, zero_mul, zero_div, zero_add, Complex.normSq_apply]
    have hns : D.re * D.re + D.im * D.im ≤ 3.09 := by nlinarith [hDre.1, hDre.2, hDim.1, hDim.2]
    have hns_pos : 0 < D.re * D.re + D.im * D.im := by nlinarith [hDim.1]
    rw [lt_div_iff₀ hns_pos]
    nlinarith [Real.pi_gt_d6, hDim.1]
  have hne (s : ℂ) (hs : s.re ∈ Icc g 2.5) :
      (1 : ℂ) - L⁻¹ * exp (-s * D) ≠ 0 := by
    intro h0
    have heq : exp (-s * D) = exp L := by
      rw [upperFixedPoint_spec.fixed]
      have h1 : L⁻¹ * exp (-s * D) = 1 := (sub_eq_zero.mp h0).symm
      calc
        exp (-s * D) = L * (L⁻¹ * exp (-s * D)) := by rw [mul_inv_cancel_left₀ hLne]
        _ = L := by rw [h1, mul_one]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have hs_eq : s = -tipLambda - (m : ℂ) * (fullTurn / D) := by
      have h1 : -s * D = (tipLambda + (m : ℂ) * (fullTurn / D)) * D := by
        rw [add_mul, hlamD, mul_assoc, div_mul_cancel₀ _ hDne]
        simpa [fullTurn, mul_assoc] using hm
      have h2 := mul_right_cancel₀ hDne h1
      linear_combination -h2
    have hre := congrArg Complex.re hs_eq
    simp only [sub_re, neg_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero] at hre
    have hα_hi : tipLambda.re < 0.788 := by linarith [htd.2]
    rcases le_or_gt (0 : ℤ) m with hm0 | hm0
    · have hm0' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      have : s.re ≤ -tipLambda.re := by rw [hre]; nlinarith
      linarith [hs.1]
    · have hm1 : (1 : ℝ) ≤ -(m : ℝ) := by
        have : m ≤ -1 := by omega
        have : (m : ℝ) ≤ -1 := by exact_mod_cast this
        linarith
      have : 2.51 < s.re := by rw [hre]; nlinarith
      linarith [hs.2]
  have hnorm_term (s : ℂ) :
      ‖L⁻¹ * exp (-s * D)‖ = ‖L‖⁻¹ * Real.exp (-s.re * D.re + s.im * D.im) := by
    rw [norm_mul, norm_inv, norm_exp]
    congr 2
    simp [Complex.mul_re]
    ring
  have hDre_nn : 0 ≤ D.re := by linarith [hDre.1]
  let Y0 : ℝ := (Real.log (2 * ‖L‖) + 2.5 * D.re + |g| * D.re) / D.im + 1
  have hY0_pos : 0 < Y0 := by
    have hL1 : 1 < ‖L‖ := upperFixedPoint_spec.one_lt
    have hlog : 0 < Real.log (2 * ‖L‖) := Real.log_pos (by linarith)
    dsimp only [Y0]; positivity
  have hY0_def : Y0 = (Real.log (2 * ‖L‖) + 2.5 * D.re + |g| * D.re) / D.im + 1 := rfl
  have hhi (s : ℂ) (hs : s.re ∈ Icc g 2.5) (hy : Y0 ≤ s.im) :
      2 ≤ ‖L⁻¹ * exp (-s * D)‖ := by
    rw [hnorm_term]
    have h1 : Real.log (2 * ‖L‖) ≤ -s.re * D.re + s.im * D.im := by
      have hmul := (div_le_iff₀ hDim_pos).mp (by linarith [hy, hY0_def] :
        (Real.log (2 * ‖L‖) + 2.5 * D.re + |g| * D.re) / D.im ≤ s.im)
      have hnn : 0 ≤ |g| * D.re := mul_nonneg (abs_nonneg g) hDre_nn
      have hsr : s.re * D.re ≤ 2.5 * D.re := mul_le_mul_of_nonneg_right hs.2 hDre_nn
      linarith
    have hexp := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by positivity : 0 < 2 * ‖L‖)] at hexp
    have hLp : 0 < ‖L‖ := norm_pos_iff.mpr hLne
    rw [← div_eq_inv_mul, le_div_iff₀ hLp]
    linarith
  have hlo (s : ℂ) (hs : s.re ∈ Icc g 2.5) (hy : s.im ≤ -Y0) :
      ‖L⁻¹ * exp (-s * D)‖ ≤ 1 / 2 := by
    rw [hnorm_term]
    have h1 : -s.re * D.re + s.im * D.im ≤ -Real.log (2 * ‖L‖) := by
      have hmul := (div_le_iff₀ hDim_pos).mp (by linarith [hy, hY0_def] :
        (Real.log (2 * ‖L‖) + 2.5 * D.re + |g| * D.re) / D.im ≤ -s.im)
      have hg_abs : -s.re ≤ |g| := by
        have := neg_le_abs g; linarith [hs.1]
      have hsr : -s.re * D.re ≤ |g| * D.re := mul_le_mul_of_nonneg_right hg_abs hDre_nn
      linarith
    have hexp := Real.exp_le_exp.mpr h1
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 2 * ‖L‖)] at hexp
    have hLp : 0 < ‖L‖ := norm_pos_iff.mpr hLne
    have hL1 : 1 ≤ ‖L‖ := upperFixedPoint_spec.one_lt.le
    have h2L : (2 : ℝ) ≤ 2 * ‖L‖ := by linarith
    have hinv2L : (2 * ‖L‖)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2L
    calc
      ‖L‖⁻¹ * Real.exp (-s.re * D.re + s.im * D.im)
          ≤ ‖L‖⁻¹ * (2 * ‖L‖)⁻¹ := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hLp.le)
      _ ≤ 1 * (2 : ℝ)⁻¹ := mul_le_mul (inv_le_one_of_one_le₀ hL1) hinv2L (by positivity) zero_le_one
      _ = 1 / 2 := by norm_num
  have hcomp : IsCompact (Icc g 2.5 ×ℂ Icc (-Y0) Y0) := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : Continuous (fun s : ℂ => ‖(1 : ℂ) - L⁻¹ * exp (-s * D)‖) :=
    (continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const)))).norm
  obtain ⟨m0, hm0_pos, hm0_le⟩ := hcomp.exists_forall_le' hcont.continuousOn
    (fun s hs => norm_pos_iff.mpr (hne s hs.1))
  let c₀ := min m0 (1 / 2)
  have hc₀ : 0 < c₀ := lt_min hm0_pos (by norm_num)
  let c₁ := min (c₀ * Real.exp (-Y0 * D.im)) ((1 / 2) * ‖L‖⁻¹ * Real.exp (-2.5 * D.re))
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by have := norm_pos_iff.mpr hLne; positivity)
  refine ⟨c₀, c₁, hc₀, hc₁, fun s hs => ?_⟩
  have hbound0 : c₀ ≤ ‖(1 : ℂ) - L⁻¹ * exp (-s * D)‖ := by
    by_cases hy1 : Y0 ≤ s.im
    · have h2 := hhi s hs hy1
      have htri := norm_sub_norm_le (L⁻¹ * exp (-s * D)) 1
      rw [norm_sub_rev, norm_one] at htri
      exact (min_le_right _ _).trans (by linarith)
    by_cases hy2 : s.im ≤ -Y0
    · have h2 := hlo s hs hy2
      have htri := norm_sub_norm_le 1 (L⁻¹ * exp (-s * D))
      rw [norm_one] at htri
      exact (min_le_right _ _).trans (by linarith)
    push_neg at hy1 hy2
    exact (min_le_left _ _).trans (hm0_le s ⟨hs, ⟨hy2.le, hy1.le⟩⟩)
  refine ⟨hbound0, fun hy0 => ?_⟩
  by_cases hy1 : Y0 ≤ s.im
  · have h2 := hhi s hs hy1
    have htri := norm_sub_norm_le (L⁻¹ * exp (-s * D)) 1
    rw [norm_sub_rev, norm_one] at htri
    have hhalf : (1 / 2) * ‖L⁻¹ * exp (-s * D)‖ ≤ ‖(1 : ℂ) - L⁻¹ * exp (-s * D)‖ := by linarith
    rw [hnorm_term, Real.exp_add] at hhalf
    have hre_ge : Real.exp (-2.5 * D.re) ≤ Real.exp (-s.re * D.re) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2, hDre.1])
    have h1 : (1 / 2) * ‖L‖⁻¹ * Real.exp (-2.5 * D.re) * Real.exp (s.im * D.im) ≤
        (1 / 2) * (‖L‖⁻¹ * (Real.exp (-s.re * D.re) * Real.exp (s.im * D.im))) := by
      have hLp : 0 ≤ (1 / 2 : ℝ) * ‖L‖⁻¹ := by positivity
      calc
        (1 / 2) * ‖L‖⁻¹ * Real.exp (-2.5 * D.re) * Real.exp (s.im * D.im)
            ≤ (1 / 2) * ‖L‖⁻¹ * Real.exp (-s.re * D.re) * Real.exp (s.im * D.im) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre_ge hLp) (Real.exp_pos _).le
        _ = (1 / 2) * (‖L‖⁻¹ * (Real.exp (-s.re * D.re) * Real.exp (s.im * D.im))) := by ring
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans (h1.trans hhalf)
  · push_neg at hy1
    have hexp : Real.exp (-Y0 * D.im) * Real.exp (s.im * D.im) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [hDim_pos]
    calc
      c₁ * Real.exp (s.im * D.im)
          ≤ (c₀ * Real.exp (-Y0 * D.im)) * Real.exp (s.im * D.im) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
      _ = c₀ * (Real.exp (-Y0 * D.im) * Real.exp (s.im * D.im)) := by ring
      _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left hexp hc₀.le
      _ = c₀ := mul_one _
      _ ≤ ‖(1 : ℂ) - L⁻¹ * exp (-s * D)‖ := hbound0

/-- Non-vanishing and uniform lower bound for the `2πi`-twisted denominator
`1 + L⁻¹ * exp (2πi s)` on `Icc g₂ 0.2 ×ℂ univ` (`1/2 - tipLambda.re < g₂`). -/
private theorem J0_denom_lower {g₂ : ℝ} (hg : 1 / 2 - tipLambda.re < g₂) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ s : ℂ, s.re ∈ Icc g₂ 0.2 →
        c₀ ≤ ‖(1 : ℂ) + upperFixedPoint⁻¹ * exp (fullTurn * s)‖ ∧
        (s.im ≤ 0 →
          c₁ * Real.exp (-2 * Real.pi * s.im) ≤
            ‖(1 : ℂ) + upperFixedPoint⁻¹ * exp (fullTurn * s)‖) := by
  let L := upperFixedPoint
  have hLne : L ≠ 0 := upperFixedPoint_spec.ne_zero'
  have hre_lam : tipLambda.re = 1 - L.im / (2 * Real.pi) := by rw [tipLambda, stripGamma_inv_re]
  have htd := tipDecayExp_bounds
  have hne (s : ℂ) (hs : s.re ∈ Icc g₂ 0.2) :
      (1 : ℂ) + L⁻¹ * exp (fullTurn * s) ≠ 0 := by
    intro h0
    have heq : exp (fullTurn * s) = exp (L + (Real.pi : ℂ) * I) := by
      rw [exp_add, upperFixedPoint_spec.fixed, exp_pi_mul_I, mul_neg_one]
      have h1 : L⁻¹ * exp (fullTurn * s) = -1 := eq_neg_of_add_eq_zero_right h0
      calc
        exp (fullTurn * s) = L * (L⁻¹ * exp (fullTurn * s)) := by rw [mul_inv_cancel_left₀ hLne]
        _ = -L := by rw [h1, mul_neg_one]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have him := congrArg Complex.im hm
    simp only [fullTurn, mul_im, mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, I_re, I_im,
      mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add, add_im, intCast_re,
      intCast_im] at him
    have hdiv : s.re = (m : ℝ) + 3 / 2 - tipLambda.re := by
      rw [hre_lam]
      have h2pi := Real.two_pi_pos.ne'
      field_simp [h2pi]
      linarith
    rcases le_or_gt (0 : ℤ) m with hm0 | hm0
    · have hm0' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      have : 0.71 < s.re := by rw [hdiv]; linarith [htd.2]
      linarith [hs.2]
    · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      have : s.re ≤ 1 / 2 - tipLambda.re := by rw [hdiv]; linarith
      linarith [hs.1]
  have hnorm_term (s : ℂ) :
      ‖L⁻¹ * exp (fullTurn * s)‖ = ‖L‖⁻¹ * Real.exp (-2 * Real.pi * s.im) := by
    rw [norm_mul, norm_inv, norm_exp, fullTurn]
    congr 2
    simp [Complex.mul_re]
  let Y0 : ℝ := Real.log (2 * ‖L‖) / (2 * Real.pi) + 1
  have hY0_pos : 0 < Y0 := by
    have hlog : 0 < Real.log (2 * ‖L‖) := Real.log_pos (by linarith [upperFixedPoint_spec.one_lt])
    dsimp only [Y0]; positivity
  have hhi (s : ℂ) (hy : s.im ≤ -Y0) : 2 ≤ ‖L⁻¹ * exp (fullTurn * s)‖ := by
    rw [hnorm_term]
    have h1 : Real.log (2 * ‖L‖) ≤ -2 * Real.pi * s.im := by
      have hmul := (div_le_iff₀ Real.two_pi_pos).mp (by dsimp [Y0] at hy; linarith :
        Real.log (2 * ‖L‖) / (2 * Real.pi) ≤ -s.im)
      linarith
    have hexp := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by positivity : 0 < 2 * ‖L‖)] at hexp
    have hLp : 0 < ‖L‖ := norm_pos_iff.mpr hLne
    rw [← div_eq_inv_mul, le_div_iff₀ hLp]
    linarith
  have hlo (s : ℂ) (hy : Y0 ≤ s.im) : ‖L⁻¹ * exp (fullTurn * s)‖ ≤ 1 / 2 := by
    rw [hnorm_term]
    have h1 : -2 * Real.pi * s.im ≤ -Real.log (2 * ‖L‖) := by
      have hmul := (div_le_iff₀ Real.two_pi_pos).mp (by dsimp [Y0] at hy; linarith :
        Real.log (2 * ‖L‖) / (2 * Real.pi) ≤ s.im)
      linarith
    have hexp := Real.exp_le_exp.mpr h1
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 2 * ‖L‖)] at hexp
    have hLp : 0 < ‖L‖ := norm_pos_iff.mpr hLne
    have hL1 : 1 ≤ ‖L‖ := upperFixedPoint_spec.one_lt.le
    calc
      ‖L‖⁻¹ * Real.exp (-2 * Real.pi * s.im)
          ≤ ‖L‖⁻¹ * (2 * ‖L‖)⁻¹ := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hLp.le)
      _ ≤ 1 * (2 * 1)⁻¹ := mul_le_mul (inv_le_one_of_one_le₀ hL1)
            (inv_anti₀ (by norm_num) (by linarith)) (by positivity) zero_le_one
      _ = 1 / 2 := by norm_num
  have hcomp : IsCompact (Icc g₂ 0.2 ×ℂ Icc (-Y0) Y0) := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : Continuous (fun s : ℂ => ‖(1 : ℂ) + L⁻¹ * exp (fullTurn * s)‖) := by fun_prop
  obtain ⟨m0, hm0_pos, hm0_le⟩ := hcomp.exists_forall_le' hcont.continuousOn
    (fun s hs => norm_pos_iff.mpr (hne s hs.1))
  let c₀ := min m0 (1 / 2)
  have hc₀ : 0 < c₀ := lt_min hm0_pos (by norm_num)
  let c₁ := min (c₀ * Real.exp (-2 * Real.pi * Y0)) ((1 / 2) * ‖L‖⁻¹)
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by have := norm_pos_iff.mpr hLne; positivity)
  refine ⟨c₀, c₁, hc₀, hc₁, fun s hs => ?_⟩
  have hbound0 : c₀ ≤ ‖(1 : ℂ) + L⁻¹ * exp (fullTurn * s)‖ := by
    by_cases hy1 : s.im ≤ -Y0
    · have h2 := hhi s hy1
      have htri := norm_sub_norm_le (L⁻¹ * exp (fullTurn * s)) (-1)
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_one] at htri
      exact (min_le_right _ _).trans (by linarith)
    by_cases hy2 : Y0 ≤ s.im
    · have h2 := hlo s hy2
      have htri := norm_sub_norm_le 1 (-(L⁻¹ * exp (fullTurn * s)))
      rw [sub_neg_eq_add, norm_neg, norm_one] at htri
      exact (min_le_right _ _).trans (by linarith)
    push_neg at hy1 hy2
    exact (min_le_left _ _).trans (hm0_le s ⟨hs, ⟨hy1.le, hy2.le⟩⟩)
  refine ⟨hbound0, fun hy0 => ?_⟩
  by_cases hy1 : s.im ≤ -Y0
  · have h2 := hhi s hy1
    have htri := norm_sub_norm_le (L⁻¹ * exp (fullTurn * s)) (-1)
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_one] at htri
    have hhalf : (1 / 2) * ‖L⁻¹ * exp (fullTurn * s)‖ ≤ ‖(1 : ℂ) + L⁻¹ * exp (fullTurn * s)‖ := by
      linarith
    rw [hnorm_term, ← mul_assoc] at hhalf
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans hhalf
  · push_neg at hy1
    have hexp : Real.exp (-2 * Real.pi * Y0) * Real.exp (-2 * Real.pi * s.im) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
    calc
      c₁ * Real.exp (-2 * Real.pi * s.im)
          ≤ (c₀ * Real.exp (-2 * Real.pi * Y0)) * Real.exp (-2 * Real.pi * s.im) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
      _ = c₀ * (Real.exp (-2 * Real.pi * Y0) * Real.exp (-2 * Real.pi * s.im)) := by ring
      _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left hexp hc₀.le
      _ = c₀ := mul_one _
      _ ≤ ‖(1 : ℂ) + L⁻¹ * exp (fullTurn * s)‖ := hbound0

/-- Helper: `x ^ n * exp (-a * x) ≤ n! / a ^ n` for `a > 0, x ≥ 0`. -/
private theorem pow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ n * Real.exp (-a * x) ≤ ((n.factorial : ℝ) / a ^ n) := by
  have hsum : (a * x) ^ n / (n.factorial : ℝ) ≤ Real.exp (a * x) :=
    Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha.le hx) n
  have h1 : (a * x) ^ n * Real.exp (-a * x) ≤ (n.factorial : ℝ) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp hsum
    linarith
  rw [mul_pow] at h1
  rw [le_div_iff₀' (pow_pos ha n), ← mul_assoc]
  exact h1

/-- Analyticity of the super-exponentially decaying half-line Laplace integral
`s ↦ ∫ x in Ioi 0, exp (s * (x + y * I)) * h x`. -/
private theorem laplace_super_diff {h : ℝ → ℂ} {y A γ c : ℝ}
    (hh : Continuous h) (hA : 0 < A) (hc : 0 < c)
    (hbd : ∀ x : ℝ, 0 ≤ x → ‖h x‖ ≤ A * Real.exp (γ * x) * Real.exp (-c * Real.exp x)) :
    Differentiable ℂ (fun s : ℂ => ∫ x in Ioi (0 : ℝ), exp (s * ((x : ℂ) + (y : ℂ) * I)) * h x) := by
  intro s₀
  let r : ℝ := 1
  let M_y : ℝ := Real.exp ((|s₀.im| + 1) * |y|)
  let B : ℝ := s₀.re + 1 + γ + 1
  let N : ℕ := max 2 ⌈max B 0 + 2⌉₊
  have hN_ge : B + 2 ≤ (N : ℝ) := by
    have h1 : max B 0 + 2 ≤ (⌈max B 0 + 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈max B 0 + 2⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 2 _
    linarith [le_max_left B 0]
  let C_b : ℝ := M_y * (1 + |y|) * A * ((N.factorial : ℝ) / c ^ N)
  let bound (x : ℝ) : ℝ := C_b * Real.exp (-x)
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
    simpa [bound] using (integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0).const_mul C_b
  have hdom (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) (s : ℂ) (hs : s ∈ ball s₀ r) :
      ‖((x : ℂ) + (y : ℂ) * I) * exp (s * ((x : ℂ) + (y : ℂ) * I)) * h x‖ ≤ bound x := by
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    have hdist : ‖s - s₀‖ < 1 := mem_ball_iff_norm.mp hs
    have hsre : s.re ≤ s₀.re + 1 := by
      have := (Complex.abs_re_le_norm (s - s₀)).trans hdist.le
      rw [sub_re, abs_le] at this; linarith
    have hsim : |s.im| ≤ |s₀.im| + 1 := by
      have := (Complex.abs_im_le_norm (s - s₀)).trans hdist.le
      rw [sub_im] at this
      have := abs_sub_abs_le_abs_sub s.im s₀.im
      linarith
    have hxy : ‖(x : ℂ) + (y : ℂ) * I‖ ≤ (1 + |y|) * Real.exp x := by
      have h1 : ‖(x : ℂ) + (y : ℂ) * I‖ ≤ x + |y| := by
        calc
          ‖(x : ℂ) + (y : ℂ) * I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
          _ = x + |y| := by
              rw [Complex.norm_real, Real.norm_of_nonneg hx0, norm_mul, norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
      have hx_le : x + 1 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have he1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
      nlinarith [abs_nonneg y]
    have hexp_n : ‖exp (s * ((x : ℂ) + (y : ℂ) * I))‖ ≤ M_y * Real.exp ((s₀.re + 1) * x) := by
      rw [norm_exp]
      have hre : (s * ((x : ℂ) + (y : ℂ) * I)).re = s.re * x - s.im * y := by
        simp [Complex.mul_re]
      rw [hre, sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (s.re * x))]
      apply mul_le_mul
      · apply Real.exp_le_exp.mpr
        have h1 : -(s.im * y) ≤ |s.im| * |y| := (neg_le_abs _).trans_eq (abs_mul _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right hsim (abs_nonneg y))
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsre hx0)
      · exact (Real.exp_pos _).le
      · exact (Real.exp_pos _).le
    have hpow := pow_mul_exp_neg_le hc N (Real.exp_pos x).le
    rw [← Real.exp_nat_mul] at hpow
    have hcomb : Real.exp (B * x) * Real.exp (-c * Real.exp x) ≤
        ((N.factorial : ℝ) / c ^ N) * Real.exp (-x) := by
      have h1 : Real.exp (B * x) ≤ Real.exp ((N : ℝ) * x) * Real.exp (-x) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
      calc
        Real.exp (B * x) * Real.exp (-c * Real.exp x)
            ≤ (Real.exp ((N : ℝ) * x) * Real.exp (-x)) * Real.exp (-c * Real.exp x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (Real.exp ((N : ℝ) * x) * Real.exp (-c * Real.exp x)) * Real.exp (-x) := by ring
        _ ≤ ((N.factorial : ℝ) / c ^ N) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    rw [norm_mul, norm_mul]
    calc
      ‖(x : ℂ) + (y : ℂ) * I‖ * ‖exp (s * ((x : ℂ) + (y : ℂ) * I))‖ * ‖h x‖
          ≤ ((1 + |y|) * Real.exp x) * (M_y * Real.exp ((s₀.re + 1) * x)) *
              (A * Real.exp (γ * x) * Real.exp (-c * Real.exp x)) :=
        mul_le_mul (mul_le_mul hxy hexp_n (norm_nonneg _) (by positivity))
          (hbd x hx0) (norm_nonneg _) (by positivity)
      _ = M_y * (1 + |y|) * A * (Real.exp (B * x) * Real.exp (-c * Real.exp x)) := by
          have he : Real.exp x * Real.exp ((s₀.re + 1) * x) * Real.exp (γ * x) = Real.exp (B * x) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [B]; ring
          calc
            _ = M_y * (1 + |y|) * A *
                  (Real.exp x * Real.exp ((s₀.re + 1) * x) * Real.exp (γ * x)) *
                  Real.exp (-c * Real.exp x) := by ring
            _ = _ := by rw [he, mul_assoc]
      _ ≤ M_y * (1 + |y|) * A * (((N.factorial : ℝ) / c ^ N) * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = bound x := by dsimp [bound, C_b]; ring
  have hmeas (s : ℂ) : AEStronglyMeasurable
      (fun x : ℝ => exp (s * ((x : ℂ) + (y : ℂ) * I)) * h x) (volume.restrict (Ioi 0)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      (continuous_ofReal.add continuous_const))).mul hh).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable
      (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I) * exp (s₀ * ((x : ℂ) + (y : ℂ) * I)) * h x)
      (volume.restrict (Ioi 0)) :=
    (((continuous_ofReal.add continuous_const).mul (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_ofReal.add continuous_const)))).mul hh).aestronglyMeasurable
  have hint0 : IntegrableOn (fun x : ℝ => exp (s₀ * ((x : ℂ) + (y : ℂ) * I)) * h x) (Ioi 0) := by
    apply hbound_int.mono' (hmeas s₀)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    rw [norm_mul]
    have hexp_n : ‖exp (s₀ * ((x : ℂ) + (y : ℂ) * I))‖ ≤ M_y * Real.exp ((s₀.re + 1) * x) := by
      rw [norm_exp]
      have hre : (s₀ * ((x : ℂ) + (y : ℂ) * I)).re = s₀.re * x - s₀.im * y := by
        simp [Complex.mul_re]
      rw [hre, sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (s₀.re * x))]
      apply mul_le_mul
      · apply Real.exp_le_exp.mpr
        have : -(s₀.im * y) ≤ |s₀.im| * |y| := (neg_le_abs _).trans_eq (abs_mul _ _)
        nlinarith [abs_nonneg y]
      · exact Real.exp_le_exp.mpr (by nlinarith)
      · exact (Real.exp_pos _).le
      · exact (Real.exp_pos _).le
    have hpow := pow_mul_exp_neg_le hc N (Real.exp_pos x).le
    rw [← Real.exp_nat_mul] at hpow
    have hcomb : Real.exp ((s₀.re + 1 + γ) * x) * Real.exp (-c * Real.exp x) ≤
        ((N.factorial : ℝ) / c ^ N) * Real.exp (-x) := by
      have h2 : Real.exp ((s₀.re + 1 + γ) * x) ≤ Real.exp ((N : ℝ) * x) * Real.exp (-x) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; dsimp [B] at hN_ge; nlinarith
      calc
        Real.exp ((s₀.re + 1 + γ) * x) * Real.exp (-c * Real.exp x)
            ≤ (Real.exp ((N : ℝ) * x) * Real.exp (-x)) * Real.exp (-c * Real.exp x) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = (Real.exp ((N : ℝ) * x) * Real.exp (-c * Real.exp x)) * Real.exp (-x) := by ring
        _ ≤ ((N.factorial : ℝ) / c ^ N) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    have h1y : (1 : ℝ) ≤ 1 + |y| := le_add_of_nonneg_right (abs_nonneg y)
    calc
      ‖exp (s₀ * ((x : ℂ) + (y : ℂ) * I))‖ * ‖h x‖
          ≤ (M_y * Real.exp ((s₀.re + 1) * x)) * (A * Real.exp (γ * x) * Real.exp (-c * Real.exp x)) :=
        mul_le_mul hexp_n (hbd x hx0) (norm_nonneg _) (by positivity)
      _ = M_y * A * (Real.exp ((s₀.re + 1 + γ) * x) * Real.exp (-c * Real.exp x)) := by
          have he : Real.exp ((s₀.re + 1) * x) * Real.exp (γ * x) = Real.exp ((s₀.re + 1 + γ) * x) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            _ = M_y * A * (Real.exp ((s₀.re + 1) * x) * Real.exp (γ * x)) *
                  Real.exp (-c * Real.exp x) := by ring
            _ = _ := by rw [he, mul_assoc]
      _ ≤ M_y * (1 + |y|) * A * (((N.factorial : ℝ) / c ^ N) * Real.exp (-x)) := by
          have hma : M_y * A ≤ M_y * (1 + |y|) * A := by
            have h0 : 0 ≤ M_y * A := by positivity
            nlinarith
          exact mul_le_mul hma hcomb (by positivity) (by positivity)
      _ = bound x := by dsimp [bound, C_b]; ring
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun s x => exp (s * ((x : ℂ) + (y : ℂ) * I)) * h x)
    (F' := fun s x => ((x : ℂ) + (y : ℂ) * I) * exp (s * ((x : ℂ) + (y : ℂ) * I)) * h x)
    (x₀ := s₀) (bound := bound) zero_lt_one (Eventually.of_forall hmeas) hint0 hmeas'
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx s hs => hdom x hx s hs)
    hbound_int
    (Eventually.of_forall fun x s _ => by
      have h1 : HasDerivAt (fun z : ℂ => z * ((x : ℂ) + (y : ℂ) * I)) ((x : ℂ) + (y : ℂ) * I) s := by
        simpa using (hasDerivAt_id s).mul_const ((x : ℂ) + (y : ℂ) * I)
      simpa [mul_comm, mul_assoc, mul_left_comm] using (h1.cexp).mul_const (h x))
  exact hd.2.differentiableAt

/-- Analyticity of the left half-line Laplace integral
`s ↦ ∫ x in Iic 0, exp (s * (x + y * I)) * h x` on `{s | -d < s.re}`. -/
private theorem laplace_neg_diff {h : ℝ → ℂ} {y A d : ℝ}
    (hh : Continuous h) (hA : 0 < A)
    (hbd : ∀ x : ℝ, x ≤ 0 → ‖h x‖ ≤ A * Real.exp (d * x)) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ x in Iic (0 : ℝ), exp (s * ((x : ℂ) + (y : ℂ) * I)) * h x)
      {s : ℂ | -d < s.re} := by
  intro s₀ hs₀
  change -d < s₀.re at hs₀
  let ε : ℝ := (s₀.re + d) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  let M_y : ℝ := Real.exp ((|s₀.im| + ε) * |y|)
  let C_b : ℝ := M_y * (1 + |y| + 1 / ε) * A
  let bound (x : ℝ) : ℝ := C_b * Real.exp (ε * x)
  have hbound_int : IntegrableOn bound (Iic (0 : ℝ)) :=
    (integrableOn_exp_mul_Iic hε 0).const_mul C_b
  have hdom (x : ℝ) (hx : x ∈ Iic (0 : ℝ)) (s : ℂ) (hs : s ∈ ball s₀ ε) :
      ‖((x : ℂ) + (y : ℂ) * I) * exp (s * ((x : ℂ) + (y : ℂ) * I)) * h x‖ ≤ bound x := by
    have hx0 : x ≤ 0 := mem_Iic.mp hx
    have hdist : ‖s - s₀‖ < ε := mem_ball_iff_norm.mp hs
    have hsre : s₀.re - ε ≤ s.re := by
      have := (Complex.abs_re_le_norm (s - s₀)).trans hdist.le
      rw [sub_re, abs_le] at this; linarith
    have hsim : |s.im| ≤ |s₀.im| + ε := by
      have := (Complex.abs_im_le_norm (s - s₀)).trans hdist.le
      rw [sub_im] at this
      have := abs_sub_abs_le_abs_sub s.im s₀.im
      linarith
    have hxy : ‖(x : ℂ) + (y : ℂ) * I‖ * Real.exp (ε * x) ≤ 1 + |y| + 1 / ε := by
      have h1 : ‖(x : ℂ) + (y : ℂ) * I‖ ≤ (-x) + |y| := by
        calc
          ‖(x : ℂ) + (y : ℂ) * I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
          _ = -x + |y| := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hx0, norm_mul, norm_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h2 : (-x) * Real.exp (ε * x) ≤ 1 / ε := by
        have hp := pow_mul_exp_neg_le hε 1 (neg_nonneg.mpr hx0)
        simpa [mul_neg, neg_mul] using hp
      have he1 : Real.exp (ε * x) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.le hx0)
      calc
        ‖(x : ℂ) + (y : ℂ) * I‖ * Real.exp (ε * x)
            ≤ (-x + |y|) * Real.exp (ε * x) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (-x) * Real.exp (ε * x) + |y| * Real.exp (ε * x) := add_mul _ _ _
        _ ≤ 1 / ε + |y| * 1 := add_le_add h2 (mul_le_mul_of_nonneg_left he1 (abs_nonneg y))
        _ ≤ 1 + |y| + 1 / ε := by linarith
    have hexp_n : ‖exp (s * ((x : ℂ) + (y : ℂ) * I))‖ ≤ M_y * Real.exp ((s₀.re - ε) * x) := by
      rw [norm_exp]
      have hre : (s * ((x : ℂ) + (y : ℂ) * I)).re = s.re * x - s.im * y := by
        simp [Complex.mul_re]
      rw [hre, sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (s.re * x))]
      apply mul_le_mul
      · apply Real.exp_le_exp.mpr
        have h1 : -(s.im * y) ≤ |s.im| * |y| := (neg_le_abs _).trans_eq (abs_mul _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right hsim (abs_nonneg y))
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hsre hx0)
      · exact (Real.exp_pos _).le
      · exact (Real.exp_pos _).le
    rw [norm_mul, norm_mul]
    have hsplit : Real.exp ((s₀.re - ε) * x) * Real.exp (d * x) = Real.exp (ε * x) * Real.exp (ε * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [ε]; ring
    calc
      ‖(x : ℂ) + (y : ℂ) * I‖ * ‖exp (s * ((x : ℂ) + (y : ℂ) * I))‖ * ‖h x‖
          ≤ ‖(x : ℂ) + (y : ℂ) * I‖ * (M_y * Real.exp ((s₀.re - ε) * x)) * (A * Real.exp (d * x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_n (norm_nonneg _)) (hbd x hx0) (norm_nonneg _)
          (by positivity)
      _ = M_y * A * (‖(x : ℂ) + (y : ℂ) * I‖ * Real.exp (ε * x)) * Real.exp (ε * x) := by
          calc
            _ = M_y * A * ‖(x : ℂ) + (y : ℂ) * I‖ * (Real.exp ((s₀.re - ε) * x) * Real.exp (d * x)) := by ring
            _ = M_y * A * ‖(x : ℂ) + (y : ℂ) * I‖ * (Real.exp (ε * x) * Real.exp (ε * x)) := by rw [hsplit]
            _ = _ := by ring
      _ ≤ M_y * A * (1 + |y| + 1 / ε) * Real.exp (ε * x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (by positivity)) (Real.exp_pos _).le
      _ = bound x := by dsimp [bound, C_b]; ring
  have hmeas (s : ℂ) : AEStronglyMeasurable
      (fun x : ℝ => exp (s * ((x : ℂ) + (y : ℂ) * I)) * h x) (volume.restrict (Iic 0)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      (continuous_ofReal.add continuous_const))).mul hh).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable
      (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I) * exp (s₀ * ((x : ℂ) + (y : ℂ) * I)) * h x)
      (volume.restrict (Iic 0)) :=
    (((continuous_ofReal.add continuous_const).mul (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_ofReal.add continuous_const)))).mul hh).aestronglyMeasurable
  have hint0 : IntegrableOn (fun x : ℝ => exp (s₀ * ((x : ℂ) + (y : ℂ) * I)) * h x) (Iic 0) := by
    apply hbound_int.mono' (hmeas s₀)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hx0 : x ≤ 0 := mem_Iic.mp hx
    rw [norm_mul, norm_exp]
    have hre : (s₀ * ((x : ℂ) + (y : ℂ) * I)).re = s₀.re * x - s₀.im * y := by simp [Complex.mul_re]
    rw [hre, sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (s₀.re * x))]
    have hyb : Real.exp (-(s₀.im * y)) ≤ M_y := by
      apply Real.exp_le_exp.mpr
      have : -(s₀.im * y) ≤ |s₀.im| * |y| := (neg_le_abs _).trans_eq (abs_mul _ _)
      nlinarith [abs_nonneg y]
    have hcomb : Real.exp (s₀.re * x) * Real.exp (d * x) ≤ Real.exp (ε * x) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; dsimp [ε]; nlinarith
    have h1y : (1 : ℝ) ≤ 1 + |y| + 1 / ε := by linarith [abs_nonneg y, one_div_pos.mpr hε]
    calc
      Real.exp (-(s₀.im * y)) * Real.exp (s₀.re * x) * ‖h x‖
          ≤ M_y * Real.exp (s₀.re * x) * (A * Real.exp (d * x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hyb (Real.exp_pos _).le) (hbd x hx0)
          (norm_nonneg _) (by positivity)
      _ = M_y * A * (Real.exp (s₀.re * x) * Real.exp (d * x)) := by ring
      _ ≤ M_y * (1 + |y| + 1 / ε) * A * Real.exp (ε * x) := by
          have hma : M_y * A ≤ M_y * (1 + |y| + 1 / ε) * A := by
            have : 0 ≤ M_y * A := by positivity
            nlinarith
          exact mul_le_mul hma hcomb (by positivity) (by positivity)
      _ = bound x := by dsimp [bound, C_b]
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Iic 0))
    (F := fun s x => exp (s * ((x : ℂ) + (y : ℂ) * I)) * h x)
    (F' := fun s x => ((x : ℂ) + (y : ℂ) * I) * exp (s * ((x : ℂ) + (y : ℂ) * I)) * h x)
    (x₀ := s₀) (bound := bound) hε (Eventually.of_forall hmeas) hint0 hmeas'
    ((ae_restrict_mem measurableSet_Iic).mono fun x hx s hs => hdom x hx s hs)
    hbound_int
    (Eventually.of_forall fun x s _ => by
      have h1 : HasDerivAt (fun z : ℂ => z * ((x : ℂ) + (y : ℂ) * I)) ((x : ℂ) + (y : ℂ) * I) s := by
        simpa using (hasDerivAt_id s).mul_const ((x : ℂ) + (y : ℂ) * I)
      simpa [mul_comm, mul_assoc, mul_left_comm] using (h1.cexp).mul_const (h x))
  exact hdiff.2.differentiableAt.differentiableWithinAt

/-- Analyticity of a two-sided Laplace integral `s ↦ ∫ x : ℝ, exp (s * x) * h x`
on `{s | -d₁ < s.re ∧ s.re < d₂}`. -/
private theorem laplace_twoSided_diff {h : ℝ → ℂ} {A d₁ d₂ : ℝ}
    (hh : Continuous h) (hA : 0 < A) (_hd₁ : 0 < d₁) (_hd₂ : 0 < d₂)
    (hl : ∀ x : ℝ, x ≤ 0 → ‖h x‖ ≤ A * Real.exp (d₁ * x))
    (hr : ∀ x : ℝ, 0 ≤ x → ‖h x‖ ≤ A * Real.exp (-d₂ * x)) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ x : ℝ, exp (s * (x : ℂ)) * h x)
      {s : ℂ | -d₁ < s.re ∧ s.re < d₂} := by
  have hsplit (s : ℂ) (hs : -d₁ < s.re ∧ s.re < d₂) :
      (∫ x : ℝ, exp (s * (x : ℂ)) * h x) =
        (∫ x in Iic (0 : ℝ), exp (s * ((x : ℂ) + (0 : ℝ) * I)) * h x) +
        (∫ x in Iic (0 : ℝ), exp ((-s) * ((x : ℂ) + (0 : ℝ) * I)) * h (-x)) := by
    have hcont : Continuous (fun x : ℝ => exp (s * (x : ℂ)) * h x) :=
      (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul hh
    have hiL : IntegrableOn (fun x : ℝ => exp (s * (x : ℂ)) * h x) (Iic 0) := by
      apply ((integrableOn_exp_mul_Iic (by linarith [hs.1] : 0 < s.re + d₁) 0).const_mul A).mono'
        hcont.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
      calc
        Real.exp (s.re * x) * ‖h x‖ ≤ Real.exp (s.re * x) * (A * Real.exp (d₁ * x)) :=
          mul_le_mul_of_nonneg_left (hl x (mem_Iic.mp hx)) (Real.exp_pos _).le
        _ = A * Real.exp ((s.re + d₁) * x) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hiR : IntegrableOn (fun x : ℝ => exp (s * (x : ℂ)) * h x) (Ioi 0) := by
      apply ((integrableOn_exp_mul_Ioi (by linarith [hs.2] : s.re - d₂ < 0) 0).const_mul A).mono'
        hcont.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
      calc
        Real.exp (s.re * x) * ‖h x‖ ≤ Real.exp (s.re * x) * (A * Real.exp (-d₂ * x)) :=
          mul_le_mul_of_nonneg_left (hr x (mem_Ioi.mp hx).le) (Real.exp_pos _).le
        _ = A * Real.exp ((s.re - d₂) * x) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hunion : (∫ x : ℝ, exp (s * (x : ℂ)) * h x) =
        (∫ x in Iic (0 : ℝ), exp (s * (x : ℂ)) * h x) +
        (∫ x in Ioi (0 : ℝ), exp (s * (x : ℂ)) * h x) := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hiL hiR]
    rw [hunion]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Iic fun x _ => ?_; simp
    · have hsub : (∫ x in Ioi (0 : ℝ), exp (s * (x : ℂ)) * h x) =
          ∫ x in Iio (0 : ℝ), exp ((-s) * ((x : ℂ) + (0 : ℝ) * I)) * h (-x) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio]
        have hcomp := Measure.integral_comp_mul_left
          (g := fun x : ℝ => (Ioi (0 : ℝ)).indicator (fun t : ℝ => exp (s * (t : ℂ)) * h t) x) (-1 : ℝ)
        simp only [abs_inv, abs_neg, abs_one, inv_one, one_smul, neg_one_mul] at hcomp
        rw [← hcomp]
        congr 1; ext x
        by_cases hx : x < 0
        · rw [indicator_of_mem (mem_Ioi.mpr (neg_pos.mpr hx)), indicator_of_mem (mem_Iio.mpr hx)]
          simp [mul_neg, neg_mul]
        · rw [indicator_of_notMem (by simp [hx]), indicator_of_notMem (by simp [hx])]
      rw [hsub, ← setIntegral_congr_set Iio_ae_eq_Iic]
  have h1 := laplace_neg_diff (y := 0) hh hA hl
  have h2 := laplace_neg_diff (h := fun x => h (-x)) (y := 0) (hh.comp continuous_neg) hA
    (fun x hx => by simpa [mul_neg] using hr (-x) (neg_nonneg.mpr hx))
  have hsum : DifferentiableOn ℂ (fun s : ℂ =>
      (∫ x in Iic (0 : ℝ), exp (s * ((x : ℂ) + (0 : ℝ) * I)) * h x) +
      (∫ x in Iic (0 : ℝ), exp ((-s) * ((x : ℂ) + (0 : ℝ) * I)) * h (-x)))
      {s : ℂ | -d₁ < s.re ∧ s.re < d₂} := by
    intro s hs
    have hdL : DifferentiableWithinAt ℂ
        (fun z : ℂ => ∫ x in Iic (0 : ℝ), exp (z * ((x : ℂ) + (0 : ℝ) * I)) * h x)
        {z : ℂ | -d₁ < z.re ∧ z.re < d₂} s :=
      (h1 s hs.1).mono fun _ hz => hz.1
    have hneg : DifferentiableWithinAt ℂ (fun z : ℂ => -z) {z : ℂ | -d₁ < z.re ∧ z.re < d₂} s :=
      differentiableWithinAt_id.neg
    have hdR : DifferentiableWithinAt ℂ
        (fun z : ℂ => ∫ x in Iic (0 : ℝ), exp ((-z) * ((x : ℂ) + (0 : ℝ) * I)) * h (-x))
        {z : ℂ | -d₁ < z.re ∧ z.re < d₂} s := by
      have hm : MapsTo (fun z : ℂ => -z) {z : ℂ | -d₁ < z.re ∧ z.re < d₂} {z : ℂ | -d₂ < z.re} := by
        intro z hz; change -d₂ < (-z).re; rw [neg_re]; linarith [hz.2]
      exact (h2 (-s) (hm hs)).comp s hneg hm
    exact hdL.add hdR
  exact hsum.congr hsplit

/-- Integration by parts for `exp (s * x) * u x` over `ℝ`. -/
private theorem ibp_exp_mul {u u' : ℝ → ℂ} {s : ℂ}
    (hderiv : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hu_cont : Continuous u')
    (hlim_pos : Tendsto (fun x : ℝ => exp (s * (x : ℂ)) * u x) atTop (𝓝 0))
    (hlim_neg : Tendsto (fun x : ℝ => exp (s * (x : ℂ)) * u x) atBot (𝓝 0))
    (hiu : Integrable (fun x : ℝ => exp (s * (x : ℂ)) * u x))
    (hiu' : Integrable (fun x : ℝ => exp (s * (x : ℂ)) * u' x)) :
    (∫ x : ℝ, exp (s * (x : ℂ)) * u' x) = -s * ∫ x : ℝ, exp (s * (x : ℂ)) * u x := by
  have hprod (x : ℝ) : HasDerivAt (fun t : ℝ => exp (s * (t : ℂ)) * u t)
      (s * (exp (s * (x : ℂ)) * u x) + exp (s * (x : ℂ)) * u' x) x := by
    have he : HasDerivAt (fun t : ℝ => exp (s * (t : ℂ))) (s * exp (s * (x : ℂ))) x := by
      have h1 : HasDerivAt (fun t : ℝ => s * (t : ℂ)) s x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul s
      simpa [mul_comm] using h1.cexp
    have hm := he.mul (hderiv x)
    convert hm using 1; ring
  have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hftc (T : ℝ) :
      (∫ x in (-T)..T, (s * (exp (s * (x : ℂ)) * u x) + exp (s * (x : ℂ)) * u' x)) =
        exp (s * (T : ℂ)) * u T - exp (s * ((-T : ℝ) : ℂ)) * u (-T) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprod x)
    have hc : Continuous (fun x : ℝ => s * (exp (s * (x : ℂ)) * u x) + exp (s * (x : ℂ)) * u' x) :=
      (continuous_const.mul ((Complex.continuous_exp.comp
        (continuous_const.mul continuous_ofReal)).mul hcont_u)).add
        ((Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul hu_cont)
    exact hc.intervalIntegrable (-T) T
  have hint_sum : Integrable (fun x : ℝ => s * (exp (s * (x : ℂ)) * u x) + exp (s * (x : ℂ)) * u' x) :=
    (hiu.const_mul s).add hiu'
  have ht1 := intervalIntegral_tendsto_integral hint_sum tendsto_neg_atTop_atBot tendsto_id
  have ht2 := hlim_pos.sub (hlim_neg.comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at ht2
  have hzero : ∫ x : ℝ, (s * (exp (s * (x : ℂ)) * u x) + exp (s * (x : ℂ)) * u' x) = 0 :=
    tendsto_nhds_unique ht1 (ht2.congr' (Eventually.of_forall fun T => (hftc T).symm))
  rw [integral_add (hiu.const_mul s) hiu', integral_const_mul] at hzero
  linear_combination hzero

set_option maxHeartbeats 400000 in
/-- Entire function `f` evaluated at `exp (tipLambda * v)`: left-asymptotic bounds
for `Q v - f 0` (`O(e^{α x})`) and `Q v - L⁻¹ Q (v - 2πi) - (1 - L⁻¹) f 0` (`O(e^{2α x})`). -/
private theorem entire_tip_left_asymptotics {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    let Q (v : ℂ) := f (exp (tipLambda * v))
    let a₀ := f 0
    let b₀ := (1 - upperFixedPoint⁻¹) * a₀
    ∃ M : ℝ, 0 < M ∧ ∀ v : ℂ, v.re ≤ 0 → v.im ∈ Icc (-2 * Real.pi) (2 * Real.pi) →
      ‖Q v - a₀‖ ≤ M * Real.exp (tipLambda.re * v.re) ∧
      ‖Q v - upperFixedPoint⁻¹ * Q (v - fullTurn) - b₀‖ ≤
        M * Real.exp (2 * tipLambda.re * v.re) ∧
      ‖deriv Q v‖ ≤ M * Real.exp (tipLambda.re * v.re) ∧
      ‖deriv (deriv Q) v‖ ≤ M * Real.exp (tipLambda.re * v.re) := by
  intro Q a₀ b₀
  have hL_ge1 : 1 ≤ ‖upperFixedPoint‖ := upperFixedPoint_spec.one_lt.le
  let R₀ : ℝ := ‖upperFixedPoint‖ * Real.exp (|tipLambda.im| * (2 * Real.pi)) + 1
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  -- Bound `f`, `deriv f`, `deriv (deriv f)` on `closedBall 0 R₀` via `dslope`
  let g1 : ℂ → ℂ := dslope f 0
  have hg1_diff : Differentiable ℂ g1 :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := univ) (c := 0) univ_mem).mpr
      hf.differentiableOn)
  have hg1_cont : Continuous g1 := hg1_diff.continuous
  let g2 : ℂ → ℂ := dslope g1 0
  have hg2_diff : Differentiable ℂ g2 :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := univ) (c := 0) univ_mem).mpr
      hg1_diff.differentiableOn)
  have hg2_cont : Continuous g2 := hg2_diff.continuous
  have hdf_diff : Differentiable ℂ (deriv f) := fun z => (hf.analyticAt z).deriv.differentiableAt
  have hdf_cont : Continuous (deriv f) := hdf_diff.continuous
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (show Differentiable ℂ (deriv (deriv f)) from fun z => (hdf_diff.analyticAt z).deriv.differentiableAt).continuous
  obtain ⟨B1, hB1⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hg1_cont.continuousOn
  obtain ⟨B2, hB2⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hg2_cont.continuousOn
  obtain ⟨Bd1, hBd1⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hdf_cont.continuousOn
  obtain ⟨Bd2, hBd2⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hddf_cont.continuousOn
  let Bmax : ℝ := max (max (max B1 B2) (max Bd1 Bd2)) 1
  have hBmax : 0 < Bmax := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let E_im : ℝ := Real.exp (|tipLambda.im| * (2 * Real.pi))
  have hE_im : 1 ≤ E_im := Real.one_le_exp (by positivity)
  let M : ℝ := (1 + ‖upperFixedPoint‖ + ‖tipLambda‖ + ‖tipLambda‖ ^ 2) * Bmax * E_im ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, fun v hvre hvim => ?_⟩
  let ζ : ℂ := exp (tipLambda * v)
  have hζ_norm : ‖ζ‖ ≤ E_im * Real.exp (tipLambda.re * v.re) := by
    dsimp only [ζ, E_im]
    rw [norm_exp, mul_re, sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (tipLambda.re * v.re))]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    have h1 : -(tipLambda.im * v.im) ≤ |tipLambda.im| * |v.im| := (neg_le_abs _).trans_eq (abs_mul _ _)
    have h2 : |v.im| ≤ 2 * Real.pi := abs_le.mpr ⟨by linarith [hvim.1], hvim.2⟩
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have hα_pos : 0 < tipLambda.re := tipLambda_re_pos
  have hexp_le1 : Real.exp (tipLambda.re * v.re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα_pos.le hvre)
  have hζ_mem : ζ ∈ closedBall (0 : ℂ) R₀ := by
    rw [mem_closedBall_zero_iff]
    calc
      ‖ζ‖ ≤ E_im * Real.exp (tipLambda.re * v.re) := hζ_norm
      _ ≤ E_im * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ ≤ ‖upperFixedPoint‖ * E_im + 1 := by nlinarith
  have hLζ_mem : upperFixedPoint * ζ ∈ closedBall (0 : ℂ) R₀ := by
    rw [mem_closedBall_zero_iff, norm_mul]
    calc
      ‖upperFixedPoint‖ * ‖ζ‖ ≤ ‖upperFixedPoint‖ * (E_im * 1) :=
        mul_le_mul_of_nonneg_left (hζ_norm.trans (mul_le_mul_of_nonneg_left hexp_le1 (by positivity)))
          (norm_nonneg _)
      _ ≤ R₀ := by dsimp [R₀, E_im]; linarith
  have hsub1 (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R₀) : ‖f z - a₀‖ ≤ Bmax * ‖z‖ := by
    have heq : f z - a₀ = z * g1 z := by
      have := sub_smul_dslope f 0 z
      simpa [g1, a₀, smul_eq_mul] using this.symm
    rw [heq, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hB1 z hz).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)))
      (norm_nonneg z)
  have hsub2 (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R₀) :
      ‖f z - a₀ - deriv f 0 * z‖ ≤ Bmax * ‖z‖ ^ 2 := by
    have hg1_0 : g1 0 = deriv f 0 := dslope_same f 0
    have he1 : f z - a₀ = z * g1 z := by
      have := sub_smul_dslope f 0 z
      simpa [g1, a₀, smul_eq_mul] using this.symm
    have he2 : g1 z - deriv f 0 = z * g2 z := by
      rw [← hg1_0]
      have := sub_smul_dslope g1 0 z
      simpa [g2, smul_eq_mul] using this.symm
    have heq : f z - a₀ - deriv f 0 * z = z ^ 2 * g2 z := by
      calc
        f z - a₀ - deriv f 0 * z = z * g1 z - deriv f 0 * z := by rw [he1]
        _ = z * (g1 z - deriv f 0) := by ring
        _ = z * (z * g2 z) := by rw [he2]
        _ = z ^ 2 * g2 z := by ring
    rw [heq, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hB2 z hz).trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)))
      (sq_nonneg _)
  have h1 : ‖Q v - a₀‖ ≤ M * Real.exp (tipLambda.re * v.re) := by
    calc
      ‖Q v - a₀‖ = ‖f ζ - a₀‖ := rfl
      _ ≤ Bmax * ‖ζ‖ := hsub1 ζ hζ_mem
      _ ≤ Bmax * (E_im * Real.exp (tipLambda.re * v.re)) :=
        mul_le_mul_of_nonneg_left hζ_norm hBmax.le
      _ ≤ M * Real.exp (tipLambda.re * v.re) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have hfac : 1 ≤ 1 + ‖upperFixedPoint‖ + ‖tipLambda‖ + ‖tipLambda‖ ^ 2 := by
          linarith [norm_nonneg upperFixedPoint, norm_nonneg tipLambda, sq_nonneg ‖tipLambda‖]
        have hEsq : E_im ≤ E_im ^ 2 := by nlinarith [hE_im]
        have hBE : Bmax * E_im ≤ Bmax * E_im ^ 2 := mul_le_mul_of_nonneg_left hEsq hBmax.le
        have hBE_nn : 0 ≤ Bmax * E_im ^ 2 := by positivity
        calc
          Bmax * E_im ≤ Bmax * E_im ^ 2 := hBE
          _ ≤ M := by dsimp only [M]; nlinarith [hfac, hBE_nn]
  have h2 : ‖Q v - upperFixedPoint⁻¹ * Q (v - fullTurn) - b₀‖ ≤
      M * Real.exp (2 * tipLambda.re * v.re) := by
    have hshift : exp (tipLambda * (v - fullTurn)) = upperFixedPoint * ζ := by
      dsimp only [ζ]
      rw [mul_sub, tipLambda_turn, exp_sub, exp_sub, exp_fullTurn, div_div_eq_mul_div,
        upperFixedPoint_spec.fixed, mul_comm (exp (tipLambda * v)), mul_div_assoc, div_one]
    have hcancel : Q v - upperFixedPoint⁻¹ * Q (v - fullTurn) - b₀ =
        (f ζ - a₀ - deriv f 0 * ζ) -
          upperFixedPoint⁻¹ * (f (upperFixedPoint * ζ) - a₀ - deriv f 0 * (upperFixedPoint * ζ)) := by
      change f ζ - upperFixedPoint⁻¹ * f (exp (tipLambda * (v - fullTurn))) -
        (1 - upperFixedPoint⁻¹) * a₀ = _
      rw [hshift]
      have hLne : upperFixedPoint ≠ 0 := upperFixedPoint_spec.ne_zero'
      field_simp [hLne]
      ring
    rw [hcancel]
    have ht1 := hsub2 ζ hζ_mem
    have ht2 := hsub2 (upperFixedPoint * ζ) hLζ_mem
    rw [norm_mul, mul_pow] at ht2
    have htri : ‖(f ζ - a₀ - deriv f 0 * ζ) -
          upperFixedPoint⁻¹ * (f (upperFixedPoint * ζ) - a₀ - deriv f 0 * (upperFixedPoint * ζ))‖ ≤
        Bmax * ‖ζ‖ ^ 2 + ‖upperFixedPoint‖⁻¹ * (Bmax * (‖upperFixedPoint‖ ^ 2 * ‖ζ‖ ^ 2)) := by
      calc
        _ ≤ ‖f ζ - a₀ - deriv f 0 * ζ‖ +
              ‖upperFixedPoint⁻¹ * (f (upperFixedPoint * ζ) - a₀ - deriv f 0 * (upperFixedPoint * ζ))‖ :=
          norm_sub_le _ _
        _ = ‖f ζ - a₀ - deriv f 0 * ζ‖ +
              ‖upperFixedPoint‖⁻¹ * ‖f (upperFixedPoint * ζ) - a₀ - deriv f 0 * (upperFixedPoint * ζ)‖ := by
          rw [norm_mul, norm_inv]
        _ ≤ _ := add_le_add ht1 (mul_le_mul_of_nonneg_left ht2 (by positivity))
    have hsimp : Bmax * ‖ζ‖ ^ 2 + ‖upperFixedPoint‖⁻¹ * (Bmax * (‖upperFixedPoint‖ ^ 2 * ‖ζ‖ ^ 2)) =
        (1 + ‖upperFixedPoint‖) * Bmax * ‖ζ‖ ^ 2 := by
      have hLn : ‖upperFixedPoint‖ ≠ 0 := norm_ne_zero_iff.mpr upperFixedPoint_spec.ne_zero'
      field_simp [hLn]
    rw [hsimp] at htri
    have hζsq : ‖ζ‖ ^ 2 ≤ E_im ^ 2 * Real.exp (2 * tipLambda.re * v.re) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hζ_norm 2
      rw [mul_pow, ← Real.exp_nat_mul (tipLambda.re * v.re) 2] at h
      have harg : ((2 : ℕ) : ℝ) * (tipLambda.re * v.re) = 2 * tipLambda.re * v.re := by push_cast; ring
      rwa [harg] at h
    calc
      _ ≤ (1 + ‖upperFixedPoint‖) * Bmax * (E_im ^ 2 * Real.exp (2 * tipLambda.re * v.re)) :=
        htri.trans (mul_le_mul_of_nonneg_left hζsq (by positivity))
      _ ≤ M * Real.exp (2 * tipLambda.re * v.re) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        dsimp only [M]
        have : 0 ≤ ‖tipLambda‖ + ‖tipLambda‖ ^ 2 := by positivity
        nlinarith [sq_nonneg E_im]
  have hQd : ∀ w : ℂ, HasDerivAt Q (tipLambda * exp (tipLambda * w) * deriv f (exp (tipLambda * w))) w := by
    intro w
    have h1 : HasDerivAt (fun z : ℂ => exp (tipLambda * z)) (tipLambda * exp (tipLambda * w)) w := by
      have := (hasDerivAt_id w).const_mul tipLambda
      simpa [mul_comm] using this.cexp
    simpa [Q, mul_comm, mul_assoc, mul_left_comm] using (hf _).hasDerivAt.comp w h1
  have h3 : ‖deriv Q v‖ ≤ M * Real.exp (tipLambda.re * v.re) := by
    rw [(hQd v).deriv, norm_mul, norm_mul]
    have hdf_v : ‖deriv f ζ‖ ≤ Bmax :=
      (hBd1 ζ hζ_mem).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    calc
      ‖tipLambda‖ * ‖ζ‖ * ‖deriv f ζ‖ ≤ ‖tipLambda‖ * (E_im * Real.exp (tipLambda.re * v.re)) * Bmax :=
        mul_le_mul (mul_le_mul_of_nonneg_left hζ_norm (norm_nonneg _)) hdf_v (norm_nonneg _) (by positivity)
      _ ≤ M * Real.exp (tipLambda.re * v.re) := by
        rw [show ‖tipLambda‖ * (E_im * Real.exp (tipLambda.re * v.re)) * Bmax =
          (‖tipLambda‖ * E_im * Bmax) * Real.exp (tipLambda.re * v.re) by ring]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have hEsq : E_im ≤ E_im ^ 2 := by nlinarith [hE_im]
        have h1' : ‖tipLambda‖ * E_im * Bmax ≤ ‖tipLambda‖ * Bmax * E_im ^ 2 := by
          rw [mul_right_comm ‖tipLambda‖ E_im Bmax]
          exact mul_le_mul_of_nonneg_left hEsq (by positivity)
        have hBE_nn : 0 ≤ Bmax * E_im ^ 2 := by positivity
        have h2' : ‖tipLambda‖ ≤ 1 + ‖upperFixedPoint‖ + ‖tipLambda‖ + ‖tipLambda‖ ^ 2 := by
          linarith [norm_nonneg upperFixedPoint, sq_nonneg ‖tipLambda‖]
        exact h1'.trans (by dsimp only [M]; nlinarith [h2', hBE_nn])
  have h4 : ‖deriv (deriv Q) v‖ ≤ M * Real.exp (tipLambda.re * v.re) := by
    have hQeq : deriv Q = fun w : ℂ => tipLambda * exp (tipLambda * w) * deriv f (exp (tipLambda * w)) :=
      funext fun w => (hQd w).deriv
    have hQd2 : HasDerivAt (deriv Q)
        (tipLambda ^ 2 * ζ * deriv f ζ + tipLambda ^ 2 * ζ ^ 2 * deriv (deriv f) ζ) v := by
      rw [hQeq]
      have ha : HasDerivAt (fun w : ℂ => tipLambda * exp (tipLambda * w)) (tipLambda ^ 2 * ζ) v := by
        have h1 : HasDerivAt (fun w : ℂ => exp (tipLambda * w)) (tipLambda * ζ) v := by
          simpa [ζ, mul_comm] using ((hasDerivAt_id v).const_mul tipLambda).cexp
        convert h1.const_mul tipLambda using 1; ring
      have hb : HasDerivAt (fun w : ℂ => deriv f (exp (tipLambda * w)))
          (tipLambda * ζ * deriv (deriv f) ζ) v := by
        have h1 : HasDerivAt (fun w : ℂ => exp (tipLambda * w)) (tipLambda * ζ) v := by
          simpa [ζ, mul_comm] using ((hasDerivAt_id v).const_mul tipLambda).cexp
        simpa [mul_comm, mul_assoc, mul_left_comm] using (hdf_diff ζ).hasDerivAt.comp v h1
      convert ha.mul hb using 1; ring
    rw [hQd2.deriv]
    have hdf_v : ‖deriv f ζ‖ ≤ Bmax :=
      (hBd1 ζ hζ_mem).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    have hddf_v : ‖deriv (deriv f) ζ‖ ≤ Bmax :=
      (hBd2 ζ hζ_mem).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    have hζ_le_E : ‖ζ‖ ≤ E_im := hζ_norm.trans (mul_le_of_le_one_right (by positivity) hexp_le1)
    calc
      ‖tipLambda ^ 2 * ζ * deriv f ζ + tipLambda ^ 2 * ζ ^ 2 * deriv (deriv f) ζ‖
          ≤ ‖tipLambda ^ 2 * ζ * deriv f ζ‖ + ‖tipLambda ^ 2 * ζ ^ 2 * deriv (deriv f) ζ‖ :=
        norm_add_le _ _
      _ = ‖tipLambda‖ ^ 2 * ‖ζ‖ * ‖deriv f ζ‖ + ‖tipLambda‖ ^ 2 * ‖ζ‖ ^ 2 * ‖deriv (deriv f) ζ‖ := by
        simp only [norm_mul, norm_pow]
      _ ≤ ‖tipLambda‖ ^ 2 * (E_im * Real.exp (tipLambda.re * v.re)) * Bmax +
          ‖tipLambda‖ ^ 2 * (E_im * (E_im * Real.exp (tipLambda.re * v.re))) * Bmax := by
        have hsq : ‖ζ‖ ^ 2 ≤ E_im * (E_im * Real.exp (tipLambda.re * v.re)) := by
          rw [sq]; exact mul_le_mul hζ_le_E hζ_norm (norm_nonneg _) (by positivity)
        exact add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left hζ_norm (sq_nonneg _)) hdf_v (norm_nonneg _) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) hddf_v (norm_nonneg _) (by positivity))
      _ ≤ M * Real.exp (tipLambda.re * v.re) := by
        -- Wait: `2 * ‖tipLambda‖^2 * Bmax * E_im^2` vs `(1 + ‖L‖ + ‖λ‖ + ‖λ‖^2) * Bmax * E_im^2`!
        -- Note `‖L‖ > 1` and `‖λ‖ < 1`, so `‖λ‖^2 < 1 < ‖L‖`, hence `2 * ‖λ‖^2 < 1 + ‖L‖ + ‖λ‖ + ‖λ‖^2`!
        have hlam_norm : ‖tipLambda‖ ^ 2 ≤ 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hre1 : tipLambda.re < 0.788 := by linarith [tipDecayExp_bounds.2]
          have hre0 : 0 < tipLambda.re := tipLambda_re_pos
          have him : |tipLambda.im| ≤ 0.1 := by
            have h1 : tipLambda = 1 + I * upperFixedPoint / (2 * (Real.pi : ℂ)) := by
              rw [tipLambda, stripGamma_inv]
              change 1 - upperFixedPoint / (2 * (Real.pi : ℂ) * I) =
                1 + I * upperFixedPoint / (2 * (Real.pi : ℂ))
              rw [div_eq_mul_inv, mul_inv, Complex.inv_I, div_eq_mul_inv]
              ring
            have him_eq : tipLambda.im = upperFixedPoint.re / (2 * Real.pi) := by
              rw [h1]
              have h2 : (I * upperFixedPoint / (2 * (Real.pi : ℂ))).im = upperFixedPoint.re / (2 * Real.pi) := by
                rw [show I * upperFixedPoint / (2 * (Real.pi : ℂ)) =
                  (I * upperFixedPoint) * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) by
                  rw [div_eq_mul_inv]; push_cast; rfl]
                simp [div_eq_mul_inv]
              simp [h2]
            rw [him_eq, abs_of_nonneg (div_nonneg (by linarith [upperFixedPoint_spec.precise_bounds.1]) Real.two_pi_pos.le)]
            rw [div_le_iff₀ Real.two_pi_pos]
            linarith [upperFixedPoint_spec.precise_bounds.2.1, Real.pi_gt_three]
          have him2 : tipLambda.im * tipLambda.im ≤ 0.01 := by
            have := pow_le_pow_left₀ (abs_nonneg _) him 2
            rw [sq_abs, sq] at this; linarith
          nlinarith
        have hfac : 2 * ‖tipLambda‖ ^ 2 ≤ 1 + ‖upperFixedPoint‖ + ‖tipLambda‖ + ‖tipLambda‖ ^ 2 := by
          linarith [norm_nonneg tipLambda]
        have hE1 : E_im ≤ E_im ^ 2 := by nlinarith
        have hlhs : ‖tipLambda‖ ^ 2 * (E_im * Real.exp (tipLambda.re * v.re)) * Bmax +
            ‖tipLambda‖ ^ 2 * (E_im * (E_im * Real.exp (tipLambda.re * v.re))) * Bmax ≤
            (2 * ‖tipLambda‖ ^ 2 * Bmax * E_im ^ 2) * Real.exp (tipLambda.re * v.re) := by
          have : 0 ≤ ‖tipLambda‖ ^ 2 * Bmax * Real.exp (tipLambda.re * v.re) := by positivity
          nlinarith
        have hcoef : 2 * ‖tipLambda‖ ^ 2 * Bmax * E_im ^ 2 ≤ M := by
          dsimp only [M]
          have hBE : 0 ≤ Bmax * E_im ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_right hfac hBE
          linarith
        exact hlhs.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
  exact ⟨h1, h2, h3, h4⟩

/-- Helper: `∫ x in Ioi 0, exp (s * (x + y * I)) = -exp (s * (y * I)) / s` for `s.re < 0`. -/
private theorem integral_exp_Ioi_neg_re {s : ℂ} (hs : s.re < 0) (y : ℝ) :
    (∫ x in Ioi (0 : ℝ), exp (s * ((x : ℂ) + (y : ℂ) * I))) = -exp (s * ((y : ℂ) * I)) / s := by
  have hsne : s ≠ 0 := fun h => hs.ne (by simp [h])
  have hcont : Continuous (fun x : ℝ => exp (s * ((x : ℂ) + (y : ℂ) * I))) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_ofReal.add continuous_const))
  have hint : IntegrableOn (fun x : ℝ => exp (s * ((x : ℂ) + (y : ℂ) * I))) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi hs 0).const_mul (Real.exp (-(s.im * y)))).mono'
      hcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [norm_exp, show (s * ((x : ℂ) + (y : ℂ) * I)).re = s.re * x - s.im * y by simp [Complex.mul_re],
      sub_eq_add_neg, Real.exp_add, mul_comm]
  have hT := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hftc (T : ℝ) :
      (∫ x in (0 : ℝ)..T, exp (s * ((x : ℂ) + (y : ℂ) * I))) =
        exp (s * ((T : ℂ) + (y : ℂ) * I)) / s - exp (s * ((y : ℂ) * I)) / s := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun t : ℝ => exp (s * ((t : ℂ) + (y : ℂ) * I)) / s)
          (exp (s * ((x : ℂ) + (y : ℂ) * I))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => s * ((t : ℂ) + (y : ℂ) * I)) s x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)).const_mul s
      have h2 := (h1.cexp).div_const s
      convert h2 using 1
      field_simp [hsne]
    simpa only [ofReal_zero, zero_add] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 T)
  have hlim0 : Tendsto (fun T : ℝ => exp (s * ((T : ℂ) + (y : ℂ) * I)) / s) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hnorm (T : ℝ) : ‖exp (s * ((T : ℂ) + (y : ℂ) * I)) / s‖ =
        (Real.exp (-(s.im * y)) / ‖s‖) * Real.exp (s.re * T) := by
      rw [norm_div, norm_exp,
        show (s * ((T : ℂ) + (y : ℂ) * I)).re = s.re * T - s.im * y by simp [Complex.mul_re],
        sub_eq_add_neg, Real.exp_add]; ring
    simp_rw [hnorm]
    have h1 : Tendsto (fun T : ℝ => s.re * T) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hs tendsto_id
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul (Real.exp (-(s.im * y)) / ‖s‖)
  have hlim := hlim0.sub_const (exp (s * ((y : ℂ) * I)) / s)
  rw [zero_sub, ← neg_div] at hlim
  exact tendsto_nhds_unique hT (hlim.congr' (Eventually.of_forall fun T => (hftc T).symm))

/-- Helper: Fourier inversion written in vertical-line variable `y = -2π ξ`. -/
private theorem fourier_inversion_vertical {f : ℝ → ℂ} (hf : Integrable f)
    (hF : Integrable (𝓕 f)) (hcont : Continuous f) (x : ℝ) :
    (2 * Real.pi : ℂ) * f x =
      ∫ y : ℝ, exp (-((y : ℂ) * (x : ℂ)) * I) * 𝓕 f (-y / (2 * Real.pi)) := by
  have hinv := hf.fourier_inversion hF (hcont.continuousAt (x := x))
  rw [Real.fourierIntegralInv_eq] at hinv
  have hscale := Measure.integral_comp_mul_left
    (g := fun y : ℝ => exp (-((y : ℂ) * (x : ℂ)) * I) * 𝓕 f (-y / (2 * Real.pi)))
    (-(2 * Real.pi))
  rw [abs_inv, abs_neg, abs_of_pos Real.two_pi_pos] at hscale
  have hrew : (∫ ξ : ℝ, exp (-(((-(2 * Real.pi) * ξ : ℝ) : ℂ) * (x : ℂ)) * I) *
        𝓕 f (-(-(2 * Real.pi) * ξ) / (2 * Real.pi))) = f x := by
    rw [← hinv]
    apply integral_congr_ae
    filter_upwards with ξ
    have h1 : -(-(2 * Real.pi) * ξ) / (2 * Real.pi) = ξ := by
      field_simp [Real.two_pi_pos.ne']
    rw [h1, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  rw [hrew] at hscale
  have hmul := congrArg (fun z : ℂ => (2 * Real.pi : ℂ) * z) hscale
  dsimp only at hmul
  rw [Complex.real_smul, ← mul_assoc,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_mul, mul_inv_cancel₀ Real.two_pi_pos.ne', ofReal_one, one_mul] at hmul
  simpa only [ofReal_mul, ofReal_ofNat] using hmul

set_option maxHeartbeats 1600000 in
/-- **Step 1 of Tip-Layer Rigidity:**
For any `γ ∈ (0, tipLambda.re - 1/2)`, an entire `tipPeriod`-periodic profile
`Q v = f (exp (tipLambda * v))` obeying the `(1 + exp v.re)^γ` interior and
super-exponentially damped jump bounds decays like `exp (-2.5 * x)` on the
compact interior strip `y ∈ [1, 4] ⊂ (0, tipPeriod.im - π)`. -/
private theorem mellin_strip_step1 {f : ℂ → ℂ} {γ cδ C_env : ℝ}
    (hf : Differentiable ℂ f)
    (hγ : γ ∈ Ioo (0 : ℝ) (tipLambda.re - 1 / 2))
    (hcδ : 0 < cδ) (hC : 0 < C_env)
    (hband : ∀ v : ℂ, v.im ∈ Icc 0 Real.pi →
      ‖f (exp (tipLambda * v))‖ ≤ C_env * (1 + Real.exp v.re) ^ γ ∧
      ‖f (exp (tipLambda * (v - fullTurn)))‖ ≤ C_env * (1 + Real.exp v.re) ^ γ ∧
      ‖(f (exp (tipLambda * v)) - upperFixedPoint⁻¹ * f (exp (tipLambda * (v - fullTurn)))) *
        exp (-(cδ : ℂ) * I * exp v)‖ ≤ C_env * (1 + Real.exp v.re) ^ γ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, ∀ y ∈ Icc (1 : ℝ) 4,
      ‖f (exp (tipLambda * ((x : ℂ) + (y : ℂ) * I)))‖ ≤ M * Real.exp (-2.5 * x) := by
  let Q (v : ℂ) : ℂ := f (exp (tipLambda * v))
  let a₀ : ℂ := f 0
  let b₀ : ℂ := (1 - upperFixedPoint⁻¹) * a₀
  let Q₁ (v : ℂ) : ℂ := Q v - a₀
  let R (v : ℂ) : ℂ := Q v - upperFixedPoint⁻¹ * Q (v - fullTurn)
  let D : ℂ := tipPeriod - fullTurn
  have hQ_diff : Differentiable ℂ Q := fun v =>
    (hf _).comp v ((differentiableAt_id.const_mul tipLambda).cexp)
  have hQ₁_diff : Differentiable ℂ Q₁ := hQ_diff.sub_const a₀
  have hR_diff : Differentiable ℂ R :=
    hQ_diff.sub ((hQ_diff.comp (differentiable_id.sub_const fullTurn)).const_mul _)
  have hQ_per (v : ℂ) : Q (v + tipPeriod) = Q v := by
    dsimp only [Q]
    rw [mul_add, tipLambda_period, exp_add, exp_fullTurn, mul_one]
  have hQ₁_per (v : ℂ) : Q₁ (v + tipPeriod) = Q₁ v := by simp only [Q₁, hQ_per]
  have hQ_le_exp {x : ℝ} (hx : 0 ≤ x) : (1 + Real.exp x) ^ γ ≤ 2 * Real.exp (γ * x) := by
    have h1 : 1 + Real.exp x ≤ 2 * Real.exp x := by linarith [Real.one_le_exp hx]
    have hγ1 : γ ≤ 1 := by linarith [hγ.2, tipDecayExp_bounds.2]
    calc
      (1 + Real.exp x) ^ γ ≤ (2 * Real.exp x) ^ γ :=
        Real.rpow_le_rpow (by positivity) h1 hγ.1.le
      _ = (2 : ℝ) ^ γ * Real.exp (γ * x) := by
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm x γ]
      _ ≤ 2 * Real.exp (γ * x) := by
        have h2γ : (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
        rw [Real.rpow_one] at h2γ
        exact mul_le_mul_of_nonneg_right h2γ (Real.exp_pos _).le
  obtain ⟨M_L, hM_L, hleft⟩ := entire_tip_left_asymptotics hf
  -- R super-exponential bound on `0 ≤ v.im ≤ π`
  have hR_super (v : ℂ) (hv : v.im ∈ Icc 0 Real.pi) :
      ‖R v‖ ≤ C_env * (1 + Real.exp v.re) ^ γ * Real.exp (-cδ * Real.sin v.im * Real.exp v.re) := by
    have hb := (hband v hv).2.2
    have heq : R v = (R v * exp (-(cδ : ℂ) * I * exp v)) * exp ((cδ : ℂ) * I * exp v) := by
      rw [mul_assoc, ← exp_add]; simp
    rw [heq, norm_mul, norm_exp]
    have hre : ((cδ : ℂ) * I * exp v).re = -cδ * Real.sin v.im * Real.exp v.re := by
      rw [mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_re, I_re, I_im,
        zero_mul, one_mul, zero_sub, exp_im]; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  have hR_super_pos (v : ℂ) (hv : v.im ∈ Icc 0 Real.pi) (hvr : 0 ≤ v.re) :
      ‖R v‖ ≤ (2 * C_env) * Real.exp (γ * v.re) * Real.exp (-(cδ * Real.sin v.im) * Real.exp v.re) := by
    have h1 := hR_super v hv
    have h2 := hQ_le_exp hvr
    calc
      ‖R v‖ ≤ C_env * (2 * Real.exp (γ * v.re)) * Real.exp (-cδ * Real.sin v.im * Real.exp v.re) :=
        h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC.le) (Real.exp_pos _).le)
      _ = _ := by ring_nf
  -- Pick `g ∈ (-tipLambda.re, -γ)`
  let g : ℝ := -(tipLambda.re + γ) / 2
  have hg_gt : -tipLambda.re < g := by dsimp [g]; linarith [hγ.2]
  have hg_lt : g < -γ := by dsimp [g]; linarith [hγ.2]
  have hg_neg : g < 0 := by linarith [hγ.1]
  -- Define `F_g v = exp (g * v) * Q₁ v` and prove its bandDecay
  let F_g (v : ℂ) : ℂ := exp ((g : ℂ) * v) * Q₁ v
  have hFg_diff : Differentiable ℂ F_g := (by fun_prop : Differentiable ℂ fun v => exp ((g : ℂ) * v)).mul hQ₁_diff
  have hFg_shift (v : ℂ) : F_g (v + tipPeriod) = exp ((g : ℂ) * tipPeriod) * F_g v := by
    simp only [F_g, mul_add, exp_add, hQ₁_per]; ring
  let A_fg : ℝ := M_L + 2 * C_env + ‖a₀‖
  have hA_fg : 0 < A_fg := by dsimp [A_fg]; positivity
  have hFg_band (a b : ℝ) (hab_sub : Icc a b ⊆ Icc (-2 * Real.pi) Real.pi)
      (hr : ∀ v : ℂ, v.im ∈ Icc a b → 0 ≤ v.re → ‖Q v‖ ≤ 2 * C_env * Real.exp (γ * v.re)) :
      bandDecay F_g a b := by
    refine ⟨A_fg, min (g + tipLambda.re) (-(g + γ)), hA_fg, lt_min (by linarith) (by linarith),
      fun y hy x => ?_⟩
    let v : ℂ := (x : ℂ) + (y : ℂ) * I
    change ‖exp ((g : ℂ) * v) * Q₁ v‖ ≤ _
    rw [norm_mul, norm_exp, show ((g : ℂ) * v).re = g * x by simp [v]]
    rcases le_total x 0 with hx | hx
    · have h1 := (hleft v (by simp [v, hx]) (by
        have hsub := hab_sub hy; simp [v]; exact ⟨by linarith [hsub.1], hsub.2.trans (by linarith [Real.pi_pos])⟩)).1
      simp only [v, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] at h1
      rw [abs_of_nonpos hx, show -min (g + tipLambda.re) (-(g + γ)) * -x =
        min (g + tipLambda.re) (-(g + γ)) * x by ring]
      calc
        Real.exp (g * x) * ‖Q₁ v‖ ≤ Real.exp (g * x) * (M_L * Real.exp (tipLambda.re * x)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = M_L * Real.exp ((g + tipLambda.re) * x) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ A_fg * Real.exp (min (g + tipLambda.re) (-(g + γ)) * x) := by
          apply mul_le_mul (by dsimp [A_fg]; linarith [norm_nonneg a₀])
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (min_le_left _ _) hx))
            (Real.exp_pos _).le hA_fg.le
    · have h1 : ‖Q₁ v‖ ≤ (2 * C_env + ‖a₀‖) * Real.exp (γ * x) := by
        have hQv := hr v (by simpa [v] using hy) (by simpa [v] using hx)
        simp only [v, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] at hQv
        have he1 : 1 ≤ Real.exp (γ * x) := Real.one_le_exp (mul_nonneg hγ.1.le hx)
        calc
          ‖Q v - a₀‖ ≤ ‖Q v‖ + ‖a₀‖ := norm_sub_le _ _
          _ ≤ 2 * C_env * Real.exp (γ * x) + ‖a₀‖ * Real.exp (γ * x) :=
            add_le_add hQv (le_mul_of_one_le_right (norm_nonneg _) he1)
          _ = (2 * C_env + ‖a₀‖) * Real.exp (γ * x) := by ring
      rw [abs_of_nonneg hx]
      calc
        Real.exp (g * x) * ‖Q₁ v‖ ≤ Real.exp (g * x) * ((2 * C_env + ‖a₀‖) * Real.exp (γ * x)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (2 * C_env + ‖a₀‖) * Real.exp ((g + γ) * x) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ A_fg * Real.exp (-min (g + tipLambda.re) (-(g + γ)) * x) := by
          apply mul_le_mul (by dsimp [A_fg]; linarith)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (by have := min_le_right (g + tipLambda.re) (-(g + γ)); linarith) hx))
            (Real.exp_pos _).le hA_fg.le
  have hFg_pos : bandDecay F_g 0 Real.pi :=
    hFg_band 0 Real.pi (fun y hy => ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩) fun v hv hvr =>
      (hband v hv).1.trans (mul_le_mul_of_nonneg_left (hQ_le_exp hvr) hC.le) |>.trans_eq (by ring)
  have hFg_neg : bandDecay F_g (-2 * Real.pi) (-Real.pi) :=
    hFg_band (-2 * Real.pi) (-Real.pi) (fun y hy => ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩) fun v hv hvr => by
      have hvi : (v + fullTurn).im ∈ Icc 0 Real.pi := by
        rw [add_im, fullTurn_im]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hb := (hband (v + fullTurn) hvi).2.1
      rw [add_sub_cancel_right, add_re, fullTurn_re, add_zero] at hb
      exact (hb.trans (mul_le_mul_of_nonneg_left (hQ_le_exp hvr) hC.le)).trans_eq (by ring)
  -- Fill the gap `[0, tipPeriod.im - π]`
  have hFg_gap : bandDecay F_g 0 (tipPeriod.im - Real.pi) := by
    have hτ := tipPeriod_bounds.2
    obtain ⟨A1, d1, hA1, hd1, h1⟩ := hFg_pos
    obtain ⟨A2, d2, hA2, hd2, h2⟩ := hFg_neg
    let Cg := Real.exp (g * tipPeriod.re) * A2 * Real.exp (d2 * |tipPeriod.re|)
    refine ⟨max A1 Cg, min d1 d2, lt_max_of_lt_left hA1, lt_min hd1 hd2, fun y hy x => ?_⟩
    rcases le_total y Real.pi with hle | hge
    · refine (h1 y ⟨hy.1, hle⟩ x).trans
        (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (neg_le_neg (min_le_left _ _)) (abs_nonneg _))) (Real.exp_nonneg _) (by positivity))
    · have hy' : y - tipPeriod.im ∈ Icc (-2 * Real.pi) (-Real.pi) := by
        constructor <;> linarith [hτ.2, hy.2, Real.pi_gt_three]
      have hsh : lineAt F_g y x = exp ((g : ℂ) * tipPeriod) *
          lineAt F_g (y - tipPeriod.im) (x - tipPeriod.re) := by
        rw [lineAt, lineAt, show ((x : ℂ) + (y : ℂ) * I) =
          (((x - tipPeriod.re : ℝ) : ℂ) + ((y - tipPeriod.im : ℝ) : ℂ) * I) + tipPeriod by
          push_cast; linear_combination re_add_im tipPeriod, hFg_shift]
      rw [hsh, norm_mul, norm_exp, show ((g : ℂ) * tipPeriod).re = g * tipPeriod.re by simp]
      refine (mul_le_mul_of_nonneg_left (h2 _ hy' _) (Real.exp_nonneg _)).trans ?_
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right A1 Cg) (Real.exp_nonneg _))
      dsimp only [Cg]
      rw [← mul_assoc, mul_assoc (Real.exp (g * tipPeriod.re) * A2), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub x tipPeriod.re) hd2.le
      have hd' := mul_le_mul_of_nonneg_right (min_le_right d1 d2) (abs_nonneg x)
      linarith
  -- Frequency shift identity on `Re s = g`: `𝓕 (x ↦ exp(g x) (R x - b₀)) ξ = (1 - L⁻¹ exp(-s D)) 𝓕(lineAt F_g 0) ξ`
  have hfreq_R (ξ : ℝ) :
      let s : ℂ := (g : ℂ) + (-(2 * Real.pi * ξ) : ℝ) * I
      (∫ x : ℝ, exp (s * (x : ℂ)) * (R x - b₀)) =
        (1 - upperFixedPoint⁻¹ * exp (-s * D)) * 𝓕 (lineAt F_g 0) ξ := by
    intro s
    have hle : -2 * Real.pi ≤ -Real.pi := by linarith [Real.pi_pos]
    have hi0 := hFg_pos.integrable hFg_diff.continuous (left_mem_Icc.mpr Real.pi_pos.le)
    have hi2 := hFg_neg.integrable hFg_diff.continuous (left_mem_Icc.mpr hle)
    have hshift_line : (fun x : ℝ => exp (s * (x : ℂ)) * (R x - b₀)) =
        fun x : ℝ => exp (↑(-2 * Real.pi * x * ξ) * I) *
          (lineAt F_g 0 x - upperFixedPoint⁻¹ * exp ((g : ℂ) * fullTurn) * lineAt F_g (-2 * Real.pi) x) := by
      ext x
      have hRb : R x - b₀ = Q₁ x - upperFixedPoint⁻¹ * Q₁ (x - fullTurn) := by
        dsimp only [R, Q₁, b₀]; ring
      rw [hRb]
      have hL0 : lineAt F_g 0 x = exp ((g : ℂ) * (x : ℂ)) * Q₁ x := by simp [lineAt, F_g]
      have hL2 : exp ((g : ℂ) * fullTurn) * lineAt F_g (-2 * Real.pi) x =
          exp ((g : ℂ) * (x : ℂ)) * Q₁ (x - fullTurn) := by
        simp only [lineAt, F_g, fullTurn, ofReal_neg, ofReal_mul, ofReal_ofNat]
        rw [show (x : ℂ) + -2 * (Real.pi : ℂ) * I = (x : ℂ) - 2 * (Real.pi : ℂ) * I by ring,
          ← mul_assoc, ← exp_add]
        congr 2; ring
      rw [hL0, mul_assoc upperFixedPoint⁻¹, hL2, mul_left_comm upperFixedPoint⁻¹ (exp ((g : ℂ) * (x : ℂ))),
        ← mul_sub, ← mul_assoc, ← exp_add]
      congr 2
      dsimp only [s]; push_cast; ring
    rw [hshift_line]
    have hfourier_eq : (∫ x : ℝ, exp (↑(-2 * Real.pi * x * ξ) * I) *
        (lineAt F_g 0 x - upperFixedPoint⁻¹ * exp ((g : ℂ) * fullTurn) * lineAt F_g (-2 * Real.pi) x)) =
        𝓕 (fun x => lineAt F_g 0 x - upperFixedPoint⁻¹ * exp ((g : ℂ) * fullTurn) * lineAt F_g (-2 * Real.pi) x) ξ := by
      rw [Real.fourierIntegral_real_eq_integral_exp_smul]
      rfl
    rw [hfourier_eq]
    have hlin : 𝓕 (fun x => lineAt F_g 0 x - upperFixedPoint⁻¹ * exp ((g : ℂ) * fullTurn) * lineAt F_g (-2 * Real.pi) x) ξ =
        𝓕 (lineAt F_g 0) ξ - upperFixedPoint⁻¹ * exp ((g : ℂ) * fullTurn) * 𝓕 (lineAt F_g (-2 * Real.pi)) ξ := by
      have h1 : 𝓕 (fun x => lineAt F_g 0 x - (upperFixedPoint⁻¹ * exp ((g : ℂ) * fullTurn)) * lineAt F_g (-2 * Real.pi) x) ξ =
          𝓕 (lineAt F_g 0) ξ - 𝓕 (fun x => (upperFixedPoint⁻¹ * exp ((g : ℂ) * fullTurn)) * lineAt F_g (-2 * Real.pi) x) ξ := by
        rw [Real.fourierIntegral_eq, Real.fourierIntegral_eq, Real.fourierIntegral_eq]
        simp_rw [smul_sub]
        exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hi0)
          ((Real.fourierIntegral_convergent_iff ξ).mpr (hi2.const_mul _))
      have h2 : 𝓕 (fun x => (upperFixedPoint⁻¹ * exp ((g : ℂ) * fullTurn)) * lineAt F_g (-2 * Real.pi) x) ξ =
          (upperFixedPoint⁻¹ * exp ((g : ℂ) * fullTurn)) * 𝓕 (lineAt F_g (-2 * Real.pi)) ξ := by
        simp_rw [Real.fourierIntegral_real_eq_integral_exp_smul, smul_eq_mul,
          mul_left_comm _ (upperFixedPoint⁻¹ * exp ((g : ℂ) * fullTurn)), integral_const_mul]
      rw [h1, h2]
    rw [hlin]
    have hline2 : lineAt F_g (-2 * Real.pi) = fun x =>
        exp (-((g : ℂ) * tipPeriod)) * lineAt F_g (-2 * Real.pi + tipPeriod.im) (x + tipPeriod.re) := by
      ext x
      rw [lineAt, lineAt, show ((x + tipPeriod.re : ℝ) : ℂ) + ((-2 * Real.pi + tipPeriod.im : ℝ) : ℂ) * I =
        ((x : ℂ) + ((-2 * Real.pi : ℝ) : ℂ) * I) + tipPeriod by
        push_cast; linear_combination re_add_im tipPeriod, hFg_shift, ← mul_assoc, ← exp_add,
        neg_add_cancel, exp_zero, one_mul]
    have hF2 : 𝓕 (lineAt F_g (-2 * Real.pi)) ξ =
        exp (-((g : ℂ) * tipPeriod) + ((2 * Real.pi * ξ * tipPeriod.re : ℝ) : ℂ) * I -
          ((2 * Real.pi * ξ * (-2 * Real.pi + tipPeriod.im) : ℝ) : ℂ)) * 𝓕 (lineAt F_g 0) ξ := by
      rw [hline2]
      have hfac (fn : ℝ → ℂ) : 𝓕 (fun x => exp (-((g : ℂ) * tipPeriod)) * fn x) ξ =
          exp (-((g : ℂ) * tipPeriod)) * 𝓕 fn ξ := by
        simp_rw [Real.fourierIntegral_real_eq_integral_exp_smul, smul_eq_mul,
          mul_left_comm _ (exp (-((g : ℂ) * tipPeriod))), integral_const_mul]
      rw [hfac, fourier_translate,
        line_fourier_shift hFg_diff (by linarith [tipPeriod_bounds.2.1, Real.pi_lt_d4])
          (hFg_gap.mono le_rfl (by linarith [Real.pi_pos])) ξ,
        sub_zero, ofReal_exp, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
      congr 2; push_cast; ring
    rw [hF2]
    have hexp_eq : exp ((g : ℂ) * fullTurn) *
        exp (-((g : ℂ) * tipPeriod) + ((2 * Real.pi * ξ * tipPeriod.re : ℝ) : ℂ) * I -
          ((2 * Real.pi * ξ * (-2 * Real.pi + tipPeriod.im) : ℝ) : ℂ)) =
        exp (-s * D) := by
      rw [← exp_add]
      congr 1
      dsimp only [s, D]
      have hK : tipPeriod = (tipPeriod.re : ℂ) + (tipPeriod.im : ℂ) * I := (re_add_im tipPeriod).symm
      have hft : fullTurn = (2 * Real.pi : ℂ) * I := rfl
      generalize tipPeriod.re = Kr, tipPeriod.im = Ki at hK ⊢
      rw [hK, hft]
      push_cast
      linear_combination -(2 * (Real.pi : ℂ) * (ξ : ℂ) * ((Ki : ℂ) - 2 * (Real.pi : ℂ))) * Complex.I_sq
    calc
      𝓕 (lineAt F_g 0) ξ - upperFixedPoint⁻¹ * exp ((g : ℂ) * fullTurn) *
          (exp (-((g : ℂ) * tipPeriod) + ((2 * Real.pi * ξ * tipPeriod.re : ℝ) : ℂ) * I -
            ((2 * Real.pi * ξ * (-2 * Real.pi + tipPeriod.im) : ℝ) : ℂ)) * 𝓕 (lineAt F_g 0) ξ)
          = (1 - upperFixedPoint⁻¹ * (exp ((g : ℂ) * fullTurn) *
              exp (-((g : ℂ) * tipPeriod) + ((2 * Real.pi * ξ * tipPeriod.re : ℝ) : ℂ) * I -
                ((2 * Real.pi * ξ * (-2 * Real.pi + tipPeriod.im) : ℝ) : ℂ)))) * 𝓕 (lineAt F_g 0) ξ := by ring
      _ = (1 - upperFixedPoint⁻¹ * exp (-s * D)) * 𝓕 (lineAt F_g 0) ξ := by rw [hexp_eq]
  -- Define `Φ_hol y₀ s` and `Φ_at y₀ s` for `y₀ ∈ (0, π)`
  let Φ_hol (y₀ : ℝ) (s : ℂ) : ℂ :=
    (∫ x in Ioi (0 : ℝ), exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * R ((x : ℂ) + (y₀ : ℂ) * I)) +
    (∫ x in Iic (0 : ℝ), exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀))
  let Φ_at (y₀ : ℝ) (s : ℂ) : ℂ := Φ_hol y₀ s + b₀ * exp (s * ((y₀ : ℂ) * I)) / s
  have hΦ_hol_diff (y₀ : ℝ) (hy₀ : y₀ ∈ Ioo 0 Real.pi) :
      DifferentiableOn ℂ (Φ_hol y₀) {s : ℂ | -(2 * tipLambda.re) < s.re} := by
    have hsin : 0 < cδ * Real.sin y₀ := mul_pos hcδ (Real.sin_pos_of_pos_of_lt_pi hy₀.1 hy₀.2)
    have h1 := laplace_super_diff (y := y₀) (h := fun x => R ((x : ℂ) + (y₀ : ℂ) * I))
      (hR_diff.continuous.comp (continuous_ofReal.add continuous_const))
      (by positivity : 0 < 2 * C_env) hsin
      (fun x hx => by
        have := hR_super_pos ((x : ℂ) + (y₀ : ℂ) * I) (by simp [hy₀.1.le, hy₀.2.le]) (by simp [hx])
        simpa using this)
    have h2 := laplace_neg_diff (y := y₀) (h := fun x => R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)
      ((hR_diff.continuous.comp (continuous_ofReal.add continuous_const)).sub continuous_const)
      hM_L (d := 2 * tipLambda.re)
      (fun x hx => by
        have := (hleft ((x : ℂ) + (y₀ : ℂ) * I) (by simp [hx])
          (by simp; constructor <;> linarith [hy₀.1, hy₀.2, Real.pi_pos])).2.1
        simpa [R] using this)
    intro s hs
    exact (h1 s).differentiableWithinAt.add (h2 s hs)
  have hΦ_eq_line (y₀ : ℝ) (hy₀ : y₀ ∈ Ioo 0 Real.pi) {s : ℂ}
      (hs1 : -(2 * tipLambda.re) < s.re) (hs2 : s.re < -γ) :
      Φ_at y₀ s = ∫ x : ℝ, exp (s * (x : ℂ)) * (R x - b₀) := by
    have hs_neg : s.re < 0 := hs2.trans (neg_lt_zero.mpr hγ.1)
    -- Step A: `Φ_at y₀ s = ∫ x, exp (s * (x + y₀ * I)) * (R (x + y₀ * I) - b₀)`
    have hcont_line : Continuous (fun x : ℝ => exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (continuous_ofReal.add continuous_const))).mul
        ((hR_diff.continuous.comp (continuous_ofReal.add continuous_const)).sub continuous_const)
    have hMy : 0 < Real.exp (-(s.im * y₀)) := Real.exp_pos _
    have hiL : IntegrableOn (fun x : ℝ => exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)) (Iic 0) := by
      apply ((integrableOn_exp_mul_Iic (by linarith : 0 < s.re + 2 * tipLambda.re) 0).const_mul (Real.exp (-(s.im * y₀)) * M_L)).mono'
        hcont_line.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [norm_mul, norm_exp, show (s * ((x : ℂ) + (y₀ : ℂ) * I)).re = s.re * x - s.im * y₀ by simp [Complex.mul_re],
        sub_eq_add_neg, Real.exp_add]
      have h1 := (hleft ((x : ℂ) + (y₀ : ℂ) * I) (by simp [mem_Iic.mp hx])
        (by simp; constructor <;> linarith [hy₀.1, hy₀.2, Real.pi_pos])).2.1
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] at h1
      calc
        Real.exp (s.re * x) * Real.exp (-(s.im * y₀)) * ‖R ((x : ℂ) + (y₀ : ℂ) * I) - b₀‖
            ≤ Real.exp (s.re * x) * Real.exp (-(s.im * y₀)) * (M_L * Real.exp (2 * tipLambda.re * x)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Real.exp (-(s.im * y₀)) * M_L * Real.exp ((s.re + 2 * tipLambda.re) * x) := by
          rw [show Real.exp (s.re * x) * Real.exp (-(s.im * y₀)) * (M_L * Real.exp (2 * tipLambda.re * x)) =
            Real.exp (-(s.im * y₀)) * M_L * (Real.exp (s.re * x) * Real.exp (2 * tipLambda.re * x)) by ring,
            ← Real.exp_add]; congr 2; ring
    have hiR_R : IntegrableOn (fun x : ℝ => exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * R ((x : ℂ) + (y₀ : ℂ) * I)) (Ioi 0) := by
      have hcont_R : Continuous (fun x : ℝ => exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * R ((x : ℂ) + (y₀ : ℂ) * I)) :=
        (Complex.continuous_exp.comp (continuous_const.mul (continuous_ofReal.add continuous_const))).mul
          (hR_diff.continuous.comp (continuous_ofReal.add continuous_const))
      apply ((integrableOn_exp_mul_Ioi (by linarith : s.re + γ < 0) 0).const_mul (Real.exp (-(s.im * y₀)) * (2 * C_env))).mono'
        hcont_R.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
      rw [norm_mul, norm_exp, show (s * ((x : ℂ) + (y₀ : ℂ) * I)).re = s.re * x - s.im * y₀ by simp [Complex.mul_re],
        sub_eq_add_neg, Real.exp_add]
      have h1 := hR_super_pos ((x : ℂ) + (y₀ : ℂ) * I) (by simp [hy₀.1.le, hy₀.2.le]) (by simp [hx0])
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im,
        zero_add] at h1
      have hle1 : Real.exp (-(cδ * Real.sin y₀) * Real.exp x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have := mul_pos hcδ (Real.sin_pos_of_pos_of_lt_pi hy₀.1 hy₀.2)
          nlinarith [Real.exp_pos x])
      have hRbd : ‖R ((x : ℂ) + (y₀ : ℂ) * I)‖ ≤ 2 * C_env * Real.exp (γ * x) :=
        h1.trans (mul_le_of_le_one_right (by positivity) hle1)
      calc
        Real.exp (s.re * x) * Real.exp (-(s.im * y₀)) * ‖R ((x : ℂ) + (y₀ : ℂ) * I)‖
            ≤ Real.exp (s.re * x) * Real.exp (-(s.im * y₀)) * (2 * C_env * Real.exp (γ * x)) :=
          mul_le_mul_of_nonneg_left hRbd (by positivity)
        _ = Real.exp (-(s.im * y₀)) * (2 * C_env) * Real.exp ((s.re + γ) * x) := by
          rw [show Real.exp (s.re * x) * Real.exp (-(s.im * y₀)) * (2 * C_env * Real.exp (γ * x)) =
            Real.exp (-(s.im * y₀)) * (2 * C_env) * (Real.exp (s.re * x) * Real.exp (γ * x)) by ring,
            ← Real.exp_add]; congr 2; ring
    have hiR_b : IntegrableOn (fun x : ℝ => exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * b₀) (Ioi 0) := by
      have hcont_b : Continuous (fun x : ℝ => exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * b₀) :=
        (Complex.continuous_exp.comp (continuous_const.mul (continuous_ofReal.add continuous_const))).mul continuous_const
      apply ((integrableOn_exp_mul_Ioi hs_neg 0).const_mul (Real.exp (-(s.im * y₀)) * ‖b₀‖)).mono'
        hcont_b.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [norm_mul, norm_exp, show (s * ((x : ℂ) + (y₀ : ℂ) * I)).re = s.re * x - s.im * y₀ by simp [Complex.mul_re],
        sub_eq_add_neg, Real.exp_add]; ring_nf; rfl
    have hsplit_R : (∫ x in Ioi (0 : ℝ), exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)) =
        (∫ x in Ioi (0 : ℝ), exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * R ((x : ℂ) + (y₀ : ℂ) * I)) +
          b₀ * exp (s * ((y₀ : ℂ) * I)) / s := by
      have hsub : (fun x : ℝ => exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)) =
          fun x : ℝ => exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * R ((x : ℂ) + (y₀ : ℂ) * I) -
            exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * b₀ := by ext x; ring
      rw [hsub, integral_sub hiR_R hiR_b, integral_mul_const, integral_exp_Ioi_neg_re hs_neg y₀]
      ring
    have hΦ_y : Φ_at y₀ s = ∫ x : ℝ, exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀) := by
      have hiR_sub : IntegrableOn (fun x : ℝ => exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) *
          (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)) (Ioi 0) := by
        have hsub : (fun x : ℝ => exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)) =
            fun x : ℝ => exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * R ((x : ℂ) + (y₀ : ℂ) * I) -
              exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * b₀ := by ext x; ring
        rw [hsub]; exact hiR_R.sub hiR_b
      have hunion : (∫ x : ℝ, exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)) =
          (∫ x in Iic (0 : ℝ), exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)) +
          (∫ x in Ioi (0 : ℝ), exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)) := by
        rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
          setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hiL hiR_sub]
      rw [hunion, hsplit_R]; dsimp only [Φ_at, Φ_hol]; ring
    rw [hΦ_y]
    -- Step B: shift from `y₀` down to `0` by `line_integrals_equal`
    let G (v : ℂ) : ℂ := exp (s * v) * (R v - b₀)
    have hG_diff : Differentiable ℂ G :=
      (by fun_prop : Differentiable ℂ fun v => exp (s * v)).mul (hR_diff.sub_const b₀)
    have hG_bd : bandDecay G 0 y₀ := by
      let My_max : ℝ := Real.exp (|s.im| * Real.pi)
      let CG : ℝ := My_max * (M_L + 2 * C_env + ‖b₀‖)
      refine ⟨CG, min (s.re + 2 * tipLambda.re) (-(s.re + γ)), by dsimp [CG]; positivity,
        lt_min (by linarith) (by linarith), fun y hy x => ?_⟩
      let v : ℂ := (x : ℂ) + (y : ℂ) * I
      have hvy : v.im ∈ Icc 0 Real.pi := by simp [v]; exact ⟨hy.1, hy.2.trans hy₀.2.le⟩
      change ‖exp (s * v) * (R v - b₀)‖ ≤ _
      rw [norm_mul, norm_exp, show (s * v).re = s.re * x - s.im * y by simp [v, Complex.mul_re],
        sub_eq_add_neg, Real.exp_add]
      have hiy : Real.exp (-(s.im * y)) ≤ My_max := by
        apply Real.exp_le_exp.mpr
        have h1 : -(s.im * y) ≤ |s.im| * |y| := (neg_le_abs _).trans_eq (abs_mul _ _)
        have h2 : |y| ≤ Real.pi := abs_le.mpr ⟨by linarith [hy.1, Real.pi_pos], hy.2.trans hy₀.2.le⟩
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      rcases le_total x 0 with hx | hx
      · have h1 := (hleft v (by simp [v, hx])
          (by simp [v]; exact ⟨by linarith [hy.1, Real.pi_pos], hy.2.trans (by linarith [hy₀.2, Real.pi_pos])⟩)).2.1
        simp only [v, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] at h1
        rw [abs_of_nonpos hx, show -min (s.re + 2 * tipLambda.re) (-(s.re + γ)) * -x =
          min (s.re + 2 * tipLambda.re) (-(s.re + γ)) * x by ring]
        calc
          Real.exp (s.re * x) * Real.exp (-(s.im * y)) * ‖R v - b₀‖
              ≤ Real.exp (s.re * x) * My_max * (M_L * Real.exp (2 * tipLambda.re * x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hiy (Real.exp_pos _).le) h1 (norm_nonneg _) (by positivity)
          _ = (My_max * M_L) * Real.exp ((s.re + 2 * tipLambda.re) * x) := by
            rw [show Real.exp (s.re * x) * My_max * (M_L * Real.exp (2 * tipLambda.re * x)) =
              (My_max * M_L) * (Real.exp (s.re * x) * Real.exp (2 * tipLambda.re * x)) by ring, ← Real.exp_add]
            congr 2; ring
          _ ≤ CG * Real.exp (min (s.re + 2 * tipLambda.re) (-(s.re + γ)) * x) := by
            apply mul_le_mul (by dsimp [CG]; nlinarith [Real.exp_pos (|s.im| * Real.pi), norm_nonneg b₀])
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (min_le_left _ _) hx))
              (Real.exp_pos _).le (by dsimp [CG]; positivity)
      · have h1 := hR_super_pos v hvy (by simp [v, hx])
        simp only [v, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im,
          zero_add] at h1
        have hle1 : Real.exp (-(cδ * Real.sin y) * Real.exp x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have := mul_nonneg hcδ.le (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (hy.2.trans hy₀.2.le))
            nlinarith [Real.exp_pos x])
        have hRb : ‖R v - b₀‖ ≤ (2 * C_env + ‖b₀‖) * Real.exp (γ * x) := by
          have he1 : 1 ≤ Real.exp (γ * x) := Real.one_le_exp (mul_nonneg hγ.1.le hx)
          calc
            ‖R v - b₀‖ ≤ ‖R v‖ + ‖b₀‖ := norm_sub_le _ _
            _ ≤ 2 * C_env * Real.exp (γ * x) + ‖b₀‖ * Real.exp (γ * x) :=
              add_le_add (h1.trans (mul_le_of_le_one_right (by positivity) hle1))
                (le_mul_of_one_le_right (norm_nonneg _) he1)
            _ = (2 * C_env + ‖b₀‖) * Real.exp (γ * x) := by ring
        rw [abs_of_nonneg hx]
        calc
          Real.exp (s.re * x) * Real.exp (-(s.im * y)) * ‖R v - b₀‖
              ≤ Real.exp (s.re * x) * My_max * ((2 * C_env + ‖b₀‖) * Real.exp (γ * x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hiy (Real.exp_pos _).le) hRb (norm_nonneg _) (by positivity)
          _ = (My_max * (2 * C_env + ‖b₀‖)) * Real.exp ((s.re + γ) * x) := by
            rw [show Real.exp (s.re * x) * My_max * ((2 * C_env + ‖b₀‖) * Real.exp (γ * x)) =
              (My_max * (2 * C_env + ‖b₀‖)) * (Real.exp (s.re * x) * Real.exp (γ * x)) by ring, ← Real.exp_add]
            congr 2; ring
          _ ≤ CG * Real.exp (-min (s.re + 2 * tipLambda.re) (-(s.re + γ)) * x) := by
            apply mul_le_mul (by dsimp [CG]; nlinarith [Real.exp_pos (|s.im| * Real.pi)])
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
                (by have := min_le_right (s.re + 2 * tipLambda.re) (-(s.re + γ)); linarith) hx))
              (Real.exp_pos _).le (by dsimp [CG]; positivity)
    have heq := line_integrals_equal hG_diff hy₀.1.le hG_bd
    simpa only [lineAt, G, ofReal_zero, zero_mul, add_zero] using heq.symm
  -- Identity theorem: `Φ_at y₀ s = Φ_at (π/2) s` for all `y₀ ∈ (0, π)` and all `s` with `-2α < s.re ∧ s ≠ 0`
  have hΦ_indep (y₀ : ℝ) (hy₀ : y₀ ∈ Ioo 0 Real.pi) {s : ℂ}
      (hs1 : -(2 * tipLambda.re) < s.re) (hs0 : s ≠ 0) :
      Φ_at y₀ s = Φ_at (Real.pi / 2) s := by
    have hpi2 : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    have hdiff_at (y : ℝ) (hy : y ∈ Ioo 0 Real.pi) :
        DifferentiableOn ℂ (Φ_at y) {z : ℂ | -(2 * tipLambda.re) < z.re ∧ z ≠ 0} := by
      intro z hz
      have h1 := (hΦ_hol_diff y hy z hz.1).mono (s := {w : ℂ | -(2 * tipLambda.re) < w.re ∧ w ≠ 0})
        fun _ hw => hw.1
      have h2 : DifferentiableAt ℂ (fun w : ℂ => b₀ * exp (w * ((y : ℂ) * I)) / w) z := by
        exact ((differentiableAt_id.mul_const ((y : ℂ) * I)).cexp.const_mul b₀).div
          differentiableAt_id hz.2
      exact h1.add h2.differentiableWithinAt
    have hopen_U : IsOpen {z : ℂ | -(2 * tipLambda.re) < z.re ∧ 0 < z.im} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
    have hopen_L : IsOpen {z : ℂ | -(2 * tipLambda.re) < z.re ∧ z.im < 0} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_im continuous_const)
    have hconv_U : Convex ℝ {z : ℂ | -(2 * tipLambda.re) < z.re ∧ 0 < z.im} := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change -(2 * tipLambda.re) < (a • z₁ + b • z₂).re ∧ 0 < (a • z₁ + b • z₂).im
      simp only [add_re, smul_re, smul_eq_mul, add_im, smul_im]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · exact ⟨by nlinarith [hz₁.1, hz₂.1, hab], by nlinarith [hz₁.2, hz₂.2, hab]⟩
      · exact ⟨by nlinarith [hz₁.1, hz₂.1, hab], by nlinarith [hz₁.2, hz₂.2, hab]⟩
    have hconv_L : Convex ℝ {z : ℂ | -(2 * tipLambda.re) < z.re ∧ z.im < 0} := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change -(2 * tipLambda.re) < (a • z₁ + b • z₂).re ∧ (a • z₁ + b • z₂).im < 0
      simp only [add_re, smul_re, smul_eq_mul, add_im, smul_im]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · exact ⟨by nlinarith [hz₁.1, hz₂.1, hab], by nlinarith [hz₁.2, hz₂.2, hab]⟩
      · exact ⟨by nlinarith [hz₁.1, hz₂.1, hab], by nlinarith [hz₁.2, hz₂.2, hab]⟩
    have hana_U (y : ℝ) (hy : y ∈ Ioo 0 Real.pi) :
        AnalyticOnNhd ℂ (Φ_at y) {z : ℂ | -(2 * tipLambda.re) < z.re ∧ 0 < z.im} :=
      (hdiff_at y hy).mono (fun z hz => ⟨hz.1, fun h => by
        have h2 := hz.2; rw [h, zero_im] at h2; exact lt_irrefl 0 h2⟩)
        |>.analyticOnNhd hopen_U
    have hana_L (y : ℝ) (hy : y ∈ Ioo 0 Real.pi) :
        AnalyticOnNhd ℂ (Φ_at y) {z : ℂ | -(2 * tipLambda.re) < z.re ∧ z.im < 0} :=
      (hdiff_at y hy).mono (fun z hz => ⟨hz.1, fun h => by
        have h2 := hz.2; rw [h, zero_im] at h2; exact lt_irrefl 0 h2⟩)
        |>.analyticOnNhd hopen_L
    have heq_U : EqOn (Φ_at y₀) (Φ_at (Real.pi / 2)) {z : ℂ | -(2 * tipLambda.re) < z.re ∧ 0 < z.im} := by
      let z₀ : ℂ := (g : ℂ) + I
      have hz₀ : z₀ ∈ {z : ℂ | -(2 * tipLambda.re) < z.re ∧ 0 < z.im} := by
        simp [z₀]; linarith [tipLambda_re_pos]
      apply (hana_U y₀ hy₀).eqOn_of_preconnected_of_eventuallyEq (hana_U (Real.pi / 2) hpi2)
        hconv_U.isPreconnected hz₀
      have hopen_strip : IsOpen {z : ℂ | -(2 * tipLambda.re) < z.re ∧ z.re < -γ} :=
        (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
      have hz₀_s : z₀ ∈ {z : ℂ | -(2 * tipLambda.re) < z.re ∧ z.re < -γ} := by
        simp [z₀]; exact ⟨by linarith [tipLambda_re_pos], hg_lt⟩
      filter_upwards [hopen_strip.mem_nhds hz₀_s] with z hz
      rw [hΦ_eq_line y₀ hy₀ hz.1 hz.2, hΦ_eq_line (Real.pi / 2) hpi2 hz.1 hz.2]
    have heq_L : EqOn (Φ_at y₀) (Φ_at (Real.pi / 2)) {z : ℂ | -(2 * tipLambda.re) < z.re ∧ z.im < 0} := by
      let z₀ : ℂ := (g : ℂ) - I
      have hz₀ : z₀ ∈ {z : ℂ | -(2 * tipLambda.re) < z.re ∧ z.im < 0} := by
        simp [z₀]; linarith [tipLambda_re_pos]
      apply (hana_L y₀ hy₀).eqOn_of_preconnected_of_eventuallyEq (hana_L (Real.pi / 2) hpi2)
        hconv_L.isPreconnected hz₀
      have hopen_strip : IsOpen {z : ℂ | -(2 * tipLambda.re) < z.re ∧ z.re < -γ} :=
        (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
      have hz₀_s : z₀ ∈ {z : ℂ | -(2 * tipLambda.re) < z.re ∧ z.re < -γ} := by
        simp [z₀]; exact ⟨by linarith [tipLambda_re_pos], hg_lt⟩
      filter_upwards [hopen_strip.mem_nhds hz₀_s] with z hz
      rw [hΦ_eq_line y₀ hy₀ hz.1 hz.2, hΦ_eq_line (Real.pi / 2) hpi2 hz.1 hz.2]
    rcases lt_trichotomy 0 s.im with him | him | him
    · exact heq_U ⟨hs1, him⟩
    · -- `s.im = 0`, `s ≠ 0`: take limit of `s + (1/(k+1)) * I` using continuity on `{z | -2α < z.re ∧ z ≠ 0}`
      have hopen_Ω : IsOpen {z : ℂ | -(2 * tipLambda.re) < z.re ∧ z ≠ 0} :=
        (isOpen_lt continuous_const continuous_re).inter isOpen_ne
      have hc1 : ContinuousAt (Φ_at y₀) s :=
        ((hdiff_at y₀ hy₀).continuousOn.continuousAt (hopen_Ω.mem_nhds ⟨hs1, hs0⟩))
      have hc2 : ContinuousAt (Φ_at (Real.pi / 2)) s :=
        ((hdiff_at (Real.pi / 2) hpi2).continuousOn.continuousAt (hopen_Ω.mem_nhds ⟨hs1, hs0⟩))
      let seq (k : ℕ) : ℂ := s + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * I
      have hseq : Tendsto seq atTop (𝓝 s) := by
        have h1 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [ofReal_zero, zero_mul, add_zero] using
          tendsto_const_nhds.add (h1.ofReal.mul_const I)
      have hseq_eq (k : ℕ) : Φ_at y₀ (seq k) = Φ_at (Real.pi / 2) (seq k) :=
        heq_U ⟨by simp [seq, hs1], by
          simp only [seq, add_im, ← him, zero_add, mul_I_im, ofReal_re]
          exact div_pos one_pos (by positivity)⟩
      exact tendsto_nhds_unique (hc1.tendsto.comp hseq)
        ((hc2.tendsto.comp hseq).congr fun k => (hseq_eq k).symm)
    · exact heq_L ⟨hs1, him⟩
  -- Uniform polynomial-in-`y` / exponential-in-`y` bounds for `Φ := Φ_at (π/2)` on `Icc g 2.5 ×ℂ {|y| ≥ 1}`
  let Φ : ℂ → ℂ := Φ_at (Real.pi / 2)
  have hΦ_bound : ∃ C_Φ : ℝ, 0 < C_Φ ∧ ∀ σ ∈ Icc g 2.5, ∀ y : ℝ,
      (1 ≤ y → ‖Φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_Φ * y ^ 4 * Real.exp (-Real.pi * y)) ∧
      (y ≤ -1 → ‖Φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_Φ * (-y) ^ 4) := by
    let C_int : ℝ := (2 * C_env) * (24 / (cδ * (2 / Real.pi)) ^ 4) * 2 +
      M_L / (g + 2 * tipLambda.re) + ‖b₀‖
    have hC_int : 0 < C_int := by
      have hg2α : 0 < g + 2 * tipLambda.re := by linarith [tipLambda_re_pos]
      dsimp only [C_int]; positivity
    refine ⟨Real.exp 1 * C_int, by positivity, fun σ hσ y => ?_⟩
    have hσ_gt : -(2 * tipLambda.re) < σ := by linarith [hσ.1, tipLambda_re_pos]
    -- Helper bound on `Φ_at y₀ (σ + y * I)` for any `y₀ ∈ (0, π)` with `0 < s0 ≤ sin y₀` and `1 ≤ |y|`
    have hcore (y₀ : ℝ) (hy₀ : y₀ ∈ Ioo 0 Real.pi) (s0 : ℝ) (hs0 : 0 < s0)
        (hsin_ge : s0 ≤ Real.sin y₀) (hy1 : 1 ≤ |y|) :
        ‖Φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤
          Real.exp (-y * y₀) * ((2 * C_env) * (24 / (cδ * s0) ^ 4) * 2 +
            M_L / (g + 2 * tipLambda.re) + ‖b₀‖) := by
      let s : ℂ := (σ : ℂ) + (y : ℂ) * I
      have hs0' : s ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [s] at this; rw [this, abs_zero] at hy1; linarith
      rw [show Φ s = Φ_at y₀ s from (hΦ_indep y₀ hy₀ (by simp [s, hσ_gt]) hs0').symm]
      dsimp only [Φ_at, Φ_hol]
      -- Bound Term 1 (`Ioi 0`)
      have hT1 : ‖∫ x in Ioi (0 : ℝ), exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * R ((x : ℂ) + (y₀ : ℂ) * I)‖ ≤
          Real.exp (-y * y₀) * ((2 * C_env) * (24 / (cδ * s0) ^ 4) * 2) := by
        have hdom (x : ℝ) (hx : 0 ≤ x) :
            ‖exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * R ((x : ℂ) + (y₀ : ℂ) * I)‖ ≤
              Real.exp (-y * y₀) * ((2 * C_env) * (24 / (cδ * s0) ^ 4)) * Real.exp (-0.5 * x) := by
          rw [norm_mul, norm_exp, show (s * ((x : ℂ) + (y₀ : ℂ) * I)).re = σ * x - y * y₀ by
            simp [s, Complex.mul_re], sub_eq_add_neg, Real.exp_add]
          have hR := hR_super_pos ((x : ℂ) + (y₀ : ℂ) * I) (by simp [hy₀.1.le, hy₀.2.le]) (by simp [hx])
          simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im,
            zero_add] at hR
          have hsin_exp : Real.exp (-(cδ * Real.sin y₀) * Real.exp x) ≤
              Real.exp (-(cδ * s0) * Real.exp x) := by
            apply Real.exp_le_exp.mpr
            rw [neg_mul, neg_mul]
            exact neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_ge hcδ.le)
              (Real.exp_pos x).le)
          have hpow := pow_mul_exp_neg_le (mul_pos hcδ hs0) 4 (Real.exp_pos x).le
          rw [← Real.exp_nat_mul] at hpow
          have h4 : Real.exp ((σ + γ) * x) ≤ Real.exp ((4 : ℕ) * x) * Real.exp (-0.5 * x) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
            have hγ_hi : γ < 0.288 := hγ.2.trans tipDecayExp_bounds.2
            push_cast; nlinarith [hσ.2, hx]
          calc
            Real.exp (σ * x) * Real.exp (-(y * y₀)) * ‖R ((x : ℂ) + (y₀ : ℂ) * I)‖
                ≤ Real.exp (σ * x) * Real.exp (-y * y₀) *
                    (2 * C_env * Real.exp (γ * x) * Real.exp (-(cδ * s0) * Real.exp x)) := by
                  rw [neg_mul]
                  exact mul_le_mul_of_nonneg_left
                    (hR.trans (mul_le_mul_of_nonneg_left hsin_exp (by positivity))) (by positivity)
            _ = Real.exp (-y * y₀) * (2 * C_env) *
                  (Real.exp ((σ + γ) * x) * Real.exp (-(cδ * s0) * Real.exp x)) := by
                  rw [show Real.exp (σ * x) * Real.exp (-y * y₀) *
                      (2 * C_env * Real.exp (γ * x) * Real.exp (-(cδ * s0) * Real.exp x)) =
                    Real.exp (-y * y₀) * (2 * C_env) *
                      ((Real.exp (σ * x) * Real.exp (γ * x)) * Real.exp (-(cδ * s0) * Real.exp x)) by ring,
                    ← Real.exp_add]; congr 3; ring
            _ ≤ Real.exp (-y * y₀) * (2 * C_env) *
                  ((Real.exp ((4 : ℕ) * x) * Real.exp (-(cδ * s0) * Real.exp x)) * Real.exp (-0.5 * x)) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  calc
                    Real.exp ((σ + γ) * x) * Real.exp (-(cδ * s0) * Real.exp x)
                        ≤ (Real.exp ((4 : ℕ) * x) * Real.exp (-0.5 * x)) * Real.exp (-(cδ * s0) * Real.exp x) :=
                      mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
                    _ = _ := by ring
            _ ≤ Real.exp (-y * y₀) * (2 * C_env) *
                  (((Nat.factorial 4 : ℝ) / (cδ * s0) ^ 4) * Real.exp (-0.5 * x)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (by positivity)
            _ = Real.exp (-y * y₀) * ((2 * C_env) * (24 / (cδ * s0) ^ 4)) * Real.exp (-0.5 * x) := by
                  norm_num [Nat.factorial]; ring
        have hint_dom : IntegrableOn (fun x : ℝ =>
            Real.exp (-y * y₀) * ((2 * C_env) * (24 / (cδ * s0) ^ 4)) * Real.exp (-0.5 * x)) (Ioi 0) :=
          (integrableOn_exp_mul_Ioi (by norm_num : (-0.5 : ℝ) < 0) 0).const_mul _
        have hcont1 : Continuous (fun x : ℝ => exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * R ((x : ℂ) + (y₀ : ℂ) * I)) :=
          (Complex.continuous_exp.comp (continuous_const.mul (continuous_ofReal.add continuous_const))).mul
            (hR_diff.continuous.comp (continuous_ofReal.add continuous_const))
        have hint1 : IntegrableOn (fun x : ℝ => ‖exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * R ((x : ℂ) + (y₀ : ℂ) * I)‖) (Ioi 0) :=
          (hint_dom.mono' hcont1.aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => hdom x (mem_Ioi.mp hx).le)).norm
        refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_ae_restrict hint1 hint_dom
          ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => hdom x (mem_Ioi.mp hx).le)).trans ?_)
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-0.5 : ℝ) < 0) 0]
        norm_num; ring_nf; rfl
      -- Bound Term 2 (`Iic 0`)
      have hT2 : ‖∫ x in Iic (0 : ℝ), exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)‖ ≤
          Real.exp (-y * y₀) * (M_L / (g + 2 * tipLambda.re)) := by
        have hg2α : 0 < g + 2 * tipLambda.re := by linarith [tipLambda_re_pos]
        have hdom (x : ℝ) (hx : x ≤ 0) :
            ‖exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)‖ ≤
              (Real.exp (-y * y₀) * M_L) * Real.exp ((g + 2 * tipLambda.re) * x) := by
          rw [norm_mul, norm_exp, show (s * ((x : ℂ) + (y₀ : ℂ) * I)).re = σ * x - y * y₀ by
            simp [s, Complex.mul_re], sub_eq_add_neg, Real.exp_add, ← neg_mul]
          have h1 := (hleft ((x : ℂ) + (y₀ : ℂ) * I) (by simp [hx])
            (by simp; constructor <;> linarith [hy₀.1, hy₀.2, Real.pi_pos])).2.1
          simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] at h1
          calc
            Real.exp (σ * x) * Real.exp (-y * y₀) * ‖R ((x : ℂ) + (y₀ : ℂ) * I) - b₀‖
                ≤ Real.exp (σ * x) * Real.exp (-y * y₀) * (M_L * Real.exp (2 * tipLambda.re * x)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (Real.exp (-y * y₀) * M_L) * Real.exp ((σ + 2 * tipLambda.re) * x) := by
              rw [show Real.exp (σ * x) * Real.exp (-y * y₀) * (M_L * Real.exp (2 * tipLambda.re * x)) =
                (Real.exp (-y * y₀) * M_L) * (Real.exp (σ * x) * Real.exp (2 * tipLambda.re * x)) by ring,
                ← Real.exp_add]; congr 2; ring
            _ ≤ (Real.exp (-y * y₀) * M_L) * Real.exp ((g + 2 * tipLambda.re) * x) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hσ.1])) (by positivity)
        have hint_dom : IntegrableOn (fun x : ℝ =>
            (Real.exp (-y * y₀) * M_L) * Real.exp ((g + 2 * tipLambda.re) * x)) (Iic 0) :=
          (integrableOn_exp_mul_Iic hg2α 0).const_mul _
        have hcont2 : Continuous (fun x : ℝ => exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)) :=
          (Complex.continuous_exp.comp (continuous_const.mul (continuous_ofReal.add continuous_const))).mul
            ((hR_diff.continuous.comp (continuous_ofReal.add continuous_const)).sub continuous_const)
        have hint2 : IntegrableOn (fun x : ℝ => ‖exp (s * ((x : ℂ) + (y₀ : ℂ) * I)) * (R ((x : ℂ) + (y₀ : ℂ) * I) - b₀)‖) (Iic 0) :=
          (hint_dom.mono' hcont2.aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Iic).mono fun x hx => hdom x (mem_Iic.mp hx))).norm
        refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_ae_restrict hint2 hint_dom
          ((ae_restrict_mem measurableSet_Iic).mono fun x hx => hdom x (mem_Iic.mp hx))).trans ?_)
        rw [integral_const_mul, integral_exp_mul_Iic hg2α 0, mul_zero, Real.exp_zero]
        ring_nf; rfl
      -- Bound Term 3 (`b₀ * exp (s * (y₀ * I)) / s`)
      have hT3 : ‖b₀ * exp (s * ((y₀ : ℂ) * I)) / s‖ ≤ Real.exp (-y * y₀) * ‖b₀‖ := by
        rw [norm_div, norm_mul, norm_exp, show (s * ((y₀ : ℂ) * I)).re = -y * y₀ by
          simp [s, Complex.mul_re]]
        have hs_ge1 : 1 ≤ ‖s‖ := hy1.trans (by simpa [s] using Complex.abs_im_le_norm s)
        exact (div_le_self (by positivity) hs_ge1).trans_eq (mul_comm _ _)
      calc
        ‖_ + _ + _‖ ≤ ‖_‖ + ‖_‖ + ‖_‖ := (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        _ ≤ Real.exp (-y * y₀) * ((2 * C_env) * (24 / (cδ * s0) ^ 4) * 2) +
            Real.exp (-y * y₀) * (M_L / (g + 2 * tipLambda.re)) +
            Real.exp (-y * y₀) * ‖b₀‖ := add_le_add (add_le_add hT1 hT2) hT3
        _ = _ := by ring
    -- Jordan inequality: `2 / π * t ≤ sin t` for `t ∈ [0, π/2]`
    have hjordan {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) : (2 / Real.pi) * t ≤ Real.sin t :=
      Real.mul_le_sin ht0 ht1
    constructor
    · intro hy1
      let y₀ : ℝ := Real.pi - 1 / y
      have hy0_pos : 0 < 1 / y := by positivity
      have hy0_le1 : 1 / y ≤ 1 := div_le_one_of_le₀ hy1 (by linarith)
      have hy₀_mem : y₀ ∈ Ioo 0 Real.pi := ⟨by dsimp [y₀]; linarith [Real.pi_gt_three], by dsimp [y₀]; linarith⟩
      have hsin_y₀ : (2 / Real.pi) / y ≤ Real.sin y₀ := by
        dsimp only [y₀]
        rw [Real.sin_pi_sub]
        have := hjordan hy0_pos.le (by linarith [Real.pi_gt_three])
        simpa [div_eq_mul_inv, mul_assoc] using this
      have hc := hcore y₀ hy₀_mem ((2 / Real.pi) / y) (by positivity) hsin_y₀
        (by rw [abs_of_pos (by linarith)]; exact hy1)
      have hexp_eq : Real.exp (-y * y₀) = Real.exp 1 * Real.exp (-Real.pi * y) := by
        rw [← Real.exp_add]; congr 1; dsimp [y₀]; field_simp [(by linarith : y ≠ 0)]; ring
      rw [hexp_eq] at hc
      have hy4_ge1 : (1 : ℝ) ≤ y ^ 4 := one_le_pow₀ hy1
      have hdiv_pow : (24 : ℝ) / (cδ * ((2 / Real.pi) / y)) ^ 4 =
          (24 / (cδ * (2 / Real.pi)) ^ 4) * y ^ 4 := by
        have hne1 : cδ ≠ 0 := hcδ.ne'
        have hne2 : (2 / Real.pi : ℝ) ≠ 0 := by positivity
        have hne3 : y ≠ 0 := by linarith
        field_simp [hne1, hne2, hne3]
      rw [hdiv_pow] at hc
      have hmid : (2 * C_env) * ((24 / (cδ * (2 / Real.pi)) ^ 4) * y ^ 4) * 2 +
          M_L / (g + 2 * tipLambda.re) + ‖b₀‖ ≤ C_int * y ^ 4 := by
        have hg2α : 0 < g + 2 * tipLambda.re := by linarith [tipLambda_re_pos]
        dsimp only [C_int]
        nlinarith [div_nonneg hM_L.le hg2α.le, norm_nonneg b₀]
      calc
        ‖Φ ((σ : ℂ) + (y : ℂ) * I)‖
            ≤ Real.exp 1 * Real.exp (-Real.pi * y) * (C_int * y ^ 4) :=
          hc.trans (mul_le_mul_of_nonneg_left hmid (by positivity))
        _ = Real.exp 1 * C_int * y ^ 4 * Real.exp (-Real.pi * y) := by ring
    · intro hy1
      let m : ℝ := -y
      have hm1 : 1 ≤ m := by dsimp [m]; linarith
      let y₀ : ℝ := 1 / m
      have hy0_pos : 0 < y₀ := by dsimp [y₀]; positivity
      have hy0_le1 : y₀ ≤ 1 := by dsimp [y₀]; exact div_le_one_of_le₀ hm1 (by linarith)
      have hy₀_mem : y₀ ∈ Ioo 0 Real.pi := ⟨hy0_pos, by linarith [Real.pi_gt_three]⟩
      have hsin_y₀ : (2 / Real.pi) / m ≤ Real.sin y₀ := by
        have := hjordan hy0_pos.le (by linarith [Real.pi_gt_three])
        simpa [y₀, div_eq_mul_inv, mul_assoc] using this
      have hc := hcore y₀ hy₀_mem ((2 / Real.pi) / m) (by positivity) hsin_y₀
        (by rw [abs_of_neg (by linarith)]; exact hm1)
      have hexp_eq : Real.exp (-y * y₀) = Real.exp 1 := by
        congr 1; dsimp [y₀, m]
        have hyne : y ≠ 0 := by linarith
        field_simp [hyne]
      rw [hexp_eq] at hc
      have hm4_ge1 : (1 : ℝ) ≤ m ^ 4 := one_le_pow₀ hm1
      have hdiv_pow : (24 : ℝ) / (cδ * ((2 / Real.pi) / m)) ^ 4 =
          (24 / (cδ * (2 / Real.pi)) ^ 4) * m ^ 4 := by
        have hne1 : cδ ≠ 0 := hcδ.ne'
        have hne2 : (2 / Real.pi : ℝ) ≠ 0 := by positivity
        have hne3 : m ≠ 0 := by linarith
        field_simp [hne1, hne2, hne3]
      rw [hdiv_pow] at hc
      have hmid : (2 * C_env) * ((24 / (cδ * (2 / Real.pi)) ^ 4) * m ^ 4) * 2 +
          M_L / (g + 2 * tipLambda.re) + ‖b₀‖ ≤ C_int * m ^ 4 := by
        have hg2α : 0 < g + 2 * tipLambda.re := by linarith [tipLambda_re_pos]
        dsimp only [C_int]
        nlinarith [div_nonneg hM_L.le hg2α.le, norm_nonneg b₀]
      calc
        ‖Φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp 1 * (C_int * m ^ 4) :=
          hc.trans (mul_le_mul_of_nonneg_left hmid (Real.exp_pos _).le)
        _ = Real.exp 1 * C_int * (-y) ^ 4 := by dsimp [m]; ring
  -- Combine `Φ` with `D_denom_lower` and shift vertical line from `g` to `2.5`
  obtain ⟨C_Φ, hC_Φ, hΦ_bd⟩ := hΦ_bound
  obtain ⟨cD0, cD1, hcD0, hcD1, hD_bd⟩ := D_denom_lower hg_gt
  let A_mer (s : ℂ) : ℂ := Φ s / (1 - upperFixedPoint⁻¹ * exp (-s * D))
  have hA_mer_bd (σ : ℝ) (hσ : σ ∈ Icc g 2.5) (y : ℝ) :
      (1 ≤ y → ‖A_mer ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        (C_Φ / cD1) * y ^ 4 * Real.exp (-(tipPeriod.im - Real.pi) * y)) ∧
      (y ≤ -1 → ‖A_mer ((σ : ℂ) + (y : ℂ) * I)‖ ≤ (C_Φ / cD0) * (-y) ^ 4) := by
    let s : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hsre : s.re ∈ Icc g 2.5 := by simpa [s] using hσ
    constructor
    · intro hy1
      have h1 := (hΦ_bd σ hσ y).1 hy1
      have h2 := (hD_bd s hsre).2 (by simp [s]; linarith)
      simp only [s, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] at h2
      rw [show A_mer s = Φ s / (1 - upperFixedPoint⁻¹ * exp (-s * D)) from rfl, norm_div]
      calc
        ‖Φ s‖ / ‖1 - upperFixedPoint⁻¹ * exp (-s * D)‖
            ≤ (C_Φ * y ^ 4 * Real.exp (-Real.pi * y)) / (cD1 * Real.exp (y * D.im)) :=
          div_le_div₀ (by positivity) h1 (by positivity) h2
        _ = (C_Φ / cD1) * y ^ 4 * Real.exp (-(tipPeriod.im - Real.pi) * y) := by
          have hex : Real.exp (-Real.pi * y) / Real.exp (y * D.im) =
              Real.exp (-(tipPeriod.im - Real.pi) * y) := by
            rw [← Real.exp_sub]; congr 1
            have hDim : D.im = tipPeriod.im - 2 * Real.pi := by simp [D, fullTurn]
            rw [hDim]; ring
          calc
            _ = (C_Φ / cD1) * y ^ 4 * (Real.exp (-Real.pi * y) / Real.exp (y * D.im)) := by ring
            _ = _ := by rw [hex]
    · intro hy1
      have h1 := (hΦ_bd σ hσ y).2 hy1
      have h2 := (hD_bd s hsre).1
      rw [show A_mer s = Φ s / (1 - upperFixedPoint⁻¹ * exp (-s * D)) from rfl, norm_div]
      calc
        ‖Φ s‖ / ‖1 - upperFixedPoint⁻¹ * exp (-s * D)‖
            ≤ (C_Φ * (-y) ^ 4) / cD0 := div_le_div₀ (by positivity) h1 hcD0 h2
        _ = (C_Φ / cD0) * (-y) ^ 4 := by ring
  -- Integral bound on `Re s = 2.5` (independent of `x` and `y₁ ∈ [1, 4]`)
  let σ_hi : ℝ := 2.5
  have hdecay_25 : ∃ M : ℝ, 0 < M ∧
      Integrable (fun y : ℝ =>
        (if 0 ≤ y then Real.exp (4 * y) else Real.exp y) * ‖A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖) ∧
      (2 * Real.pi)⁻¹ * (∫ y : ℝ,
        (if 0 ≤ y then Real.exp (4 * y) else Real.exp y) * ‖A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖) ≤ M := by
    have hcontA : Continuous (fun y : ℝ => ‖A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖) := by
      have h25_gt : -(2 * tipLambda.re) < σ_hi := by dsimp [σ_hi]; linarith [tipLambda_re_pos]
      have hΦ_diff_pi2 := hΦ_hol_diff (Real.pi / 2) ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
      have hcont_line : Continuous (fun y : ℝ => A_mer ((σ_hi : ℂ) + (y : ℂ) * I)) := by
        refine Continuous.div ?_ ?_ fun y => ?_
        · refine (hΦ_diff_pi2.continuousOn.comp_continuous (by fun_prop) fun y => by
            change -(2 * tipLambda.re) < ((σ_hi : ℂ) + (y : ℂ) * I).re; simp [h25_gt]).add ?_
          exact ((continuous_const.mul (Complex.continuous_exp.comp
            ((continuous_const.add (continuous_ofReal.mul continuous_const)).mul continuous_const))).div
            (continuous_const.add (continuous_ofReal.mul continuous_const)) fun y h => by
            have := congrArg Complex.re h; simp [σ_hi] at this; norm_num at this)
        · exact continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
            ((continuous_const.add (continuous_ofReal.mul continuous_const)).neg.mul continuous_const)))
        · exact norm_pos_iff.mp (hcD0.trans_le (hD_bd _ (by
            simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
            exact ⟨by dsimp [σ_hi]; linarith, le_rfl⟩)).1)
      exact hcont_line.norm
    obtain ⟨B_comp, hB_comp⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-1 : ℝ) 1) hcontA.continuousOn
    let C_top : ℝ := max (max (Real.exp 4 * (|B_comp| + 1)) (C_Φ / cD1 * (24 / (0.3 : ℝ) ^ 4)))
      (C_Φ / cD0 * (24 / (0.5 : ℝ) ^ 4))
    have hC_top : 0 < C_top := lt_of_lt_of_le (by positivity)
      ((le_max_left _ _).trans (le_max_left _ _))
    have hint_env : Integrable (fun y : ℝ =>
        (if 0 ≤ y then Real.exp (4 * y) else Real.exp y) * ‖A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖) := by
      apply ((integrable_exp_tail (by norm_num : (0 : ℝ) < 0.4)).const_mul (C_top * Real.exp 0.4)).mono'
      · have hm1 : Measurable (fun y : ℝ => if 0 ≤ y then Real.exp (4 * y) else Real.exp y) :=
          Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)
        exact (hm1.mul hcontA.measurable).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
        have h25_mem : σ_hi ∈ Icc g 2.5 := ⟨by dsimp [σ_hi]; linarith, le_rfl⟩
        rcases le_or_gt 1 y with hy1 | hy1
        · rw [if_pos (by linarith)]
          have hA := (hA_mer_bd σ_hi h25_mem y).1 hy1
          have hK := tipPeriod_bounds.2.1
          have hgap : (0.7 : ℝ) ≤ tipPeriod.im - Real.pi - 4 := by linarith [Real.pi_lt_d6]
          have hpow := pow_mul_exp_neg_le (by norm_num : (0 : ℝ) < 0.3) 4 (by linarith : 0 ≤ y)
          rw [abs_of_pos (by linarith)]
          calc
            Real.exp (4 * y) * ‖A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖
                ≤ Real.exp (4 * y) * ((C_Φ / cD1) * y ^ 4 * Real.exp (-(tipPeriod.im - Real.pi) * y)) :=
              mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
            _ = (C_Φ / cD1) * (y ^ 4 * Real.exp (-(tipPeriod.im - Real.pi - 4) * y)) := by
              rw [show Real.exp (4 * y) * ((C_Φ / cD1) * y ^ 4 * Real.exp (-(tipPeriod.im - Real.pi) * y)) =
                (C_Φ / cD1) * (y ^ 4 * (Real.exp (4 * y) * Real.exp (-(tipPeriod.im - Real.pi) * y))) by ring,
                ← Real.exp_add]; congr 3; ring
            _ ≤ (C_Φ / cD1) * (y ^ 4 * Real.exp (-0.3 * y) * Real.exp (-0.4 * y)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [mul_assoc, ← Real.exp_add]
              apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
            _ ≤ (C_Φ / cD1) * ((24 / (0.3 : ℝ) ^ 4) * Real.exp (-0.4 * y)) := by
              apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le) (by positivity)
              simpa [Nat.factorial] using hpow
            _ ≤ C_top * Real.exp 0.4 * Real.exp (-0.4 * y) := by
              have hle : C_Φ / cD1 * (24 / (0.3 : ℝ) ^ 4) ≤ C_top :=
                (le_max_right _ _).trans (le_max_left _ _)
              have he1 : 1 ≤ Real.exp 0.4 := Real.one_le_exp (by norm_num)
              have hle' : C_Φ / cD1 * (24 / (0.3 : ℝ) ^ 4) ≤ C_top * Real.exp 0.4 :=
                hle.trans (le_mul_of_one_le_right hC_top.le he1)
              have hmul := mul_le_mul_of_nonneg_right hle' (Real.exp_pos (-0.4 * y)).le
              linarith
        rcases le_or_gt y (-1) with hy2 | hy2
        · rw [if_neg (by linarith)]
          have hA := (hA_mer_bd σ_hi h25_mem y).2 hy2
          have hpow := pow_mul_exp_neg_le (by norm_num : (0 : ℝ) < 0.5) 4 (by linarith : 0 ≤ -y)
          rw [abs_of_neg (by linarith)]
          calc
            Real.exp y * ‖A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖
                ≤ Real.exp y * ((C_Φ / cD0) * (-y) ^ 4) := mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
            _ = (C_Φ / cD0) * ((-y) ^ 4 * Real.exp (-0.5 * (-y)) * Real.exp (-0.5 * (-y))) := by
              rw [mul_assoc, ← Real.exp_add, show -0.5 * -y + -0.5 * -y = y by ring]; ring
            _ ≤ (C_Φ / cD0) * ((24 / (0.5 : ℝ) ^ 4) * Real.exp (-0.4 * (-y))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul (by simpa [Nat.factorial] using hpow)
                (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
            _ ≤ C_top * Real.exp 0.4 * Real.exp (-0.4 * (-y)) := by
              have hle : C_Φ / cD0 * (24 / (0.5 : ℝ) ^ 4) ≤ C_top := le_max_right _ _
              have he1 : 1 ≤ Real.exp 0.4 := Real.one_le_exp (by norm_num)
              have hle' : C_Φ / cD0 * (24 / (0.5 : ℝ) ^ 4) ≤ C_top * Real.exp 0.4 :=
                hle.trans (le_mul_of_one_le_right hC_top.le he1)
              have hmul := mul_le_mul_of_nonneg_right hle' (Real.exp_pos (-0.4 * (-y))).le
              linarith
        · have hy_mem : y ∈ Icc (-1 : ℝ) 1 := ⟨hy2.le, hy1.le⟩
          have hAn : ‖A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖ ≤ |B_comp| + 1 := by
            have := hB_comp y hy_mem
            rw [Real.norm_of_nonneg (norm_nonneg _)] at this
            linarith [le_abs_self B_comp]
          have hfac : (if 0 ≤ y then Real.exp (4 * y) else Real.exp y) ≤ Real.exp 4 := by
            split_ifs <;> exact Real.exp_le_exp.mpr (by linarith)
          have hexp_ge : 1 ≤ Real.exp 0.4 * Real.exp (-0.4 * |y|) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            have : |y| ≤ 1 := abs_le.mpr hy_mem
            linarith
          calc
            (if 0 ≤ y then Real.exp (4 * y) else Real.exp y) * ‖A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖
                ≤ Real.exp 4 * (|B_comp| + 1) := mul_le_mul hfac hAn (norm_nonneg _) (Real.exp_pos _).le
            _ ≤ C_top := (le_max_left _ _).trans (le_max_left _ _)
            _ ≤ C_top * (Real.exp 0.4 * Real.exp (-0.4 * |y|)) := le_mul_of_one_le_right hC_top.le hexp_ge
            _ = C_top * Real.exp 0.4 * Real.exp (-0.4 * |y|) := by ring
    let M : ℝ := max ((2 * Real.pi)⁻¹ * ∫ y : ℝ,
      (if 0 ≤ y then Real.exp (4 * y) else Real.exp y) * ‖A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖) 1
    exact ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hint_env, le_max_left _ _⟩
  obtain ⟨M, hM_pos, hint_env, hM_le⟩ := hdecay_25
  refine ⟨M, hM_pos, fun x y₁ hy₁ => ?_⟩
  let v : ℂ := (x : ℂ) + (y₁ : ℂ) * I
  -- Contour shift from `Re s = g` to `Re s = 2.5` for `G_v s = exp (-s * v) * A_mer s`
  let h_v (s : ℂ) : ℂ :=
    b₀ * exp (s * (((Real.pi / 2 : ℝ) : ℂ) * I - v)) - a₀ * (1 - upperFixedPoint⁻¹ * exp (-s * D))
  have hh_v0 : h_v 0 = 0 := by
    simp only [h_v, zero_mul, exp_zero, mul_one, neg_zero]
    dsimp only [b₀]; ring
  have hh_v_diff : Differentiable ℂ h_v := by
    dsimp only [h_v]; fun_prop
  let E_v (s : ℂ) : ℂ :=
    (exp (-s * v) * Φ_hol (Real.pi / 2) s + dslope h_v 0 s) / (1 - upperFixedPoint⁻¹ * exp (-s * D)) +
      a₀ / (s - 10)
  have hE_v_eq {s : ℂ} (hs : s ≠ 0) (hsre : s.re ∈ Icc g 2.5) :
      E_v s = exp (-s * v) * A_mer s - poleKernel a₀ s := by
    let denom : ℂ := 1 - upperFixedPoint⁻¹ * exp (-s * D)
    have hden : denom ≠ 0 := norm_pos_iff.mp (hcD0.trans_le (hD_bd s hsre).1)
    have hs10 : s - 10 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hsre.2]
    change (exp (-s * v) * Φ_hol (Real.pi / 2) s + dslope h_v 0 s) / denom + a₀ / (s - 10) =
      exp (-s * v) * ((Φ_hol (Real.pi / 2) s + b₀ * exp (s * (((Real.pi / 2 : ℝ) : ℂ) * I)) / s) / denom) -
        (a₀ / s - a₀ / (s - 10))
    have hdsl : dslope h_v 0 s =
        (b₀ * (exp (-s * v) * exp (s * (((Real.pi / 2 : ℝ) : ℂ) * I))) - a₀ * denom) / s := by
      rw [dslope_of_ne h_v hs, slope_def_field, hh_v0, sub_zero, sub_zero]
      dsimp only [h_v, denom]
      rw [← exp_add, show s * (((Real.pi / 2 : ℝ) : ℂ) * I - v) =
        -s * v + s * (((Real.pi / 2 : ℝ) : ℂ) * I) by ring]
    rw [hdsl]
    field_simp [hs, hden, hs10]
    ring
  have hE_v_diff : DifferentiableOn ℂ E_v (Icc g 2.5 ×ℂ univ) := by
    have hpi2 : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    have hdΦ := hΦ_hol_diff (Real.pi / 2) hpi2
    have hdv_all : Differentiable ℂ (dslope h_v 0) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := univ) (c := 0) univ_mem).mpr
        hh_v_diff.differentiableOn)
    intro s hs
    have hsre : s.re ∈ Icc g 2.5 := hs.1
    have hden : (1 : ℂ) - upperFixedPoint⁻¹ * exp (-s * D) ≠ 0 :=
      norm_pos_iff.mp (hcD0.trans_le (hD_bd s hsre).1)
    have hs10 : s - 10 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hsre.2]
    have h1 : DifferentiableWithinAt ℂ (fun z : ℂ => exp (-z * v) * Φ_hol (Real.pi / 2) z)
        (Icc g 2.5 ×ℂ univ) s := by
      have ha : DifferentiableAt ℂ (fun z : ℂ => exp (-z * v)) s := by fun_prop
      have hb : DifferentiableWithinAt ℂ (Φ_hol (Real.pi / 2)) (Icc g 2.5 ×ℂ univ) s :=
        (hdΦ s (by change -(2 * tipLambda.re) < s.re; linarith [hsre.1, tipLambda_re_pos])).mono fun z hz => by
          change -(2 * tipLambda.re) < z.re; linarith [hz.1.1, tipLambda_re_pos]
      exact ha.differentiableWithinAt.mul hb
    have h2 : DifferentiableAt ℂ (dslope h_v 0) s := hdv_all s
    have h3 : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) - upperFixedPoint⁻¹ * exp (-z * D)) s := by
      fun_prop
    have h4 : DifferentiableAt ℂ (fun z : ℂ => a₀ / (z - 10)) s :=
      (differentiableAt_const a₀).div (differentiableAt_id.sub_const 10) hs10
    exact ((h1.add h2.differentiableWithinAt).div h3.differentiableWithinAt hden).add
      h4.differentiableWithinAt
  have hE_v_bd : ∃ C_E : ℝ, ∀ σ ∈ Icc g 2.5, ∀ y : ℝ,
      ‖E_v ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_E / (1 + y ^ 2) := by
    have hcomp : IsCompact (Icc g 2.5 ×ℂ Icc (-1 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨B_E, hB_E⟩ := hcomp.exists_bound_of_continuousOn
      (hE_v_diff.continuousOn.mono fun z hz => ⟨hz.1, trivial⟩)
    let Ex : ℝ := max (Real.exp (-g * x)) (Real.exp (-2.5 * x))
    have hEx_pos : 0 < Ex := lt_max_of_lt_left (Real.exp_pos _)
    have hEx_ge (σ : ℝ) (hσ : σ ∈ Icc g 2.5) : Real.exp (-σ * x) ≤ Ex := by
      rcases le_total 0 x with hx | hx
      · exact (Real.exp_le_exp.mpr (by nlinarith [hσ.1])).trans (le_max_left _ _)
      · exact (Real.exp_le_exp.mpr (by nlinarith [hσ.2])).trans (le_max_right _ _)
    let C_tail1 : ℝ := Ex * (C_Φ / cD1) * (1440 / (0.7 : ℝ) ^ 6)
    let C_tail2 : ℝ := Ex * (C_Φ / cD0) * 1440
    let C_E : ℝ := 2 * (|B_E| + 1) + (C_tail1 + C_tail2) + 20 * ‖a₀‖
    refine ⟨C_E, fun σ hσ y => ?_⟩
    let s : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hsre : s.re ∈ Icc g 2.5 := by simpa [s] using hσ
    rcases le_or_gt 1 |y| with hy1 | hy1
    · have hs0 : s ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [s] at this; rw [this, abs_zero] at hy1; linarith
      have hs10 : s - 10 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [s] at this; linarith [hσ.2]
      rw [hE_v_eq hs0 hsre]
      have hpole_bd : ‖poleKernel a₀ s‖ ≤ (20 * ‖a₀‖) / (1 + y ^ 2) := by
        rw [poleKernel_eq a₀ hs0 hs10, norm_div, norm_mul, norm_neg, norm_ofNat, norm_mul]
        have hy_sq1 : ‖s‖ ≥ |y| := by simpa [s] using Complex.abs_im_le_norm s
        have hy_sq2 : ‖s - 10‖ ≥ |y| := by
          have := Complex.abs_im_le_norm (s - 10)
          rwa [sub_im, show (10 : ℂ).im = 0 from by norm_num, sub_zero,
            show s.im = y by simp [s]] at this
        have h1y2 : (1 + y ^ 2) / 2 ≤ ‖s‖ * ‖s - 10‖ := by
          have hy2 : 1 ≤ y ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hy1
          have hmul := mul_le_mul hy_sq1 hy_sq2 (abs_nonneg y) (norm_nonneg s)
          rw [← sq, sq_abs] at hmul
          linarith
        calc
          10 * ‖a₀‖ / (‖s‖ * ‖s - 10‖) ≤ 10 * ‖a₀‖ / ((1 + y ^ 2) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h1y2
          _ = 20 * ‖a₀‖ / (1 + y ^ 2) := by
            have h1y_ne : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
            field_simp [h1y_ne]; ring
      have hexp_v : ‖exp (-s * v)‖ = Real.exp (-σ * x) * Real.exp (y * y₁) := by
        rw [norm_exp, ← Real.exp_add]; congr 1
        simp [s, v, Complex.mul_re]
      have hG_bd : ‖exp (-s * v) * A_mer s‖ ≤ (C_tail1 + C_tail2) / (1 + y ^ 2) := by
        rw [norm_mul, hexp_v]
        rcases le_total 0 y with hy0 | hy0
        · have hy_ge1 : 1 ≤ y := by rwa [abs_of_nonneg hy0] at hy1
          have hA := (hA_mer_bd σ hσ y).1 hy_ge1
          have hgap : (0.7 : ℝ) ≤ tipPeriod.im - Real.pi - y₁ := by
            linarith [tipPeriod_bounds.2.1, Real.pi_lt_d6, hy₁.2]
          have hpow := pow_mul_exp_neg_le (by norm_num : (0 : ℝ) < 0.7) 6 hy0
          have hy2_le : 1 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith
          have hfac : y ^ 4 * Real.exp (-0.7 * y) ≤ (1440 / (0.7 : ℝ) ^ 6) / (1 + y ^ 2) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + y ^ 2)]
            calc
              y ^ 4 * Real.exp (-0.7 * y) * (1 + y ^ 2) ≤ y ^ 4 * Real.exp (-0.7 * y) * (2 * y ^ 2) :=
                mul_le_mul_of_nonneg_left hy2_le (by positivity)
              _ = 2 * (y ^ 6 * Real.exp (-0.7 * y)) := by ring
              _ ≤ 2 * ((Nat.factorial 6 : ℝ) / (0.7 : ℝ) ^ 6) :=
                mul_le_mul_of_nonneg_left hpow (by norm_num)
              _ = 1440 / (0.7 : ℝ) ^ 6 := by norm_num [Nat.factorial]
          have h1 : Real.exp (-σ * x) * Real.exp (y * y₁) * ‖A_mer s‖ ≤
              Ex * (C_Φ / cD1) * (y ^ 4 * Real.exp (-0.7 * y)) := by
            calc
              Real.exp (-σ * x) * Real.exp (y * y₁) * ‖A_mer s‖
                  ≤ Ex * Real.exp (y * y₁) *
                      ((C_Φ / cD1) * y ^ 4 * Real.exp (-(tipPeriod.im - Real.pi) * y)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hEx_ge σ hσ) (Real.exp_pos _).le) hA
                  (norm_nonneg _) (by positivity)
              _ = Ex * (C_Φ / cD1) * (y ^ 4 * (Real.exp (y * y₁) * Real.exp (-(tipPeriod.im - Real.pi) * y))) := by ring
              _ = Ex * (C_Φ / cD1) * (y ^ 4 * Real.exp (-(tipPeriod.im - Real.pi - y₁) * y)) := by
                rw [← Real.exp_add]; congr 3; ring
              _ ≤ Ex * (C_Φ / cD1) * (y ^ 4 * Real.exp (-0.7 * y)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)) (by positivity)
          calc
            Real.exp (-σ * x) * Real.exp (y * y₁) * ‖A_mer s‖
                ≤ Ex * (C_Φ / cD1) * ((1440 / (0.7 : ℝ) ^ 6) / (1 + y ^ 2)) :=
              h1.trans (mul_le_mul_of_nonneg_left hfac (by positivity))
            _ = C_tail1 / (1 + y ^ 2) := by dsimp [C_tail1]; ring
            _ ≤ (C_tail1 + C_tail2) / (1 + y ^ 2) :=
              div_le_div_of_nonneg_right (by dsimp [C_tail2]; linarith [show 0 ≤ C_tail2 by dsimp [C_tail2]; positivity]) (by positivity)
        · have hy_le : y ≤ -1 := by
            have := abs_of_nonpos hy0; linarith
          have hA := (hA_mer_bd σ hσ y).2 hy_le
          have hpow := pow_mul_exp_neg_le zero_lt_one 6 (by linarith : 0 ≤ -y)
          have hy2_le : 1 + y ^ 2 ≤ 2 * (-y) ^ 2 := by nlinarith
          have hfac : (-y) ^ 4 * Real.exp (-1 * (-y)) ≤ 1440 / (1 + y ^ 2) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + y ^ 2)]
            calc
              (-y) ^ 4 * Real.exp (-1 * (-y)) * (1 + y ^ 2) ≤ (-y) ^ 4 * Real.exp (-1 * (-y)) * (2 * (-y) ^ 2) :=
                mul_le_mul_of_nonneg_left hy2_le (by positivity)
              _ = 2 * ((-y) ^ 6 * Real.exp (-1 * (-y))) := by ring
              _ ≤ 2 * ((Nat.factorial 6 : ℝ) / (1 : ℝ) ^ 6) :=
                mul_le_mul_of_nonneg_left hpow (by norm_num)
              _ = 1440 := by norm_num [Nat.factorial]
          have h1 : Real.exp (-σ * x) * Real.exp (y * y₁) * ‖A_mer s‖ ≤
              Ex * (C_Φ / cD0) * ((-y) ^ 4 * Real.exp (-1 * (-y))) := by
            have hy1_exp : Real.exp (y * y₁) ≤ Real.exp (-1 * (-y)) :=
              Real.exp_le_exp.mpr (by nlinarith [hy₁.1])
            calc
              Real.exp (-σ * x) * Real.exp (y * y₁) * ‖A_mer s‖
                  ≤ Ex * Real.exp (-1 * (-y)) * ((C_Φ / cD0) * (-y) ^ 4) :=
                mul_le_mul (mul_le_mul (hEx_ge σ hσ) hy1_exp (Real.exp_pos _).le hEx_pos.le) hA
                  (norm_nonneg _) (by positivity)
              _ = Ex * (C_Φ / cD0) * ((-y) ^ 4 * Real.exp (-1 * (-y))) := by ring
          calc
            Real.exp (-σ * x) * Real.exp (y * y₁) * ‖A_mer s‖
                ≤ Ex * (C_Φ / cD0) * (1440 / (1 + y ^ 2)) :=
              h1.trans (mul_le_mul_of_nonneg_left hfac (by positivity))
            _ = C_tail2 / (1 + y ^ 2) := by dsimp [C_tail2]; ring
            _ ≤ (C_tail1 + C_tail2) / (1 + y ^ 2) :=
              div_le_div_of_nonneg_right (by linarith [show 0 ≤ C_tail1 by dsimp [C_tail1]; positivity]) (by positivity)
      calc
        ‖exp (-s * v) * A_mer s - poleKernel a₀ s‖
            ≤ ‖exp (-s * v) * A_mer s‖ + ‖poleKernel a₀ s‖ := norm_sub_le _ _
        _ ≤ (C_tail1 + C_tail2) / (1 + y ^ 2) + (20 * ‖a₀‖) / (1 + y ^ 2) := add_le_add hG_bd hpole_bd
        _ = ((C_tail1 + C_tail2) + 20 * ‖a₀‖) / (1 + y ^ 2) := (add_div _ _ _).symm
        _ ≤ C_E / (1 + y ^ 2) :=
          div_le_div_of_nonneg_right (by dsimp [C_E]; linarith [abs_nonneg B_E]) (by positivity)
    · have hy_mem : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy1.le
      have hB : ‖E_v s‖ ≤ |B_E| + 1 :=
        (hB_E s ⟨hsre, by simpa [s] using hy_mem⟩).trans (by linarith [le_abs_self B_E])
      have hy2 : 1 + y ^ 2 ≤ 2 := by nlinarith [hy_mem.1, hy_mem.2]
      calc
        ‖E_v s‖ ≤ (2 * (|B_E| + 1)) / (1 + y ^ 2) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + y ^ 2)]
          nlinarith [norm_nonneg (E_v s)]
        _ ≤ C_E / (1 + y ^ 2) :=
          div_le_div_of_nonneg_right (by
            dsimp [C_E]
            have h1 : 0 ≤ C_tail1 := by dsimp [C_tail1]; positivity
            have h2 : 0 ≤ C_tail2 := by dsimp [C_tail2]; positivity
            linarith [norm_nonneg a₀]) (by positivity)
  obtain ⟨C_E, hCE⟩ := hE_v_bd
  have hshift_eq := vertical_line_integrals_equal (by linarith : g ≤ 2.5) hE_v_diff hCE
  -- Evaluate LHS (`Re s = g`) via `fourier_inversion_vertical`
  have hL_eval : (∫ y : ℝ, E_v ((g : ℂ) + (y : ℂ) * I)) = (2 * Real.pi : ℂ) * Q₁ v := by
    have hpt (y : ℝ) : E_v ((g : ℂ) + (y : ℂ) * I) =
        exp (-((g : ℂ) + (y : ℂ) * I) * v) * A_mer ((g : ℂ) + (y : ℂ) * I) -
          poleKernel a₀ ((g : ℂ) + (y : ℂ) * I) := by
      have hs0 : (g : ℂ) + (y : ℂ) * I ≠ 0 := fun h =>
        hg_neg.ne (by simpa using congrArg Complex.re h)
      exact hE_v_eq hs0 (by simp; linarith)
    simp_rw [hpt]
    have hy₁_gap : y₁ ∈ Ioo 0 (tipPeriod.im - Real.pi) :=
      ⟨by linarith [hy₁.1], by linarith [hy₁.2, tipPeriod_bounds.2.1, Real.pi_lt_d6]⟩
    have hiF := hFg_gap.integrable hFg_diff.continuous (Ioo_subset_Icc_self hy₁_gap)
    have hiFF := line_fourier_integrable hFg_diff hy₁_gap hFg_gap
    have hA_eq (y : ℝ) :
        exp (-((g : ℂ) + (y : ℂ) * I) * v) * A_mer ((g : ℂ) + (y : ℂ) * I) =
          exp (-((g : ℂ) * v)) * (exp (-((y : ℂ) * (x : ℂ)) * I) *
            𝓕 (lineAt F_g y₁) (-y / (2 * Real.pi))) := by
      let ξ : ℝ := -y / (2 * Real.pi)
      have hξ : -(2 * Real.pi * ξ) = y := by dsimp [ξ]; field_simp [Real.two_pi_pos.ne']
      let s : ℂ := (g : ℂ) + (y : ℂ) * I
      have hden : (1 : ℂ) - upperFixedPoint⁻¹ * exp (-s * D) ≠ 0 :=
        norm_pos_iff.mp (hcD0.trans_le (hD_bd s (by simp [s]; linarith)).1)
      have hpi2 : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
      have hΦs : Φ s = (1 - upperFixedPoint⁻¹ * exp (-s * D)) * 𝓕 (lineAt F_g 0) ξ := by
        rw [show Φ s = Φ_at (Real.pi / 2) s from rfl,
          hΦ_eq_line (Real.pi / 2) hpi2 (by simp [s]; linarith [tipLambda_re_pos]) (by simp [s, hg_lt])]
        have hfr := hfreq_R ξ
        dsimp only at hfr
        rwa [hξ] at hfr
      have hAs : A_mer s = 𝓕 (lineAt F_g 0) ξ := by
        dsimp only [A_mer]; rw [hΦs, mul_div_cancel_left₀ _ hden]
      have hsh := line_fourier_shift hFg_diff hy₁_gap.1.le (hFg_gap.mono le_rfl hy₁_gap.2.le) ξ
      rw [hAs, hsh, sub_zero, show -(2 * Real.pi * ξ) * y₁ = y * y₁ by linear_combination y₁ * hξ,
        ofReal_exp, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
      congr 2; dsimp only [s, v]; push_cast
      linear_combination -(y : ℂ) * (y₁ : ℂ) * Complex.I_sq
    have hiG : Integrable (fun y : ℝ =>
        exp (-((g : ℂ) + (y : ℂ) * I) * v) * A_mer ((g : ℂ) + (y : ℂ) * I)) := by
      simp_rw [hA_eq]
      have hcomp : Integrable (fun y : ℝ => 𝓕 (lineAt F_g y₁) (-y / (2 * Real.pi))) := by
        have hrew : (fun y : ℝ => 𝓕 (lineAt F_g y₁) (-y / (2 * Real.pi))) =
            fun y => 𝓕 (lineAt F_g y₁) ((-(2 * Real.pi)⁻¹) * y) := by
          ext y; congr 1; ring
        rw [hrew]
        exact hiFF.comp_mul_left' (neg_ne_zero.mpr (inv_ne_zero Real.two_pi_pos.ne'))
      apply (hcomp.norm.const_mul ‖exp (-((g : ℂ) * v))‖).mono'
      · have hc : Continuous (fun y : ℝ => exp (-((g : ℂ) * v)) *
            (exp (-((y : ℂ) * (x : ℂ)) * I) * 𝓕 (lineAt F_g y₁) (-y / (2 * Real.pi)))) :=
          continuous_const.mul ((Complex.continuous_exp.comp
            (((continuous_ofReal.mul continuous_const).neg).mul continuous_const)).mul
            ((line_fourier_continuous hiF).comp (continuous_neg.div_const _)))
        exact hc.aestronglyMeasurable
      · filter_upwards with y
        rw [norm_mul, norm_mul, show ‖exp (-((y : ℂ) * (x : ℂ)) * I)‖ = 1 by
          rw [show -((y : ℂ) * (x : ℂ)) * I = ((-(y * x) : ℝ) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I], one_mul]
    have hiP : Integrable (fun y : ℝ => poleKernel a₀ ((g : ℂ) + (y : ℂ) * I)) := by
      have hiE : Integrable (fun y : ℝ => E_v ((g : ℂ) + (y : ℂ) * I)) := by
        have hc : Continuous (fun y : ℝ => E_v ((g : ℂ) + (y : ℂ) * I)) :=
          hE_v_diff.continuousOn.comp_continuous (by fun_prop) fun y => ⟨by simp; linarith, trivial⟩
        exact ((integrable_inv_one_add_sq.const_mul C_E).mono' hc.aestronglyMeasurable
          (Eventually.of_forall fun y => by
            have := hCE g ⟨le_rfl, by linarith⟩ y
            rwa [div_eq_mul_inv] at this))
      have heq : (fun y : ℝ => poleKernel a₀ ((g : ℂ) + (y : ℂ) * I)) =
          fun y : ℝ => exp (-((g : ℂ) + (y : ℂ) * I) * v) * A_mer ((g : ℂ) + (y : ℂ) * I) -
            E_v ((g : ℂ) + (y : ℂ) * I) := by ext y; rw [hpt y]; ring
      rw [heq]; exact hiG.sub hiE
    rw [integral_sub hiG hiP, poleKernel_integral_neg a₀ hg_neg, sub_zero]
    simp_rw [hA_eq, integral_const_mul, ← fourier_inversion_vertical hiF hiFF (lineAt_continuous hFg_diff.continuous y₁) x]
    change exp (-((g : ℂ) * v)) * ((2 * Real.pi : ℂ) * (exp ((g : ℂ) * v) * Q₁ v)) = _
    calc
      exp (-((g : ℂ) * v)) * ((2 * Real.pi : ℂ) * (exp ((g : ℂ) * v) * Q₁ v))
          = (2 * Real.pi : ℂ) * (exp (-((g : ℂ) * v)) * exp ((g : ℂ) * v)) * Q₁ v := by ring
      _ = (2 * Real.pi : ℂ) * Q₁ v := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
  -- Evaluate RHS (`Re s = σ_hi = 2.5`)
  have hdom25 (y : ℝ) : ‖exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖ ≤
      Real.exp (-2.5 * x) * ((if 0 ≤ y then Real.exp (4 * y) else Real.exp y) *
        ‖A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖) := by
    have hre25 : (-((σ_hi : ℂ) + (y : ℂ) * I) * v).re = -2.5 * x + y * y₁ := by
      dsimp only [σ_hi, v]
      rw [neg_mul, neg_re, mul_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
        add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
        add_im, ofReal_im, mul_I_im, ofReal_re, zero_add,
        add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
      ring
    rw [norm_mul, norm_exp, hre25, Real.exp_add, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    split_ifs with hy0
    · exact Real.exp_le_exp.mpr (by nlinarith [hy₁.2])
    · exact Real.exp_le_exp.mpr (by nlinarith [hy₁.1])
  have hpt25 (y : ℝ) : E_v ((σ_hi : ℂ) + (y : ℂ) * I) =
      exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * A_mer ((σ_hi : ℂ) + (y : ℂ) * I) -
        poleKernel a₀ ((σ_hi : ℂ) + (y : ℂ) * I) := by
    have hs0 : (σ_hi : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [σ_hi] at this; norm_num at this
    exact hE_v_eq hs0 (by
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      exact ⟨by dsimp [σ_hi]; linarith, le_rfl⟩)
  have hcE25 : Continuous (fun y : ℝ => E_v ((σ_hi : ℂ) + (y : ℂ) * I)) :=
    hE_v_diff.continuousOn.comp_continuous (continuous_const.add (continuous_ofReal.mul continuous_const))
      fun y => ⟨by
        change ((σ_hi : ℂ) + (y : ℂ) * I).re ∈ Icc g 2.5
        simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
        exact ⟨by dsimp [σ_hi]; linarith, le_rfl⟩, trivial⟩
  have hcG25 : Continuous (fun y : ℝ =>
      exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * A_mer ((σ_hi : ℂ) + (y : ℂ) * I)) := by
    have hcP : Continuous (fun y : ℝ => poleKernel a₀ ((σ_hi : ℂ) + (y : ℂ) * I)) := by
      unfold poleKernel
      refine (continuous_const.div (continuous_const.add (continuous_ofReal.mul continuous_const)) fun y h => by
        have hre : σ_hi = 0 := by simpa [add_re, mul_I_re] using congrArg Complex.re h
        dsimp [σ_hi] at hre; norm_num at hre).sub
        (continuous_const.div ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const)
          fun y h => by
            have hre : σ_hi - 10 = 0 := by simpa [sub_re, add_re, mul_I_re] using congrArg Complex.re h
            dsimp [σ_hi] at hre; norm_num at hre)
    have heq : (fun y : ℝ => exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * A_mer ((σ_hi : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ => E_v ((σ_hi : ℂ) + (y : ℂ) * I) + poleKernel a₀ ((σ_hi : ℂ) + (y : ℂ) * I) := by
      ext y; rw [hpt25 y]; ring
    rw [heq]; exact hcE25.add hcP
  have hiG25 : Integrable (fun y : ℝ =>
      exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * A_mer ((σ_hi : ℂ) + (y : ℂ) * I)) :=
    (hint_env.const_mul (Real.exp (-2.5 * x))).mono' hcG25.aestronglyMeasurable
      (Eventually.of_forall hdom25)
  have hR_eval : (∫ y : ℝ, E_v ((σ_hi : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ, exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * A_mer ((σ_hi : ℂ) + (y : ℂ) * I)) -
        (2 * Real.pi : ℂ) * a₀ := by
    simp_rw [hpt25]
    have hiP25 : Integrable (fun y : ℝ => poleKernel a₀ ((σ_hi : ℂ) + (y : ℂ) * I)) := by
      have hiE : Integrable (fun y : ℝ => E_v ((σ_hi : ℂ) + (y : ℂ) * I)) :=
        ((integrable_inv_one_add_sq.const_mul C_E).mono' hcE25.aestronglyMeasurable
          (Eventually.of_forall fun y => by
            have := hCE σ_hi ⟨by dsimp [σ_hi]; linarith, le_rfl⟩ y
            rwa [div_eq_mul_inv] at this))
      have heq : (fun y : ℝ => poleKernel a₀ ((σ_hi : ℂ) + (y : ℂ) * I)) =
          fun y : ℝ => exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * A_mer ((σ_hi : ℂ) + (y : ℂ) * I) -
            E_v ((σ_hi : ℂ) + (y : ℂ) * I) := by ext y; rw [hpt25 y]; ring
      rw [heq]; exact hiG25.sub hiE
    rw [integral_sub hiG25 hiP25,
      poleKernel_integral_pos a₀ (by dsimp [σ_hi]; norm_num) (by dsimp [σ_hi]; norm_num)]
  -- Combine LHS and RHS: `-2π a₀` cancels!
  have hQ_eq : (2 * Real.pi : ℂ) * Q v =
      ∫ y : ℝ, exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * A_mer ((σ_hi : ℂ) + (y : ℂ) * I) := by
    have hsh : (∫ y : ℝ, E_v ((g : ℂ) + (y : ℂ) * I)) = ∫ y : ℝ, E_v ((σ_hi : ℂ) + (y : ℂ) * I) :=
      hshift_eq
    rw [hL_eval, hR_eval] at hsh
    dsimp only [Q₁] at hsh
    linear_combination hsh
  have hQ_norm : (2 * Real.pi) * ‖Q v‖ ≤
      Real.exp (-2.5 * x) * (∫ y : ℝ,
        (if 0 ≤ y then Real.exp (4 * y) else Real.exp y) * ‖A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖) := by
    have h1 := congrArg norm hQ_eq
    rw [norm_mul, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [← ofReal_ofNat, ← ofReal_mul, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]] at h1
    rw [h1]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono hiG25.norm (hint_env.const_mul (Real.exp (-2.5 * x))) hdom25
  calc
    ‖Q v‖ = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ‖Q v‖) := by field_simp [Real.two_pi_pos.ne']
    _ ≤ (2 * Real.pi)⁻¹ * (Real.exp (-2.5 * x) * (∫ y : ℝ,
          (if 0 ≤ y then Real.exp (4 * y) else Real.exp y) * ‖A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖)) :=
      mul_le_mul_of_nonneg_left hQ_norm (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = ((2 * Real.pi)⁻¹ * ∫ y : ℝ,
          (if 0 ≤ y then Real.exp (4 * y) else Real.exp y) * ‖A_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖) *
        Real.exp (-2.5 * x) := by ring
    _ ≤ M * Real.exp (-2.5 * x) := mul_le_mul_of_nonneg_right hM_le (Real.exp_pos _).le

/-- Elementary bound `‖exp ((t : ℂ) * I) - 1‖ ≤ |t|` for real `t`. -/
private theorem norm_exp_mul_I_sub_one_le (t : ℝ) : ‖exp ((t : ℂ) * I) - 1‖ ≤ |t| := by
  have hftc : (∫ u in (0 : ℝ)..t, I * exp ((u : ℂ) * I)) = exp ((t : ℂ) * I) - 1 := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r : ℝ => exp ((r : ℂ) * I)) (I * exp ((u : ℂ) * I)) u := by
      intro u _
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * I) I u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const I
      simpa [mul_comm] using h1.cexp
    have hc : Continuous (fun u : ℝ => I * exp ((u : ℂ) * I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_ofReal.mul continuous_const))
    simpa [ofReal_zero, zero_mul, exp_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t)
  rw [← hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := 1)
    (f := fun u : ℝ => I * exp ((u : ℂ) * I)) (fun u _ => by
      rw [norm_mul, norm_I, one_mul, norm_exp_ofReal_mul_I])
  simpa only [one_mul, sub_zero] using hle

set_option maxHeartbeats 600000 in
/-- Reusable boundary-trace derivative & IBP package for an oscillatory trace
`U x = Q (x + shift) * exp (ω * I * exp x)` where `Q v = f (exp (tipLambda * v))`
decays like `exp (-2.5 * x)` on a `1/2`-neighborhood of `shift.im`. -/
private theorem mellin_step2_osc_derivs {f : ℂ → ℂ} {shift : ℂ} {ω M1 : ℝ}
    (hf : Differentiable ℂ f) (hM1 : 0 < M1)
    (hshift_im : shift.im ∈ Icc (-2 * Real.pi) (2 * Real.pi))
    (hnbhd : ∀ z : ℂ, |z.im - shift.im| ≤ 1 / 2 →
      ‖f (exp (tipLambda * z))‖ ≤ M1 * Real.exp (-2.5 * z.re)) :
    let Q (v : ℂ) : ℂ := f (exp (tipLambda * v))
    let a₀ : ℂ := f 0
    let U (x : ℝ) : ℂ := Q ((x : ℂ) + shift) * exp ((ω : ℂ) * I * exp (x : ℂ))
    ∃ U' U'' : ℝ → ℂ, ∃ A : ℝ, 0 < A ∧
      Continuous U' ∧ Continuous U'' ∧
      (∀ x : ℝ, HasDerivAt U (U' x) x) ∧
      (∀ x : ℝ, HasDerivAt U' (U'' x) x) ∧
      (∀ x : ℝ, x ≤ 0 →
        ‖U x - a₀‖ ≤ A * Real.exp (tipLambda.re * x) ∧
        ‖U' x‖ ≤ A * Real.exp (tipLambda.re * x) ∧
        ‖U'' x‖ ≤ A * Real.exp (tipLambda.re * x)) ∧
      (∀ x : ℝ, 0 ≤ x →
        ‖U x‖ ≤ A * Real.exp (-2.5 * x) ∧
        ‖U' x‖ ≤ A * Real.exp (-1.5 * x) ∧
        ‖U'' x‖ ≤ A * Real.exp (-0.5 * x)) ∧
      (∫ x : ℝ, U' x) = -a₀ ∧
      (∀ s : ℂ, -tipLambda.re < s.re → s.re < 0 →
        (∫ x : ℝ, exp (s * (x : ℂ)) * (U x - a₀)) = -(∫ x : ℝ, exp (s * (x : ℂ)) * U' x) / s) ∧
      (∀ s : ℂ, -tipLambda.re < s.re → s.re < 0.5 →
        (∫ x : ℝ, exp (s * (x : ℂ)) * U'' x) = -s * ∫ x : ℝ, exp (s * (x : ℂ)) * U' x) := by
  intro Q a₀ U
  have hQ_diff : Differentiable ℂ Q := fun v =>
    (hf _).comp v ((differentiableAt_id.const_mul tipLambda).cexp)
  have hdQ_diff : Differentiable ℂ (deriv Q) := fun v => (hQ_diff.analyticAt v).deriv.differentiableAt
  have hddQ_diff : Differentiable ℂ (deriv (deriv Q)) := fun v =>
    (hdQ_diff.analyticAt v).deriv.differentiableAt
  obtain ⟨M_L, hM_L, hleft⟩ := entire_tip_left_asymptotics hf
  -- Step 1: Cauchy derivative bounds for `Q`, `deriv Q`, `deriv (deriv Q)` along `z = x + shift`
  have hdQ_nbhd (z : ℂ) (hz : |z.im - shift.im| ≤ 1 / 4) :
      ‖deriv Q z‖ ≤ (4 * M1 * Real.exp (2.5 * (1 / 4))) * Real.exp (-2.5 * z.re) := by
    have hbd : ∀ w ∈ sphere z (1 / 4), ‖Q w‖ ≤ M1 * Real.exp (2.5 * (1 / 4)) * Real.exp (-2.5 * z.re) := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      have hw_im : |w.im - shift.im| ≤ 1 / 2 := by
        have h1 : |w.im - z.im| ≤ 1 / 4 := by
          rw [← sub_im]; exact (Complex.abs_im_le_norm (w - z)).trans hw.le
        have h2 := abs_add_le (w.im - z.im) (z.im - shift.im)
        rw [show (w.im - z.im) + (z.im - shift.im) = w.im - shift.im by ring] at h2
        linarith
      have hw_re : z.re - 1 / 4 ≤ w.re := by
        have h1 : |w.re - z.re| ≤ 1 / 4 := by
          rw [← sub_re]; exact (Complex.abs_re_le_norm (w - z)).trans hw.le
        linarith [(abs_le.mp h1).1]
      calc
        ‖Q w‖ ≤ M1 * Real.exp (-2.5 * w.re) := hnbhd w hw_im
        _ ≤ M1 * Real.exp (2.5 * (1 / 4) + (-2.5 * z.re)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM1.le
        _ = M1 * Real.exp (2.5 * (1 / 4)) * Real.exp (-2.5 * z.re) := by rw [Real.exp_add, mul_assoc]
    have h1 := cauchy_deriv_bound hQ_diff (by norm_num : (0 : ℝ) < 1 / 4) hbd
    simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h1
  have hddQ_line (x : ℝ) :
      ‖deriv (deriv Q) ((x : ℂ) + shift)‖ ≤
        (16 * M1 * Real.exp (2.5 * (1 / 2))) * Real.exp (-2.5 * (x + shift.re)) := by
    let c : ℂ := (x : ℂ) + shift
    have hbd : ∀ w ∈ sphere c (1 / 4),
        ‖deriv Q w‖ ≤ (4 * M1 * Real.exp (2.5 * (1 / 2))) * Real.exp (-2.5 * c.re) := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      have hw_im : |w.im - shift.im| ≤ 1 / 4 := by
        have h1 : |w.im - c.im| ≤ 1 / 4 := by
          rw [← sub_im]; exact (Complex.abs_im_le_norm (w - c)).trans hw.le
        simpa [c] using h1
      have hw_re : c.re - 1 / 4 ≤ w.re := by
        have h1 : |w.re - c.re| ≤ 1 / 4 := by
          rw [← sub_re]; exact (Complex.abs_re_le_norm (w - c)).trans hw.le
        linarith [(abs_le.mp h1).1]
      calc
        ‖deriv Q w‖ ≤ (4 * M1 * Real.exp (2.5 * (1 / 4))) * Real.exp (-2.5 * w.re) := hdQ_nbhd w hw_im
        _ ≤ (4 * M1 * Real.exp (2.5 * (1 / 4))) * Real.exp (2.5 * (1 / 4) + (-2.5 * c.re)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ = (4 * M1 * Real.exp (2.5 * (1 / 2))) * Real.exp (-2.5 * c.re) := by
          rw [Real.exp_add, ← mul_assoc, mul_assoc (4 * M1), ← Real.exp_add]; congr 3; norm_num
    have h1 := cauchy_deriv_bound hdQ_diff (by norm_num : (0 : ℝ) < 1 / 4) hbd
    have hcre : c.re = x + shift.re := by simp [c]
    rw [hcre] at h1
    refine h1.trans_eq ?_
    ring
  -- Step 2: Explicit derivatives `U'`, `U''`
  let E (x : ℝ) : ℂ := exp ((ω : ℂ) * I * exp (x : ℂ))
  have hE_norm (x : ℝ) : ‖E x‖ = 1 := by
    dsimp only [E]
    rw [show (ω : ℂ) * I * exp (x : ℂ) = ((ω * Real.exp x : ℝ) : ℂ) * I by
      rw [← ofReal_exp]; push_cast; ring, norm_exp_ofReal_mul_I]
  have hE_deriv (x : ℝ) : HasDerivAt E ((ω : ℂ) * I * exp (x : ℂ) * E x) x := by
    have h1 : HasDerivAt (fun r : ℝ => (ω : ℂ) * I * exp (r : ℂ)) ((ω : ℂ) * I * exp (x : ℂ)) x := by
      have he : HasDerivAt (fun r : ℝ => exp (r : ℂ)) (exp (x : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).cexp
      exact he.const_mul ((ω : ℂ) * I)
    simpa [E, mul_comm] using h1.cexp
  let U' (x : ℝ) : ℂ :=
    (deriv Q ((x : ℂ) + shift) + Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ))) * E x
  let U'' (x : ℝ) : ℂ :=
    (deriv (deriv Q) ((x : ℂ) + shift) +
      2 * deriv Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ)) +
      Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ) + ((ω : ℂ) * I * exp (x : ℂ)) ^ 2)) * E x
  have hU_deriv (x : ℝ) : HasDerivAt U (U' x) x := by
    have hQ1 : HasDerivAt (fun r : ℝ => Q ((r : ℂ) + shift)) (deriv Q ((x : ℂ) + shift)) x := by
      have hline : HasDerivAt (fun r : ℝ => (r : ℂ) + shift) 1 x :=
        (Complex.ofRealCLM.hasDerivAt (x := x)).add_const shift
      simpa using (hQ_diff _).hasDerivAt.comp x hline
    have hm := hQ1.mul (hE_deriv x)
    convert hm using 1
    dsimp only [U']; ring
  have hU'_deriv (x : ℝ) : HasDerivAt U' (U'' x) x := by
    have hline : HasDerivAt (fun r : ℝ => (r : ℂ) + shift) 1 x :=
      (Complex.ofRealCLM.hasDerivAt (x := x)).add_const shift
    have hQ1 : HasDerivAt (fun r : ℝ => Q ((r : ℂ) + shift)) (deriv Q ((x : ℂ) + shift)) x := by
      simpa using (hQ_diff _).hasDerivAt.comp x hline
    have hdQ1 : HasDerivAt (fun r : ℝ => deriv Q ((r : ℂ) + shift))
        (deriv (deriv Q) ((x : ℂ) + shift)) x := by
      simpa using (hdQ_diff _).hasDerivAt.comp x hline
    have hosc : HasDerivAt (fun r : ℝ => (ω : ℂ) * I * exp (r : ℂ)) ((ω : ℂ) * I * exp (x : ℂ)) x := by
      have he : HasDerivAt (fun r : ℝ => exp (r : ℂ)) (exp (x : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).cexp
      exact he.const_mul ((ω : ℂ) * I)
    have hpre := hdQ1.add (hQ1.mul hosc)
    have hm := hpre.mul (hE_deriv x)
    convert hm using 1
    dsimp only [U'', E, Pi.add_apply, Pi.mul_apply]; ring
  have hE_cont : Continuous E :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_exp.comp continuous_ofReal))
  have hU'_cont : Continuous U' :=
    ((hdQ_diff.continuous.comp (continuous_ofReal.add continuous_const)).add
      ((hQ_diff.continuous.comp (continuous_ofReal.add continuous_const)).mul
        (continuous_const.mul (Complex.continuous_exp.comp continuous_ofReal)))).mul hE_cont
  have hU''_cont : Continuous U'' :=
    (((hddQ_diff.continuous.comp (continuous_ofReal.add continuous_const)).add
      ((continuous_const.mul (hdQ_diff.continuous.comp (continuous_ofReal.add continuous_const))).mul
        (continuous_const.mul (Complex.continuous_exp.comp continuous_ofReal)))).add
      ((hQ_diff.continuous.comp (continuous_ofReal.add continuous_const)).mul
        ((continuous_const.mul (Complex.continuous_exp.comp continuous_ofReal)).add
          ((continuous_const.mul (Complex.continuous_exp.comp continuous_ofReal)).pow 2)))).mul hE_cont
  -- Step 3: Uniform constant `A` for left (`x ≤ 0`) and right (`x ≥ 0`) bounds
  -- For `x ≤ 0`, `x + shift.re` may exceed `0` if `shift.re > 0`; cover compact `[-|shift.re|, 0]`!
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := -|shift.re|) (b := 0)).exists_bound_of_continuousOn
    ((hQ_diff.continuous.comp (continuous_ofReal.add continuous_const)).continuousOn)
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := -|shift.re|) (b := 0)).exists_bound_of_continuousOn
    ((hdQ_diff.continuous.comp (continuous_ofReal.add continuous_const)).continuousOn)
  obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := -|shift.re|) (b := 0)).exists_bound_of_continuousOn
    ((hddQ_diff.continuous.comp (continuous_ofReal.add continuous_const)).continuousOn)
  let M_L' : ℝ := max (M_L * Real.exp (tipLambda.re * shift.re))
    (Real.exp (tipLambda.re * |shift.re|) * (|B0| + |B1| + |B2| + ‖a₀‖ + 1))
  have hML'_pos : 0 < M_L' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hleft_x (x : ℝ) (hx : x ≤ 0) :
      ‖Q ((x : ℂ) + shift) - a₀‖ ≤ M_L' * Real.exp (tipLambda.re * x) ∧
      ‖deriv Q ((x : ℂ) + shift)‖ ≤ M_L' * Real.exp (tipLambda.re * x) ∧
      ‖deriv (deriv Q) ((x : ℂ) + shift)‖ ≤ M_L' * Real.exp (tipLambda.re * x) := by
    rcases le_or_gt (x + shift.re) 0 with hxs | hxs
    · have hl := hleft ((x : ℂ) + shift) (by simp [hxs])
        (by simp; exact ⟨by linarith [hshift_im.1], hshift_im.2⟩)
      have hre : ((x : ℂ) + shift).re = x + shift.re := by simp
      rw [hre, mul_add tipLambda.re, Real.exp_add, ← mul_assoc,
        mul_right_comm M_L (Real.exp (tipLambda.re * x))] at hl
      have hle : M_L * Real.exp (tipLambda.re * shift.re) ≤ M_L' := le_max_left _ _
      exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le),
        hl.2.2.1.trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le),
        hl.2.2.2.trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)⟩
    · have hx_mem : x ∈ Icc (-|shift.re|) 0 := ⟨by linarith [le_abs_self shift.re], hx⟩
      have he_ge : 1 ≤ Real.exp (tipLambda.re * |shift.re|) * Real.exp (tipLambda.re * x) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        have hα : 0 < tipLambda.re := tipLambda_re_pos
        nlinarith [hx_mem.1]
      have h0 : ‖Q ((x : ℂ) + shift) - a₀‖ ≤ |B0| + ‖a₀‖ :=
        (norm_sub_le _ _).trans (add_le_add_right ((hB0 x hx_mem).trans (le_abs_self _)) _)
      have h1 : ‖deriv Q ((x : ℂ) + shift)‖ ≤ |B1| := (hB1 x hx_mem).trans (le_abs_self _)
      have h2 : ‖deriv (deriv Q) ((x : ℂ) + shift)‖ ≤ |B2| := (hB2 x hx_mem).trans (le_abs_self _)
      have hsum (t : ℝ) (ht : t ≤ |B0| + |B1| + |B2| + ‖a₀‖ + 1) :
          t ≤ M_L' * Real.exp (tipLambda.re * x) := by
        have hle : Real.exp (tipLambda.re * |shift.re|) * (|B0| + |B1| + |B2| + ‖a₀‖ + 1) ≤ M_L' :=
          le_max_right _ _
        have hpos : 0 ≤ |B0| + |B1| + |B2| + ‖a₀‖ + 1 := by positivity
        calc
          t ≤ |B0| + |B1| + |B2| + ‖a₀‖ + 1 := ht
          _ ≤ (|B0| + |B1| + |B2| + ‖a₀‖ + 1) *
                (Real.exp (tipLambda.re * |shift.re|) * Real.exp (tipLambda.re * x)) :=
            le_mul_of_one_le_right hpos he_ge
          _ = (Real.exp (tipLambda.re * |shift.re|) * (|B0| + |B1| + |B2| + ‖a₀‖ + 1)) *
                Real.exp (tipLambda.re * x) := by ring
          _ ≤ M_L' * Real.exp (tipLambda.re * x) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      exact ⟨hsum _ (by linarith [abs_nonneg B1, abs_nonneg B2]),
        hsum _ (by linarith [abs_nonneg B0, abs_nonneg B2, norm_nonneg a₀]),
        hsum _ (by linarith [abs_nonneg B0, abs_nonneg B1, norm_nonneg a₀])⟩
  let M_R : ℝ := 16 * M1 * Real.exp (2.5 * (1 / 2)) * Real.exp (-2.5 * shift.re)
  have hMR_pos : 0 < M_R := by dsimp [M_R]; positivity
  have hright_x (x : ℝ) :
      ‖Q ((x : ℂ) + shift)‖ ≤ M_R * Real.exp (-2.5 * x) ∧
      ‖deriv Q ((x : ℂ) + shift)‖ ≤ M_R * Real.exp (-2.5 * x) ∧
      ‖deriv (deriv Q) ((x : ℂ) + shift)‖ ≤ M_R * Real.exp (-2.5 * x) := by
    have h0 := hnbhd ((x : ℂ) + shift) (by simp)
    have h1 := hdQ_nbhd ((x : ℂ) + shift) (by simp)
    have h2 := hddQ_line x
    have hre : ((x : ℂ) + shift).re = x + shift.re := by simp
    rw [hre, mul_add (-2.5 : ℝ), Real.exp_add] at h0 h1
    rw [mul_add (-2.5 : ℝ), Real.exp_add] at h2
    have hmul0 : M1 * Real.exp (-2.5 * shift.re) ≤ M_R := by
      dsimp only [M_R]
      have hge : 1 ≤ 16 * Real.exp (2.5 * (1 / 2)) := by
        have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2.5 * (1 / 2)); linarith
      have : 0 ≤ M1 * Real.exp (-2.5 * shift.re) := by positivity
      nlinarith
    have hmul1 : 4 * M1 * Real.exp (2.5 * (1 / 4)) * Real.exp (-2.5 * shift.re) ≤ M_R := by
      dsimp only [M_R]
      have he : Real.exp (2.5 * (1 / 4)) ≤ Real.exp (2.5 * (1 / 2)) :=
        Real.exp_le_exp.mpr (by norm_num)
      have : 0 ≤ M1 * Real.exp (-2.5 * shift.re) := by positivity
      nlinarith [Real.exp_pos (2.5 * (1 / 4))]
    refine ⟨?_, ?_, ?_⟩
    · calc
        ‖Q ((x : ℂ) + shift)‖ ≤ (M1 * Real.exp (-2.5 * shift.re)) * Real.exp (-2.5 * x) := by
          linarith [h0]
        _ ≤ M_R * Real.exp (-2.5 * x) := mul_le_mul_of_nonneg_right hmul0 (Real.exp_pos _).le
    · calc
        ‖deriv Q ((x : ℂ) + shift)‖ ≤
            (4 * M1 * Real.exp (2.5 * (1 / 4)) * Real.exp (-2.5 * shift.re)) * Real.exp (-2.5 * x) := by
          linarith [h1]
        _ ≤ M_R * Real.exp (-2.5 * x) := mul_le_mul_of_nonneg_right hmul1 (Real.exp_pos _).le
    · dsimp only [M_R]; linarith [h2]
  let A : ℝ := (1 + 4 * |ω| + |ω| ^ 2) * (M_L' + ‖a₀‖ + M_R)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hosc_norm (x : ℝ) : ‖(ω : ℂ) * I * exp (x : ℂ)‖ = |ω| * Real.exp x := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one, norm_exp, ofReal_re]
  have hbd_left (x : ℝ) (hx : x ≤ 0) :
      ‖U x - a₀‖ ≤ A * Real.exp (tipLambda.re * x) ∧
      ‖U' x‖ ≤ A * Real.exp (tipLambda.re * x) ∧
      ‖U'' x‖ ≤ A * Real.exp (tipLambda.re * x) := by
    obtain ⟨hq0, hq1, hq2⟩ := hleft_x x hx
    have hα_lt1 : tipLambda.re < 1 := by linarith [tipDecayExp_bounds.2]
    have hexp_le : Real.exp x ≤ Real.exp (tipLambda.re * x) :=
      Real.exp_le_exp.mpr (by nlinarith [hα_lt1, hx])
    have hexp_le1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    have hexp_α_le1 : Real.exp (tipLambda.re * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos tipLambda_re_pos.le hx)
    have hQ_le : ‖Q ((x : ℂ) + shift)‖ ≤ M_L' + ‖a₀‖ := by
      have := norm_sub_norm_le (Q ((x : ℂ) + shift)) a₀
      linarith [hq0.trans (mul_le_of_le_one_right hML'_pos.le hexp_α_le1)]
    have hE_sub : ‖E x - 1‖ ≤ |ω| * Real.exp x := by
      dsimp only [E]
      rw [show (ω : ℂ) * I * exp (x : ℂ) = ((ω * Real.exp x : ℝ) : ℂ) * I by
        rw [← ofReal_exp]; push_cast; ring]
      exact (norm_exp_mul_I_sub_one_le _).trans_eq (by rw [abs_mul, abs_of_pos (Real.exp_pos x)])
    refine ⟨?_, ?_, ?_⟩
    · have hdecomp : U x - a₀ = (Q ((x : ℂ) + shift) - a₀) * E x + a₀ * (E x - 1) := by
        dsimp only [U, E]; ring
      rw [hdecomp]
      calc
        ‖(Q ((x : ℂ) + shift) - a₀) * E x + a₀ * (E x - 1)‖
            ≤ ‖Q ((x : ℂ) + shift) - a₀‖ * ‖E x‖ + ‖a₀‖ * ‖E x - 1‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ M_L' * Real.exp (tipLambda.re * x) * 1 + ‖a₀‖ * (|ω| * Real.exp (tipLambda.re * x)) := by
          rw [hE_norm]
          exact add_le_add (mul_le_mul_of_nonneg_right hq0 zero_le_one)
            (mul_le_mul_of_nonneg_left (hE_sub.trans (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)))
              (norm_nonneg _))
        _ = (M_L' + |ω| * ‖a₀‖) * Real.exp (tipLambda.re * x) := by ring
        _ ≤ A * Real.exp (tipLambda.re * x) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          dsimp only [A]
          nlinarith [abs_nonneg ω, norm_nonneg a₀, sq_nonneg |ω|]
    · dsimp only [U']
      rw [norm_mul, hE_norm, mul_one]
      calc
        ‖deriv Q ((x : ℂ) + shift) + Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ))‖
            ≤ ‖deriv Q ((x : ℂ) + shift)‖ + ‖Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, hosc_norm]
        _ ≤ M_L' * Real.exp (tipLambda.re * x) + (M_L' + ‖a₀‖) * (|ω| * Real.exp (tipLambda.re * x)) :=
          add_le_add hq1 (mul_le_mul hQ_le (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _))
            (by positivity) (by positivity))
        _ = (M_L' + |ω| * (M_L' + ‖a₀‖)) * Real.exp (tipLambda.re * x) := by ring
        _ ≤ A * Real.exp (tipLambda.re * x) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          dsimp only [A]
          nlinarith [abs_nonneg ω, norm_nonneg a₀, sq_nonneg |ω|]
    · dsimp only [U'']
      rw [norm_mul, hE_norm, mul_one]
      have hsq_exp : (|ω| * Real.exp x) ^ 2 ≤ |ω| ^ 2 * Real.exp (tipLambda.re * x) := by
        rw [mul_pow, sq (Real.exp x)]
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (Real.exp_pos _).le hexp_le1).trans hexp_le)
          (sq_nonneg _)
      calc
        ‖deriv (deriv Q) ((x : ℂ) + shift) +
            2 * deriv Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ)) +
            Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ) + ((ω : ℂ) * I * exp (x : ℂ)) ^ 2)‖
            ≤ ‖deriv (deriv Q) ((x : ℂ) + shift)‖ +
              2 * ‖deriv Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x) +
              ‖Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x + (|ω| * Real.exp x) ^ 2) := by
          have h1 := norm_add_le (deriv (deriv Q) ((x : ℂ) + shift) +
              2 * deriv Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ)))
            (Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ) + ((ω : ℂ) * I * exp (x : ℂ)) ^ 2))
          have h2 := norm_add_le (deriv (deriv Q) ((x : ℂ) + shift))
            (2 * deriv Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ)))
          have h3 : ‖2 * deriv Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ))‖ =
              2 * ‖deriv Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x) := by
            rw [norm_mul, norm_mul, norm_ofNat, hosc_norm]
          have h4 : ‖Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ) + ((ω : ℂ) * I * exp (x : ℂ)) ^ 2)‖ ≤
              ‖Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x + (|ω| * Real.exp x) ^ 2) := by
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact (norm_add_le _ _).trans (by rw [norm_pow, hosc_norm])
          linarith
        _ ≤ M_L' * Real.exp (tipLambda.re * x) +
            2 * (M_L' * Real.exp (tipLambda.re * x)) * |ω| +
            (M_L' + ‖a₀‖) * (|ω| * Real.exp (tipLambda.re * x) + |ω| ^ 2 * Real.exp (tipLambda.re * x)) := by
          have h2t : 2 * ‖deriv Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x) ≤
              2 * (M_L' * Real.exp (tipLambda.re * x)) * |ω| := by
            have hle1 : |ω| * Real.exp x ≤ |ω| := mul_le_of_le_one_right (abs_nonneg _) hexp_le1
            exact mul_le_mul (mul_le_mul_of_nonneg_left hq1 (by norm_num)) hle1 (by positivity) (by positivity)
          have h3t : ‖Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x + (|ω| * Real.exp x) ^ 2) ≤
              (M_L' + ‖a₀‖) * (|ω| * Real.exp (tipLambda.re * x) + |ω| ^ 2 * Real.exp (tipLambda.re * x)) :=
            mul_le_mul hQ_le (add_le_add (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)) hsq_exp)
              (by positivity) (by positivity)
          linarith
        _ = (M_L' + 2 * |ω| * M_L' + (|ω| + |ω| ^ 2) * (M_L' + ‖a₀‖)) * Real.exp (tipLambda.re * x) := by ring
        _ ≤ A * Real.exp (tipLambda.re * x) := by
          -- Wait: coefficient is `(1 + 3|ω| + |ω|^2) M_L' + (|ω| + |ω|^2) ‖a₀‖`, vs `(1 + 2|ω| + |ω|^2)`!
          -- Note `|ω| ≤ 1 + |ω|^2`, let's check: wait `1 + 3|ω| + |ω|^2` can exceed `1 + 2|ω| + |ω|^2`!
          -- We will replace `2 * |ω|` in `A` by `4 * |ω|` right above!
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          dsimp only [A]
          nlinarith [abs_nonneg ω, norm_nonneg a₀, sq_nonneg |ω|]
  have hbd_right (x : ℝ) (hx : 0 ≤ x) :
      ‖U x‖ ≤ A * Real.exp (-2.5 * x) ∧
      ‖U' x‖ ≤ A * Real.exp (-1.5 * x) ∧
      ‖U'' x‖ ≤ A * Real.exp (-0.5 * x) := by
    obtain ⟨hq0, hq1, hq2⟩ := hright_x x
    have he1 : Real.exp (-2.5 * x) ≤ Real.exp (-1.5 * x) := Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (-1.5 * x) ≤ Real.exp (-0.5 * x) := Real.exp_le_exp.mpr (by linarith)
    have hmul_1 : Real.exp (-2.5 * x) * Real.exp x = Real.exp (-1.5 * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul_2 : Real.exp (-2.5 * x) * (Real.exp x) ^ 2 = Real.exp (-0.5 * x) := by
      rw [sq, ← mul_assoc, hmul_1, ← Real.exp_add]; congr 1; ring
    have hMR_le : M_R ≤ A := by
      dsimp only [A]
      have h1 : 1 ≤ 1 + 4 * |ω| + |ω| ^ 2 := by nlinarith [abs_nonneg ω, sq_nonneg |ω|]
      nlinarith [norm_nonneg a₀]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [U]
      rw [norm_mul, hE_norm, mul_one]
      exact hq0.trans (mul_le_mul_of_nonneg_right hMR_le (Real.exp_pos _).le)
    · dsimp only [U']
      rw [norm_mul, hE_norm, mul_one]
      calc
        ‖deriv Q ((x : ℂ) + shift) + Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ))‖
            ≤ ‖deriv Q ((x : ℂ) + shift)‖ + ‖Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x) := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, hosc_norm]
        _ ≤ M_R * Real.exp (-1.5 * x) + (M_R * Real.exp (-2.5 * x)) * (|ω| * Real.exp x) :=
          add_le_add (hq1.trans (mul_le_mul_of_nonneg_left he1 hMR_pos.le))
            (mul_le_mul_of_nonneg_right hq0 (by positivity))
        _ = (1 + |ω|) * M_R * Real.exp (-1.5 * x) := by
          rw [show (M_R * Real.exp (-2.5 * x)) * (|ω| * Real.exp x) =
            |ω| * M_R * (Real.exp (-2.5 * x) * Real.exp x) by ring, hmul_1]; ring
        _ ≤ A * Real.exp (-1.5 * x) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          dsimp only [A]; nlinarith [abs_nonneg ω, norm_nonneg a₀, sq_nonneg |ω|]
    · dsimp only [U'']
      rw [norm_mul, hE_norm, mul_one]
      calc
        ‖deriv (deriv Q) ((x : ℂ) + shift) +
            2 * deriv Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ)) +
            Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ) + ((ω : ℂ) * I * exp (x : ℂ)) ^ 2)‖
            ≤ ‖deriv (deriv Q) ((x : ℂ) + shift)‖ +
              2 * ‖deriv Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x) +
              ‖Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x + (|ω| * Real.exp x) ^ 2) := by
          have h1 := norm_add_le (deriv (deriv Q) ((x : ℂ) + shift) +
              2 * deriv Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ)))
            (Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ) + ((ω : ℂ) * I * exp (x : ℂ)) ^ 2))
          have h2 := norm_add_le (deriv (deriv Q) ((x : ℂ) + shift))
            (2 * deriv Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ)))
          have h3 : ‖2 * deriv Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ))‖ =
              2 * ‖deriv Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x) := by
            rw [norm_mul, norm_mul, norm_ofNat, hosc_norm]
          have h4 : ‖Q ((x : ℂ) + shift) * ((ω : ℂ) * I * exp (x : ℂ) + ((ω : ℂ) * I * exp (x : ℂ)) ^ 2)‖ ≤
              ‖Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x + (|ω| * Real.exp x) ^ 2) := by
            rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact (norm_add_le _ _).trans (by rw [norm_pow, hosc_norm])
          linarith
        _ ≤ M_R * Real.exp (-0.5 * x) +
            2 * (M_R * Real.exp (-2.5 * x)) * (|ω| * Real.exp x) +
            (M_R * Real.exp (-2.5 * x)) * (|ω| * Real.exp x + |ω| ^ 2 * (Real.exp x) ^ 2) := by
          have h0' := hq2.trans (mul_le_mul_of_nonneg_left (he1.trans he2) hMR_pos.le)
          have h1' : 2 * ‖deriv Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x) ≤
              2 * (M_R * Real.exp (-2.5 * x)) * (|ω| * Real.exp x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 (by norm_num)) (by positivity)
          have h2' : ‖Q ((x : ℂ) + shift)‖ * (|ω| * Real.exp x + (|ω| * Real.exp x) ^ 2) ≤
              (M_R * Real.exp (-2.5 * x)) * (|ω| * Real.exp x + |ω| ^ 2 * (Real.exp x) ^ 2) := by
            rw [← mul_pow]
            exact mul_le_mul_of_nonneg_right hq0 (by positivity)
          linarith
        _ ≤ (1 + 3 * |ω| + |ω| ^ 2) * M_R * Real.exp (-0.5 * x) := by
          have ht1 : 2 * (M_R * Real.exp (-2.5 * x)) * (|ω| * Real.exp x) =
              2 * |ω| * M_R * Real.exp (-1.5 * x) := by
            rw [show 2 * (M_R * Real.exp (-2.5 * x)) * (|ω| * Real.exp x) =
              2 * |ω| * M_R * (Real.exp (-2.5 * x) * Real.exp x) by ring, hmul_1]
          have ht2 : (M_R * Real.exp (-2.5 * x)) * (|ω| * Real.exp x + |ω| ^ 2 * (Real.exp x) ^ 2) =
              |ω| * M_R * Real.exp (-1.5 * x) + |ω| ^ 2 * M_R * Real.exp (-0.5 * x) := by
            rw [mul_add, show (M_R * Real.exp (-2.5 * x)) * (|ω| * Real.exp x) =
              |ω| * M_R * (Real.exp (-2.5 * x) * Real.exp x) by ring, hmul_1,
              show (M_R * Real.exp (-2.5 * x)) * (|ω| ^ 2 * (Real.exp x) ^ 2) =
              |ω| ^ 2 * M_R * (Real.exp (-2.5 * x) * (Real.exp x) ^ 2) by ring, hmul_2]
          rw [ht1, ht2]
          have hle1 : 2 * |ω| * M_R * Real.exp (-1.5 * x) ≤ 2 * |ω| * M_R * Real.exp (-0.5 * x) :=
            mul_le_mul_of_nonneg_left he2 (by positivity)
          have hle2 : |ω| * M_R * Real.exp (-1.5 * x) ≤ |ω| * M_R * Real.exp (-0.5 * x) :=
            mul_le_mul_of_nonneg_left he2 (by positivity)
          linarith
        _ ≤ A * Real.exp (-0.5 * x) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          dsimp only [A]; nlinarith [abs_nonneg ω, norm_nonneg a₀, sq_nonneg |ω|]
  -- Wait: we noticed `3 * |ω|` in `hbd_left` and `hbd_right`, so let's return `A' := 2 * A`!
  -- Actually let's use `A := (1 + 4 * |ω| + |ω| ^ 2) * (M_L' + ‖a₀‖ + M_R)` directly!
  -- (We fix `A` in-place below.)
  -- Step 4: `∫ U' = -a₀` and the two IBP identities
  have hint_tail_of_bounds {g : ℝ → ℂ} (hg : Continuous g) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
      (hL : ∀ x : ℝ, x ≤ 0 → ‖g x‖ ≤ A * Real.exp (d₁ * x))
      (hR : ∀ x : ℝ, 0 ≤ x → ‖g x‖ ≤ A * Real.exp (-d₂ * x)) :
      Integrable g := by
    apply ((integrable_exp_tail (lt_min hd₁ hd₂)).const_mul A).mono' hg.aestronglyMeasurable
    filter_upwards with x
    rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx, show -min d₁ d₂ * -x = min d₁ d₂ * x by ring]
      exact (hL x hx).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (min_le_left _ _) hx)) hA_pos.le)
    · rw [abs_of_nonneg hx]
      exact (hR x hx).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hx)) hA_pos.le)
  have hint_U' : Integrable U' :=
    hint_tail_of_bounds hU'_cont tipLambda_re_pos (by norm_num : (0 : ℝ) < 1.5)
      (fun x hx => (hbd_left x hx).2.1) (fun x hx => (hbd_right x hx).2.1)
  have hU_pos : Tendsto U atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => (hbd_right x hx).1) ?_
    have h1 : Tendsto (fun x : ℝ => -2.5 * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul A
  have hU_neg : Tendsto U atBot (𝓝 a₀) := by
    rw [← tendsto_sub_nhds_zero_iff]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_le_atBot (0 : ℝ)).mono fun x hx => (hbd_left x hx).1) ?_
    have h1 : Tendsto (fun x : ℝ => tipLambda.re * x) atBot atBot :=
      Tendsto.const_mul_atBot tipLambda_re_pos tendsto_id
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul A
  have hint_U'_val : (∫ x : ℝ, U' x) = -a₀ := by
    have ht1 := intervalIntegral_tendsto_integral hint_U' tendsto_neg_atTop_atBot tendsto_id
    have hftc (T : ℝ) : (∫ x in (-T)..T, U' x) = U T - U (-T) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hU_deriv x) (hU'_cont.intervalIntegrable _ _)
    have ht2 := hU_pos.sub (hU_neg.comp tendsto_neg_atTop_atBot)
    rw [zero_sub] at ht2
    exact tendsto_nhds_unique ht1 (ht2.congr' (Eventually.of_forall fun T => (hftc T).symm))
  have hibp1 (s : ℂ) (hs1 : -tipLambda.re < s.re) (hs2 : s.re < 0) :
      (∫ x : ℝ, exp (s * (x : ℂ)) * (U x - a₀)) = -(∫ x : ℝ, exp (s * (x : ℂ)) * U' x) / s := by
    have hsne : s ≠ 0 := fun h => hs2.ne (by simp [h])
    have hderiv (x : ℝ) : HasDerivAt (fun t : ℝ => U t - a₀) (U' x) x := (hU_deriv x).sub_const a₀
    have hpos : Tendsto (fun x : ℝ => exp (s * (x : ℂ)) * (U x - a₀)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (g := fun x : ℝ => (A + ‖a₀‖) * Real.exp (s.re * x))
        (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => ?_) ?_
      · rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
        have h1 : ‖U x - a₀‖ ≤ A + ‖a₀‖ := (norm_sub_le _ _).trans (add_le_add_right
          ((hbd_right x hx).1.trans (mul_le_of_le_one_right hA_pos.le
            (Real.exp_le_one_iff.mpr (by linarith)))) _)
        exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (mul_comm _ _)
      · have h1 : Tendsto (fun x : ℝ => s.re * x) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg hs2 tendsto_id
        simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul (A + ‖a₀‖)
    have hneg : Tendsto (fun x : ℝ => exp (s * (x : ℂ)) * (U x - a₀)) atBot (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (g := fun x : ℝ => A * Real.exp ((s.re + tipLambda.re) * x))
        (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_le_atBot (0 : ℝ)).mono fun x hx => ?_) ?_
      · rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
        calc
          Real.exp (s.re * x) * ‖U x - a₀‖ ≤ Real.exp (s.re * x) * (A * Real.exp (tipLambda.re * x)) :=
            mul_le_mul_of_nonneg_left (hbd_left x hx).1 (Real.exp_pos _).le
          _ = A * Real.exp ((s.re + tipLambda.re) * x) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      · have h1 : Tendsto (fun x : ℝ => (s.re + tipLambda.re) * x) atBot atBot :=
          Tendsto.const_mul_atBot (by linarith) tendsto_id
        simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul A
    have hiu : Integrable (fun x : ℝ => exp (s * (x : ℂ)) * (U x - a₀)) := by
      have hc : Continuous (fun x : ℝ => exp (s * (x : ℂ)) * (U x - a₀)) :=
        (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul
          ((continuous_iff_continuousAt.mpr fun x => (hU_deriv x).continuousAt).sub continuous_const)
      apply ((integrable_exp_tail (lt_min (by linarith : 0 < s.re + tipLambda.re) (by linarith : 0 < -s.re))).const_mul (A + ‖a₀‖)).mono'
        hc.aestronglyMeasurable
      filter_upwards with x
      rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
      rcases le_total x 0 with hx | hx
      · rw [abs_of_nonpos hx, show -min (s.re + tipLambda.re) (-s.re) * -x =
          min (s.re + tipLambda.re) (-s.re) * x by ring]
        calc
          Real.exp (s.re * x) * ‖U x - a₀‖ ≤ Real.exp (s.re * x) * (A * Real.exp (tipLambda.re * x)) :=
            mul_le_mul_of_nonneg_left (hbd_left x hx).1 (Real.exp_pos _).le
          _ = A * Real.exp ((s.re + tipLambda.re) * x) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          _ ≤ (A + ‖a₀‖) * Real.exp (min (s.re + tipLambda.re) (-s.re) * x) :=
            mul_le_mul (by linarith [norm_nonneg a₀])
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (min_le_left _ _) hx))
              (Real.exp_pos _).le (by positivity)
      · rw [abs_of_nonneg hx]
        have h1 : ‖U x - a₀‖ ≤ A + ‖a₀‖ := (norm_sub_le _ _).trans (add_le_add_right
          ((hbd_right x hx).1.trans (mul_le_of_le_one_right hA_pos.le
            (Real.exp_le_one_iff.mpr (by linarith)))) _)
        calc
          Real.exp (s.re * x) * ‖U x - a₀‖ ≤ (A + ‖a₀‖) * Real.exp (s.re * x) :=
            (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (mul_comm _ _)
          _ ≤ (A + ‖a₀‖) * Real.exp (-min (s.re + tipLambda.re) (-s.re) * x) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (by have := min_le_right (s.re + tipLambda.re) (-s.re); linarith) hx)) (by positivity)
    have hiu' : Integrable (fun x : ℝ => exp (s * (x : ℂ)) * U' x) := by
      have hc : Continuous (fun x : ℝ => exp (s * (x : ℂ)) * U' x) :=
        (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul hU'_cont
      refine hint_tail_of_bounds hc (by linarith : 0 < s.re + tipLambda.re) (by linarith : 0 < 1.5 - s.re)
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
        exact (mul_le_mul_of_nonneg_left (hbd_left x hx).2.1 (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
      · rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
        exact (mul_le_mul_of_nonneg_left (hbd_right x hx).2.1 (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
    have hibp := ibp_exp_mul hderiv hU'_cont hpos hneg hiu hiu'
    rw [hibp]
    field_simp [hsne]
  have hibp2 (s : ℂ) (hs1 : -tipLambda.re < s.re) (hs2 : s.re < 0.5) :
      (∫ x : ℝ, exp (s * (x : ℂ)) * U'' x) = -s * ∫ x : ℝ, exp (s * (x : ℂ)) * U' x := by
    have hpos : Tendsto (fun x : ℝ => exp (s * (x : ℂ)) * U' x) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (g := fun x : ℝ => A * Real.exp ((s.re - 1.5) * x))
        (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => ?_) ?_
      · rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
        exact (mul_le_mul_of_nonneg_left (hbd_right x hx).2.1 (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
      · have h1 : Tendsto (fun x : ℝ => (s.re - 1.5) * x) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul A
    have hneg : Tendsto (fun x : ℝ => exp (s * (x : ℂ)) * U' x) atBot (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (g := fun x : ℝ => A * Real.exp ((s.re + tipLambda.re) * x))
        (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_le_atBot (0 : ℝ)).mono fun x hx => ?_) ?_
      · rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
        exact (mul_le_mul_of_nonneg_left (hbd_left x hx).2.1 (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
      · have h1 : Tendsto (fun x : ℝ => (s.re + tipLambda.re) * x) atBot atBot :=
          Tendsto.const_mul_atBot (by linarith) tendsto_id
        simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul A
    have hiu' : Integrable (fun x : ℝ => exp (s * (x : ℂ)) * U' x) := by
      have hc : Continuous (fun x : ℝ => exp (s * (x : ℂ)) * U' x) :=
        (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul hU'_cont
      refine hint_tail_of_bounds hc (by linarith : 0 < s.re + tipLambda.re) (by linarith : 0 < 1.5 - s.re)
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
        exact (mul_le_mul_of_nonneg_left (hbd_left x hx).2.1 (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
      · rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
        exact (mul_le_mul_of_nonneg_left (hbd_right x hx).2.1 (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
    have hiu'' : Integrable (fun x : ℝ => exp (s * (x : ℂ)) * U'' x) := by
      have hc : Continuous (fun x : ℝ => exp (s * (x : ℂ)) * U'' x) :=
        (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul hU''_cont
      refine hint_tail_of_bounds hc (by linarith : 0 < s.re + tipLambda.re) (by linarith : 0 < 0.5 - s.re)
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
        exact (mul_le_mul_of_nonneg_left (hbd_left x hx).2.2 (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
      · rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
        exact (mul_le_mul_of_nonneg_left (hbd_right x hx).2.2 (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
    exact ibp_exp_mul hU'_deriv hU''_cont hpos hneg hiu' hiu''
  exact ⟨U', U'', A, hA_pos, hU'_cont, hU''_cont, hU_deriv, hU'_deriv, hbd_left, hbd_right,
    hint_U'_val, hibp1, hibp2⟩

/-- Standalone vertical contour shift from `Re s = g₂` to `Re s = 0.2` for a
meromorphic Mellin transform `num s / (s * (1 + L⁻¹ exp (2πi s)))` with simple
pole `r₀ / s` at `0` and uniform `K_tail / (1 + y^2)` vertical tails. -/
private theorem mellin_step2_contour_shift {g₂ : ℝ} (hg₂_gt : 1 / 2 - tipLambda.re < g₂)
    (hg₂_neg : g₂ < 0)
    {F : ℂ → ℂ} {r₀ : ℂ} {num : ℂ → ℂ} {a_y b_y : ℝ}
    (hF_diff : Differentiable ℂ F)
    (hFg_bd : bandDecay (fun v => exp ((g₂ : ℂ) * v) * (F v - r₀)) a_y b_y)
    (hnum_diff : DifferentiableOn ℂ num {s : ℂ | -tipLambda.re < s.re ∧ s.re < 0.5})
    (hnum_0 : num 0 = r₀ * ((1 : ℂ) + upperFixedPoint⁻¹ * exp (fullTurn * 0)))
    (hfreq : ∀ y : ℝ,
      num ((g₂ : ℂ) + (y : ℂ) * I) /
        (((g₂ : ℂ) + (y : ℂ) * I) * ((1 : ℂ) + upperFixedPoint⁻¹ * exp (fullTurn * ((g₂ : ℂ) + (y : ℂ) * I)))) =
        𝓕 (lineAt (fun v => exp ((g₂ : ℂ) * v) * (F v - r₀)) 0) (-y / (2 * Real.pi)))
    (hab : a_y < b_y) (ha_le : a_y ≤ 0) (hb_ge : 0 ≤ b_y)
    {K_tail : ℝ} (hKt_pos : 0 < K_tail)
    (htail : ∀ σ ∈ Icc g₂ (0.2 : ℝ), ∀ y : ℝ, 1 ≤ |y| → ∀ y₁ ∈ Ioo a_y b_y,
      ‖exp (-(((σ : ℂ) + (y : ℂ) * I)) * ((0 : ℂ) + (y₁ : ℂ) * I)) *
        (num ((σ : ℂ) + (y : ℂ) * I) /
          (((σ : ℂ) + (y : ℂ) * I) * ((1 : ℂ) + upperFixedPoint⁻¹ * exp (fullTurn * ((σ : ℂ) + (y : ℂ) * I)))))‖ ≤
        K_tail / (1 + y ^ 2)) :
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ x : ℝ, ∀ y₁ ∈ Icc a_y b_y,
      ‖F ((x : ℂ) + (y₁ : ℂ) * I)‖ ≤ C_F * Real.exp (-0.2 * x) := by
  let σ_hi : ℝ := 0.2
  let denomJ (s : ℂ) : ℂ := 1 + upperFixedPoint⁻¹ * exp (fullTurn * s)
  obtain ⟨cJ0, _, hcJ0, _, hJ_den⟩ := J0_denom_lower hg₂_gt
  let F_g (v : ℂ) : ℂ := exp ((g₂ : ℂ) * v) * (F v - r₀)
  have hFg_diff : Differentiable ℂ F_g :=
    (by fun_prop : Differentiable ℂ fun v => exp ((g₂ : ℂ) * v)).mul (hF_diff.sub_const _)
  let M_mer (s : ℂ) : ℂ := num s / (s * denomJ s)
  have hcontM : Continuous (fun y : ℝ => ‖M_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖) := by
    have hc : Continuous (fun y : ℝ => M_mer ((σ_hi : ℂ) + (y : ℂ) * I)) := by
      refine Continuous.div ?_ ?_ fun y => ?_
      · exact hnum_diff.continuousOn.comp_continuous (continuous_const.add (continuous_ofReal.mul continuous_const))
          fun y => by
            change -tipLambda.re < ((σ_hi : ℂ) + (y : ℂ) * I).re ∧ ((σ_hi : ℂ) + (y : ℂ) * I).re < 0.5
            simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, σ_hi]
            exact ⟨by linarith [tipLambda_re_pos], by norm_num⟩
      · exact (continuous_const.add (continuous_ofReal.mul continuous_const)).mul
          (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (continuous_const.add (continuous_ofReal.mul continuous_const))))))
      · refine mul_ne_zero (fun h => by
          have hre : σ_hi = 0 := by simpa [add_re, mul_I_re] using congrArg Complex.re h
          dsimp [σ_hi] at hre; norm_num at hre) ?_
        exact norm_pos_iff.mp (hcJ0.trans_le (hJ_den _ (by
          simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
          exact ⟨by dsimp [σ_hi]; linarith, le_rfl⟩)).1)
    exact hc.norm
  obtain ⟨B_mid, hB_mid⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1) hcontM.continuousOn
  let E_ab : ℝ := Real.exp (max |a_y| |b_y|)
  let C_top : ℝ := max (2 * E_ab * (|B_mid| + 1)) K_tail
  have hC_top : 0 < C_top := lt_of_lt_of_le hKt_pos (le_max_right _ _)
  let C_F : ℝ := (2 * Real.pi)⁻¹ * (C_top * ∫ y : ℝ, (1 + y ^ 2)⁻¹) + 1
  have hC_F_pos : 0 < C_F := by
    have : 0 ≤ (2 * Real.pi)⁻¹ * (C_top * ∫ y : ℝ, (1 + y ^ 2)⁻¹) :=
      mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
        (mul_nonneg hC_top.le (integral_nonneg fun y => by positivity))
    linarith
  have hopen_bd (x : ℝ) (y₁ : ℝ) (hy₁ : y₁ ∈ Ioo a_y b_y) :
      ‖F ((x : ℂ) + (y₁ : ℂ) * I)‖ ≤ C_F * Real.exp (-0.2 * x) := by
    let v : ℂ := (x : ℂ) + (y₁ : ℂ) * I
    let h_v (s : ℂ) : ℂ := exp (-s * v) * num s - r₀ * denomJ s
    have hh_v0 : h_v 0 = 0 := by simp [h_v, denomJ, hnum_0]
    have hh_v_diff : DifferentiableOn ℂ h_v {s : ℂ | -tipLambda.re < s.re ∧ s.re < 0.5} := by
      intro s hs
      have h1 : DifferentiableAt ℂ (fun z => exp (-z * v)) s := by fun_prop
      have h2 : DifferentiableAt ℂ denomJ s := by dsimp only [denomJ]; fun_prop
      exact (h1.differentiableWithinAt.mul (hnum_diff s hs)).sub (h2.differentiableWithinAt.const_mul r₀)
    have hopen_S : IsOpen {s : ℂ | -tipLambda.re < s.re ∧ s.re < 0.5} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    have h0_S : (0 : ℂ) ∈ {s : ℂ | -tipLambda.re < s.re ∧ s.re < 0.5} := by
      simp [tipLambda_re_pos]; norm_num
    have hdsl_diff : DifferentiableOn ℂ (dslope h_v 0) {s : ℂ | -tipLambda.re < s.re ∧ s.re < 0.5} :=
      (Complex.differentiableOn_dslope (hopen_S.mem_nhds h0_S)).mpr hh_v_diff
    let E_v (s : ℂ) : ℂ := dslope h_v 0 s / denomJ s + r₀ / (s - 10)
    have hE_eq {s : ℂ} (hs : s ≠ 0) (hsre : s.re ∈ Icc g₂ σ_hi) :
        E_v s = exp (-s * v) * M_mer s - poleKernel r₀ s := by
      have hden : denomJ s ≠ 0 := norm_pos_iff.mp (hcJ0.trans_le (hJ_den s hsre).1)
      have hs10 : s - 10 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; dsimp [σ_hi] at hsre; linarith [hsre.2]
      dsimp only [E_v, M_mer, poleKernel]
      rw [dslope_of_ne h_v hs, slope_def_field, hh_v0, sub_zero, sub_zero]
      dsimp only [h_v]
      field_simp [hs, hden, hs10]; ring
    have hE_diff : DifferentiableOn ℂ E_v (Icc g₂ σ_hi ×ℂ univ) := by
      intro s hs
      have hsre : s.re ∈ Icc g₂ σ_hi := hs.1
      have hden : denomJ s ≠ 0 := norm_pos_iff.mp (hcJ0.trans_le (hJ_den s hsre).1)
      have hs10 : s - 10 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; dsimp [σ_hi] at hsre; linarith [hsre.2]
      have h1 : DifferentiableWithinAt ℂ (dslope h_v 0) (Icc g₂ σ_hi ×ℂ univ) s :=
        (hdsl_diff s ⟨by linarith [hsre.1], by dsimp [σ_hi] at hsre; linarith [hsre.2]⟩).mono
          fun z hz => ⟨by linarith [hz.1.1], by dsimp [σ_hi] at hz; linarith [hz.1.2]⟩
      have h2 : DifferentiableAt ℂ denomJ s := by dsimp only [denomJ]; fun_prop
      have h3 : DifferentiableAt ℂ (fun z : ℂ => r₀ / (z - 10)) s :=
        (differentiableAt_const r₀).div (differentiableAt_id.sub_const 10) hs10
      exact (h1.div h2.differentiableWithinAt hden).add h3.differentiableWithinAt
    have hE_bd : ∃ C_E : ℝ, ∀ σ ∈ Icc g₂ σ_hi, ∀ y : ℝ, ‖E_v ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_E / (1 + y ^ 2) := by
      obtain ⟨B_E, hB_E⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc g₂ σ_hi ×ℂ Icc (-1 : ℝ) 1)
        (hE_diff.continuousOn.mono fun z hz => ⟨hz.1, trivial⟩)
      let Ex : ℝ := max (Real.exp (-g₂ * x)) (Real.exp (-σ_hi * x))
      have hEx_ge (σ : ℝ) (hσ : σ ∈ Icc g₂ σ_hi) : Real.exp (-σ * x) ≤ Ex := by
        rcases le_total 0 x with hx | hx
        · exact (Real.exp_le_exp.mpr (by nlinarith [hσ.1])).trans (le_max_left _ _)
        · exact (Real.exp_le_exp.mpr (by nlinarith [hσ.2])).trans (le_max_right _ _)
      let C_E : ℝ := 2 * (|B_E| + 1) + Ex * K_tail + 20 * ‖r₀‖
      refine ⟨C_E, fun σ hσ y => ?_⟩
      let s : ℂ := (σ : ℂ) + (y : ℂ) * I
      have hsre : s.re ∈ Icc g₂ σ_hi := by simpa [s] using hσ
      rcases le_or_gt 1 |y| with hy1 | hy1
      · have hs0 : s ≠ 0 := fun h => by
          have := congrArg Complex.im h; simp [s] at this; rw [this, abs_zero] at hy1; linarith
        have hs10 : s - 10 ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp [s] at this; dsimp [σ_hi] at hσ; linarith [hσ.2]
        rw [hE_eq hs0 hsre]
        have hpole : ‖poleKernel r₀ s‖ ≤ (20 * ‖r₀‖) / (1 + y ^ 2) := by
          rw [poleKernel_eq r₀ hs0 hs10, norm_div, norm_mul, norm_neg, norm_ofNat, norm_mul]
          have h1 : |y| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
          have h2 : |y| ≤ ‖s - 10‖ := by
            have := Complex.abs_im_le_norm (s - 10)
            rwa [sub_im, show (10 : ℂ).im = 0 from by norm_num, sub_zero, show s.im = y by simp [s]] at this
          have h1y2 : (1 + y ^ 2) / 2 ≤ ‖s‖ * ‖s - 10‖ := by
            have hy2 : 1 ≤ y ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hy1
            have hmul := mul_le_mul h1 h2 (abs_nonneg y) (norm_nonneg s)
            rw [← sq, sq_abs] at hmul; linarith
          calc
            10 * ‖r₀‖ / (‖s‖ * ‖s - 10‖) ≤ 10 * ‖r₀‖ / ((1 + y ^ 2) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h1y2
            _ = 20 * ‖r₀‖ / (1 + y ^ 2) := by
              have h1y : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
              field_simp [h1y]; ring
        have hG : ‖exp (-s * v) * M_mer s‖ ≤ (Ex * K_tail) / (1 + y ^ 2) := by
          have hfac : ‖exp (-s * v) * M_mer s‖ =
              Real.exp (-σ * x) * ‖exp (-s * ((0 : ℂ) + (y₁ : ℂ) * I)) * M_mer s‖ := by
            rw [norm_mul, norm_mul, norm_exp, norm_exp, ← mul_assoc, ← Real.exp_add]
            congr 2; simp [s, v, Complex.mul_re]
          rw [hfac]
          calc
            Real.exp (-σ * x) * ‖exp (-s * ((0 : ℂ) + (y₁ : ℂ) * I)) * M_mer s‖
                ≤ Ex * (K_tail / (1 + y ^ 2)) :=
              mul_le_mul (hEx_ge σ hσ) (htail σ hσ y hy1 y₁ hy₁) (norm_nonneg _)
                (lt_max_of_lt_left (Real.exp_pos _)).le
            _ = (Ex * K_tail) / (1 + y ^ 2) := by ring
        calc
          ‖exp (-s * v) * M_mer s - poleKernel r₀ s‖
              ≤ ‖exp (-s * v) * M_mer s‖ + ‖poleKernel r₀ s‖ := norm_sub_le _ _
          _ ≤ (Ex * K_tail) / (1 + y ^ 2) + (20 * ‖r₀‖) / (1 + y ^ 2) := add_le_add hG hpole
          _ = (Ex * K_tail + 20 * ‖r₀‖) / (1 + y ^ 2) := (add_div _ _ _).symm
          _ ≤ C_E / (1 + y ^ 2) := div_le_div_of_nonneg_right (by dsimp [C_E]; linarith [abs_nonneg B_E]) (by positivity)
      · have hy_mem : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy1.le
        have hB : ‖E_v s‖ ≤ |B_E| + 1 :=
          (hB_E s ⟨hsre, by simpa [s] using hy_mem⟩).trans (by linarith [le_abs_self B_E])
        have hy2 : 1 + y ^ 2 ≤ 2 := by nlinarith [hy_mem.1, hy_mem.2]
        calc
          ‖E_v s‖ ≤ (2 * (|B_E| + 1)) / (1 + y ^ 2) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + y ^ 2)]; nlinarith [norm_nonneg (E_v s)]
          _ ≤ C_E / (1 + y ^ 2) := div_le_div_of_nonneg_right (by
            dsimp [C_E]; have : 0 ≤ Ex * K_tail := mul_nonneg (lt_max_of_lt_left (Real.exp_pos _)).le hKt_pos.le
            linarith [norm_nonneg r₀]) (by positivity)
    obtain ⟨C_E, hCE⟩ := hE_bd
    have hshift_eq := vertical_line_integrals_equal (by dsimp [σ_hi]; linarith : g₂ ≤ σ_hi) hE_diff hCE
    have hL_eval : (∫ y : ℝ, E_v ((g₂ : ℂ) + (y : ℂ) * I)) = (2 * Real.pi : ℂ) * (F v - r₀) := by
      have hpt (y : ℝ) : E_v ((g₂ : ℂ) + (y : ℂ) * I) =
          exp (-((g₂ : ℂ) + (y : ℂ) * I) * v) * M_mer ((g₂ : ℂ) + (y : ℂ) * I) -
            poleKernel r₀ ((g₂ : ℂ) + (y : ℂ) * I) :=
        hE_eq (fun h => hg₂_neg.ne (by simpa using congrArg Complex.re h))
          (by simp; dsimp [σ_hi]; linarith)
      simp_rw [hpt]
      have hiF := hFg_bd.integrable hFg_diff.continuous (Ioo_subset_Icc_self hy₁)
      have hiFF := line_fourier_integrable hFg_diff hy₁ hFg_bd
      have hA_eq (y : ℝ) :
          exp (-((g₂ : ℂ) + (y : ℂ) * I) * v) * M_mer ((g₂ : ℂ) + (y : ℂ) * I) =
            exp (-((g₂ : ℂ) * v)) * (exp (-((y : ℂ) * (x : ℂ)) * I) *
              𝓕 (lineAt F_g y₁) (-y / (2 * Real.pi))) := by
        let ξ : ℝ := -y / (2 * Real.pi)
        have hξ : -(2 * Real.pi * ξ) = y := by dsimp [ξ]; field_simp [Real.two_pi_pos.ne']
        have hM : M_mer ((g₂ : ℂ) + (y : ℂ) * I) = 𝓕 (lineAt F_g 0) ξ := hfreq y
        have hsh : 𝓕 (lineAt F_g y₁) ξ = (Real.exp (y * y₁) : ℂ) * 𝓕 (lineAt F_g 0) ξ := by
          rcases le_total 0 y₁ with hy0 | hy0
          · have h1 := line_fourier_shift hFg_diff hy0 (hFg_bd.mono ha_le hy₁.2.le) ξ
            simpa [sub_zero, show -(2 * Real.pi * ξ) * y₁ = y * y₁ by linear_combination y₁ * hξ] using h1
          · have h1 := line_fourier_shift hFg_diff hy0 (hFg_bd.mono hy₁.1.le hb_ge) ξ
            have h2 := congrArg (fun z : ℂ => (Real.exp (y * y₁) : ℂ) * z) h1
            dsimp only at h2
            rw [zero_sub, show -(2 * Real.pi * ξ) * (-y₁) = -(y * y₁) by linear_combination -y₁ * hξ,
              ← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one, one_mul] at h2
            exact h2.symm
        rw [hM, hsh, ofReal_exp, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
        congr 2; dsimp only [v]; push_cast
        linear_combination -(y : ℂ) * (y₁ : ℂ) * Complex.I_sq
      have hiG : Integrable (fun y : ℝ =>
          exp (-((g₂ : ℂ) + (y : ℂ) * I) * v) * M_mer ((g₂ : ℂ) + (y : ℂ) * I)) := by
        simp_rw [hA_eq]
        have hcomp : Integrable (fun y : ℝ => 𝓕 (lineAt F_g y₁) (-y / (2 * Real.pi))) := by
          have hrew : (fun y : ℝ => 𝓕 (lineAt F_g y₁) (-y / (2 * Real.pi))) =
              fun y => 𝓕 (lineAt F_g y₁) ((-(2 * Real.pi)⁻¹) * y) := by ext y; congr 1; ring
          rw [hrew]; exact hiFF.comp_mul_left' (neg_ne_zero.mpr (inv_ne_zero Real.two_pi_pos.ne'))
        apply (hcomp.norm.const_mul ‖exp (-((g₂ : ℂ) * v))‖).mono'
        · have hc : Continuous (fun y : ℝ => exp (-((g₂ : ℂ) * v)) *
              (exp (-((y : ℂ) * (x : ℂ)) * I) * 𝓕 (lineAt F_g y₁) (-y / (2 * Real.pi)))) :=
            continuous_const.mul ((Complex.continuous_exp.comp
              (((continuous_ofReal.mul continuous_const).neg).mul continuous_const)).mul
              ((line_fourier_continuous hiF).comp (continuous_neg.div_const _)))
          exact hc.aestronglyMeasurable
        · filter_upwards with y
          rw [norm_mul, norm_mul, show ‖exp (-((y : ℂ) * (x : ℂ)) * I)‖ = 1 by
            rw [show -((y : ℂ) * (x : ℂ)) * I = ((-(y * x) : ℝ) : ℂ) * I by push_cast; ring,
              norm_exp_ofReal_mul_I], one_mul]
      have hiP : Integrable (fun y : ℝ => poleKernel r₀ ((g₂ : ℂ) + (y : ℂ) * I)) := by
        have hiE : Integrable (fun y : ℝ => E_v ((g₂ : ℂ) + (y : ℂ) * I)) := by
          have hc : Continuous (fun y : ℝ => E_v ((g₂ : ℂ) + (y : ℂ) * I)) :=
            hE_diff.continuousOn.comp_continuous (continuous_const.add (continuous_ofReal.mul continuous_const))
              fun y => ⟨by simp; dsimp [σ_hi]; linarith, trivial⟩
          exact ((integrable_inv_one_add_sq.const_mul C_E).mono' hc.aestronglyMeasurable
            (Eventually.of_forall fun y => by
              have := hCE g₂ ⟨le_rfl, by dsimp [σ_hi]; linarith⟩ y; rwa [div_eq_mul_inv] at this))
        have heq : (fun y : ℝ => poleKernel r₀ ((g₂ : ℂ) + (y : ℂ) * I)) =
            fun y : ℝ => exp (-((g₂ : ℂ) + (y : ℂ) * I) * v) * M_mer ((g₂ : ℂ) + (y : ℂ) * I) -
              E_v ((g₂ : ℂ) + (y : ℂ) * I) := by ext y; rw [hpt y]; ring
        rw [heq]; exact hiG.sub hiE
      rw [integral_sub hiG hiP, poleKernel_integral_neg r₀ hg₂_neg, sub_zero]
      simp_rw [hA_eq]
      rw [integral_const_mul, ← fourier_inversion_vertical hiF hiFF (lineAt_continuous hFg_diff.continuous y₁) x]
      change exp (-((g₂ : ℂ) * v)) * ((2 * Real.pi : ℂ) * (exp ((g₂ : ℂ) * v) * (F v - r₀))) = _
      calc
        _ = (2 * Real.pi : ℂ) * (exp (-((g₂ : ℂ) * v)) * exp ((g₂ : ℂ) * v)) * (F v - r₀) := by ring
        _ = (2 * Real.pi : ℂ) * (F v - r₀) := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
    have hdom2 (y : ℝ) : ‖exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * M_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp (-0.2 * x) * (C_top * (1 + y ^ 2)⁻¹) := by
      have hre2 : (-((σ_hi : ℂ) + (y : ℂ) * I) * v).re = -0.2 * x + y * y₁ := by
        dsimp only [σ_hi, v]
        rw [neg_mul, neg_re, mul_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
          add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
          add_im, ofReal_im, mul_I_im, ofReal_re, zero_add,
          add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]; ring
      rcases le_or_gt 1 |y| with hy1 | hy1
      · have ht := htail σ_hi ⟨by dsimp [σ_hi]; linarith, le_rfl⟩ y hy1 y₁ hy₁
        have hfac : ‖exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * M_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖ =
            Real.exp (-0.2 * x) * ‖exp (-((σ_hi : ℂ) + (y : ℂ) * I) * ((0 : ℂ) + (y₁ : ℂ) * I)) *
              M_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖ := by
          rw [norm_mul, norm_mul, norm_exp, norm_exp, hre2, Real.exp_add, mul_assoc]
          congr 2; rw [show (-((σ_hi : ℂ) + (y : ℂ) * I) * ((0 : ℂ) + (y₁ : ℂ) * I)).re = y * y₁ by
            simp [Complex.mul_re]]
        rw [hfac]
        refine mul_le_mul_of_nonneg_left (ht.trans ?_) (Real.exp_pos _).le
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · have hy_mem : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy1.le
        have hMb : ‖M_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖ ≤ |B_mid| + 1 := by
          have := hB_mid y hy_mem; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
          linarith [le_abs_self B_mid]
        have hyy₁ : y * y₁ ≤ max |a_y| |b_y| := by
          have h1 : |y * y₁| = |y| * |y₁| := abs_mul y y₁
          have h2 : |y₁| ≤ max |a_y| |b_y| := by
            rw [abs_le]; constructor <;>
              linarith [hy₁.1, hy₁.2, neg_abs_le a_y, le_abs_self b_y, le_max_left |a_y| |b_y|, le_max_right |a_y| |b_y|]
          calc
            y * y₁ ≤ |y * y₁| := le_abs_self _
            _ = |y| * |y₁| := h1
            _ ≤ 1 * max |a_y| |b_y| := mul_le_mul hy1.le h2 (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        have hy2 : 1 + y ^ 2 ≤ 2 := by nlinarith [hy_mem.1, hy_mem.2]
        rw [norm_mul, norm_exp, hre2, Real.exp_add, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        calc
          Real.exp (y * y₁) * ‖M_mer ((σ_hi : ℂ) + (y : ℂ) * I)‖
              ≤ E_ab * (|B_mid| + 1) := mul_le_mul (Real.exp_le_exp.mpr hyy₁) hMb (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ (2 * E_ab * (|B_mid| + 1)) * (1 + y ^ 2)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + y ^ 2)]
            have : 0 ≤ E_ab * (|B_mid| + 1) := by dsimp [E_ab]; positivity
            nlinarith
          _ ≤ C_top * (1 + y ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hpt2 (y : ℝ) : E_v ((σ_hi : ℂ) + (y : ℂ) * I) =
        exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * M_mer ((σ_hi : ℂ) + (y : ℂ) * I) -
          poleKernel r₀ ((σ_hi : ℂ) + (y : ℂ) * I) :=
      hE_eq (fun h => by
        have hre : σ_hi = 0 := by simpa [add_re, mul_I_re] using congrArg Complex.re h
        dsimp [σ_hi] at hre; norm_num at hre)
        (by
          simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
          exact ⟨by dsimp [σ_hi]; linarith, le_rfl⟩)
    have hcE2 : Continuous (fun y : ℝ => E_v ((σ_hi : ℂ) + (y : ℂ) * I)) :=
      hE_diff.continuousOn.comp_continuous (continuous_const.add (continuous_ofReal.mul continuous_const))
        fun y => ⟨by
          change ((σ_hi : ℂ) + (y : ℂ) * I).re ∈ Icc g₂ σ_hi
          simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
          exact ⟨by dsimp [σ_hi]; linarith, le_rfl⟩, trivial⟩
    have hcG2 : Continuous (fun y : ℝ => exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * M_mer ((σ_hi : ℂ) + (y : ℂ) * I)) := by
      have hcP : Continuous (fun y : ℝ => poleKernel r₀ ((σ_hi : ℂ) + (y : ℂ) * I)) := by
        unfold poleKernel
        refine (continuous_const.div (continuous_const.add (continuous_ofReal.mul continuous_const)) fun y h => by
          have hre : σ_hi = 0 := by simpa [add_re, mul_I_re] using congrArg Complex.re h
          dsimp [σ_hi] at hre; norm_num at hre).sub
          (continuous_const.div ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const)
            fun y h => by
              have hre : σ_hi - 10 = 0 := by simpa [sub_re, add_re, mul_I_re] using congrArg Complex.re h
              dsimp [σ_hi] at hre; norm_num at hre)
      have heq : (fun y : ℝ => exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * M_mer ((σ_hi : ℂ) + (y : ℂ) * I)) =
          fun y : ℝ => E_v ((σ_hi : ℂ) + (y : ℂ) * I) + poleKernel r₀ ((σ_hi : ℂ) + (y : ℂ) * I) := by
        ext y; rw [hpt2 y]; ring
      rw [heq]; exact hcE2.add hcP
    have hiG2 : Integrable (fun y : ℝ => exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * M_mer ((σ_hi : ℂ) + (y : ℂ) * I)) :=
      ((integrable_inv_one_add_sq.const_mul C_top).const_mul (Real.exp (-0.2 * x))).mono'
        hcG2.aestronglyMeasurable (Eventually.of_forall hdom2)
    have hR_eval : (∫ y : ℝ, E_v ((σ_hi : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ, exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * M_mer ((σ_hi : ℂ) + (y : ℂ) * I)) -
          (2 * Real.pi : ℂ) * r₀ := by
      simp_rw [hpt2]
      have hiP2 : Integrable (fun y : ℝ => poleKernel r₀ ((σ_hi : ℂ) + (y : ℂ) * I)) := by
        have hiE : Integrable (fun y : ℝ => E_v ((σ_hi : ℂ) + (y : ℂ) * I)) :=
          ((integrable_inv_one_add_sq.const_mul C_E).mono' hcE2.aestronglyMeasurable
            (Eventually.of_forall fun y => by
              have := hCE σ_hi ⟨by dsimp [σ_hi]; linarith, le_rfl⟩ y; rwa [div_eq_mul_inv] at this))
        have heq : (fun y : ℝ => poleKernel r₀ ((σ_hi : ℂ) + (y : ℂ) * I)) =
            fun y : ℝ => exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * M_mer ((σ_hi : ℂ) + (y : ℂ) * I) -
              E_v ((σ_hi : ℂ) + (y : ℂ) * I) := by ext y; rw [hpt2 y]; ring
        rw [heq]; exact hiG2.sub hiE
      rw [integral_sub hiG2 hiP2,
        poleKernel_integral_pos r₀ (by dsimp [σ_hi]; norm_num) (by dsimp [σ_hi]; norm_num)]
    have hF_eq : (2 * Real.pi : ℂ) * F v =
        ∫ y : ℝ, exp (-((σ_hi : ℂ) + (y : ℂ) * I) * v) * M_mer ((σ_hi : ℂ) + (y : ℂ) * I) := by
      rw [hL_eval, hR_eval] at hshift_eq; linear_combination hshift_eq
    have h1 := congrArg norm hF_eq
    rw [norm_mul, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [← ofReal_ofNat, ← ofReal_mul, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]] at h1
    have hbd : (2 * Real.pi) * ‖F v‖ ≤ Real.exp (-0.2 * x) * (C_top * ∫ y : ℝ, (1 + y ^ 2)⁻¹) := by
      rw [h1]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_mono hiG2.norm ((integrable_inv_one_add_sq.const_mul C_top).const_mul (Real.exp (-0.2 * x))) hdom2
    calc
      ‖F v‖ = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ‖F v‖) := by field_simp [Real.two_pi_pos.ne']
      _ ≤ (2 * Real.pi)⁻¹ * (Real.exp (-0.2 * x) * (C_top * ∫ y : ℝ, (1 + y ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr Real.two_pi_pos.le)
      _ ≤ C_F * Real.exp (-0.2 * x) := by
        dsimp only [C_F]; nlinarith [Real.exp_pos (-0.2 * x)]
  refine ⟨C_F, hC_F_pos, fun x y₁ hy₁ => ?_⟩
  have hcl : y₁ ∈ closure (Ioo a_y b_y) := by rwa [closure_Ioo hab.ne]
  have hclosed : IsClosed {y : ℝ | ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ C_F * Real.exp (-0.2 * x)} :=
    isClosed_le ((hF_diff.continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const))).norm)
      continuous_const
  exact (closure_minimal (fun y hy => hopen_bd x y hy) hclosed) hcl

set_option maxHeartbeats 1200000 in
/-- **Step 2 of Tip-Layer Rigidity:**
Under the same hypotheses as `mellin_strip_step1` plus the exterior bound on `y ∈ [-π, 0]`,
both `H v = Q v * exp (-cδ * I * exp v)` on `y ∈ [-π, 0]` and
`Cfun v = (Q v - L⁻¹ Q (v - fullTurn)) * exp (-cδ * I * exp v)` on `y ∈ [0, π]`
decay exponentially like `exp (-0.2 * x)` as `x → +∞`. -/
private theorem mellin_strip_step2 {f : ℂ → ℂ} {γ cδ C_env : ℝ}
    (hf : Differentiable ℂ f)
    (hγ : γ ∈ Ioo (0 : ℝ) (tipLambda.re - 1 / 2))
    (hcδ : 0 < cδ) (hC : 0 < C_env)
    (hband : ∀ v : ℂ, v.im ∈ Icc 0 Real.pi →
      ‖f (exp (tipLambda * v))‖ ≤ C_env * (1 + Real.exp v.re) ^ γ ∧
      ‖f (exp (tipLambda * (v - fullTurn)))‖ ≤ C_env * (1 + Real.exp v.re) ^ γ ∧
      ‖(f (exp (tipLambda * v)) - upperFixedPoint⁻¹ * f (exp (tipLambda * (v - fullTurn)))) *
        exp (-(cδ : ℂ) * I * exp v)‖ ≤ C_env * (1 + Real.exp v.re) ^ γ)
    (hH_band : ∀ v : ℂ, v.im ∈ Icc (-Real.pi) 0 →
      ‖f (exp (tipLambda * v)) * exp (-(cδ : ℂ) * I * exp v)‖ ≤ C_env * (1 + Real.exp v.re) ^ γ) :
    let Q (v : ℂ) : ℂ := f (exp (tipLambda * v))
    let H (v : ℂ) : ℂ := Q v * exp (-(cδ : ℂ) * I * exp v)
    let Cfun (v : ℂ) : ℂ := (Q v - upperFixedPoint⁻¹ * Q (v - fullTurn)) * exp (-(cδ : ℂ) * I * exp v)
    ∃ C_H C_C : ℝ, 0 < C_H ∧ 0 < C_C ∧
      (∀ x : ℝ, ∀ y ∈ Icc (-Real.pi) 0, ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤ C_H * Real.exp (-0.2 * x)) ∧
      (∀ x : ℝ, ∀ y ∈ Icc 0 Real.pi, ‖Cfun ((x : ℂ) + (y : ℂ) * I)‖ ≤ C_C * Real.exp (-0.2 * x)) := by
  intro Q H Cfun
  let a₀ : ℂ := f 0
  let b₀ : ℂ := (1 - upperFixedPoint⁻¹) * a₀
  let L : ℂ := upperFixedPoint
  have hQ_diff : Differentiable ℂ Q := fun v =>
    (hf _).comp v ((differentiableAt_id.const_mul tipLambda).cexp)
  have hQ_per (v : ℂ) : Q (v + tipPeriod) = Q v := by
    dsimp only [Q]; rw [mul_add, tipLambda_period, exp_add, exp_fullTurn, mul_one]
  have hE_diff : Differentiable ℂ (fun v : ℂ => exp (-(cδ : ℂ) * I * exp v)) := by fun_prop
  have hH_diff : Differentiable ℂ H := hQ_diff.mul hE_diff
  have hC_diff : Differentiable ℂ Cfun :=
    (hQ_diff.sub ((hQ_diff.comp (differentiable_id.sub_const fullTurn)).const_mul _)).mul hE_diff
  obtain ⟨M1, hM1, hstep1⟩ := mellin_strip_step1 hf hγ hcδ hC hband
  -- Invoke `mellin_step2_osc_derivs` at `y = π` (`ω = cδ`) and `y = -2π` (`ω = -cδ`)
  obtain ⟨Uπ', Uπ'', Aπ, hAπ, hUπ'_cont, hUπ''_cont, _, _, hUπ_L, hUπ_R, hUπ_int, hUπ_ibp1, hUπ_ibp2⟩ :=
    mellin_step2_osc_derivs (shift := (Real.pi : ℂ) * I) (ω := cδ) (M1 := M1) hf hM1
      (by simp; constructor <;> linarith [Real.pi_pos])
      (fun z hz => by
        have hzim : z.im ∈ Icc (1 : ℝ) 4 := by
          have := abs_le.mp hz
          simp only [mul_I_im, ofReal_re] at this
          constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_d4]
        have h1 := hstep1 z.re z.im hzim
        rwa [re_add_im z] at h1)
  let M1' : ℝ := M1 * Real.exp (-2.5 * tipPeriod.re)
  have hM1' : 0 < M1' := by dsimp [M1']; positivity
  obtain ⟨U0', U0'', A0, hA0, hU0'_cont, hU0''_cont, _, _, hU0_L, hU0_R, hU0_int, hU0_ibp1, hU0_ibp2⟩ :=
    mellin_step2_osc_derivs (shift := -fullTurn) (ω := -cδ) (M1 := M1') hf hM1'
      (by simp [fullTurn]; linarith [Real.pi_pos])
      (fun z hz => by
        have hzim : (z + tipPeriod).im ∈ Icc (1 : ℝ) 4 := by
          have := abs_le.mp hz
          simp only [neg_im, fullTurn_im] at this
          rw [add_im]
          constructor <;> linarith [tipPeriod_bounds.2.1, tipPeriod_bounds.2.2, Real.pi_gt_three, Real.pi_lt_d4]
        have h1 := hstep1 (z + tipPeriod).re (z + tipPeriod).im hzim
        rw [re_add_im (z + tipPeriod)] at h1
        change ‖Q z‖ ≤ M1' * Real.exp (-2.5 * z.re)
        rw [← hQ_per z]
        refine h1.trans_eq ?_
        rw [add_re, mul_add, Real.exp_add]; dsimp only [M1']; ring)
  -- Laplace transforms `J₀`, `J_π` of `U0'`, `Uπ'`
  let J₀ (s : ℂ) : ℂ := ∫ x : ℝ, exp (s * (x : ℂ)) * U0' x
  let J_π (s : ℂ) : ℂ := ∫ x : ℝ, exp (s * (x : ℂ)) * Uπ' x
  have hJ₀_diff : DifferentiableOn ℂ J₀ {s : ℂ | -tipLambda.re < s.re ∧ s.re < 0.5} :=
    (laplace_twoSided_diff hU0'_cont hA0 tipLambda_re_pos (by norm_num : (0 : ℝ) < 1.5)
      (fun x hx => (hU0_L x hx).2.1) (fun x hx => (hU0_R x hx).2.1)).mono
      fun _ hs => ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hJπ_diff : DifferentiableOn ℂ J_π {s : ℂ | -tipLambda.re < s.re ∧ s.re < 0.5} :=
    (laplace_twoSided_diff hUπ'_cont hAπ tipLambda_re_pos (by norm_num : (0 : ℝ) < 1.5)
      (fun x hx => (hUπ_L x hx).2.1) (fun x hx => (hUπ_R x hx).2.1)).mono
      fun _ hs => ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hJ₀_0 : J₀ 0 = -a₀ := by simpa [J₀] using hU0_int
  have hJπ_0 : J_π 0 = -a₀ := by simpa [J_π] using hUπ_int
  -- Choose strip `[g₂, σ_hi]` with `g₂ ∈ (1/2 - α, -γ)` and `σ_hi = 0.2`
  let g₂ : ℝ := (1 / 2 - tipLambda.re - γ) / 2
  let σ_hi : ℝ := 0.2
  have hg₂_gt : 1 / 2 - tipLambda.re < g₂ := by dsimp [g₂]; linarith [hγ.2]
  have hg₂_lt : g₂ < -γ := by dsimp [g₂]; linarith [hγ.2]
  have hg₂_neg : g₂ < 0 := by linarith [hγ.1]
  have hg₂_gt_negα : -tipLambda.re < g₂ := by linarith
  -- Uniform `B_J / ‖s‖` bound for `J₀` and `J_π` on `s.re ∈ [g₂, 0.2]`
  let B_J : ℝ := (A0 + Aπ) * (1 / (g₂ + tipLambda.re) + 1 / (0.5 - σ_hi))
  have hBJ_pos : 0 < B_J := by
    have h1 : 0 < g₂ + tipLambda.re := by linarith
    have h2 : 0 < 0.5 - σ_hi := by dsimp [σ_hi]; norm_num
    dsimp [B_J]; positivity
  have hJ_bound_core {W' W'' : ℝ → ℂ} {AW : ℝ} (hAW : 0 < AW) (hAW_le : AW ≤ A0 + Aπ)
      (hW''_cont : Continuous W'')
      (hL : ∀ x : ℝ, x ≤ 0 → ‖W'' x‖ ≤ AW * Real.exp (tipLambda.re * x))
      (hR : ∀ x : ℝ, 0 ≤ x → ‖W'' x‖ ≤ AW * Real.exp (-0.5 * x))
      (hibp : ∀ s : ℂ, -tipLambda.re < s.re → s.re < 0.5 →
        (∫ x : ℝ, exp (s * (x : ℂ)) * W'' x) = -s * ∫ x : ℝ, exp (s * (x : ℂ)) * W' x)
      {s : ℂ} (hsre : s.re ∈ Icc g₂ σ_hi) (hs0 : s ≠ 0) :
      ‖∫ x : ℝ, exp (s * (x : ℂ)) * W' x‖ ≤ B_J / ‖s‖ := by
    have hs1 : -tipLambda.re < s.re := lt_of_lt_of_le hg₂_gt_negα hsre.1
    have hs2 : s.re < 0.5 := lt_of_le_of_lt hsre.2 (by dsimp [σ_hi]; norm_num)
    have h1 := congrArg norm (hibp s hs1 hs2)
    rw [norm_mul, norm_neg] at h1
    have hposL : 0 < g₂ + tipLambda.re := by linarith
    have hposR : 0 < 0.5 - σ_hi := by dsimp [σ_hi]; norm_num
    have hdomL : IntegrableOn (fun x : ℝ => AW * Real.exp ((g₂ + tipLambda.re) * x)) (Iic 0) :=
      (integrableOn_exp_mul_Iic hposL 0).const_mul AW
    have hdomR : IntegrableOn (fun x : ℝ => AW * Real.exp (-(0.5 - σ_hi) * x)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hposR) 0).const_mul AW
    have hcW : Continuous (fun x : ℝ => exp (s * (x : ℂ)) * W'' x) :=
      (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul hW''_cont
    have hbdL (x : ℝ) (hx : x ≤ 0) : ‖exp (s * (x : ℂ)) * W'' x‖ ≤ AW * Real.exp ((g₂ + tipLambda.re) * x) := by
      rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
      calc
        Real.exp (s.re * x) * ‖W'' x‖ ≤ Real.exp (s.re * x) * (AW * Real.exp (tipLambda.re * x)) :=
          mul_le_mul_of_nonneg_left (hL x hx) (Real.exp_pos _).le
        _ = AW * Real.exp ((s.re + tipLambda.re) * x) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ AW * Real.exp ((g₂ + tipLambda.re) * x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hsre.1, hx])) hAW.le
    have hbdR (x : ℝ) (hx : 0 ≤ x) : ‖exp (s * (x : ℂ)) * W'' x‖ ≤ AW * Real.exp (-(0.5 - σ_hi) * x) := by
      rw [norm_mul, norm_exp, show (s * (x : ℂ)).re = s.re * x by simp]
      calc
        Real.exp (s.re * x) * ‖W'' x‖ ≤ Real.exp (s.re * x) * (AW * Real.exp (-0.5 * x)) :=
          mul_le_mul_of_nonneg_left (hR x hx) (Real.exp_pos _).le
        _ = AW * Real.exp ((s.re - 0.5) * x) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ AW * Real.exp (-(0.5 - σ_hi) * x) := by
          have hs_le : s.re ≤ 0.2 := hsre.2
          have harg : s.re - 0.5 ≤ -(0.5 - σ_hi) := by dsimp only [σ_hi]; linarith
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right harg hx)) hAW.le
    have hiL : IntegrableOn (fun x : ℝ => exp (s * (x : ℂ)) * W'' x) (Iic 0) :=
      hdomL.mono' hcW.aestronglyMeasurable ((ae_restrict_mem measurableSet_Iic).mono fun x hx => hbdL x (mem_Iic.mp hx))
    have hiR : IntegrableOn (fun x : ℝ => exp (s * (x : ℂ)) * W'' x) (Ioi 0) :=
      hdomR.mono' hcW.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => hbdR x (mem_Ioi.mp hx).le)
    have hunion : (∫ x : ℝ, exp (s * (x : ℂ)) * W'' x) =
        (∫ x in Iic (0 : ℝ), exp (s * (x : ℂ)) * W'' x) + (∫ x in Ioi (0 : ℝ), exp (s * (x : ℂ)) * W'' x) := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hiL hiR]
    have hIL : ‖∫ x in Iic (0 : ℝ), exp (s * (x : ℂ)) * W'' x‖ ≤ AW * (1 / (g₂ + tipLambda.re)) := by
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_ae_restrict hiL.norm hdomL
        ((ae_restrict_mem measurableSet_Iic).mono fun x hx => hbdL x (mem_Iic.mp hx))).trans ?_)
      rw [integral_const_mul, integral_exp_mul_Iic hposL 0, mul_zero, Real.exp_zero]
    have hIR : ‖∫ x in Ioi (0 : ℝ), exp (s * (x : ℂ)) * W'' x‖ ≤ AW * (1 / (0.5 - σ_hi)) := by
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_ae_restrict hiR.norm hdomR
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => hbdR x (mem_Ioi.mp hx).le)).trans ?_)
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hposR) 0, mul_zero, Real.exp_zero,
        div_neg, neg_div, neg_neg]
    have htot : ‖s‖ * ‖∫ x : ℝ, exp (s * (x : ℂ)) * W' x‖ ≤ B_J := by
      rw [← h1, hunion]
      calc
        ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ AW * (1 / (g₂ + tipLambda.re)) + AW * (1 / (0.5 - σ_hi)) := add_le_add hIL hIR
        _ = AW * (1 / (g₂ + tipLambda.re) + 1 / (0.5 - σ_hi)) := by ring
        _ ≤ B_J := mul_le_mul_of_nonneg_right hAW_le (by positivity)
    rw [le_div_iff₀ (norm_pos_iff.mpr hs0), mul_comm]
    exact htot
  have hJ₀_bd {s : ℂ} (hsre : s.re ∈ Icc g₂ σ_hi) (hs0 : s ≠ 0) : ‖J₀ s‖ ≤ B_J / ‖s‖ :=
    hJ_bound_core hA0 (by linarith) hU0''_cont (fun x hx => (hU0_L x hx).2.2)
      (fun x hx => (hU0_R x hx).2.2) hU0_ibp2 hsre hs0
  have hJπ_bd {s : ℂ} (hsre : s.re ∈ Icc g₂ σ_hi) (hs0 : s ≠ 0) : ‖J_π s‖ ≤ B_J / ‖s‖ :=
    hJ_bound_core hAπ (by linarith) hUπ''_cont (fun x hx => (hUπ_L x hx).2.2)
      (fun x hx => (hUπ_R x hx).2.2) hUπ_ibp2 hsre hs0
  -- Band decay for `H_g v = exp (g₂ v) (H v - a₀)` on `[-π, 0]` and `C_g v = exp (g₂ v) (Cfun v - b₀)` on `[0, π]`
  obtain ⟨M_L, hM_L, hleft⟩ := entire_tip_left_asymptotics hf
  have hQ_le_exp {x : ℝ} (hx : 0 ≤ x) : (1 + Real.exp x) ^ γ ≤ 2 * Real.exp (γ * x) := by
    have h1 : 1 + Real.exp x ≤ 2 * Real.exp x := by linarith [Real.one_le_exp hx]
    have hγ1 : γ ≤ 1 := by linarith [hγ.2, tipDecayExp_bounds.2]
    calc
      (1 + Real.exp x) ^ γ ≤ (2 * Real.exp x) ^ γ := Real.rpow_le_rpow (by positivity) h1 hγ.1.le
      _ = (2 : ℝ) ^ γ * Real.exp (γ * x) := by
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm x γ]
      _ ≤ 2 * Real.exp (γ * x) := by
        have h2γ : (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
        rw [Real.rpow_one] at h2γ; exact mul_le_mul_of_nonneg_right h2γ (Real.exp_pos _).le
  have hexp_sub_one_le (z : ℂ) (hz : ‖z‖ ≤ cδ) : ‖exp z - 1‖ ≤ Real.exp cδ * ‖z‖ := by
    have hftc : (∫ t in (0 : ℝ)..1, z * exp ((t : ℂ) * z)) = exp z - 1 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => exp ((r : ℂ) * z)) (z * exp ((t : ℂ) * z)) t := by
        intro t _
        have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * z) z t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
        simpa [mul_comm] using h1.cexp
      have hc : Continuous (fun t : ℝ => z * exp ((t : ℂ) * z)) :=
        continuous_const.mul (Complex.continuous_exp.comp (continuous_ofReal.mul continuous_const))
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
    rw [← hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := Real.exp cδ * ‖z‖) (f := fun t : ℝ => z * exp ((t : ℂ) * z)) (fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        rw [norm_mul, norm_exp, mul_comm ‖z‖]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        calc
          ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
          _ = t * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          _ ≤ 1 * cδ := mul_le_mul ht.2 hz (norm_nonneg _) zero_le_one
          _ = cδ := one_mul cδ)
    simpa only [sub_zero, abs_one, mul_one] using hle
  let H_g (v : ℂ) : ℂ := exp ((g₂ : ℂ) * v) * (H v - a₀)
  let C_g (v : ℂ) : ℂ := exp ((g₂ : ℂ) * v) * (Cfun v - b₀)
  have hHg_diff : Differentiable ℂ H_g := (by fun_prop : Differentiable ℂ fun v => exp ((g₂ : ℂ) * v)).mul (hH_diff.sub_const _)
  have hCg_diff : Differentiable ℂ C_g := (by fun_prop : Differentiable ℂ fun v => exp ((g₂ : ℂ) * v)).mul (hC_diff.sub_const _)
  let d_band : ℝ := min (g₂ + tipLambda.re) (-(g₂ + γ))
  have hd_band : 0 < d_band := lt_min (by linarith) (by linarith)
  have hHg_bd : bandDecay H_g (-Real.pi) 0 := by
    let AH : ℝ := Real.exp cδ * (M_L + cδ * ‖a₀‖) + 2 * C_env + ‖a₀‖
    refine ⟨AH, d_band, by dsimp [AH]; positivity, hd_band, fun y hy x => ?_⟩
    let v : ℂ := (x : ℂ) + (y : ℂ) * I
    change ‖exp ((g₂ : ℂ) * v) * (H v - a₀)‖ ≤ _
    rw [norm_mul, norm_exp, show ((g₂ : ℂ) * v).re = g₂ * x by simp [v]]
    rcases le_total x 0 with hx | hx
    · have hα_lt1 : tipLambda.re < 1 := by linarith [tipDecayExp_bounds.2]
      have hexp_le : Real.exp x ≤ Real.exp (tipLambda.re * x) := Real.exp_le_exp.mpr (by nlinarith)
      have hz_norm : ‖-(cδ : ℂ) * I * exp v‖ ≤ cδ := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hcδ.le, norm_I,
          mul_one, norm_exp, show v.re = x by simp [v]]
        exact mul_le_of_le_one_right hcδ.le (Real.exp_le_one_iff.mpr hx)
      have hEv_norm : ‖exp (-(cδ : ℂ) * I * exp v)‖ ≤ Real.exp cδ := by
        rw [norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hz_norm)
      have hEv_sub : ‖exp (-(cδ : ℂ) * I * exp v) - 1‖ ≤ Real.exp cδ * (cδ * Real.exp x) := by
        have := hexp_sub_one_le _ hz_norm
        rwa [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hcδ.le, norm_I,
          mul_one, norm_exp, show v.re = x by simp [v]] at this
      have hQ1 := (hleft v (by simp [v, hx]) (by simp [v]; constructor <;> linarith [hy.1, hy.2, Real.pi_pos])).1
      simp only [v, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] at hQ1
      have hdecomp : H v - a₀ = (Q v - a₀) * exp (-(cδ : ℂ) * I * exp v) + a₀ * (exp (-(cδ : ℂ) * I * exp v) - 1) := by
        dsimp only [H]; ring
      have hH_le : ‖H v - a₀‖ ≤ (Real.exp cδ * (M_L + cδ * ‖a₀‖)) * Real.exp (tipLambda.re * x) := by
        rw [hdecomp]
        calc
          ‖_ + _‖ ≤ ‖Q v - a₀‖ * ‖exp (-(cδ : ℂ) * I * exp v)‖ + ‖a₀‖ * ‖exp (-(cδ : ℂ) * I * exp v) - 1‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ (M_L * Real.exp (tipLambda.re * x)) * Real.exp cδ +
              ‖a₀‖ * (Real.exp cδ * (cδ * Real.exp (tipLambda.re * x))) :=
            add_le_add (mul_le_mul hQ1 hEv_norm (norm_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left (hEv_sub.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_le hcδ.le) (Real.exp_pos _).le)) (norm_nonneg _))
          _ = _ := by ring
      rw [abs_of_nonpos hx, show -d_band * -x = d_band * x by ring]
      calc
        Real.exp (g₂ * x) * ‖H v - a₀‖ ≤
            (Real.exp cδ * (M_L + cδ * ‖a₀‖)) * Real.exp ((g₂ + tipLambda.re) * x) := by
          refine (mul_le_mul_of_nonneg_left hH_le (Real.exp_pos _).le).trans_eq ?_
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ AH * Real.exp (d_band * x) :=
          mul_le_mul (by dsimp [AH]; linarith [norm_nonneg a₀])
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (min_le_left _ _) hx))
            (Real.exp_pos _).le (by dsimp [AH]; positivity)
    · have hHb := hH_band v (by simpa [v] using hy)
      simp only [v, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] at hHb
      have hH_le : ‖H v - a₀‖ ≤ (2 * C_env + ‖a₀‖) * Real.exp (γ * x) := by
        have he1 : 1 ≤ Real.exp (γ * x) := Real.one_le_exp (mul_nonneg hγ.1.le hx)
        calc
          ‖H v - a₀‖ ≤ ‖H v‖ + ‖a₀‖ := norm_sub_le _ _
          _ ≤ 2 * C_env * Real.exp (γ * x) + ‖a₀‖ * Real.exp (γ * x) :=
            add_le_add (hHb.trans ((mul_le_mul_of_nonneg_left (hQ_le_exp hx) hC.le).trans_eq (by ring)))
              (le_mul_of_one_le_right (norm_nonneg _) he1)
          _ = _ := by ring
      rw [abs_of_nonneg hx]
      calc
        Real.exp (g₂ * x) * ‖H v - a₀‖ ≤ (2 * C_env + ‖a₀‖) * Real.exp ((g₂ + γ) * x) := by
          refine (mul_le_mul_of_nonneg_left hH_le (Real.exp_pos _).le).trans_eq ?_
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ AH * Real.exp (-d_band * x) :=
          mul_le_mul (by dsimp [AH]; linarith [show 0 ≤ Real.exp cδ * (M_L + cδ * ‖a₀‖) by positivity])
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (by have := min_le_right (g₂ + tipLambda.re) (-(g₂ + γ)); linarith) hx))
            (Real.exp_pos _).le (by dsimp [AH]; positivity)
  have hCg_bd : bandDecay C_g 0 Real.pi := by
    let AC : ℝ := Real.exp cδ * (M_L + cδ * ‖b₀‖) + 2 * C_env + ‖b₀‖
    refine ⟨AC, d_band, by dsimp [AC]; positivity, hd_band, fun y hy x => ?_⟩
    let v : ℂ := (x : ℂ) + (y : ℂ) * I
    change ‖exp ((g₂ : ℂ) * v) * (Cfun v - b₀)‖ ≤ _
    rw [norm_mul, norm_exp, show ((g₂ : ℂ) * v).re = g₂ * x by simp [v]]
    rcases le_total x 0 with hx | hx
    · have hα_lt1 : tipLambda.re < 1 := by linarith [tipDecayExp_bounds.2]
      have hexp_le : Real.exp x ≤ Real.exp (tipLambda.re * x) := Real.exp_le_exp.mpr (by nlinarith)
      have hexp_2α : Real.exp (2 * tipLambda.re * x) ≤ Real.exp (tipLambda.re * x) :=
        Real.exp_le_exp.mpr (by nlinarith [tipLambda_re_pos])
      have hz_norm : ‖-(cδ : ℂ) * I * exp v‖ ≤ cδ := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hcδ.le, norm_I,
          mul_one, norm_exp, show v.re = x by simp [v]]
        exact mul_le_of_le_one_right hcδ.le (Real.exp_le_one_iff.mpr hx)
      have hEv_norm : ‖exp (-(cδ : ℂ) * I * exp v)‖ ≤ Real.exp cδ := by
        rw [norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hz_norm)
      have hEv_sub : ‖exp (-(cδ : ℂ) * I * exp v) - 1‖ ≤ Real.exp cδ * (cδ * Real.exp x) := by
        have := hexp_sub_one_le _ hz_norm
        rwa [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hcδ.le, norm_I,
          mul_one, norm_exp, show v.re = x by simp [v]] at this
      have hR1 := (hleft v (by simp [v, hx]) (by simp [v]; constructor <;> linarith [hy.1, hy.2, Real.pi_pos])).2.1
      simp only [v, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] at hR1
      have hR1' : ‖Q v - L⁻¹ * Q (v - fullTurn) - b₀‖ ≤ M_L * Real.exp (tipLambda.re * x) :=
        hR1.trans (mul_le_mul_of_nonneg_left hexp_2α hM_L.le)
      have hdecomp : Cfun v - b₀ =
          (Q v - L⁻¹ * Q (v - fullTurn) - b₀) * exp (-(cδ : ℂ) * I * exp v) +
            b₀ * (exp (-(cδ : ℂ) * I * exp v) - 1) := by dsimp only [Cfun, L]; ring
      have hC_le : ‖Cfun v - b₀‖ ≤ (Real.exp cδ * (M_L + cδ * ‖b₀‖)) * Real.exp (tipLambda.re * x) := by
        rw [hdecomp]
        calc
          ‖_ + _‖ ≤ ‖Q v - L⁻¹ * Q (v - fullTurn) - b₀‖ * ‖exp (-(cδ : ℂ) * I * exp v)‖ +
              ‖b₀‖ * ‖exp (-(cδ : ℂ) * I * exp v) - 1‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ (M_L * Real.exp (tipLambda.re * x)) * Real.exp cδ +
              ‖b₀‖ * (Real.exp cδ * (cδ * Real.exp (tipLambda.re * x))) :=
            add_le_add (mul_le_mul hR1' hEv_norm (norm_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left (hEv_sub.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_le hcδ.le) (Real.exp_pos _).le)) (norm_nonneg _))
          _ = _ := by ring
      rw [abs_of_nonpos hx, show -d_band * -x = d_band * x by ring]
      calc
        Real.exp (g₂ * x) * ‖Cfun v - b₀‖ ≤
            (Real.exp cδ * (M_L + cδ * ‖b₀‖)) * Real.exp ((g₂ + tipLambda.re) * x) := by
          refine (mul_le_mul_of_nonneg_left hC_le (Real.exp_pos _).le).trans_eq ?_
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ AC * Real.exp (d_band * x) :=
          mul_le_mul (by dsimp [AC]; linarith [norm_nonneg b₀])
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (min_le_left _ _) hx))
            (Real.exp_pos _).le (by dsimp [AC]; positivity)
    · have hCb := (hband v (by simpa [v] using hy)).2.2
      simp only [v, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] at hCb
      have hC_le : ‖Cfun v - b₀‖ ≤ (2 * C_env + ‖b₀‖) * Real.exp (γ * x) := by
        have he1 : 1 ≤ Real.exp (γ * x) := Real.one_le_exp (mul_nonneg hγ.1.le hx)
        calc
          ‖Cfun v - b₀‖ ≤ ‖Cfun v‖ + ‖b₀‖ := norm_sub_le _ _
          _ ≤ 2 * C_env * Real.exp (γ * x) + ‖b₀‖ * Real.exp (γ * x) :=
            add_le_add (hCb.trans ((mul_le_mul_of_nonneg_left (hQ_le_exp hx) hC.le).trans_eq (by ring)))
              (le_mul_of_one_le_right (norm_nonneg _) he1)
          _ = _ := by ring
      rw [abs_of_nonneg hx]
      calc
        Real.exp (g₂ * x) * ‖Cfun v - b₀‖ ≤ (2 * C_env + ‖b₀‖) * Real.exp ((g₂ + γ) * x) := by
          refine (mul_le_mul_of_nonneg_left hC_le (Real.exp_pos _).le).trans_eq ?_
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ AC * Real.exp (-d_band * x) :=
          mul_le_mul (by dsimp [AC]; linarith [show 0 ≤ Real.exp cδ * (M_L + cδ * ‖b₀‖) by positivity])
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (by have := min_le_right (g₂ + tipLambda.re) (-(g₂ + γ)); linarith) hx))
            (Real.exp_pos _).le (by dsimp [AC]; positivity)
  -- Meromorphic formulas `H_mer` and `C_mer` on `s.re ∈ [g₂, 0.2]`
  obtain ⟨cJ0, cJ1, hcJ0, hcJ1, hJ_den⟩ := J0_denom_lower hg₂_gt
  let denomJ (s : ℂ) : ℂ := 1 + L⁻¹ * exp (fullTurn * s)
  let H_num (s : ℂ) : ℂ := -exp ((Real.pi : ℂ) * I * s) * J_π s - L⁻¹ * J₀ s
  let C_num (s : ℂ) : ℂ := -exp ((Real.pi : ℂ) * I * s) * J_π s + L⁻¹ * L⁻¹ * exp (fullTurn * s) * J₀ s
  let H_mer (s : ℂ) : ℂ := H_num s / (s * denomJ s)
  let C_mer (s : ℂ) : ℂ := C_num s / (s * denomJ s)
  -- Identify `H_mer` and `C_mer` with Fourier transforms on `Re s = g₂`
  have hfreq_HC (y : ℝ) :
      let s : ℂ := (g₂ : ℂ) + (y : ℂ) * I
      let ξ : ℝ := -y / (2 * Real.pi)
      H_mer s = 𝓕 (lineAt H_g 0) ξ ∧ C_mer s = 𝓕 (lineAt C_g 0) ξ := by
    intro s ξ
    have hξ : -(2 * Real.pi * ξ) = y := by dsimp [ξ]; field_simp [Real.two_pi_pos.ne']
    have hsre : s.re = g₂ := by simp [s]
    have hs0 : s ≠ 0 := fun h => hg₂_neg.ne (by simpa [s] using congrArg Complex.re h)
    have hden : denomJ s ≠ 0 :=
      norm_pos_iff.mp (hcJ0.trans_le (hJ_den s (by rw [hsre]; exact ⟨le_rfl, by linarith [hg₂_neg]⟩)).1)
    have hiH0 := hHg_bd.integrable hHg_diff.continuous (right_mem_Icc.mpr (neg_nonpos.mpr Real.pi_pos.le))
    have hiC0 := hCg_bd.integrable hCg_diff.continuous (left_mem_Icc.mpr Real.pi_pos.le)
    have hiHπ := hHg_bd.integrable hHg_diff.continuous (left_mem_Icc.mpr (neg_nonpos.mpr Real.pi_pos.le))
    have hiCπ := hCg_bd.integrable hCg_diff.continuous (right_mem_Icc.mpr Real.pi_pos.le)
    have hfour_eq (F : ℂ → ℂ) (y₀ : ℝ) :
        𝓕 (lineAt (fun v => exp ((g₂ : ℂ) * v) * F v) y₀) ξ =
          exp ((g₂ : ℂ) * ((y₀ : ℂ) * I)) * ∫ x : ℝ, exp (s * (x : ℂ)) * F ((x : ℂ) + (y₀ : ℂ) * I) := by
      rw [Real.fourierIntegral_real_eq_integral_exp_smul, ← integral_const_mul]
      apply integral_congr_ae; filter_upwards with x
      simp only [lineAt, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
      congr 2; dsimp only [s]; rw [← hξ]; push_cast; ring
    have heq1 : 𝓕 (lineAt C_g 0) ξ - 𝓕 (lineAt H_g 0) ξ = L⁻¹ * J₀ s / s := by
      have h1 := hfour_eq (fun v => Cfun v - b₀) 0
      have h2 := hfour_eq (fun v => H v - a₀) 0
      simp only [ofReal_zero, zero_mul, mul_zero, exp_zero, one_mul, add_zero] at h1 h2
      rw [h1, h2]
      have hfiC : Integrable (fun x : ℝ => exp (s * (x : ℂ)) * (Cfun x - b₀)) := by
        refine hiC0.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact ((Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul
            ((hC_diff.continuous.comp continuous_ofReal).sub continuous_const)).aestronglyMeasurable
        · simp only [lineAt, C_g, ofReal_zero, zero_mul, add_zero, norm_mul, norm_exp,
            show (s * (x : ℂ)).re = g₂ * x by simp [s],
            show ((g₂ : ℂ) * (x : ℂ)).re = g₂ * x by simp]; exact le_rfl
      have hfiH : Integrable (fun x : ℝ => exp (s * (x : ℂ)) * (H x - a₀)) := by
        refine hiH0.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact ((Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul
            ((hH_diff.continuous.comp continuous_ofReal).sub continuous_const)).aestronglyMeasurable
        · simp only [lineAt, H_g, ofReal_zero, zero_mul, add_zero, norm_mul, norm_exp,
            show (s * (x : ℂ)).re = g₂ * x by simp [s],
            show ((g₂ : ℂ) * (x : ℂ)).re = g₂ * x by simp]; exact le_rfl
      rw [← integral_sub hfiC hfiH]
      have hpt : (fun x : ℝ => exp (s * (x : ℂ)) * (Cfun x - b₀) - exp (s * (x : ℂ)) * (H x - a₀)) =
          fun x : ℝ => -L⁻¹ * (exp (s * (x : ℂ)) * (Q ((x : ℂ) + (-fullTurn)) * exp (((-cδ : ℝ) : ℂ) * I * exp (x : ℂ)) - a₀)) := by
        ext x; dsimp only [Cfun, H, b₀, L]; push_cast; rw [sub_eq_add_neg (x : ℂ) fullTurn]; ring
      rw [hpt, integral_const_mul, hU0_ibp1 s (by rw [hsre]; linarith) (by rw [hsre]; exact hg₂_neg)]
      dsimp only [J₀]; ring
    have heq2 : 𝓕 (lineAt C_g 0) ξ + L⁻¹ * exp (fullTurn * s) * 𝓕 (lineAt H_g 0) ξ =
        -exp ((Real.pi : ℂ) * I * s) * J_π s / s := by
      have hshC := line_fourier_shift hCg_diff Real.pi_pos.le hCg_bd ξ
      have hshH := line_fourier_shift hHg_diff (neg_nonpos.mpr Real.pi_pos.le) hHg_bd ξ
      rw [sub_zero, show -(2 * Real.pi * ξ) * Real.pi = y * Real.pi by linear_combination Real.pi * hξ] at hshC
      rw [zero_sub, neg_neg, show -(2 * Real.pi * ξ) * Real.pi = y * Real.pi by linear_combination Real.pi * hξ] at hshH
      have hCπ_val := hfour_eq (fun v => Cfun v - b₀) Real.pi
      have hHπ_val := hfour_eq (fun v => H v - a₀) (-Real.pi)
      have hI1 : (∫ x : ℝ, exp (s * (x : ℂ)) * (Cfun ((x : ℂ) + (Real.pi : ℂ) * I) - b₀)) =
          exp (-((Real.pi : ℂ) * I * s)) * 𝓕 (lineAt C_g 0) ξ := by
        rw [hshC] at hCπ_val
        have hmul := congrArg (fun z : ℂ => exp (-((g₂ : ℂ) * ((Real.pi : ℂ) * I))) * z) hCπ_val
        dsimp only at hmul
        rw [← mul_assoc (exp (-((g₂ : ℂ) * ((Real.pi : ℂ) * I)))) (exp ((g₂ : ℂ) * ((Real.pi : ℂ) * I))),
          ← exp_add, neg_add_cancel, exp_zero, one_mul] at hmul
        rw [← hmul, ofReal_exp, ← mul_assoc, ← exp_add]
        congr 2; dsimp only [s]; push_cast; linear_combination (y : ℂ) * (Real.pi : ℂ) * Complex.I_sq
      have hI2 : (∫ x : ℝ, exp (s * (x : ℂ)) * (H ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * I) - a₀)) =
          exp ((Real.pi : ℂ) * I * s) * 𝓕 (lineAt H_g 0) ξ := by
        have hHπ_sol : 𝓕 (lineAt H_g (-Real.pi)) ξ = (Real.exp (-(y * Real.pi)) : ℂ) * 𝓕 (lineAt H_g 0) ξ := by
          rw [hshH, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one, one_mul]
        rw [hHπ_sol] at hHπ_val
        have hmul := congrArg (fun z : ℂ => exp (-((g₂ : ℂ) * (((-Real.pi : ℝ) : ℂ) * I))) * z) hHπ_val
        dsimp only at hmul
        rw [← mul_assoc (exp (-((g₂ : ℂ) * (((-Real.pi : ℝ) : ℂ) * I)))) (exp ((g₂ : ℂ) * (((-Real.pi : ℝ) : ℂ) * I))),
          ← exp_add, neg_add_cancel, exp_zero, one_mul] at hmul
        rw [← hmul, ofReal_exp, ← mul_assoc, ← exp_add]
        congr 2; dsimp only [s]; push_cast; linear_combination -(y : ℂ) * (Real.pi : ℂ) * Complex.I_sq
      have hfiCπ : Integrable (fun x : ℝ => exp (s * (x : ℂ)) * (Cfun ((x : ℂ) + (Real.pi : ℂ) * I) - b₀)) := by
        refine hiCπ.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact ((Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul
            ((hC_diff.continuous.comp (continuous_ofReal.add continuous_const)).sub continuous_const)).aestronglyMeasurable
        · simp only [lineAt, C_g, norm_mul, norm_exp,
            show (s * (x : ℂ)).re = g₂ * x by simp [s],
            show ((g₂ : ℂ) * ((x : ℂ) + (Real.pi : ℂ) * I)).re = g₂ * x by simp]; exact le_rfl
      have hfiHπ : Integrable (fun x : ℝ => L⁻¹ * (exp (s * (x : ℂ)) * (H ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * I) - a₀))) := by
        refine (hiHπ.norm.mono' ?_ (Eventually.of_forall fun x => ?_)).const_mul L⁻¹
        · exact ((Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul
            ((hH_diff.continuous.comp (continuous_ofReal.add continuous_const)).sub continuous_const)).aestronglyMeasurable
        · simp only [lineAt, H_g, norm_mul, norm_exp,
            show (s * (x : ℂ)).re = g₂ * x by simp [s],
            show ((g₂ : ℂ) * ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * I)).re = g₂ * x by simp]; exact le_rfl
      have hsum : exp (-((Real.pi : ℂ) * I * s)) * 𝓕 (lineAt C_g 0) ξ +
          L⁻¹ * (exp ((Real.pi : ℂ) * I * s) * 𝓕 (lineAt H_g 0) ξ) = -J_π s / s := by
        rw [← hI1, ← hI2, ← integral_const_mul, ← integral_add hfiCπ hfiHπ]
        have hpt : (fun x : ℝ => exp (s * (x : ℂ)) * (Cfun ((x : ℂ) + (Real.pi : ℂ) * I) - b₀) +
              L⁻¹ * (exp (s * (x : ℂ)) * (H ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * I) - a₀))) =
            fun x : ℝ => exp (s * (x : ℂ)) * (Q ((x : ℂ) + (Real.pi : ℂ) * I) * exp ((cδ : ℂ) * I * exp (x : ℂ)) - a₀) := by
          ext x
          have he_p : exp ((x : ℂ) + (Real.pi : ℂ) * I) = -exp (x : ℂ) := by
            rw [exp_add, exp_pi_mul_I]; ring
          have he_m : exp ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * I) = -exp (x : ℂ) := by
            rw [ofReal_neg, neg_mul, exp_add, exp_neg, exp_pi_mul_I]; ring
          have hsh_ft : (x : ℂ) + (Real.pi : ℂ) * I - fullTurn = (x : ℂ) + ((-Real.pi : ℝ) : ℂ) * I := by
            dsimp only [fullTurn]; push_cast; ring
          dsimp only [Cfun, H, b₀, L]
          rw [he_p, he_m, hsh_ft]
          have heq_e : -(cδ : ℂ) * I * -exp (x : ℂ) = (cδ : ℂ) * I * exp (x : ℂ) := by ring
          rw [heq_e]; ring
        rw [hpt, hUπ_ibp1 s (by rw [hsre]; linarith) (by rw [hsre]; exact hg₂_neg)]
      have hmul := congrArg (fun z : ℂ => exp ((Real.pi : ℂ) * I * s) * z) hsum
      dsimp only at hmul
      have h2pi : exp ((Real.pi : ℂ) * I * s) * exp ((Real.pi : ℂ) * I * s) = exp (fullTurn * s) := by
        rw [← exp_add]; congr 1; dsimp [fullTurn]; ring
      rw [mul_add, ← mul_assoc (exp ((Real.pi : ℂ) * I * s)) (exp (-((Real.pi : ℂ) * I * s))),
        ← exp_add, add_neg_cancel, exp_zero, one_mul,
        show exp ((Real.pi : ℂ) * I * s) * (L⁻¹ * (exp ((Real.pi : ℂ) * I * s) * 𝓕 (lineAt H_g 0) ξ)) =
          L⁻¹ * (exp ((Real.pi : ℂ) * I * s) * exp ((Real.pi : ℂ) * I * s)) * 𝓕 (lineAt H_g 0) ξ by ring,
        h2pi] at hmul
      rw [hmul]; ring
    constructor
    · dsimp only [H_mer, H_num, denomJ]
      have hsub : (1 + L⁻¹ * exp (fullTurn * s)) * 𝓕 (lineAt H_g 0) ξ =
          (-exp ((Real.pi : ℂ) * I * s) * J_π s - L⁻¹ * J₀ s) / s := by
        have h := congrArg₂ (· - ·) heq2 heq1
        dsimp only at h
        linear_combination h
      rw [div_eq_iff (mul_ne_zero hs0 hden)]
      have hm := congrArg (fun z : ℂ => s * z) hsub
      dsimp only at hm
      rw [mul_div_cancel₀ _ hs0] at hm
      linear_combination -hm
    · dsimp only [C_mer, C_num, denomJ]
      have hcomb : (1 + L⁻¹ * exp (fullTurn * s)) * 𝓕 (lineAt C_g 0) ξ =
          (-exp ((Real.pi : ℂ) * I * s) * J_π s + L⁻¹ * L⁻¹ * exp (fullTurn * s) * J₀ s) / s := by
        have h1 := heq2
        have h2 := congrArg (fun z : ℂ => L⁻¹ * exp (fullTurn * s) * z) heq1
        dsimp only at h2
        linear_combination h1 + h2
      rw [div_eq_iff (mul_ne_zero hs0 hden)]
      have hm := congrArg (fun z : ℂ => s * z) hcomb
      dsimp only at hm
      rw [mul_div_cancel₀ _ hs0] at hm
      linear_combination -hm
  -- Apply `mellin_step2_contour_shift` to `H` on `[-π, 0]` and `Cfun` on `[0, π]`
  have hL_inv_le1 : ‖L⁻¹‖ ≤ 1 := by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ upperFixedPoint_spec.one_lt.le
  have hH_res : ∃ C_H : ℝ, 0 < C_H ∧ ∀ x : ℝ, ∀ y ∈ Icc (-Real.pi) 0,
      ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤ C_H * Real.exp (-0.2 * x) := by
    refine mellin_step2_contour_shift hg₂_gt hg₂_neg hH_diff hHg_bd ?_ ?_ (fun y => (hfreq_HC y).1)
      (neg_lt_zero.mpr Real.pi_pos) (neg_nonpos.mpr Real.pi_pos.le) le_rfl
      (K_tail := 4 * B_J * (1 / cJ0 + 1 / cJ1)) (by positivity) ?_
    · intro s hs
      have he : DifferentiableAt ℂ (fun z => -exp ((Real.pi : ℂ) * I * z)) s := by fun_prop
      exact (he.differentiableWithinAt.mul (hJπ_diff s hs)).sub ((hJ₀_diff s hs).const_mul L⁻¹)
    · simp only [H_num, mul_zero, exp_zero, mul_one, hJπ_0, hJ₀_0]; ring
    · intro σ hσ y hy1 y₁ hy₁
      let s : ℂ := (σ : ℂ) + (y : ℂ) * I
      have hsre : s.re ∈ Icc g₂ σ_hi := by simpa [s] using hσ
      have hs0 : s ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [s] at this; rw [this, abs_zero] at hy1; linarith
      have hy_le_s : |y| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
      have hy2_le : (1 + y ^ 2) / 2 ≤ ‖s‖ ^ 2 := by
        have h1 : 1 ≤ y ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hy1
        have h2 : y ^ 2 ≤ ‖s‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy_le_s 2
        linarith
      have hexp_y₁ : ‖exp (-s * ((0 : ℂ) + (y₁ : ℂ) * I))‖ = Real.exp (y * y₁) := by
        rw [norm_exp]; congr 1; simp [s, Complex.mul_re]
      have hexp_π : ‖exp ((Real.pi : ℂ) * I * s)‖ = Real.exp (-Real.pi * y) := by
        rw [norm_exp]; congr 1; simp [s, Complex.mul_re]
      have hnum_bd : ‖H_num s‖ ≤ (Real.exp (-Real.pi * y) + 1) * (B_J / ‖s‖) := by
        dsimp only [H_num]
        calc
          ‖-exp ((Real.pi : ℂ) * I * s) * J_π s - L⁻¹ * J₀ s‖
              ≤ ‖exp ((Real.pi : ℂ) * I * s)‖ * ‖J_π s‖ + ‖L⁻¹‖ * ‖J₀ s‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_neg, norm_mul]
          _ ≤ Real.exp (-Real.pi * y) * (B_J / ‖s‖) + 1 * (B_J / ‖s‖) :=
            add_le_add (by rw [hexp_π]; exact mul_le_mul_of_nonneg_left (hJπ_bd hsre hs0) (Real.exp_pos _).le)
              (mul_le_mul hL_inv_le1 (hJ₀_bd hsre hs0) (norm_nonneg _) zero_le_one)
          _ = _ := by ring
      rw [norm_mul, hexp_y₁, norm_div, norm_mul]
      rcases le_total 0 y with hy0 | hy0
      · have h1 : Real.exp (-Real.pi * y) + 1 ≤ 2 := by
          have := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hy0] : -Real.pi * y ≤ 0); linarith
        have h2 : Real.exp (y * y₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hy₁.2])
        have hden := (hJ_den s hsre).1
        calc
          Real.exp (y * y₁) * (‖H_num s‖ / (‖s‖ * ‖denomJ s‖))
              ≤ 1 * ((2 * (B_J / ‖s‖)) / (‖s‖ * cJ0)) :=
            mul_le_mul h2 (div_le_div₀ (by positivity) (hnum_bd.trans (mul_le_mul_of_nonneg_right h1 (by positivity)))
              (mul_pos (norm_pos_iff.mpr hs0) hcJ0) (mul_le_mul_of_nonneg_left hden (norm_nonneg _)))
              (by positivity) zero_le_one
          _ = (2 * B_J / cJ0) / ‖s‖ ^ 2 := by
            have hsne : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
            field_simp [hsne, hcJ0.ne']
          _ ≤ (2 * B_J / cJ0) / ((1 + y ^ 2) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hy2_le
          _ = (4 * B_J * (1 / cJ0)) / (1 + y ^ 2) := by
            have h1y : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
            field_simp [h1y, hcJ0.ne']; ring
          _ ≤ (4 * B_J * (1 / cJ0 + 1 / cJ1)) / (1 + y ^ 2) :=
            div_le_div_of_nonneg_right (by nlinarith [div_pos one_pos hcJ1]) (by positivity)
      · have h1 : Real.exp (-Real.pi * y) + 1 ≤ 2 * Real.exp (-Real.pi * y) := by
          have := Real.one_le_exp (by nlinarith [Real.pi_pos] : 0 ≤ -Real.pi * y); linarith
        have hden := (hJ_den s hsre).2 (by simp [s, hy0])
        simp only [s, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] at hden
        have hprod : Real.exp (y * y₁) * (Real.exp (-Real.pi * y) / Real.exp (-2 * Real.pi * y)) ≤ 1 := by
          rw [← Real.exp_sub, ← Real.exp_add, Real.exp_le_one_iff]
          have : y * y₁ + (-Real.pi * y - -2 * Real.pi * y) = y * (y₁ + Real.pi) := by ring
          rw [this]; nlinarith [hy₁.1]
        calc
          Real.exp (y * y₁) * (‖H_num s‖ / (‖s‖ * ‖denomJ s‖))
              ≤ Real.exp (y * y₁) * ((2 * Real.exp (-Real.pi * y) * (B_J / ‖s‖)) / (‖s‖ * (cJ1 * Real.exp (-2 * Real.pi * y)))) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
              (hnum_bd.trans (mul_le_mul_of_nonneg_right h1 (by positivity)))
              (mul_pos (norm_pos_iff.mpr hs0) (by positivity))
              (mul_le_mul_of_nonneg_left hden (norm_nonneg _))) (Real.exp_pos _).le
          _ = (Real.exp (y * y₁) * (Real.exp (-Real.pi * y) / Real.exp (-2 * Real.pi * y))) * ((2 * B_J / cJ1) / ‖s‖ ^ 2) := by
            have hsne : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
            field_simp [hsne, hcJ1.ne', (Real.exp_pos (-2 * Real.pi * y)).ne']
          _ ≤ 1 * ((2 * B_J / cJ1) / ((1 + y ^ 2) / 2)) :=
            mul_le_mul hprod (div_le_div_of_nonneg_left (by positivity) (by positivity) hy2_le) (by positivity) zero_le_one
          _ = (4 * B_J * (1 / cJ1)) / (1 + y ^ 2) := by
            have h1y : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
            field_simp [h1y, hcJ1.ne']; ring
          _ ≤ (4 * B_J * (1 / cJ0 + 1 / cJ1)) / (1 + y ^ 2) :=
            div_le_div_of_nonneg_right (by nlinarith [div_pos one_pos hcJ0]) (by positivity)
  -- Apply `mellin_step2_contour_shift` to `Cfun` on `[0, π]`
  have hC_res : ∃ C_C : ℝ, 0 < C_C ∧ ∀ x : ℝ, ∀ y ∈ Icc 0 Real.pi,
      ‖Cfun ((x : ℂ) + (y : ℂ) * I)‖ ≤ C_C * Real.exp (-0.2 * x) := by
    refine mellin_step2_contour_shift hg₂_gt hg₂_neg hC_diff hCg_bd ?_ ?_ (fun y => (hfreq_HC y).2)
      Real.pi_pos le_rfl Real.pi_pos.le
      (K_tail := 4 * B_J * (1 / cJ0 + 1 / cJ1)) (by positivity) ?_
    · intro s hs
      have he1 : DifferentiableAt ℂ (fun z => -exp ((Real.pi : ℂ) * I * z)) s := by fun_prop
      have he2 : DifferentiableAt ℂ (fun z => L⁻¹ * L⁻¹ * exp (fullTurn * z)) s := by fun_prop
      exact (he1.differentiableWithinAt.mul (hJπ_diff s hs)).add (he2.differentiableWithinAt.mul (hJ₀_diff s hs))
    · simp only [C_num, mul_zero, exp_zero, mul_one, hJπ_0, hJ₀_0, b₀, L]; ring
    · intro σ hσ y hy1 y₁ hy₁
      let s : ℂ := (σ : ℂ) + (y : ℂ) * I
      have hsre : s.re ∈ Icc g₂ σ_hi := by simpa [s] using hσ
      have hs0 : s ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [s] at this; rw [this, abs_zero] at hy1; linarith
      have hy_le_s : |y| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
      have hy2_le : (1 + y ^ 2) / 2 ≤ ‖s‖ ^ 2 := by
        have h1 : 1 ≤ y ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hy1
        have h2 : y ^ 2 ≤ ‖s‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy_le_s 2
        linarith
      have hexp_y₁ : ‖exp (-s * ((0 : ℂ) + (y₁ : ℂ) * I))‖ = Real.exp (y * y₁) := by
        rw [norm_exp]; congr 1; simp [s, Complex.mul_re]
      have hexp_π : ‖exp ((Real.pi : ℂ) * I * s)‖ = Real.exp (-Real.pi * y) := by
        rw [norm_exp]; congr 1; simp [s, Complex.mul_re]
      have hexp_2π : ‖exp (fullTurn * s)‖ = Real.exp (-2 * Real.pi * y) := by
        rw [norm_exp]; congr 1; simp [s, fullTurn, Complex.mul_re]
      have hnum_bd : ‖C_num s‖ ≤ (Real.exp (-Real.pi * y) + Real.exp (-2 * Real.pi * y)) * (B_J / ‖s‖) := by
        dsimp only [C_num]
        have hL2 : ‖L⁻¹ * L⁻¹‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg L⁻¹]
        calc
          ‖-exp ((Real.pi : ℂ) * I * s) * J_π s + L⁻¹ * L⁻¹ * exp (fullTurn * s) * J₀ s‖
              ≤ ‖exp ((Real.pi : ℂ) * I * s)‖ * ‖J_π s‖ + ‖L⁻¹ * L⁻¹‖ * ‖exp (fullTurn * s)‖ * ‖J₀ s‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_neg, norm_mul, norm_mul]
          _ ≤ Real.exp (-Real.pi * y) * (B_J / ‖s‖) + 1 * Real.exp (-2 * Real.pi * y) * (B_J / ‖s‖) := by
            refine add_le_add ?_ ?_
            · rw [hexp_π]; exact mul_le_mul_of_nonneg_left (hJπ_bd hsre hs0) (Real.exp_pos _).le
            · rw [hexp_2π]
              exact mul_le_mul (mul_le_mul_of_nonneg_right hL2 (Real.exp_pos _).le)
                (hJ₀_bd hsre hs0) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      rw [norm_mul, hexp_y₁, norm_div, norm_mul]
      rcases le_total 0 y with hy0 | hy0
      · have h1 : Real.exp (-Real.pi * y) + Real.exp (-2 * Real.pi * y) ≤ 2 * Real.exp (-Real.pi * y) := by
          have := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos] : -2 * Real.pi * y ≤ -Real.pi * y); linarith
        have hprod : Real.exp (y * y₁) * Real.exp (-Real.pi * y) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [hy₁.2]
        have hden := (hJ_den s hsre).1
        calc
          Real.exp (y * y₁) * (‖C_num s‖ / (‖s‖ * ‖denomJ s‖))
              ≤ Real.exp (y * y₁) * ((2 * Real.exp (-Real.pi * y) * (B_J / ‖s‖)) / (‖s‖ * cJ0)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
              (hnum_bd.trans (mul_le_mul_of_nonneg_right h1 (by positivity)))
              (mul_pos (norm_pos_iff.mpr hs0) hcJ0) (mul_le_mul_of_nonneg_left hden (norm_nonneg _)))
              (Real.exp_pos _).le
          _ = (Real.exp (y * y₁) * Real.exp (-Real.pi * y)) * ((2 * B_J / cJ0) / ‖s‖ ^ 2) := by
            have hsne : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
            field_simp [hsne, hcJ0.ne']
          _ ≤ 1 * ((2 * B_J / cJ0) / ((1 + y ^ 2) / 2)) :=
            mul_le_mul hprod (div_le_div_of_nonneg_left (by positivity) (by positivity) hy2_le) (by positivity) zero_le_one
          _ = (4 * B_J * (1 / cJ0)) / (1 + y ^ 2) := by
            have h1y : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
            field_simp [h1y, hcJ0.ne']; ring
          _ ≤ (4 * B_J * (1 / cJ0 + 1 / cJ1)) / (1 + y ^ 2) :=
            div_le_div_of_nonneg_right (by nlinarith [div_pos one_pos hcJ1]) (by positivity)
      · have h1 : Real.exp (-Real.pi * y) + Real.exp (-2 * Real.pi * y) ≤ 2 * Real.exp (-2 * Real.pi * y) := by
          have := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos] : -Real.pi * y ≤ -2 * Real.pi * y); linarith
        have h2 : Real.exp (y * y₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hy₁.1])
        have hden := (hJ_den s hsre).2 (by simp [s, hy0])
        simp only [s, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] at hden
        calc
          Real.exp (y * y₁) * (‖C_num s‖ / (‖s‖ * ‖denomJ s‖))
              ≤ 1 * ((2 * Real.exp (-2 * Real.pi * y) * (B_J / ‖s‖)) / (‖s‖ * (cJ1 * Real.exp (-2 * Real.pi * y)))) :=
            mul_le_mul h2 (div_le_div₀ (by positivity)
              (hnum_bd.trans (mul_le_mul_of_nonneg_right h1 (by positivity)))
              (mul_pos (norm_pos_iff.mpr hs0) (by positivity))
              (mul_le_mul_of_nonneg_left hden (norm_nonneg _))) (by positivity) zero_le_one
          _ = (2 * B_J / cJ1) / ‖s‖ ^ 2 := by
            have hsne : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
            field_simp [hsne, hcJ1.ne', (Real.exp_pos (-2 * Real.pi * y)).ne']
          _ ≤ (2 * B_J / cJ1) / ((1 + y ^ 2) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hy2_le
          _ = (4 * B_J * (1 / cJ1)) / (1 + y ^ 2) := by
            have h1y : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
            field_simp [h1y, hcJ1.ne']; ring
          _ ≤ (4 * B_J * (1 / cJ0 + 1 / cJ1)) / (1 + y ^ 2) :=
            div_le_div_of_nonneg_right (by nlinarith [div_pos one_pos hcJ0]) (by positivity)
  obtain ⟨C_H, hCH, hH_bd⟩ := hH_res
  obtain ⟨C_C, hCC, hC_bd⟩ := hC_res
  exact ⟨C_H, C_C, hCH, hCC, hH_bd, hC_bd⟩

/-- **Main Tip-Layer Rigidity Theorem (Shifted-Weight Range `γ ∈ (0, tipLambda.re - 1/2)`):**
An entire profile `f : ℂ → ℂ` whose tip-coordinate pullback `Q v = f (exp (tipLambda * v))`
satisfies the shifted-weight `(1 + exp v.re)^γ` interior, companion, jump, and exterior
oscillatory bounds must vanish identically: `∀ ζ : ℂ, f ζ = 0`. -/
private theorem tipLayer_profile_zero {f : ℂ → ℂ} {γ cδ C_env : ℝ}
    (hf : Differentiable ℂ f)
    (hγ : γ ∈ Ioo (0 : ℝ) (tipLambda.re - 1 / 2))
    (hcδ : 0 < cδ) (hC : 0 < C_env)
    (hband : ∀ v : ℂ, v.im ∈ Icc 0 Real.pi →
      ‖f (exp (tipLambda * v))‖ ≤ C_env * (1 + Real.exp v.re) ^ γ ∧
      ‖f (exp (tipLambda * (v - fullTurn)))‖ ≤ C_env * (1 + Real.exp v.re) ^ γ ∧
      ‖(f (exp (tipLambda * v)) - upperFixedPoint⁻¹ * f (exp (tipLambda * (v - fullTurn)))) *
        exp (-(cδ : ℂ) * I * exp v)‖ ≤ C_env * (1 + Real.exp v.re) ^ γ)
    (hH_band : ∀ v : ℂ, v.im ∈ Icc (-Real.pi) 0 →
      ‖f (exp (tipLambda * v)) * exp (-(cδ : ℂ) * I * exp v)‖ ≤ C_env * (1 + Real.exp v.re) ^ γ) :
    ∀ ζ : ℂ, f ζ = 0 := by
  let Q (v : ℂ) : ℂ := f (exp (tipLambda * v))
  have hQ_diff : Differentiable ℂ Q := fun v =>
    (hf _).comp v ((differentiableAt_id.const_mul tipLambda).cexp)
  have hQ_per (v : ℂ) : Q (v + tipPeriod) = Q v := by
    dsimp only [Q]; rw [mul_add, tipLambda_period, exp_add, exp_fullTurn, mul_one]
  obtain ⟨M1, hM1, hstep1⟩ := mellin_strip_step1 hf hγ hcδ hC hband
  obtain ⟨C_H, C_C, hCH, hCC, hH_bd, hC_bd⟩ := mellin_strip_step2 hf hγ hcδ hC hband hH_band
  have hQ_le_exp {x : ℝ} (hx : 0 ≤ x) : (1 + Real.exp x) ^ γ ≤ 2 * Real.exp (γ * x) := by
    have h1 : 1 + Real.exp x ≤ 2 * Real.exp x := by linarith [Real.one_le_exp hx]
    have hγ1 : γ ≤ 1 := by linarith [hγ.2, tipDecayExp_bounds.2]
    calc
      (1 + Real.exp x) ^ γ ≤ (2 * Real.exp x) ^ γ := Real.rpow_le_rpow (by positivity) h1 hγ.1.le
      _ = (2 : ℝ) ^ γ * Real.exp (γ * x) := by
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm x γ]
      _ ≤ 2 * Real.exp (γ * x) := by
        have h2γ : (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
        rw [Real.rpow_one] at h2γ; exact mul_le_mul_of_nonneg_right h2γ (Real.exp_pos _).le
  -- Half-strip exponential decay on `[0, ∞) × [0, π]`
  have hband_top : ∃ M_top : ℝ, 0 < M_top ∧ ∀ z : ℂ, 0 ≤ z.re → z.im ∈ Icc 0 Real.pi →
      ‖Q z‖ ≤ M_top * Real.exp (-0.2 * z.re) := by
    let C0 : ℝ := max (2 * C_env) (max C_H M1)
    have hC0 : 0 < C0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine half_strip_exp_decay (r := 0.2) (γ := γ) hQ_diff Real.pi_pos (by linarith) hC0 ?_ ?_ ?_
    · intro z hzr hzi
      have h1 := (hband z hzi).1.trans (mul_le_mul_of_nonneg_left (hQ_le_exp hzr) hC.le)
      rw [← mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (by linarith [le_max_left (2 * C_env) (max C_H M1)]) (Real.exp_pos _).le)
    · intro x _
      have h1 := hH_bd x 0 ⟨neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩
      simp only [ofReal_zero, zero_mul, add_zero, norm_mul] at h1
      have he1 : ‖exp (-(cδ : ℂ) * I * exp (x : ℂ))‖ = 1 := by
        rw [show -(cδ : ℂ) * I * exp (x : ℂ) = ((-cδ * Real.exp x : ℝ) : ℂ) * I by
          rw [← ofReal_exp]; push_cast; ring, norm_exp_ofReal_mul_I]
      rw [he1, mul_one] at h1
      simpa only [ofReal_zero, zero_mul, add_zero] using
        h1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
    · intro x hx
      have h1 := hstep1 x Real.pi ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_lt_d4]⟩
      have he : Real.exp (-2.5 * x) ≤ Real.exp (-0.2 * x) := Real.exp_le_exp.mpr (by linarith)
      exact (h1.trans (mul_le_mul_of_nonneg_left he hM1.le)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
  -- Half-strip exponential decay on `[0, ∞) × [-2π, -π]`
  have hband_bot : ∃ M_bot : ℝ, 0 < M_bot ∧ ∀ z : ℂ, 0 ≤ z.re → z.im ∈ Icc (-2 * Real.pi) (-Real.pi) →
      ‖Q z‖ ≤ M_bot * Real.exp (-0.2 * z.re) := by
    let M1' : ℝ := M1 * Real.exp (-2.5 * tipPeriod.re)
    let C0 : ℝ := max (2 * C_env) (max C_H M1')
    have hC0 : 0 < C0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine half_strip_exp_decay (r := 0.2) (γ := γ) hQ_diff (by linarith [Real.pi_pos]) (by linarith) hC0 ?_ ?_ ?_
    · intro z hzr hzi
      have hzp : (z + fullTurn).im ∈ Icc 0 Real.pi := by
        rw [add_im, fullTurn_im]; exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
      have hb := (hband (z + fullTurn) hzp).2.1
      rw [add_sub_cancel_right, add_re, fullTurn_re, add_zero] at hb
      have h1 := hb.trans (mul_le_mul_of_nonneg_left (hQ_le_exp hzr) hC.le)
      rw [← mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (by linarith [le_max_left (2 * C_env) (max C_H M1')]) (Real.exp_pos _).le)
    · intro x hx
      have him : tipPeriod.im - 2 * Real.pi ∈ Icc (1 : ℝ) 4 := by
        constructor <;> linarith [tipPeriod_bounds.2.1, tipPeriod_bounds.2.2, Real.pi_gt_three, Real.pi_lt_d4]
      have h1 := hstep1 (x + tipPeriod.re) (tipPeriod.im - 2 * Real.pi) him
      have hsh : ((x : ℂ) + ((-2 * Real.pi : ℝ) : ℂ) * I) + tipPeriod =
          ((x + tipPeriod.re : ℝ) : ℂ) + ((tipPeriod.im - 2 * Real.pi : ℝ) : ℂ) * I := by
        push_cast; linear_combination -re_add_im tipPeriod
      change ‖Q ((x : ℂ) + ((-2 * Real.pi : ℝ) : ℂ) * I)‖ ≤ _
      rw [← hQ_per, hsh]
      have he : Real.exp (-2.5 * x) ≤ Real.exp (-0.2 * x) := Real.exp_le_exp.mpr (by linarith)
      have h2 : M1 * Real.exp (-2.5 * (x + tipPeriod.re)) = M1' * Real.exp (-2.5 * x) := by
        rw [mul_add, Real.exp_add]; dsimp only [M1']; ring
      rw [h2] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left he (by dsimp [M1']; positivity))).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
    · intro x _
      have h1 := hH_bd x (-Real.pi) ⟨le_rfl, neg_nonpos.mpr Real.pi_pos.le⟩
      simp only [norm_mul] at h1
      have he1 : ‖exp (-(cδ : ℂ) * I * exp ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * I))‖ = 1 := by
        have hm : exp ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * I) = -exp (x : ℂ) := by
          rw [ofReal_neg, neg_mul, exp_add, exp_neg, exp_pi_mul_I]; ring
        rw [hm, show -(cδ : ℂ) * I * -exp (x : ℂ) = ((cδ * Real.exp x : ℝ) : ℂ) * I by
          rw [← ofReal_exp]; push_cast; ring, norm_exp_ofReal_mul_I]
      rw [he1, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
  obtain ⟨M_top, hM_top, htop⟩ := hband_top
  obtain ⟨M_bot, hM_bot, hbot⟩ := hband_bot
  -- Invoke `flatProfile_zero_of_gamma` with `γ₀ = 0.2`!
  let C_fin : ℝ := max (max M_top M_bot) (max (C_C + C_H) (2 * C_env))
  have hC_fin : 0 < C_fin := lt_of_lt_of_le hM_top ((le_max_left _ _).trans (le_max_left _ _))
  have hQ_zero (v : ℂ) : Q v = 0 := by
    refine flatProfile_zero_of_gamma (γ₀ := 0.2) (by norm_num) hC_fin hQ_diff hQ_per ?_ ?_ ?_ v
    · -- Left bound on `z.re ≤ 0`, `z.im ∈ [-2π, π]`
      obtain ⟨M_L, hM_L, hleft⟩ := entire_tip_left_asymptotics hf
      refine ⟨M_L + ‖f 0‖, fun z hzr hzi => ?_⟩
      have h1 := (hleft z hzr ⟨hzi.1, by linarith [hzi.2, Real.pi_pos]⟩).1
      have he1 : Real.exp (tipLambda.re * z.re) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos tipLambda_re_pos.le hzr)
      have htri := norm_sub_norm_le (Q z) (f 0)
      linarith [h1.trans (mul_le_of_le_one_right hM_L.le he1)]
    · -- Band decay `‖Q z‖, ‖Q (z - fullTurn)‖ ≤ C_fin * exp (-0.2 * z.re)` for `z.im ∈ [0, π]`
      intro z hzi
      rcases le_total 0 z.re with hzr | hzr
      · constructor
        · exact (htop z hzr hzi).trans (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_pos _).le)
        · have hzi' : (z - fullTurn).im ∈ Icc (-2 * Real.pi) (-Real.pi) := by
            rw [sub_im, fullTurn_im]; exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
          have hzr' : 0 ≤ (z - fullTurn).re := by simp [fullTurn, hzr]
          have h1 := hbot (z - fullTurn) hzr' hzi'
          simp only [sub_re, fullTurn_re, sub_zero] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_pos _).le)
      · have he1 : (1 + Real.exp z.re) ^ γ ≤ 2 := by
          have h1 : 1 + Real.exp z.re ≤ 2 := by linarith [Real.exp_le_one_iff.mpr hzr]
          have hγ1 : γ ≤ 1 := by linarith [hγ.2, tipDecayExp_bounds.2]
          exact (Real.rpow_le_rpow (by positivity) h1 hγ.1.le).trans
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1).trans_eq (Real.rpow_one _))
        have he_ge : 1 ≤ Real.exp (-0.2 * z.re) := Real.one_le_exp (by linarith)
        have hC2 : 2 * C_env ≤ C_fin := (le_max_right _ _).trans (le_max_right _ _)
        constructor
        · calc
            ‖Q z‖ ≤ C_env * 2 := (hband z hzi).1.trans (mul_le_mul_of_nonneg_left he1 hC.le)
            _ = 2 * C_env := by ring
            _ ≤ C_fin * 1 := by linarith
            _ ≤ C_fin * Real.exp (-0.2 * z.re) := mul_le_mul_of_nonneg_left he_ge hC_fin.le
        · calc
            ‖Q (z - fullTurn)‖ ≤ C_env * 2 := (hband z hzi).2.1.trans (mul_le_mul_of_nonneg_left he1 hC.le)
            _ = 2 * C_env := by ring
            _ ≤ C_fin * 1 := by linarith
            _ ≤ C_fin * Real.exp (-0.2 * z.re) := mul_le_mul_of_nonneg_left he_ge hC_fin.le
    · -- Jump-pairing bound: `‖Q z - L⁻¹ Q (z - fullTurn)‖ * ‖Q (conj z)‖ = ‖Cfun z‖ * ‖H (conj z)‖`!
      intro z hzi
      have hcancel : ‖Q z - upperFixedPoint⁻¹ * Q (z - fullTurn)‖ * ‖Q (conj z)‖ =
          ‖(Q z - upperFixedPoint⁻¹ * Q (z - fullTurn)) * exp (-(cδ : ℂ) * I * exp z)‖ *
            ‖Q (conj z) * exp (-(cδ : ℂ) * I * exp (conj z))‖ := by
        rw [norm_mul, norm_mul, norm_exp, norm_exp]
        have hre1 : (-(cδ : ℂ) * I * exp z).re = cδ * Real.sin z.im * Real.exp z.re := by
          rw [mul_assoc, mul_re, neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, zero_mul, sub_zero,
            mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, exp_im]; ring
        have hre2 : (-(cδ : ℂ) * I * exp (conj z)).re = -(cδ * Real.sin z.im * Real.exp z.re) := by
          rw [mul_assoc, mul_re, neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, zero_mul, sub_zero,
            mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, exp_im, conj_re, conj_im, Real.sin_neg]; ring
        rw [hre1, hre2, mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [hcancel]
      have h1 := hC_bd z.re z.im hzi
      rw [re_add_im z] at h1
      have h2 := hH_bd z.re (-z.im) ⟨by linarith [hzi.2], by linarith [hzi.1]⟩
      have hconj_eq : (z.re : ℂ) + ((-z.im : ℝ) : ℂ) * I = conj z := by
        apply Complex.ext <;> simp
      rw [hconj_eq] at h2
      have hCC_le : C_C ≤ C_fin :=
        (by linarith : C_C ≤ C_C + C_H).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hCH_le : C_H ≤ C_fin :=
        (by linarith : C_H ≤ C_C + C_H).trans ((le_max_left _ _).trans (le_max_right _ _))
      calc
        _ ≤ (C_C * Real.exp (-0.2 * z.re)) * (C_H * Real.exp (-0.2 * z.re)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ ≤ (C_fin * Real.exp (-0.2 * z.re)) * (C_fin * Real.exp (-0.2 * z.re)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCC_le (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_right hCH_le (Real.exp_pos _).le) (by positivity) (by positivity)
        _ = (C_fin * Real.exp (-0.2 * z.re)) ^ 2 := (sq _).symm
  -- Deduce `f ζ = 0` for all `ζ : ℂ` (nonzero by `exp`, and `0` by continuity!)
  intro ζ
  by_cases hζ : ζ = 0
  · subst hζ
    have hseq : Tendsto (fun k : ℕ => exp (tipLambda * (-(k : ℝ) : ℂ))) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hn (k : ℕ) : ‖exp (tipLambda * (-(k : ℝ) : ℂ))‖ = Real.exp (-tipLambda.re * (k : ℝ)) := by
        rw [norm_exp]; congr 1; simp [mul_re]
      simp_rw [hn]
      exact Real.tendsto_exp_atBot.comp
        ((Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr tipLambda_re_pos) tendsto_id).comp
          tendsto_natCast_atTop_atTop)
    have hlim := hf.continuous.continuousAt.tendsto.comp hseq
    have h0 : Tendsto (fun k : ℕ => f (exp (tipLambda * (-(k : ℝ) : ℂ)))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr (fun k => (hQ_zero (-(k : ℝ) : ℂ)).symm)
    exact tendsto_nhds_unique hlim h0
  · have harg : exp (tipLambda * (log ζ / tipLambda)) = ζ := by
      rw [mul_div_cancel₀ _ tipLambda_ne, exp_log hζ]
    rw [← harg]
    exact hQ_zero (log ζ / tipLambda)

/-! ## Section 4: Shifted-Weight Uniform Edge Bound & Quantitative Tip Decay -/

/-- Exact oscillatory power limit of the rotated Möbius chart at tip-layer scale
`a_i = -log n_i`: `(weldingMobius δ (exp (a_i + v))) ^ n_i / (weldingUnit δ) ^ n_i →
exp (2 * sin δ * I * exp v)`. -/
private theorem weldingMobius_power_limit {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ < Real.pi)
    {l : Ultrafilter ℕ} {n : ℕ → ℕ} (hn : Tendsto n (l : Filter ℕ) atTop)
    {a : ℕ → ℝ} (ha : ∀ᶠ i in (l : Filter ℕ), a i = -Real.log (n i : ℝ)) (v : ℂ) :
    Tendsto (fun i => weldingMobius δ (exp ((a i : ℂ) + v)) ^ (n i) / (weldingUnit δ) ^ (n i))
      (l : Filter ℕ) (𝓝 (exp (((2 * Real.sin δ : ℝ) : ℂ) * I * exp v))) := by
  let u : ℂ := weldingUnit δ
  have hu_norm : ‖u‖ = 1 := weldingUnit_norm δ
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by rw [hu_norm]; exact zero_lt_one)
  have hu_conj_mul : conj u * u = 1 := by
    rw [mul_comm, mul_conj', hu_norm, ofReal_one, one_pow]
  have hu_sub : u - conj u = ((2 * Real.sin δ : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp [u, conj_re]
    · rw [sub_im, conj_im, mul_I_im, ofReal_re]
      change (weldingUnit δ).im - -(weldingUnit δ).im = 2 * Real.sin δ
      rw [weldingUnit_im]; ring
  have hmob_div {s : ℂ} (hs : ‖s‖ < 1) :
      weldingMobius δ s / u = 1 + ((2 * Real.sin δ : ℝ) : ℂ) * I * s / (1 - u * s) := by
    have h1us : 1 - u * s ≠ 0 := by
      intro h
      have h1 : ‖u * s‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
      rw [norm_mul, hu_norm, one_mul] at h1
      linarith
    have hden : s - conj u ≠ 0 := by
      intro h
      have h1 : ‖s‖ = 1 := by rw [sub_eq_zero.mp h, norm_conj, hu_norm]
      linarith
    change (conj u * s - 1) / (s - conj u) / u = _
    rw [div_div, show (s - conj u) * u = -(1 - u * s) by
      rw [sub_mul, hu_conj_mul]; ring, ← hu_sub,
      div_eq_iff (neg_ne_zero.mpr h1us), add_mul, div_mul_eq_mul_div,
      show (u - conj u) * s * -(1 - u * s) / (1 - u * s) = -((u - conj u) * s) by
        rw [mul_neg, neg_div, mul_div_cancel_right₀ _ h1us]]
    ring
  let s (i : ℕ) : ℂ := exp ((a i : ℂ) + v)
  have hn_pos : ∀ᶠ i in (l : Filter ℕ), 1 ≤ n i := hn.eventually (eventually_ge_atTop 1)
  have hs_eq : ∀ᶠ i in (l : Filter ℕ), s i = exp v / (n i : ℂ) := by
    filter_upwards [ha, hn_pos] with i hai hni
    dsimp only [s]
    have hnpos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hai, exp_add, ofReal_neg, exp_neg, ← ofReal_exp, Real.exp_log hnpos, ofReal_natCast,
      div_eq_mul_inv, mul_comm]
  have hinv_n : Tendsto (fun i => ((n i : ℂ))⁻¹) (l : Filter ℕ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_inv, Complex.norm_natCast] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hs0 : Tendsto s (l : Filter ℕ) (𝓝 0) := by
    have h1 : Tendsto (fun i => exp v * ((n i : ℂ))⁻¹) (l : Filter ℕ) (𝓝 0) := by
      simpa only [mul_zero] using hinv_n.const_mul (exp v)
    exact h1.congr' (hs_eq.mono fun i hi => by rw [hi, div_eq_mul_inv])
  let z₀ : ℂ := ((2 * Real.sin δ : ℝ) : ℂ) * I * exp v
  have hz₀_ne : z₀ ≠ 0 := by
    have hsin : (2 * Real.sin δ : ℝ) ≠ 0 :=
      (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ)).ne'
    exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hsin) Complex.I_ne_zero) (exp_ne_zero v)
  let z (i : ℕ) : ℂ := z₀ / (1 - u * s i)
  have hz_lim : Tendsto z (l : Filter ℕ) (𝓝 z₀) := by
    have hden : Tendsto (fun i => (1 : ℂ) - u * s i) (l : Filter ℕ) (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hs0.const_mul u)
    simpa only [div_one] using tendsto_const_nhds.div hden one_ne_zero
  let w (i : ℕ) : ℂ := z i / (n i : ℂ)
  have hw0 : Tendsto w (l : Filter ℕ) (𝓝 0) := by
    have h1 := hz_lim.mul hinv_n
    rw [mul_zero] at h1
    exact h1.congr fun i => (div_eq_mul_inv _ _).symm
  have hw_ne : ∀ᶠ i in (l : Filter ℕ), w i ≠ 0 := by
    filter_upwards [hz_lim.eventually (isOpen_ne.mem_nhds hz₀_ne), hn_pos] with i hzi hni
    exact div_ne_zero hzi (Nat.cast_ne_zero.mpr (by omega))
  have hlog_slope : Tendsto (fun i => log (1 + w i) / w i) (l : Filter ℕ) (𝓝 1) := by
    have hd : HasDerivAt (fun t : ℂ => log (1 + t)) 1 0 := by
      have h1 : HasDerivAt (fun t : ℂ => (1 : ℂ) + t) 1 0 := (hasDerivAt_id 0).const_add 1
      simpa using (hasDerivAt_log (by rw [add_zero]; exact one_mem_slitPlane)).comp 0 h1
    have hsl := hd.tendsto_slope_zero
    have hcomp := hsl.comp (tendsto_nhdsWithin_iff.mpr ⟨hw0, hw_ne⟩)
    exact hcomp.congr fun i => by simp [smul_eq_mul, div_eq_inv_mul]
  have hn_log : Tendsto (fun i => (n i : ℂ) * log (1 + w i)) (l : Filter ℕ) (𝓝 z₀) := by
    have h1 := hz_lim.mul hlog_slope
    rw [mul_one] at h1
    apply h1.congr'
    filter_upwards [hz_lim.eventually (isOpen_ne.mem_nhds hz₀_ne), hn_pos] with i hzi hni
    have hnne : (n i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [w]
    field_simp [hnne, hzi]
  have hexp_lim : Tendsto (fun i => exp ((n i : ℂ) * log (1 + w i))) (l : Filter ℕ) (𝓝 (exp z₀)) :=
    Complex.continuous_exp.continuousAt.tendsto.comp hn_log
  apply hexp_lim.congr'
  filter_upwards [hs_eq, (tendsto_zero_iff_norm_tendsto_zero.mp hs0).eventually (gt_mem_nhds one_pos),
    (tendsto_zero_iff_norm_tendsto_zero.mp hw0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hn_pos] with i hsi hs1 hw1 hni
  have h1w_ne : (1 : ℂ) + w i ≠ 0 := by
    intro h
    have h1 : ‖w i‖ = 1 := by
      have : w i = -1 := eq_neg_of_add_eq_zero_right h
      rw [this, norm_neg, norm_one]
    linarith
  have h1w_eq : (1 : ℂ) + w i = weldingMobius δ (s i) / u := by
    dsimp only [w, z, z₀]
    rw [hmob_div hs1, hsi]
    ring
  rw [exp_nat_mul, exp_log h1w_ne, h1w_eq, div_pow]

/-- Shifted-weight blow-up zoom structure for rational exponent `γ = p / q ∈ (0, tipLambda.re - 1/2)`. -/
private structure TipZoomShifted where
  t : TipZoom
  p : ℕ
  q : ℕ
  hp : 0 < p
  hq : 0 < q
  hγ : (p : ℝ) / (q : ℝ) ∈ Ioo (0 : ℝ) (tipLambda.re - 1 / 2)
  B0 : ℕ → ℝ
  hB0 : ∀ i, 0 < B0 i
  hwm : ∀ i w, ‖w‖ ≤ 1 →
    ‖juliaEval (t.n i) (t.X w) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn t.δ (t.n i) w‖ ^ p ≤ 1 ∧
    ‖juliaEval (t.n i) (exp (t.X w)) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn t.δ (t.n i) w‖ ^ p ≤ 1

namespace TipZoomShifted
variable (z : TipZoomShifted)

def γ : ℝ := (z.p : ℝ) / (z.q : ℝ)
theorem q_pos : (0 : ℝ) < (z.q : ℝ) := Nat.cast_pos.mpr z.hq
theorem q_ne : z.q ≠ 0 := z.hq.ne'
theorem γ_pos : 0 < z.γ := z.hγ.1
theorem γ_lt : z.γ < tipLambda.re - 1 / 2 := z.hγ.2

def scale (i : ℕ) : ℂ := (Real.exp (-z.γ * z.t.a i) : ℂ)
def pFn (i : ℕ) (u : ℂ) : ℂ := z.scale i * (juliaEval (z.t.n i) u / (z.B0 i : ℂ))
def P (i : ℕ) (v : ℂ) : ℂ := z.pFn i (z.t.U i v)
def Q (i : ℕ) (v : ℂ) : ℂ := z.pFn i (z.t.d.flat (z.t.q i v))
def C (i : ℕ) (v : ℂ) : ℂ := (z.P i v - z.t.A i v * z.P i (v - fullTurn)) / z.t.power i v
def H (i : ℕ) (v : ℂ) : ℂ := z.P i v / z.t.power i v
def physical (i : ℕ) (w : ℂ) : ℂ := z.pFn i (z.t.d.ψ (exp (tipLambda * (z.t.a i : ℂ)) * z.t.d.g 0 * w))
def profile : ℂ → ℂ := germLim z.t.l z.Q

theorem Q_periodic (i : ℕ) : Function.Periodic (z.Q i) tipPeriod := fun v => by
  rw [Q, Q, TipZoom.q, TipZoom.q, ← add_assoc, z.t.d.flat_periodic]

theorem profile_periodic (v : ℂ) : z.profile (v + tipPeriod) = z.profile v := by
  simp only [profile, germLim, z.Q_periodic _ v]

theorem Q_eq_physical (i : ℕ) (v : ℂ) : z.Q i v = z.physical i (exp (tipLambda * v)) := by
  rw [Q, physical, TipForm.flat, TipZoom.q, mul_add, exp_add, mul_right_comm]

theorem pFn_diff (i : ℕ) : Differentiable ℂ (z.pFn i) := by unfold pFn juliaEval; fun_prop

theorem near_P_diff (v : ℂ) : ∀ᶠ x in z.t.near v, DifferentiableAt ℂ (z.P x.1) x.2 :=
  (z.t.near_U_diff v).mono fun x hx => (z.pFn_diff x.1 _).comp _ hx

theorem near_Q_diff (v : ℂ) : ∀ᶠ x in z.t.near v, DifferentiableAt ℂ (z.Q x.1) x.2 := by
  have ht := (z.t.near_power_arg v).mul_const (z.t.d.g 0)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually z.t.d.hol.eventually_analyticAt] with x h
  have hq : DifferentiableAt ℂ (z.t.q x.1) x.2 := by unfold TipZoom.q; fun_prop
  exact (z.pFn_diff x.1 _).comp _ (h.differentiableAt.comp x.2
    (f := fun u => exp (tipLambda * z.t.q x.1 u) * z.t.d.g 0) ((hq.const_mul tipLambda).cexp.mul_const _))

theorem near_C_diff (v : ℂ) : ∀ᶠ x in z.t.near v, DifferentiableAt ℂ (z.C x.1) x.2 := by
  have ht : Tendsto (fun x : ℕ × ℂ => (x.1, x.2 - fullTurn)) (z.t.near v) (z.t.near (v - fullTurn)) :=
    tendsto_fst.prodMk (tendsto_snd.sub_const _)
  filter_upwards [z.near_P_diff v, z.t.near_U_diff v, ht.eventually (z.near_P_diff _),
    z.t.near_power v] with x hp hu hq hw
  have h1 : DifferentiableAt ℂ (fun u => z.P x.1 (u - fullTurn)) x.2 :=
    DifferentiableAt.comp (g := z.P x.1) x.2 hq (differentiableAt_id.sub_const fullTurn)
  have h2 : DifferentiableAt ℂ (z.t.A x.1) x.2 := hu.neg.cexp
  exact (hp.sub (h2.mul h1)).div hw.1 hw.2

theorem near_H_diff (v : ℂ) : ∀ᶠ x in z.t.near v, DifferentiableAt ℂ (z.H x.1) x.2 := by
  filter_upwards [z.near_P_diff v, z.t.near_power v] with x hp hw
  exact hp.div hw.1 hw.2

theorem hold_Q {v : ℂ} (h : GermBound z.t.l z.P v) : GermBound z.t.l z.Q v := by
  obtain ⟨C, hC⟩ := h.prod_bound
  have hb : Tendsto (fun x => z.t.d.back (z.t.s x.1 x.2)) (z.t.near v) (𝓝 0) := by
    simpa only [z.t.d.back_zero] using z.t.d.back_hol.continuousAt.tendsto.comp (z.t.near_s v)
  have ht : Tendsto (fun x => (x.1, x.2 + z.t.d.back (z.t.s x.1 x.2))) (z.t.near v) (z.t.near v) := by
    simpa only [add_zero] using (tendsto_fst.prodMk (tendsto_snd.add hb))
  apply GermBound.of_prod (z.near_Q_diff v) (C := C)
  filter_upwards [ht.eventually hC, (z.t.near_s v).eventually z.t.d.flat_raw] with x hp he
  change ‖z.P x.1 (x.2 + z.t.d.back (z.t.s x.1 x.2))‖ ≤ C at hp
  rw [Q, he (z.t.q _ _) rfl]
  simpa only [P, TipZoom.U, TipZoom.q, add_assoc] using hp

theorem hold_P {v : ℂ} (h : GermBound z.t.l z.Q v) : GermBound z.t.l z.P v := by
  obtain ⟨C, hC⟩ := h.prod_bound
  have hb : Tendsto (fun x => z.t.d.corr (z.t.s x.1 x.2)) (z.t.near v) (𝓝 0) := by
    simpa only [z.t.d.corr_zero] using z.t.d.corr_hol.continuousAt.tendsto.comp (z.t.near_s v)
  have ht : Tendsto (fun x => (x.1, x.2 + z.t.d.corr (z.t.s x.1 x.2))) (z.t.near v) (z.t.near v) := by
    simpa only [add_zero] using (tendsto_fst.prodMk (tendsto_snd.add hb))
  apply GermBound.of_prod (z.near_P_diff v) (C := C)
  filter_upwards [ht.eventually hC, (z.t.near_s v).eventually
    (z.t.d.unitHol.continuousAt.eventually_ne z.t.d.unit)] with x hp he
  change ‖z.Q x.1 (x.2 + z.t.d.corr (z.t.s x.1 x.2))‖ ≤ C at hp
  rw [P, TipZoom.U, z.t.d.raw_flat he]
  simpa only [Q, TipZoom.q, add_assoc] using hp

theorem hold_period {v w : ℂ} (h : GermBound z.t.l z.Q v)
    (he : ∀ i, Function.Periodic (z.Q i) w) : GermBound z.t.l z.Q (v + w) := by
  obtain ⟨C, hC⟩ := h.prod_bound
  have ht : Tendsto (fun x : ℕ × ℂ => (x.1, x.2 - w)) (z.t.near (v + w)) (z.t.near v) := by
    simpa only [TipZoom.near, add_sub_cancel_right] using
      (tendsto_fst.prodMk (tendsto_snd.sub_const w) :
        Tendsto (fun x : ℕ × ℂ => (x.1, x.2 - w)) (z.t.filt ×ˢ 𝓝 (v + w)) (z.t.filt ×ˢ 𝓝 (v + w - w)))
  apply GermBound.of_prod (z.near_Q_diff _) (C := C)
  filter_upwards [ht.eventually hC] with x hp
  change ‖z.Q x.1 (x.2 - w)‖ ≤ C at hp
  rwa [(he x.1).sub_eq] at hp

theorem move_P {v : ℂ} {x : ℕ → ℂ} (hv : GermBound z.t.l z.Q v)
    (hx : Tendsto x z.t.filt (𝓝 v)) :
    Tendsto (fun i => z.P i (x i)) z.t.filt (𝓝 (z.profile v)) := by
  have hs : Tendsto (fun i => z.t.s i (x i)) z.t.filt (𝓝 0) := prod_lim (z.t.near_s v) hx
  have hc : Tendsto (fun i => z.t.d.corr (z.t.s i (x i))) z.t.filt (𝓝 0) := by
    simpa only [z.t.d.corr_zero] using z.t.d.corr_hol.continuousAt.tendsto.comp hs
  have hxc := hx.add hc; rw [add_zero] at hxc
  apply (hv.tendsto hxc).congr'
  filter_upwards [hs.eventually (z.t.d.unitHol.continuousAt.eventually_ne z.t.d.unit)] with i hi
  dsimp only [P, TipZoom.U, Q]
  rw [z.t.d.raw_flat hi]; simp only [TipZoom.s, TipZoom.q, add_assoc]

theorem lim_P {v : ℂ} (hv : GermBound z.t.l z.Q v) :
    Tendsto (fun i => z.P i v) z.t.filt (𝓝 (z.profile v)) :=
  z.move_P hv tendsto_const_nhds

theorem H_mul {i : ℕ} {v : ℂ} (hw : z.t.power i v ≠ 0) : z.H i v * z.t.power i v = z.P i v :=
  div_mul_cancel₀ _ hw

theorem C_mul {i : ℕ} {v : ℂ} (hw : z.t.power i v ≠ 0) :
    z.C i v * z.t.power i v = z.P i v - z.t.A i v * z.P i (v - fullTurn) := div_mul_cancel₀ _ hw

theorem H_shift (i : ℕ) (v : ℂ) : z.C i v = z.H i v - z.t.A i v * z.H i (v - fullTurn) := by
  rw [C, H, H, z.t.power_sub, sub_div, mul_div_assoc]

theorem C_residual {i : ℕ} {v : ℂ} (hw : z.t.W i v ≠ 0) (hx : z.t.X (z.t.W i v) = z.t.U i v)
    (he : z.t.U i (v - fullTurn) = exp (z.t.U i v)) :
    z.C i v = -(z.scale i * edgeResidual z.t.X (z.t.n i) (z.B0 i) (z.t.W i v)) := by
  rw [edgeResidual_eq hw, C, P, P, pFn, pFn, TipZoom.A, TipZoom.power, hx, he, residual]
  ring

theorem H_exterior {i : ℕ} {v : ℂ} (hy : z.t.Y (z.t.W i v) = z.t.U i v) :
    z.H i v = z.scale i * edgeExterior z.t.Y (z.t.n i) (z.B0 i) (z.t.W i v) := by
  rw [H, P, pFn, TipZoom.power, edgeExterior, hy, mul_div_assoc, div_div]

theorem outside_shifted_bound (i : ℕ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖edgeExterior z.t.Y (z.t.n i) (z.B0 i) w‖ ^ z.q / ‖shiftedEdgeOut z.t.δ (z.t.n i) w‖ ^ z.p ≤
      (4 : ℝ) ^ z.p := by
  refine shifted_edge_exterior_bound z.t.edge.charts.outside (fun v hv => ?_) hw
  have hnorm (u : ℂ) :
      ‖juliaEval (z.t.n i) u / ((z.B0 i : ℂ) * v ^ z.t.n i)‖ = ‖juliaEval (z.t.n i) u / (z.B0 i : ℂ)‖ := by
    rw [norm_div, norm_mul, norm_pow, hv, one_pow, mul_one, norm_div]
  rw [edgeExterior, hnorm]
  by_cases hv1 : v = weldingUnit z.t.δ
  · -- At `v = u`, `Y u = liftLower δ Z L u = L = X u`!
    have hYeq : z.t.Y v = z.t.X v := by
      have hu_im : 0 ≤ (weldingUnit z.t.δ).im := by
        rw [weldingUnit_im]; exact (Real.sin_pos_of_pos_of_lt_pi z.t.edge.charts.lift.pos z.t.edge.charts.lift.lt).le
      rw [hv1, z.t.edge.charts.yu _ hu_im (weldingUnit_norm _).ge,
        z.t.edge.charts.xu _ hu_im (weldingUnit_norm _).le, liftLower, liftUpper, if_pos rfl, if_pos rfl]
    rw [hYeq]; exact (z.hwm i v hv.le).1
  by_cases hv2 : v = conj (weldingUnit z.t.δ)
  · have hYeq : z.t.Y v = z.t.X v := by
      have hu_im : 0 ≤ (weldingUnit z.t.δ).im := by
        rw [weldingUnit_im]; exact (Real.sin_pos_of_pos_of_lt_pi z.t.edge.charts.lift.pos z.t.edge.charts.lift.lt).le
      rw [hv2, z.t.edge.charts.ys _ (by rw [weldingUnit_norm]),
        z.t.edge.charts.xs _ (by rw [weldingUnit_norm]),
        z.t.edge.charts.yu _ hu_im (weldingUnit_norm _).ge,
        z.t.edge.charts.xu _ hu_im (weldingUnit_norm _).le, liftLower, liftUpper, if_pos rfl, if_pos rfl]
    rw [hYeq]; exact (z.hwm i v hv.le).1
  rcases (z.t.edge.contact v hv hv1 hv2).2 with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm.self_of_nhds hv.ge]; exact (z.hwm i v hv.le).1
  · rw [hm.self_of_nhds hv.ge]; exact (z.hwm i v hv.le).2

/-- Extract `‖scale i * u‖ ≤ M^(1/q) * (12 * (exp v.re + (n_i * exp a_i)⁻¹))^γ` from
`‖u‖^q / ‖shiftedEdge‖^p ≤ M`. -/
theorem zoom_bound_from_ratio {i : ℕ} {v u : ℂ} {M E : ℝ} (hM : 0 < M)
    (hE_pos : 0 < E) (hE_le : E ≤ 12 * (‖z.t.s i v‖ + 1 / ((z.t.n i : ℝ) + 1)))
    (hdiv : ‖u‖ ^ z.q / E ^ z.p ≤ M) :
    ‖z.scale i * u‖ ≤
      M ^ (1 / (z.q : ℝ)) * (12 : ℝ) ^ z.γ *
        (Real.exp v.re + (((z.t.n i : ℝ) + 1) * Real.exp (z.t.a i))⁻¹) ^ z.γ := by
  have h1 : ‖u‖ ^ z.q ≤ M * E ^ z.p := (div_le_iff₀ (pow_pos hE_pos z.p)).mp hdiv
  have h2 : ‖u‖ ≤ M ^ (1 / (z.q : ℝ)) * E ^ z.γ := by
    apply le_of_pow_le_pow_left₀ z.q_ne (by positivity)
    rw [mul_pow, ← Real.rpow_natCast (M ^ _), ← Real.rpow_mul hM.le,
      one_div_mul_cancel z.q_pos.ne', Real.rpow_one,
      ← Real.rpow_natCast (E ^ _), ← Real.rpow_mul hE_pos.le,
      show z.γ * (z.q : ℝ) = (z.p : ℝ) by dsimp only [γ]; field_simp [z.q_pos.ne'],
      Real.rpow_natCast]
    exact h1
  have hs_eq : ‖z.t.s i v‖ = Real.exp (z.t.a i) * Real.exp v.re := by
    rw [TipZoom.s, norm_exp, TipZoom.q_re, Real.exp_add]
  have hfactor : 12 * (‖z.t.s i v‖ + 1 / ((z.t.n i : ℝ) + 1)) =
      Real.exp (z.t.a i) * (12 * (Real.exp v.re + (((z.t.n i : ℝ) + 1) * Real.exp (z.t.a i))⁻¹)) := by
    rw [hs_eq]
    have hene : Real.exp (z.t.a i) ≠ 0 := (Real.exp_pos _).ne'
    have hnne : ((z.t.n i : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hene, hnne]
  have hE_rpow : E ^ z.γ ≤
      Real.exp (z.γ * z.t.a i) * (12 : ℝ) ^ z.γ *
        (Real.exp v.re + (((z.t.n i : ℝ) + 1) * Real.exp (z.t.a i))⁻¹) ^ z.γ := by
    calc
      E ^ z.γ ≤ (Real.exp (z.t.a i) * (12 * (Real.exp v.re + (((z.t.n i : ℝ) + 1) * Real.exp (z.t.a i))⁻¹))) ^ z.γ :=
        Real.rpow_le_rpow hE_pos.le (hE_le.trans_eq hfactor) z.γ_pos.le
      _ = Real.exp (z.t.a i) ^ z.γ * (12 : ℝ) ^ z.γ *
            (Real.exp v.re + (((z.t.n i : ℝ) + 1) * Real.exp (z.t.a i))⁻¹) ^ z.γ := by
        rw [Real.mul_rpow (Real.exp_pos _).le (by positivity),
          Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
      _ = _ := by rw [← Real.exp_mul, mul_comm (z.t.a i) z.γ]
  have hsc : ‖z.scale i‖ = Real.exp (-z.γ * z.t.a i) := by
    rw [scale, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [norm_mul, hsc]
  calc
    Real.exp (-z.γ * z.t.a i) * ‖u‖
        ≤ Real.exp (-z.γ * z.t.a i) * (M ^ (1 / (z.q : ℝ)) *
            (Real.exp (z.γ * z.t.a i) * (12 : ℝ) ^ z.γ *
              (Real.exp v.re + (((z.t.n i : ℝ) + 1) * Real.exp (z.t.a i))⁻¹) ^ z.γ)) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hE_rpow (by positivity))) (Real.exp_pos _).le
    _ = (Real.exp (-z.γ * z.t.a i) * Real.exp (z.γ * z.t.a i)) *
          (M ^ (1 / (z.q : ℝ)) * (12 : ℝ) ^ z.γ *
            (Real.exp v.re + (((z.t.n i : ℝ) + 1) * Real.exp (z.t.a i))⁻¹) ^ z.γ) := by ring
    _ = _ := by rw [← Real.exp_add, show -z.γ * z.t.a i + z.γ * z.t.a i = 0 by ring, Real.exp_zero, one_mul]

/-- Uniform control constant `c` in both coarse (`size → ∞`, envelope `c * exp (γ * v.re)`)
and tip-layer (`a_i = -log n_i`, envelope `c * (1 + exp v.re)^γ`) regimes. -/
theorem raw_control :
    ∃ c : ℝ, 0 < c ∧
      (∀ v : ℂ, ∀ᶠ x in z.t.near v, x.2.im ∈ Icc 0 Real.pi →
        let env := c * (Real.exp x.2.re + (((z.t.n x.1 : ℝ) + 1) * Real.exp (z.t.a x.1))⁻¹) ^ z.γ
        ‖z.P x.1 x.2‖ ≤ env ∧ ‖z.P x.1 (x.2 - fullTurn)‖ ≤ env ∧ ‖z.C x.1 x.2‖ ≤ env) ∧
      (∀ v : ℂ, ∀ᶠ x in z.t.near v, x.2.im ∈ Icc (-Real.pi) 0 →
        ‖z.H x.1 x.2‖ ≤
          c * (Real.exp x.2.re + (((z.t.n x.1 : ℝ) + 1) * Real.exp (z.t.a x.1))⁻¹) ^ z.γ) := by
  obtain ⟨Cd, hCd, hd⟩ := shifted_edge_residual_bound (δ := z.t.δ) z.t.edge.charts.inside
    z.t.edge.charts.zero z.p z.q
  let M : ℝ := max (max 1 Cd) ((4 : ℝ) ^ z.p)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
  let c : ℝ := M ^ (1 / (z.q : ℝ)) * (12 : ℝ) ^ z.γ
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_, ?_⟩
  · intro v
    filter_upwards [z.t.near_chart v] with x hx h
    obtain ⟨hw, hz, he⟩ := hx
    have hi := hw.inside (by rw [z.t.q_im]; exact h)
    have hx' : z.t.X (z.t.W x.1 x.2) = z.t.U x.1 x.2 :=
      (hw.x_chart z.t.edge.charts (by rw [z.t.q_im]; exact h)).trans
        (hz ⟨by linarith [h.1, Real.pi_pos], h.2⟩)
    have hh := z.hwm x.1 (z.t.W x.1 x.2) hi
    rw [hx'] at hh
    have hEpos := shiftedEdgeIn_norm_pos z.t.δ (z.t.n x.1) hi
    have hEle := shiftedEdgeIn_tipWindow_upper hw (z.t.n x.1)
    rw [z.C_residual hw.ne hx' he, norm_neg, P, P, he]
    exact ⟨z.zoom_bound_from_ratio hM hEpos hEle (hh.1.trans ((le_max_left _ _).trans (le_max_left _ _))),
      z.zoom_bound_from_ratio hM hEpos hEle (hh.2.trans ((le_max_left _ _).trans (le_max_left _ _))),
      z.zoom_bound_from_ratio hM hEpos hEle ((hd (z.t.n x.1) (z.B0 x.1) (z.hwm x.1) _ hi).trans
        ((le_max_right _ _).trans (le_max_left _ _)))⟩
  · intro v
    filter_upwards [z.t.near_chart v] with x hx h
    obtain ⟨hw, hz, _⟩ := hx
    have hi := hw.outside (by rw [z.t.q_im]; exact h)
    have hy : z.t.Y (z.t.W x.1 x.2) = z.t.U x.1 x.2 :=
      (hw.y_chart z.t.edge.charts (by rw [z.t.q_im]; exact h)).trans
        (hz ⟨h.1, by linarith [h.2, Real.pi_pos]⟩)
    have hEpos := shiftedEdgeOut_norm_pos z.t.δ (z.t.n x.1) hi
    have hEle := shiftedEdgeOut_tipWindow_upper hw (z.t.n x.1)
    rw [z.H_exterior hy]
    exact z.zoom_bound_from_ratio hM hEpos hEle ((z.outside_shifted_bound x.1 hi).trans (le_max_right _ _))

/-- Coarse-regime (`size i = n_i * exp a_i → ∞`) envelope control:
`‖P‖, ‖C‖, ‖H‖ ≤ c' * exp (γ * v.re)` locally near every `v`. -/
theorem coarse_control (ht : Tendsto z.t.size z.t.filt atTop) :
    ∃ c' : ℝ, 0 < c' ∧
      (∀ v : ℂ, ∀ᶠ x in z.t.near v, x.2.im ∈ Icc 0 Real.pi →
        ‖z.P x.1 x.2‖ ≤ c' * Real.exp (z.γ * x.2.re) ∧
        ‖z.P x.1 (x.2 - fullTurn)‖ ≤ c' * Real.exp (z.γ * x.2.re) ∧
        ‖z.C x.1 x.2‖ ≤ c' * Real.exp (z.γ * x.2.re)) ∧
      (∀ v : ℂ, ∀ᶠ x in z.t.near v, x.2.im ∈ Icc (-Real.pi) 0 →
        ‖z.H x.1 x.2‖ ≤ c' * Real.exp (z.γ * x.2.re)) := by
  obtain ⟨c, hc, hIn, hOut⟩ := z.raw_control
  let c' : ℝ := c * (2 : ℝ) ^ z.γ
  have hc' : 0 < c' := by dsimp [c']; positivity
  have hsmall (v : ℂ) : ∀ᶠ x in z.t.near v,
      (((z.t.n x.1 : ℝ) + 1) * Real.exp (z.t.a x.1))⁻¹ ≤ Real.exp x.2.re := by
    have hre_ev : ∀ᶠ x in z.t.near v, Real.exp (v.re - 1) ≤ Real.exp x.2.re :=
      (continuous_re.continuousAt.tendsto.comp tendsto_snd).eventually
        ((lt_mem_nhds (by linarith : v.re - 1 < v.re)).mono fun _ h => Real.exp_le_exp.mpr h.le)
    have hsz_ev : ∀ᶠ x in z.t.near v, Real.exp (1 - v.re) ≤ z.t.size x.1 :=
      (ht.comp tendsto_fst).eventually (eventually_ge_atTop _)
    filter_upwards [hre_ev, hsz_ev] with x hre hsz
    have hsz_le : z.t.size x.1 ≤ ((z.t.n x.1 : ℝ) + 1) * Real.exp (z.t.a x.1) := by
      dsimp only [TipZoom.size]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hpos : 0 < Real.exp (1 - v.re) := Real.exp_pos _
    calc
      (((z.t.n x.1 : ℝ) + 1) * Real.exp (z.t.a x.1))⁻¹ ≤ (Real.exp (1 - v.re))⁻¹ :=
        inv_anti₀ hpos (hsz.trans hsz_le)
      _ = Real.exp (v.re - 1) := by rw [← Real.exp_neg]; congr 1; ring
      _ ≤ Real.exp x.2.re := hre
  have hstep (r a_t : ℝ) (ha : a_t ≤ Real.exp r) (ha0 : 0 ≤ a_t) :
      c * (Real.exp r + a_t) ^ z.γ ≤ c' * Real.exp (z.γ * r) := by
    calc
      c * (Real.exp r + a_t) ^ z.γ ≤ c * (2 * Real.exp r) ^ z.γ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) z.γ_pos.le) hc.le
      _ = c * ((2 : ℝ) ^ z.γ * Real.exp (z.γ * r)) := by
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm r z.γ]
      _ = c' * Real.exp (z.γ * r) := by dsimp [c']; ring
  refine ⟨c', hc', fun v => ?_, fun v => ?_⟩
  · filter_upwards [hIn v, hsmall v] with x hx hs h
    have hbound := hstep x.2.re _ hs (by positivity)
    exact ⟨(hx h).1.trans hbound, (hx h).2.1.trans hbound, (hx h).2.2.trans hbound⟩
  · filter_upwards [hOut v, hsmall v] with x hx hs h
    exact (hx h).trans (hstep x.2.re _ hs (by positivity))

/-- Coarse-regime (`size i → ∞`) vanishing on `v.im ∈ [0, π]` via negative-weight
twisted-strip descent (`difference_period_twist_neg` + `full_turn_twist_neg`). -/
theorem coarse_vanish (ht : Tendsto z.t.size z.t.filt atTop)
    {v : ℂ} (hv : v.im ∈ Icc 0 Real.pi) :
    Tendsto (fun i => z.P i v) z.t.filt (𝓝 0) ∧
    Tendsto (fun i => z.P i (v - fullTurn)) z.t.filt (𝓝 0) := by
  obtain ⟨c, hc_pos, hIn, hOut⟩ := z.coarse_control ht
  have hγ_neg : -z.γ ∈ Ioo (1 / 2 - tipLambda.re) 0 := ⟨by linarith [z.γ_lt], neg_lt_zero.mpr z.γ_pos⟩
  have hH_germ {w : ℂ} (hw : w.im ∈ Ioo (-Real.pi) 0) : GermBound z.t.l z.H w := by
    apply GermBound.of_majorant (z.near_H_diff w)
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_re))).continuousAt
    filter_upwards [z.t.near_band hw, hOut w] with x hx ho
    exact ho (Ioo_subset_Icc_self hx)
  have hC_germ {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) : GermBound z.t.l z.C w := by
    apply GermBound.of_majorant (z.near_C_diff w)
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_re))).continuousAt
    filter_upwards [z.t.near_band hw, hIn w] with x hx hi
    exact (hi (Ioo_subset_Icc_self hx)).2.2
  have hQ_upper {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) : GermBound z.t.l z.Q w := by
    apply z.hold_Q
    apply GermBound.of_majorant (z.near_P_diff w)
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_re))).continuousAt
    filter_upwards [z.t.near_band hw, hIn w] with x hx hi
    exact (hi (Ioo_subset_Icc_self hx)).1
  have hQ_lower {w : ℂ} (hw : w.im ∈ Ioo (-2 * Real.pi) (-Real.pi)) : GermBound z.t.l z.Q w := by
    have h' : (w + fullTurn).im ∈ Ioo 0 Real.pi := by
      rw [add_im, fullTurn_im]; constructor <;> linarith [hw.1, hw.2]
    apply z.hold_Q
    apply GermBound.of_majorant (z.near_P_diff w)
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_re))).continuousAt
    filter_upwards [(z.t.near_up w).eventually (z.t.near_band h'),
      (z.t.near_up w).eventually (hIn _)] with x hx hi
    have hb := (hi (Ioo_subset_Icc_self hx)).2.1
    rw [add_sub_cancel_right, add_re, fullTurn_re, add_zero] at hb
    exact hb
  have hQ_cover {w : ℂ} (hw : w ∈ horizontalStrip 0 (tipPeriod.im - Real.pi)) : GermBound z.t.l z.Q w := by
    rcases lt_or_ge w.im Real.pi with h | h
    · exact hQ_upper ⟨hw.1, h⟩
    have h' : (w - tipPeriod).im ∈ Ioo (-2 * Real.pi) (-Real.pi) := by
      rw [sub_im]; constructor <;> linarith [hw.2, tipPeriod_width.2]
    simpa only [sub_add_cancel] using z.hold_period (hQ_lower h') z.Q_periodic
  have hprof_zero : EqOn z.profile 0 (horizontalStrip 0 (tipPeriod.im - Real.pi)) := by
    have htw := difference_period_twist_neg hγ_neg
    apply twisted_strip_vanish_gamma (γ₀ := -z.γ) (D := tipPeriod - fullTurn) (m := upperFixedPoint)
      (C := c) htw.1 (by rw [sub_im, fullTurn_im]; linarith [Real.pi_pos])
      upperFixedPoint_spec.ne_zero' (fun _ hw => (hQ_cover hw).analyticAt) _ _ htw.2
    · intro w hw hwd
      have hhi := hwd.2; rw [add_im, sub_im, fullTurn_im] at hhi
      have hw' : w.im ∈ Ioo 0 Real.pi := ⟨hw.1, by linarith⟩
      have h1 := (hC_germ hw').tendsto_const.mul (z.t.power_zero ht hw')
      rw [mul_zero] at h1
      have hw'' : (w - fullTurn).im ∈ Ioo (-2 * Real.pi) (-Real.pi) := by
        rw [sub_im, fullTurn_im]; constructor <;> linarith [hw'.1, hw'.2]
      have h2 := (z.lim_P (hQ_upper hw')).sub ((z.t.lim_A w).mul (z.lim_P (hQ_lower hw'')))
      have he := tendsto_nhds_unique h2 (h1.congr' ((prod_at_point (z.t.near_power w)).mono
        fun _ hp => z.C_mul hp.2))
      change z.profile (w + (tipPeriod - fullTurn)) = upperFixedPoint * z.profile w
      rw [show w + (tipPeriod - fullTurn) = w - fullTurn + tipPeriod by ring, z.profile_periodic,
        sub_eq_zero.mp he, mul_inv_cancel_left₀ upperFixedPoint_spec.ne_zero']
    · intro w hw
      rw [show -(-z.γ) * w.re = z.γ * w.re by ring]
      change ‖z.profile w‖ ≤ c * Real.exp (z.γ * w.re)
      rcases lt_or_ge w.im Real.pi with h | h
      · apply le_of_tendsto (z.lim_P (hQ_cover hw)).norm
        exact (prod_at_point (hIn w)).mono fun _ hi => (hi ⟨hw.1.le, h.le⟩).1
      have h' : (w - tipPeriod).im ∈ Ioo (-2 * Real.pi) (-Real.pi) := by
        rw [sub_im]; constructor <;> linarith [hw.2, tipPeriod_width.2]
      have h'' : (w - tipPeriod + fullTurn).im ∈ Icc 0 Real.pi := by
        rw [add_im, fullTurn_im]; constructor <;> linarith [h'.1, h'.2]
      have he : z.profile (w - tipPeriod) = z.profile w := by
        simpa only [sub_add_cancel] using (z.profile_periodic (w - tipPeriod)).symm
      rw [← he]
      apply le_of_tendsto (z.lim_P (hQ_lower h')).norm
      filter_upwards [prod_at_point (hIn (w - tipPeriod + fullTurn))] with i hi
      have hh := (hi h'').2.1
      rw [add_sub_cancel_right, add_re, sub_re, fullTurn_re, add_zero] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [z.γ_pos, tipPeriod_bounds.1.1])) hc_pos.le)
  have hupper_zero {w : ℂ} (hw : w ∈ horizontalStrip 0 (tipPeriod.im - Real.pi)) :
      Tendsto (fun i => z.P i w) z.t.filt (𝓝 0) := by
    have h := z.lim_P (hQ_cover hw)
    rwa [hprof_zero hw] at h
  have hcomp_germ {w : ℂ} (hw : w.im ∈ Ioo (-1) 1) :
      GermBound z.t.l z.P (w - fullTurn) ∧ z.profile (w - fullTurn) = z.profile (w - fullTurn + tipPeriod) := by
    have hh : w - fullTurn + tipPeriod ∈ horizontalStrip 0 (tipPeriod.im - Real.pi) := by
      simp only [horizontalStrip, mem_setOf_eq, add_im, sub_im, fullTurn_im]
      constructor <;> linarith [hw.1, hw.2, tipPeriod_gap, Real.pi_gt_three]
    have hb := z.hold_period (hQ_cover hh) (fun i => (z.Q_periodic i).neg)
    rw [← sub_eq_add_neg, add_sub_cancel_right] at hb
    exact ⟨z.hold_P hb, (z.profile_periodic _).symm⟩
  have hcomp_zero {w : ℂ} (hw : w.im ∈ Ioo (-1) 1) :
      Tendsto (fun i => z.P i (w - fullTurn)) z.t.filt (𝓝 0) := by
    have hh : w - fullTurn + tipPeriod ∈ horizontalStrip 0 (tipPeriod.im - Real.pi) := by
      simp only [horizontalStrip, mem_setOf_eq, add_im, sub_im, fullTurn_im]
      constructor <;> linarith [hw.1, hw.2, tipPeriod_gap, Real.pi_gt_three]
    have hg := hcomp_germ hw
    have h := z.lim_P (z.hold_Q hg.1)
    rw [hg.2, hprof_zero hh] at h
    exact h
  have hA_bd (w : ℂ) : ∀ᶠ x in z.t.near w, ‖z.t.A x.1 x.2‖ ≤ 1 :=
    (z.t.near_A w).norm.eventually_le_const (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ upperFixedPoint_spec.one_lt)
  have hC_wide {w : ℂ} (hy : w.im ∈ Ioo (-1) (Real.pi + 1)) : GermBound z.t.l z.C w := by
    rcases lt_or_ge 0 w.im with hp | hp
    · have hc' : w ∈ horizontalStrip 0 (tipPeriod.im - Real.pi) := ⟨hp, by linarith [hy.2, tipPeriod_gap]⟩
      obtain ⟨B, hB⟩ := (z.hold_P (hQ_cover hc')).prod_bound
      apply GermBound.of_majorant (z.near_C_diff w)
        (b := fun u => |B| + c * Real.exp (z.γ * u.re))
        (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_re)))).continuousAt
      filter_upwards [z.t.near_band ⟨hp, hy.2⟩, hA_bd w, hB, hIn w,
        (z.t.near_down w).eventually (hOut _), (z.t.near_down w).eventually (z.t.near_chart _)]
        with x hx ha hq hi ho hw'
      rcases le_or_gt x.2.im Real.pi with he | he
      · exact (hi ⟨hx.1.le, he⟩).2.2.trans (le_add_of_nonneg_left (abs_nonneg _))
      have hx' : (x.2 - fullTurn).im ∈ Icc (-Real.pi) 0 := by
        rw [sub_im, fullTurn_im]; constructor <;> linarith [hx.2, Real.pi_gt_three]
      have hn : 1 ≤ ‖z.t.power x.1 x.2‖ := by
        rw [← z.t.power_sub, TipZoom.power, norm_pow]
        exact one_le_pow₀ (hw'.1.outside (by rw [z.t.q_im]; exact hx'))
      rw [z.H_shift]
      apply (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [H, norm_div]; exact (div_le_self (norm_nonneg _) hn).trans (hq.trans (le_abs_self _))
      · rw [norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _) ha).trans
        have h1 := ho hx'
        rwa [sub_re, fullTurn_re, sub_zero] at h1
    · have hy' : w.im ∈ Ioo (-1) 1 := ⟨hy.1, by linarith⟩
      obtain ⟨B, hB⟩ := (hcomp_germ hy').1.prod_bound
      apply GermBound.of_majorant (z.near_C_diff w)
        (b := fun u => c * Real.exp (z.γ * u.re) + |B|)
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_re))).add
          continuous_const).continuousAt
      have hb : w.im ∈ Ioo (-Real.pi) Real.pi :=
        ⟨by linarith [hy'.1, Real.pi_gt_three], by linarith [hy'.2, Real.pi_gt_three]⟩
      filter_upwards [z.t.near_band hb, hA_bd w, (z.t.near_down w).eventually hB,
        hIn w, hOut w, z.t.near_chart w] with x hx ha hq hi ho hw'
      rcases le_total 0 x.2.im with he | he
      · exact (hi ⟨he, hx.2.le⟩).2.2.trans (le_add_of_nonneg_right (abs_nonneg _))
      have hx' : (z.t.q x.1 x.2).im ∈ Icc (-Real.pi) 0 := by rw [z.t.q_im]; exact ⟨hx.1.le, he⟩
      have hn : 1 ≤ ‖z.t.power x.1 x.2‖ := by
        rw [TipZoom.power, norm_pow]; exact one_le_pow₀ (hw'.1.outside hx')
      rw [z.H_shift]
      apply (norm_sub_le _ _).trans (add_le_add (ho ⟨hx.1.le, he⟩) ?_)
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) ha).trans
      rw [H, z.t.power_sub, norm_div]
      exact (div_le_self (norm_nonneg _) hn).trans (hq.trans (le_abs_self _))
  have hfirst {w : ℂ} (hy : w.im ∈ Ioo (-1) 0) : germLim z.t.l z.C w = germLim z.t.l z.H w := by
    have hv' : w.im ∈ Ioo (-Real.pi) 0 := ⟨by linarith [hy.1, Real.pi_gt_three], hy.2⟩
    have hz' : w.im ∈ Ioo (-1) 1 := ⟨hy.1, by linarith [hy.2]⟩
    have h1 := (hcomp_zero hz').mul (z.t.inv_power_zero ht hv')
    have h2 := (hH_germ hv').tendsto_const.sub ((z.t.lim_A w).mul h1)
    rw [mul_zero, mul_zero, sub_zero] at h2
    apply tendsto_nhds_unique (hC_wide ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩).tendsto_const
    exact h2.congr' (Eventually.of_forall fun i => by simp only [z.H_shift, H, z.t.power_sub, div_eq_mul_inv])
  have hsecond {w : ℂ} (hy : w.im ∈ Ioo Real.pi (Real.pi + 1)) :
      germLim z.t.l z.C w = -upperFixedPoint⁻¹ * germLim z.t.l z.H (w - fullTurn) := by
    have hv' : (w - fullTurn).im ∈ Ioo (-Real.pi) 0 := by
      rw [sub_im, fullTurn_im]; constructor <;> linarith [hy.1, hy.2, Real.pi_gt_three]
    have hz' : w ∈ horizontalStrip 0 (tipPeriod.im - Real.pi) :=
      ⟨Real.pi_pos.trans hy.1, by linarith [hy.2, tipPeriod_gap]⟩
    have h1 := (hupper_zero hz').mul (z.t.inv_power_zero ht hv')
    have h2 := h1.sub ((z.t.lim_A w).mul (hH_germ hv').tendsto_const)
    rw [mul_zero, zero_sub, ← neg_mul] at h2
    apply tendsto_nhds_unique (hC_wide ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩).tendsto_const
    exact h2.congr' (Eventually.of_forall fun i => by simp only [z.H_shift, H, z.t.power_sub, div_eq_mul_inv])
  let sewn (w : ℂ) := if w.im < 0 then germLim z.t.l z.H w else germLim z.t.l z.C w
  have hsewn_top {w : ℂ} (hy : -1 < w.im) : sewn w = germLim z.t.l z.C w := by
    dsimp only [sewn]; split
    · next h => exact (hfirst ⟨hy, h⟩).symm
    · rfl
  have hsewn_ana : AnalyticOnNhd ℂ sewn (horizontalStrip (-Real.pi) (Real.pi + 1)) := by
    intro w hw
    rcases lt_or_ge w.im 0 with h | h
    · apply (hH_germ ⟨hw.1, h⟩).analyticAt.congr
      filter_upwards [continuous_im.continuousAt.tendsto.eventually (gt_mem_nhds h)] with u hu
      exact (if_pos hu).symm
    have h' : -1 < w.im := by linarith
    apply (hC_wide ⟨h', hw.2⟩).analyticAt.congr
    filter_upwards [continuous_im.continuousAt.tendsto.eventually (lt_mem_nhds h')] with u hu
    exact (hsewn_top hu).symm
  have hnormH {w : ℂ} (hw : w.im ∈ Ioo (-Real.pi) 0) : ‖germLim z.t.l z.H w‖ ≤ c * Real.exp (z.γ * w.re) := by
    apply le_of_tendsto (hH_germ hw).tendsto_const.norm
    exact (prod_at_point (hOut w)).mono fun _ hi => hi (Ioo_subset_Icc_self hw)
  have hsewn_zero : EqOn sewn 0 (horizontalStrip (-Real.pi) (Real.pi + 1)) := by
    have htw := full_turn_twist_neg hγ_neg
    apply twisted_strip_vanish_gamma (γ₀ := -z.γ) (C := c) htw.1 (by rw [fullTurn_im]; linarith)
      (neg_ne_zero.mpr (inv_ne_zero upperFixedPoint_spec.ne_zero')) hsewn_ana _ _ htw.2
    · intro w hw hw'
      have hp := hw'.2; rw [add_im, fullTurn_im] at hp
      have hl : w.im < 0 := by linarith [Real.pi_gt_three]
      have hu : Real.pi < (w + fullTurn).im := by rw [add_im, fullTurn_im]; linarith [hw.1]
      rw [hsewn_top (by linarith [Real.pi_pos] : -1 < (w + fullTurn).im),
        hsecond ⟨hu, hw'.2⟩, add_sub_cancel_right]
      dsimp only [sewn]; rw [if_pos hl]
    · intro w hw
      rw [show -(-z.γ) * w.re = z.γ * w.re by ring]
      rcases lt_or_ge w.im 0 with hl | hl
      · dsimp only [sewn]; rw [if_pos hl]; exact hnormH ⟨hw.1, hl⟩
      dsimp only [sewn]; rw [if_neg hl.not_gt]
      rcases le_or_gt w.im Real.pi with hu | hu
      · apply le_of_tendsto (hC_wide ⟨by linarith, hw.2⟩).tendsto_const.norm
        exact (prod_at_point (hIn w)).mono fun _ hi => (hi ⟨hl, hu⟩).2.2
      rw [hsecond ⟨hu, hw.2⟩, norm_mul, norm_neg, norm_inv]
      apply (mul_le_of_le_one_left (norm_nonneg _) (inv_lt_one_of_one_lt₀ upperFixedPoint_spec.one_lt).le).trans
      have h1 := hnormH (w := w - fullTurn) (by rw [sub_im, fullTurn_im]; constructor <;> linarith [hw.2, Real.pi_gt_three])
      rwa [sub_re, fullTurn_re, sub_zero] at h1
  have hC0 : Tendsto (fun i => z.C i v) z.t.filt (𝓝 0) := by
    have hl : -1 < v.im := by linarith [hv.1]
    have hu : v.im < Real.pi + 1 := by linarith [hv.2]
    have hh := (hC_wide ⟨hl, hu⟩).tendsto_const
    rw [← hsewn_top hl, hsewn_zero ⟨by linarith [hv.1, Real.pi_pos], hu⟩] at hh
    exact hh
  have hj : Tendsto (fun i => z.P i v - z.t.A i v * z.P i (v - fullTurn)) z.t.filt (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu := hC0.norm; rw [norm_zero] at hu
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
    filter_upwards [prod_at_point (z.t.near_chart v), prod_at_point (z.t.near_power v)] with i hi hw
    change ‖z.P i v - z.t.A i v * z.P i (v - fullTurn)‖ ≤ ‖z.C i v‖
    rw [← z.C_mul hw.2, norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [TipZoom.power, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hi.1.inside (by rw [z.t.q_im]; exact hv))
  rcases hv.1.eq_or_lt with he | hp
  · have hq := hcomp_zero (w := v) ⟨by linarith, by linarith⟩
    have hh := hj.add ((z.t.lim_A v).mul hq)
    simp only [sub_add_cancel, mul_zero, add_zero] at hh
    exact ⟨hh, hq⟩
  · have hq := hupper_zero (w := v) ⟨hp, by linarith [hv.2, tipPeriod_gap]⟩
    have hh := (hq.sub hj).div (z.t.lim_A v) (inv_ne_zero upperFixedPoint_spec.ne_zero')
    rw [sub_zero, zero_div] at hh
    refine ⟨hq, hh.congr' (Eventually.of_forall fun i => ?_)⟩
    dsimp only [Pi.div_apply]
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ (show z.t.A i v ≠ 0 from exp_ne_zero _)]

/-- Tip-layer (`a_i = -log n_i`) entire vanishing: `physical i` converges locally uniformly
to `0` on ALL of `ℂ`! -/
theorem tipLayer_physical_vanish (hn_top : Tendsto z.t.n z.t.filt atTop)
    (ha : ∀ᶠ i in z.t.filt, z.t.a i = -Real.log (z.t.n i : ℝ)) :
    ∀ ζ : ℂ, GermBound z.t.l z.physical ζ ∧ germLim z.t.l z.physical ζ = 0 := by
  have hn_pos : ∀ᶠ i in z.t.filt, 1 ≤ z.t.n i := hn_top.eventually (eventually_ge_atTop 1)
  have hsz_le1 : ∀ᶠ i in z.t.filt, z.t.size i ≤ 1 := by
    filter_upwards [ha, hn_pos] with i hai hni
    have hnp : (0 : ℝ) < (z.t.n i : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [TipZoom.size]
    rw [hai, Real.exp_neg, Real.exp_log hnp, mul_inv_cancel₀ hnp.ne']
  have hinv_le1 : ∀ᶠ i in z.t.filt, (((z.t.n i : ℝ) + 1) * Real.exp (z.t.a i))⁻¹ ≤ 1 := by
    filter_upwards [ha, hn_pos] with i hai hni
    have hnp : (0 : ℝ) < (z.t.n i : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hai, Real.exp_neg, Real.exp_log hnp]
    apply inv_le_one_of_one_le₀
    rw [← div_eq_mul_inv, one_le_div hnp]; linarith
  obtain ⟨c, hc_pos, hIn, hOut⟩ := z.raw_control
  -- Step 1: `GermBound z.t.l z.Q v` for ALL `v : ℂ`
  have hQ_all : ∀ w : ℂ, GermBound z.t.l z.Q w := by
    have hband : ∀ {w : ℂ}, w.im ∈ Ioo (-2 * Real.pi) Real.pi → GermBound z.t.l z.Q w := by
      intro w hw
      let f_b := fun u : ℂ => Real.exp (9 / (2 * Real.sin z.t.δ) * 1 * Real.exp u.re)
      let env := fun u : ℂ => c * (Real.exp u.re + 1) ^ z.γ * max 1 (f_b u)
      have hcont_env : Continuous env := by
        unfold env f_b
        exact (continuous_const.mul ((Real.continuous_exp.comp continuous_re).add continuous_const
          |>.rpow_const fun u => Or.inl (add_pos (Real.exp_pos _) zero_lt_one).ne')).mul
          (continuous_const.max (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_exp.comp continuous_re))))
      apply z.hold_Q
      apply GermBound.of_majorant (z.near_P_diff w) hcont_env.continuousAt
      filter_upwards [z.t.near_band hw, hIn w, hOut w, (z.t.near_up w).eventually (hIn (w + fullTurn)),
        z.t.power_bound hsz_le1 w, z.t.near_power w, tendsto_fst.eventually hinv_le1]
        with x hy hi ho hj hb hp h1
      have hmono (u : ℂ) : c * (Real.exp u.re + (((z.t.n x.1 : ℝ) + 1) * Real.exp (z.t.a x.1))⁻¹) ^ z.γ ≤
          c * (Real.exp u.re + 1) ^ z.γ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) z.γ_pos.le) hc_pos.le
      have he : 0 ≤ c * (Real.exp x.2.re + 1) ^ z.γ := by positivity
      have hs := le_mul_of_one_le_right he (le_max_left (1 : ℝ) (f_b x.2))
      rcases le_total 0 x.2.im with hp' | hp'
      · exact ((hi ⟨hp', hy.2.le⟩).1.trans (hmono x.2)).trans hs
      rcases le_total (-Real.pi) x.2.im with hp'' | hp''
      · rw [← z.H_mul hp.2, norm_mul]
        exact mul_le_mul ((ho ⟨hp'', hp'⟩).trans (hmono x.2)) (hb.trans (le_max_right _ _)) (norm_nonneg _) he
      have hi' : (x.2 + fullTurn).im ∈ Icc 0 Real.pi := by
        rw [add_im, fullTurn_im]; constructor <;> linarith [hy.1]
      have hq := (hj hi').2.1
      rw [add_sub_cancel_right, add_re, fullTurn_re, add_zero] at hq
      exact (hq.trans (hmono x.2)).trans hs
    intro w
    have ht : 0 < tipPeriod.im := by linarith [tipPeriod_width.1, Real.pi_pos]
    let a0 := (-Real.pi - tipPeriod.im) / 2
    obtain ⟨j, hj, _⟩ := existsUnique_add_zsmul_mem_Ico ht w.im a0
    have hji : (w + j • tipPeriod).im ∈ Ioo (-2 * Real.pi) Real.pi := by
      rw [add_im, Complex.smul_im]
      have := tipPeriod_width.2; have h1 := hj.1; have h2 := hj.2; dsimp only [a0] at h1 h2
      constructor <;> linarith
    simpa using z.hold_period (hband hji) (fun i => ((z.Q_periodic i).zsmul j).neg)
  -- Step 2: `physical i` is uniformly bounded on every disk `ball 0 r` → `GermBound z.t.l z.physical ζ` for all `ζ : ℂ`
  have hphys_hol (r : ℝ) : ∀ᶠ i in z.t.filt, DiffContOnCl ℂ (z.physical i) (ball 0 r) := by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp z.t.d.hol.eventually_analyticAt
    have ha0 : Tendsto (fun i => exp (tipLambda * (z.t.a i : ℂ))) z.t.filt (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact Real.tendsto_exp_atBot.comp (z.t.left.const_mul_atBot tipLambda_re_pos)
    have ht := ((ha0.mul_const (z.t.d.g 0)).norm.mul_const (max r 0))
    rw [zero_mul, norm_zero, zero_mul] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
    have h : DifferentiableOn ℂ (z.physical i) (closedBall 0 r) := by
      intro w hw
      let a_c := exp (tipLambda * (z.t.a i : ℂ)) * z.t.d.g 0
      have ha' : a_c * w ∈ ball (0 : ℂ) ε := by
        rw [mem_ball_zero_iff, norm_mul]
        have hwr : ‖w‖ ≤ max r 0 := (mem_closedBall_zero_iff.mp hw).trans (le_max_left _ _)
        exact (mul_le_mul_of_nonneg_left hwr (norm_nonneg _)).trans_lt hi
      exact ((z.pFn_diff i _).comp w ((hsub ha').differentiableAt.comp w
        (differentiableAt_id.const_mul a_c))).differentiableWithinAt
    exact h.diffContOnCl_ball (Subset.refl _)
  have hphys_bd (r : ℝ) (hr : 0 < r) : ∃ B : ℝ, ∀ᶠ i in z.t.filt, ∀ w : ℂ, ‖w‖ ≤ r → ‖z.physical i w‖ ≤ B := by
    let logArc (y : ℝ) := ((Real.log r : ℂ) + (y : ℂ) * I) / tipLambda
    have hk : IsCompact (logArc '' Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.image (by unfold logArc; fun_prop)
    obtain ⟨B, hB⟩ := germBound_compact hk (fun v _ => hQ_all v)
    refine ⟨B, ?_⟩
    filter_upwards [hphys_hol r, hB] with i ha_h hb w hw
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ha_h
    · intro u hu
      rw [frontier_ball _ hr.ne', mem_sphere_zero_iff_norm] at hu
      have hu0 : u ≠ 0 := norm_pos_iff.mp (hu.symm ▸ hr)
      have he : exp (tipLambda * logArc (arg u)) = u := by
        dsimp only [logArc]; rw [mul_div_cancel₀ _ tipLambda_ne, ← hu]; exact exp_log hu0
      have hn := hb _ (mem_image_of_mem logArc ⟨(neg_pi_lt_arg u).le, arg_le_pi u⟩)
      rwa [z.Q_eq_physical, he] at hn
    · rw [closure_ball _ hr.ne']; exact mem_closedBall_zero_iff.mpr hw
  have hphys_germ (ζ : ℂ) : GermBound z.t.l z.physical ζ := by
    let r : ℝ := ‖ζ‖ + 2
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨B, hB⟩ := hphys_bd r hr
    refine ⟨1, one_pos, B, ?_⟩
    filter_upwards [hphys_hol r, hB] with i hhol hb
    refine ⟨fun w hw => ?_, fun w hw => hb w ?_⟩
    · have hball : w ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hw
        calc ‖w‖ = ‖(w - ζ) + ζ‖ := by ring_nf
          _ ≤ ‖w - ζ‖ + ‖ζ‖ := norm_add_le _ _
          _ < r := by dsimp [r]; linarith
      exact (hhol.differentiableOn w hball).differentiableAt (isOpen_ball.mem_nhds hball) |>.differentiableWithinAt
    · rw [mem_ball, dist_eq_norm] at hw
      calc ‖w‖ = ‖(w - ζ) + ζ‖ := by ring_nf
        _ ≤ ‖w - ζ‖ + ‖ζ‖ := norm_add_le _ _
        _ ≤ r := by dsimp [r]; linarith
  -- Step 3: Let `f := germLim z.t.l z.physical` (entire!); verify `tipLayer_profile_zero`!
  let f : ℂ → ℂ := germLim z.t.l z.physical
  have hf_diff : Differentiable ℂ f := fun ζ => (hphys_germ ζ).analyticAt.differentiableAt
  have hf_eq (v : ℂ) : f (exp (tipLambda * v)) = z.profile v := by
    have h1 := (hphys_germ (exp (tipLambda * v))).tendsto_const
    have h2 := (hQ_all v).tendsto_const
    exact tendsto_nhds_unique h1 (h2.congr fun i => z.Q_eq_physical i v)
  -- Compact ultrafilter limit `ω` of `(weldingUnit δ)^(n i)` on `sphere 0 1`
  have hmap : sphere (0 : ℂ) 1 ∈ z.t.l.map (fun i => (weldingUnit z.t.δ) ^ (z.t.n i)) :=
    Ultrafilter.mem_map.mpr (Eventually.of_forall fun i => by
      rw [mem_sphere_zero_iff_norm, norm_pow, weldingUnit_norm, one_pow])
  obtain ⟨ω, hω_mem, hω_lim⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds' _ hmap
  have hω_norm : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.mp hω_mem
  have hω_ne : ω ≠ 0 := norm_pos_iff.mp (by rw [hω_norm]; exact zero_lt_one)
  have hpow_lim (v : ℂ) : Tendsto (fun i => z.t.power i v) z.t.filt
      (𝓝 (ω * exp (((2 * Real.sin z.t.δ : ℝ) : ℂ) * I * exp v))) := by
    have hq := weldingMobius_power_limit z.t.edge.charts.lift.pos z.t.edge.charts.lift.lt
      hn_top ha v
    have hmul := (show Tendsto _ z.t.filt (𝓝 ω) from hω_lim).mul hq
    refine hmul.congr' (Eventually.of_forall fun i => ?_)
    dsimp only [TipZoom.power, TipZoom.W, TipZoom.s, TipZoom.q]
    have hu_ne : (weldingUnit z.t.δ) ^ (z.t.n i) ≠ 0 :=
      pow_ne_zero _ (norm_pos_iff.mp (by rw [weldingUnit_norm]; exact zero_lt_one))
    rw [mul_div_cancel₀ _ hu_ne]
  have hf_zero : ∀ ζ : ℂ, f ζ = 0 := by
    have hsin : 0 < 2 * Real.sin z.t.δ :=
      mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi z.t.edge.charts.lift.pos z.t.edge.charts.lift.lt)
    refine tipLayer_profile_zero (γ := z.γ) (cδ := 2 * Real.sin z.t.δ) (C_env := c)
      hf_diff z.hγ hsin hc_pos ?_ ?_
    · intro v hv
      have h1 : ‖f (exp (tipLambda * v))‖ ≤ c * (1 + Real.exp v.re) ^ z.γ := by
        rw [hf_eq v, add_comm 1 (Real.exp v.re)]
        apply le_of_tendsto (z.lim_P (hQ_all v)).norm
        filter_upwards [prod_at_point (hIn v), hinv_le1] with i hi hinv
        exact (hi hv).1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith) z.γ_pos.le) hc_pos.le)
      have h2 : ‖f (exp (tipLambda * (v - fullTurn)))‖ ≤ c * (1 + Real.exp v.re) ^ z.γ := by
        rw [hf_eq (v - fullTurn), add_comm 1 (Real.exp v.re)]
        apply le_of_tendsto (z.lim_P (hQ_all (v - fullTurn))).norm
        filter_upwards [prod_at_point (hIn v), hinv_le1] with i hi hinv
        exact (hi hv).2.1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith) z.γ_pos.le) hc_pos.le)
      have h3 : ‖(f (exp (tipLambda * v)) - upperFixedPoint⁻¹ * f (exp (tipLambda * (v - fullTurn)))) *
          exp (-((2 * Real.sin z.t.δ : ℝ) : ℂ) * I * exp v)‖ ≤ c * (1 + Real.exp v.re) ^ z.γ := by
        rw [hf_eq v, hf_eq (v - fullTurn), add_comm 1 (Real.exp v.re)]
        have hC_lim : Tendsto (fun i => z.C i v) z.t.filt
            (𝓝 ((z.profile v - upperFixedPoint⁻¹ * z.profile (v - fullTurn)) /
              (ω * exp (((2 * Real.sin z.t.δ : ℝ) : ℂ) * I * exp v)))) :=
          ((z.lim_P (hQ_all v)).sub ((z.t.lim_A v).mul (z.lim_P (hQ_all (v - fullTurn))))).div
            (hpow_lim v) (mul_ne_zero hω_ne (exp_ne_zero _))
        have hnorm_eq : ‖(z.profile v - upperFixedPoint⁻¹ * z.profile (v - fullTurn)) /
              (ω * exp (((2 * Real.sin z.t.δ : ℝ) : ℂ) * I * exp v))‖ =
            ‖(z.profile v - upperFixedPoint⁻¹ * z.profile (v - fullTurn)) *
              exp (-((2 * Real.sin z.t.δ : ℝ) : ℂ) * I * exp v)‖ := by
          rw [norm_div, norm_mul, hω_norm, one_mul, div_eq_mul_inv, ← norm_inv, ← exp_neg, ← norm_mul,
            show -(((2 * Real.sin z.t.δ : ℝ) : ℂ) * I * exp v) =
              -((2 * Real.sin z.t.δ : ℝ) : ℂ) * I * exp v by ring]
        rw [← hnorm_eq]
        apply le_of_tendsto hC_lim.norm
        filter_upwards [prod_at_point (hIn v), hinv_le1] with i hi hinv
        exact (hi hv).2.2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith) z.γ_pos.le) hc_pos.le)
      exact ⟨h1, h2, h3⟩
    · intro v hv
      rw [hf_eq v, add_comm 1 (Real.exp v.re)]
      have hH_lim : Tendsto (fun i => z.H i v) z.t.filt
          (𝓝 (z.profile v / (ω * exp (((2 * Real.sin z.t.δ : ℝ) : ℂ) * I * exp v)))) :=
        (z.lim_P (hQ_all v)).div (hpow_lim v) (mul_ne_zero hω_ne (exp_ne_zero _))
      have hnorm_eq : ‖z.profile v / (ω * exp (((2 * Real.sin z.t.δ : ℝ) : ℂ) * I * exp v))‖ =
          ‖z.profile v * exp (-((2 * Real.sin z.t.δ : ℝ) : ℂ) * I * exp v)‖ := by
        rw [norm_div, norm_mul, hω_norm, one_mul, div_eq_mul_inv, ← norm_inv, ← exp_neg, ← norm_mul,
          show -(((2 * Real.sin z.t.δ : ℝ) : ℂ) * I * exp v) =
            -((2 * Real.sin z.t.δ : ℝ) : ℂ) * I * exp v by ring]
      rw [← hnorm_eq]
      apply le_of_tendsto hH_lim.norm
      filter_upwards [prod_at_point (hOut v), hinv_le1] with i ho hinv
      exact (ho hv).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) z.γ_pos.le) hc_pos.le)
  exact fun ζ => ⟨hphys_germ ζ, hf_zero ζ⟩

end TipZoomShifted

private theorem real_axis_scale_shifted {s : ℂ} (hs : s.im = 0) (hn : s ≠ 0) :
    exp ((Real.log ‖s‖ : ℂ) + 0) = s ∨ exp ((Real.log ‖s‖ : ℂ) + (Real.pi : ℂ) * I) = s := by
  have hs' : (s.re : ℂ) = s := Complex.ext (ofReal_re _) (by rw [ofReal_im, hs])
  rw [add_zero, exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log (norm_pos_iff.mpr hn)]
  have hn' : ‖s‖ = |s.re| := calc
    ‖s‖ = ‖(s.re : ℂ)‖ := by rw [hs']
    _ = |s.re| := by rw [norm_real, Real.norm_eq_abs]
  rcases le_total 0 s.re with h | h
  · exact Or.inl (by rw [hn', abs_of_nonneg h, hs'])
  · exact Or.inr (by rw [hn', abs_of_nonpos h, ofReal_neg, hs']; ring)

private theorem juliaEval_conj_shifted (n : ℕ) (z : ℂ) : juliaEval n (conj z) = conj (juliaEval n z) := by
  rw [juliaEval, juliaEval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1), map_sum]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨q, hq⟩ := juliaPoly_rational n k
  simp only [hq, map_mul, map_pow, map_ratCast]

/-- Upper-tip vanishing for the shifted-weight peak ratio: covers BOTH the tip-layer
regime (`n_i * ‖s_i‖ ≤ M`, including `w_i = u`) and the coarse regime (`n_i * ‖s_i‖ → ∞`). -/
private theorem TipForm.upper_tip_vanishes_shifted {δ : ℝ} {Z X Y : ℂ → ℂ} (d : TipForm Z)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hγ : (p : ℝ) / (q : ℝ) ∈ Ioo (0 : ℝ) (tipLambda.re - 1 / 2))
    {l : Ultrafilter ℕ} {n : ℕ → ℕ} {B0 : ℕ → ℝ} (hB0 : ∀ i, 0 < B0 i)
    (hn_top : Tendsto n (l : Filter ℕ) atTop)
    (edge : EdgeNormalization l δ Z X Y n (fun i => 18 * B0 i))
    (hwm : ∀ i w, ‖w‖ ≤ 1 →
      ‖juliaEval (n i) (X w) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) w‖ ^ p ≤ 1 ∧
      ‖juliaEval (n i) (exp (X w)) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) w‖ ^ p ≤ 1)
    {w : ℕ → ℂ} (hnorm : ∀ᶠ i in (l : Filter ℕ), ‖w i‖ = 1)
    (hw : Tendsto w (l : Filter ℕ) (𝓝 (weldingUnit δ))) :
    Tendsto (fun i => ‖juliaEval (n i) (X (w i)) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) (w i)‖ ^ p)
      (l : Filter ℕ) (𝓝 0) ∧
    Tendsto (fun i => ‖juliaEval (n i) (exp (X (w i))) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) (w i)‖ ^ p)
      (l : Filter ℕ) (𝓝 0) := by
  have hδ0 := edge.charts.lift.pos
  have hδπ := edge.charts.lift.lt
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ
  have hu : 0 < (weldingUnit δ).im := by rw [weldingUnit_im]; exact hsin
  let s (i : ℕ) : ℂ := weldingMobius δ (w i)
  have hs0 : Tendsto s (l : Filter ℕ) (𝓝 0) := by
    have ht := (weldingMobius_analyticAt hδ0 hδπ hu.le).continuousAt.tendsto.comp hw
    rwa [(weldingMobius_eq_zero_iff hδ0 hδπ hu.le).mpr rfl] at ht
  -- Lower bound on `‖shiftedEdgeIn δ (n i) (w i)‖` near `weldingUnit δ`:
  -- `‖w_i - r_in * conj u‖ → ‖u - conj u‖ = 2 * sin δ`, so eventually `≥ sin δ`
  have hconj_lim : Tendsto (fun i => ‖w i - (shiftedRadiusIn (n i) : ℂ) * conj (weldingUnit δ)‖)
      (l : Filter ℕ) (𝓝 (2 * Real.sin δ)) := by
    have hr_lim : Tendsto (fun i => (shiftedRadiusIn (n i) : ℂ)) (l : Filter ℕ) (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
        simpa only [add_zero] using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      exact (h1.comp hn_top).ofReal
    have hsub := (hw.sub (hr_lim.mul_const (conj (weldingUnit δ)))).norm
    have heq : ‖weldingUnit δ - 1 * conj (weldingUnit δ)‖ = 2 * Real.sin δ := by
      rw [one_mul, show weldingUnit δ - conj (weldingUnit δ) = ((2 * Real.sin δ : ℝ) : ℂ) * I by
        apply Complex.ext
        · simp [conj_re]
        · rw [sub_im, conj_im, mul_I_im, ofReal_re, weldingUnit_im]; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_I, mul_one]
    rwa [heq] at hsub
  have hE_lower : ∀ᶠ i in (l : Filter ℕ),
      (Real.sin δ / 4) * (‖w i - weldingUnit δ‖ + 1 / ((n i : ℝ) + 1)) ≤
        ‖shiftedEdgeIn δ (n i) (w i)‖ := by
    filter_upwards [hnorm, hconj_lim.eventually (lt_mem_nhds (by linarith : Real.sin δ < 2 * Real.sin δ))] with i hi hc
    rw [shiftedEdgeIn, norm_mul]
    have h1 := shiftedEdgeIn_unit_lower δ (n i) hi
    calc
      (Real.sin δ / 4) * (‖w i - weldingUnit δ‖ + 1 / ((n i : ℝ) + 1))
          = ((‖w i - weldingUnit δ‖ + 1 / ((n i : ℝ) + 1)) / 4) * Real.sin δ := by ring
      _ ≤ ‖w i - (shiftedRadiusIn (n i) : ℂ) * weldingUnit δ‖ *
            ‖w i - (shiftedRadiusIn (n i) : ℂ) * conj (weldingUnit δ)‖ :=
        mul_le_mul h1 hc.le hsin.le (norm_nonneg _)
  -- Split on whether `n_i * ‖s_i‖` is bounded (`TipLayer`) or tends to `+∞` (`Coarse`)
  by_cases hbd : ∃ M : ℝ, ∀ᶠ i in (l : Filter ℕ), (n i : ℝ) * ‖s i‖ ≤ M
  · -- **CASE 1: Tip-layer regime `(n i : ℝ) * ‖s i‖ ≤ M` (includes `w i = u`!)**
    obtain ⟨M, hM⟩ := hbd
    let M₁ : ℝ := max M 1
    have hM₁ : 1 ≤ M₁ := le_max_right _ _
    let a (i : ℕ) : ℝ := -Real.log (n i : ℝ)
    have ha_bot : Tendsto a (l : Filter ℕ) atBot :=
      tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn_top))
    let t : TipZoom := ⟨l, δ, Z, X, Y, n, fun i => 18 * B0 i, a, edge, d, ha_bot⟩
    let zs : TipZoomShifted := ⟨t, p, q, hp, hq, hγ, B0, hB0, hwm⟩
    have hphys_van := zs.tipLayer_physical_vanish hn_top (Eventually.of_forall fun _ => rfl)
    -- Map `X (w i)` and `exp (X (w i))` to `d.ψ (exp (λ a_i) * d.g 0 * ζ_i)` with `ζ_i` in a compact disk!
    have hgn_ne : d.g 0 ≠ 0 := d.unit
    let ζ (i : ℕ) : ℂ :=
      if s i = 0 then 0
      else exp (tipLambda * (log (s i) - (a i : ℂ))) * (d.g (s i) / d.g 0)
    let R_ζ : ℝ := (Real.exp (tipLambda.re * Real.log M₁ + |tipLambda.im| * Real.pi)) * 2 + 1
    have hζ_bd : ∀ᶠ i in (l : Filter ℕ), ‖ζ i‖ ≤ R_ζ := by
      have hg_ev : ∀ᶠ i in (l : Filter ℕ), ‖d.g (s i) / d.g 0‖ ≤ 2 := by
        have h1 : Tendsto (fun i => ‖d.g (s i) / d.g 0‖) (l : Filter ℕ) (𝓝 1) := by
          have := ((d.unitHol.continuousAt.tendsto.comp hs0).div_const (d.g 0)).norm
          rwa [div_self hgn_ne, norm_one] at this
        exact (h1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h => h.le
      filter_upwards [hM, hg_ev, hn_top.eventually (eventually_ge_atTop 1)] with i hMi hgi hni
      dsimp only [ζ]
      split_ifs with h0
      · rw [norm_zero]; dsimp [R_ζ]; positivity
      · rw [norm_mul, norm_exp]
        have hnp : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (by omega)
        have hs_pos : 0 < ‖s i‖ := norm_pos_iff.mpr h0
        have hre_log : (log (s i) - (a i : ℂ)).re ≤ Real.log M₁ := by
          rw [sub_re, log_re, ofReal_re]
          dsimp only [a]
          rw [sub_neg_eq_add, ← Real.log_mul hs_pos.ne' hnp.ne', mul_comm]
          exact Real.log_le_log (mul_pos hnp hs_pos) (hMi.trans (le_max_left _ _))
        have him_log : |(log (s i) - (a i : ℂ)).im| ≤ Real.pi := by
          rw [sub_im, log_im, ofReal_im, sub_zero]
          exact abs_le.mpr ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩
        have hre_prod : (tipLambda * (log (s i) - (a i : ℂ))).re ≤
            tipLambda.re * Real.log M₁ + |tipLambda.im| * Real.pi := by
          rw [mul_re]
          have h1 := mul_le_mul_of_nonneg_left hre_log tipLambda_re_pos.le
          have h2 : -(tipLambda.im * (log (s i) - (a i : ℂ)).im) ≤ |tipLambda.im| * Real.pi :=
            ((neg_le_abs _).trans_eq (abs_mul _ _)).trans
              (mul_le_mul_of_nonneg_left him_log (abs_nonneg _))
          linarith
        calc
          Real.exp (tipLambda * (log (s i) - (a i : ℂ))).re * ‖d.g (s i) / d.g 0‖
              ≤ Real.exp (tipLambda.re * Real.log M₁ + |tipLambda.im| * Real.pi) * 2 :=
            mul_le_mul (Real.exp_le_exp.mpr hre_prod) hgi (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ R_ζ := by dsimp [R_ζ]; linarith
    have hX_eq : ∀ᶠ i in (l : Filter ℕ),
        X (w i) = d.ψ (exp (tipLambda * (a i : ℂ)) * d.g 0 * ζ i) ∧
        exp (X (w i)) = d.ψ (exp (tipLambda * (a i : ℂ)) * d.g 0 * (upperFixedPoint * ζ i)) := by
      have ha_ev : ∀ᶠ i in (l : Filter ℕ), a i + Real.log M₁ < min 0 d.A :=
        (ha_bot.atBot_add tendsto_const_nhds).eventually (eventually_lt_atBot (min 0 d.A))
      have harg0 : Tendsto (fun i => exp (tipLambda * (a i : ℂ)) * d.g 0 * ζ i) (l : Filter ℕ) (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        have h1 : Tendsto (fun i => Real.exp (tipLambda.re * a i) * ‖d.g 0‖ * R_ζ) (l : Filter ℕ) (𝓝 0) := by
          have := (Real.tendsto_exp_atBot.comp (ha_bot.const_mul_atBot tipLambda_re_pos)).mul_const ‖d.g 0‖ |>.mul_const R_ζ
          simpa using this
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
        filter_upwards [hζ_bd] with i hi
        rw [norm_mul, norm_mul, norm_exp, show (tipLambda * (a i : ℂ)).re = tipLambda.re * a i by simp]
        exact mul_le_mul_of_nonneg_left hi (by positivity)
      filter_upwards [hnorm, (continuous_im.continuousAt.tendsto.comp hw).eventually (lt_mem_nhds hu),
        hs0.eventually (tipWindow_nhds hδ0 hδπ), hM, ha_ev, hn_top.eventually (eventually_ge_atTop 1),
        harg0.eventually d.koenigs] with i hni hwim htw hMi haA hndeg hkoen
      change 0 < (w i).im at hwim
      have hX1 : X (w i) = d.ψ (exp (tipLambda * (a i : ℂ)) * d.g 0 * ζ i) := by
        by_cases hs_z : s i = 0
        · have hwu : w i = weldingUnit δ := (weldingMobius_eq_zero_iff hδ0 hδπ hwim.le).mp hs_z
          rw [hwu, edge.charts.xu _ hu.le (weldingUnit_norm _).le, liftUpper, if_pos rfl]
          simp only [ζ, if_pos hs_z, mul_zero, d.base]
        · have hwi_eq : weldingMobius δ (s i) = w i := by
            apply weldingMobius_invol _ (weldingMobius_ne_conj hδ0 hδπ hwim.le)
            intro h; rw [h, conj_im] at hwim; linarith [hu]
          have hsim : (s i).im = 0 := by simp [s, weldingMobius_im, hni]
          let q_i : ℂ := log (s i)
          have hqi_exp : exp q_i = s i := exp_log hs_z
          have hqi_re : q_i.re = Real.log ‖s i‖ := log_re (s i)
          have hqi_im : q_i.im ∈ Icc 0 Real.pi := by
            rw [show q_i.im = arg (s i) from log_im (s i)]
            have hs_re_ne : (s i).re ≠ 0 := fun h => hs_z (Complex.ext h hsim)
            rcases lt_or_gt_of_ne hs_re_ne with hneg | hpos
            · rw [arg_eq_pi_iff.mpr ⟨hneg, hsim⟩]; exact ⟨Real.pi_pos.le, le_rfl⟩
            · rw [arg_eq_zero_iff.mpr ⟨hpos.le, hsim⟩]; exact ⟨le_rfl, Real.pi_pos.le⟩
          have hnp : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (by omega)
          have hs_pos : 0 < ‖s i‖ := norm_pos_iff.mpr hs_z
          have hqi_re_lt : q_i.re < min 0 d.A := by
            have h1 : Real.log ‖s i‖ ≤ a i + Real.log M₁ := by
              dsimp only [a]
              have hle : ‖s i‖ ≤ M₁ / (n i : ℝ) := (le_div_iff₀' hnp).mpr (hMi.trans (le_max_left _ _))
              calc
                Real.log ‖s i‖ ≤ Real.log (M₁ / (n i : ℝ)) := Real.log_le_log hs_pos hle
                _ = Real.log M₁ - Real.log (n i : ℝ) := Real.log_div (by linarith) hnp.ne'
                _ = -Real.log (n i : ℝ) + Real.log M₁ := by ring
            linarith
          have hXw : X (w i) = d.raw q_i := by
            rw [← hqi_exp] at htw
            rw [← hwi_eq, ← hqi_exp]
            exact (htw.x_chart edge.charts hqi_im).trans
              (d.chart q_i ⟨hqi_re_lt.le.trans (min_le_left _ _), ⟨by linarith [hqi_im.1, Real.pi_pos], hqi_im.2⟩⟩
                (hqi_re_lt.trans_le (min_le_right _ _)))
          rw [hXw, TipForm.raw, hqi_exp]
          congr 1
          dsimp only [ζ, q_i]; rw [if_neg hs_z]
          have hmul_exp : exp (tipLambda * (a i : ℂ)) * exp (tipLambda * (log (s i) - (a i : ℂ))) =
              exp (tipLambda * log (s i)) := by
            rw [← exp_add, ← mul_add, add_sub_cancel]
          calc
            exp (tipLambda * log (s i)) * d.g (s i)
                = (exp (tipLambda * (a i : ℂ)) * exp (tipLambda * (log (s i) - (a i : ℂ)))) *
                    (d.g 0 * (d.g (s i) / d.g 0)) := by rw [hmul_exp, mul_div_cancel₀ _ hgn_ne]
            _ = exp (tipLambda * (a i : ℂ)) * d.g 0 * (exp (tipLambda * (log (s i) - (a i : ℂ))) * (d.g (s i) / d.g 0)) := by ring
      refine ⟨hX1, ?_⟩
      rw [hX1, hkoen]
      congr 1; ring
    -- Extract compact ultrafilter limit `ζ_*` of `ζ i` → `physical i (ζ i) → 0` and `physical i (L * ζ i) → 0`!
    have hmapζ : closedBall (0 : ℂ) R_ζ ∈ l.map ζ :=
      Ultrafilter.mem_map.mpr (hζ_bd.mono fun _ hi => mem_closedBall_zero_iff.mpr hi)
    obtain ⟨ζ_star, _, hζ_lim⟩ := (isCompact_closedBall (0 : ℂ) R_ζ).ultrafilter_le_nhds' _ hmapζ
    have hζ_t : Tendsto ζ (l : Filter ℕ) (𝓝 ζ_star) := hζ_lim
    have hlim1 : Tendsto (fun i => zs.physical i (ζ i)) (l : Filter ℕ) (𝓝 0) := by
      have h := (hphys_van ζ_star).1.tendsto hζ_t
      rwa [(hphys_van ζ_star).2] at h
    have hlim2 : Tendsto (fun i => zs.physical i (upperFixedPoint * ζ i)) (l : Filter ℕ) (𝓝 0) := by
      have h := (hphys_van (upperFixedPoint * ζ_star)).1.tendsto (hζ_t.const_mul upperFixedPoint)
      rwa [(hphys_van (upperFixedPoint * ζ_star)).2] at h
    have hfinish {u : ℕ → ℂ} (hu_lim : Tendsto (fun i => zs.pFn i (u i)) (l : Filter ℕ) (𝓝 0)) :
        Tendsto (fun i => ‖juliaEval (n i) (u i) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) (w i)‖ ^ p)
          (l : Filter ℕ) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have htop : Tendsto (fun i => ((8 / Real.sin δ) ^ p) * ‖zs.pFn i (u i)‖ ^ q) (l : Filter ℕ) (𝓝 0) := by
        simpa only [norm_zero, zero_pow hq.ne', mul_zero] using (hu_lim.norm.pow q).const_mul ((8 / Real.sin δ) ^ p)
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htop
      filter_upwards [hE_lower, hn_top.eventually (eventually_ge_atTop 1)] with i hEl hni
      rw [Real.norm_of_nonneg (by positivity)]
      have hnp : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (by omega)
      have hE_ge : (Real.sin δ / 8) / (n i : ℝ) ≤ ‖shiftedEdgeIn δ (n i) (w i)‖ := by
        have h1 : 1 / ((n i : ℝ) + 1) ≤ ‖w i - weldingUnit δ‖ + 1 / ((n i : ℝ) + 1) :=
          le_add_of_nonneg_left (norm_nonneg _)
        have h2 : (n i : ℝ) + 1 ≤ 2 * (n i : ℝ) := by
          have : (1 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hni
          linarith
        have h3 : (1 / 2) / (n i : ℝ) ≤ 1 / ((n i : ℝ) + 1) := by
          rw [div_div, one_div_le_one_div (by positivity) (by positivity)]; linarith
        calc
          (Real.sin δ / 8) / (n i : ℝ) = (Real.sin δ / 4) * ((1 / 2) / (n i : ℝ)) := by ring
          _ ≤ (Real.sin δ / 4) * (1 / ((n i : ℝ) + 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ ≤ (Real.sin δ / 4) * (‖w i - weldingUnit δ‖ + 1 / ((n i : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ ‖shiftedEdgeIn δ (n i) (w i)‖ := hEl
      have hsc_q : ‖zs.scale i‖ ^ q = (n i : ℝ) ^ p := by
        rw [TipZoomShifted.scale, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          ← Real.exp_nat_mul]
        dsimp only [a, TipZoomShifted.γ]
        have harg : (q : ℝ) * (-((p : ℝ) / (q : ℝ)) * -Real.log (n i : ℝ)) = Real.log (n i : ℝ) * (p : ℝ) := by
          field_simp [zs.q_pos.ne']
        rw [harg, Real.exp_mul, Real.exp_log hnp, Real.rpow_natCast]
      have hpf : ‖zs.pFn i (u i)‖ ^ q = (n i : ℝ) ^ p * ‖juliaEval (n i) (u i) / (B0 i : ℂ)‖ ^ q := by
        rw [TipZoomShifted.pFn, norm_mul, mul_pow, hsc_q]
      have hE_pow := pow_le_pow_left₀ (by positivity) hE_ge p
      calc
        ‖juliaEval (n i) (u i) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) (w i)‖ ^ p
            ≤ ‖juliaEval (n i) (u i) / (B0 i : ℂ)‖ ^ q / ((Real.sin δ / 8) / (n i : ℝ)) ^ p :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hE_pow
        _ = (8 / Real.sin δ) ^ p * ((n i : ℝ) ^ p * ‖juliaEval (n i) (u i) / (B0 i : ℂ)‖ ^ q) := by
          rw [div_pow, div_pow, div_pow]; field_simp [hsin.ne', hnp.ne']
        _ = (8 / Real.sin δ) ^ p * ‖zs.pFn i (u i)‖ ^ q := by rw [hpf]
    exact ⟨hfinish (hlim1.congr' (hX_eq.mono fun i hi => by dsimp only [TipZoomShifted.physical]; rw [hi.1])),
      hfinish (hlim2.congr' (hX_eq.mono fun i hi => by dsimp only [TipZoomShifted.physical]; rw [hi.2]))⟩
  · -- **CASE 2: Coarse regime `(n i : ℝ) * ‖s i‖ → +∞` (eventually `s i ≠ 0` and `w i ≠ u`!)**
    have hns_top : Tendsto (fun i => (n i : ℝ) * ‖s i‖) (l : Filter ℕ) atTop := by
      apply Filter.tendsto_atTop.mpr
      intro M
      exact (Ultrafilter.eventually_or.mp (Eventually.of_forall fun i =>
        le_total ((n i : ℝ) * ‖s i‖) M)).resolve_left fun he => hbd ⟨M, he⟩
    have hs_ne : ∀ᶠ i in (l : Filter ℕ), s i ≠ 0 := by
      filter_upwards [hns_top.eventually (eventually_gt_atTop (0 : ℝ))] with i hi h0
      rw [h0, norm_zero, mul_zero] at hi; exact lt_irrefl 0 hi
    let a (i : ℕ) : ℝ := Real.log ‖s i‖
    have ha_bot : Tendsto a (l : Filter ℕ) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hs0, hs_ne⟩))
    let t : TipZoom := ⟨l, δ, Z, X, Y, n, fun i => 18 * B0 i, a, edge, d, ha_bot⟩
    let zs : TipZoomShifted := ⟨t, p, q, hp, hq, hγ, B0, hB0, hwm⟩
    have hsz_top : Tendsto t.size t.filt atTop := by
      refine hns_top.congr' (hs_ne.mono fun i hi => ?_)
      dsimp only [TipZoom.size, a]; rw [Real.exp_log (norm_pos_iff.mpr hi)]
    have hr : ∀ᶠ i in (l : Filter ℕ), ‖s i‖ = Real.exp (a i) :=
      hs_ne.mono fun _ hi => (Real.exp_log (norm_pos_iff.mpr hi)).symm
    have hcircle {v : ℂ} (hv : v.im ∈ Icc 0 Real.pi) (heq : ∀ᶠ i in t.filt, t.s i v = s i) :
        Tendsto (fun i => ‖juliaEval (n i) (X (w i)) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) (w i)‖ ^ p)
          t.filt (𝓝 0) ∧
        Tendsto (fun i => ‖juliaEval (n i) (exp (X (w i))) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) (w i)‖ ^ p)
          t.filt (𝓝 0) := by
      have hw' : ∀ᶠ i in t.filt, t.W i v = w i := by
        filter_upwards [heq, (continuous_im.continuousAt.tendsto.comp hw).eventually (lt_mem_nhds hu)]
          with i hi hw0
        change 0 < (w i).im at hw0
        rw [TipZoom.W, hi]
        apply weldingMobius_invol _ (weldingMobius_ne_conj hδ0 hδπ hw0.le)
        intro h; rw [h, conj_im] at hw0; linarith
      have hx : ∀ᶠ i in t.filt, X (w i) = t.U i v ∧ exp (X (w i)) = t.U i (v - fullTurn) := by
        filter_upwards [hw', prod_at_point (t.near_chart v)] with i hi hc
        obtain ⟨hw0, hz, hs'⟩ := hc
        have ha'' : X (w i) = t.U i v := by
          rw [← hi]
          exact (hw0.x_chart edge.charts (by rw [t.q_im]; exact hv)).trans
            (hz ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩)
        exact ⟨ha'', by rw [ha'']; exact hs'.symm⟩
      have hwu_lower : ∀ᶠ i in t.filt, Real.sin δ * Real.exp (a i) ≤ ‖w i - weldingUnit δ‖ := by
        have hwc_lim : Tendsto (fun i => ‖w i - conj (weldingUnit δ)‖) t.filt (𝓝 (2 * Real.sin δ)) := by
          have h1 := (hw.sub_const (conj (weldingUnit δ))).norm
          have heq' : ‖weldingUnit δ - conj (weldingUnit δ)‖ = 2 * Real.sin δ := by
            rw [show weldingUnit δ - conj (weldingUnit δ) = ((2 * Real.sin δ : ℝ) : ℂ) * I by
              apply Complex.ext
              · simp [conj_re]
              · rw [sub_im, conj_im, mul_I_im, ofReal_re, weldingUnit_im]; ring,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_I, mul_one]
          rwa [heq'] at h1
        filter_upwards [hr, hwc_lim.eventually (lt_mem_nhds (by linarith : Real.sin δ < 2 * Real.sin δ))] with i hri hwc
        have hmn := weldingMobius_norm δ (w i)
        have hwc_pos : 0 < ‖w i - conj (weldingUnit δ)‖ := hsin.trans hwc
        have heq_wu : ‖w i - weldingUnit δ‖ = ‖s i‖ * ‖w i - conj (weldingUnit δ)‖ := by
          dsimp only [s]; rw [hmn, div_mul_cancel₀ _ hwc_pos.ne']
        rw [heq_wu, hri, mul_comm]
        exact mul_le_mul_of_nonneg_left hwc.le (Real.exp_pos _).le
      have hfinish {u : ℕ → ℂ} (hu_lim : Tendsto (fun i => zs.pFn i (u i)) t.filt (𝓝 0)) :
          Tendsto (fun i => ‖juliaEval (n i) (u i) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) (w i)‖ ^ p)
            t.filt (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        have htop : Tendsto (fun i => ((4 / Real.sin δ ^ 2) ^ p) * ‖zs.pFn i (u i)‖ ^ q) t.filt (𝓝 0) := by
          simpa only [norm_zero, zero_pow hq.ne', mul_zero] using
            (hu_lim.norm.pow q).const_mul ((4 / Real.sin δ ^ 2) ^ p)
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htop
        filter_upwards [hE_lower, hwu_lower] with i hEl hwu
        rw [Real.norm_of_nonneg (by positivity)]
        have hE_ge : (Real.sin δ ^ 2 / 4) * Real.exp (a i) ≤ ‖shiftedEdgeIn δ (n i) (w i)‖ := by
          calc
            (Real.sin δ ^ 2 / 4) * Real.exp (a i) = (Real.sin δ / 4) * (Real.sin δ * Real.exp (a i)) := by ring
            _ ≤ (Real.sin δ / 4) * (‖w i - weldingUnit δ‖ + 1 / ((n i : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (hwu.trans (le_add_of_nonneg_right (by positivity))) (by positivity)
            _ ≤ ‖shiftedEdgeIn δ (n i) (w i)‖ := hEl
        have hsc_q : ‖zs.scale i‖ ^ q = Real.exp (-(p : ℝ) * a i) := by
          rw [TipZoomShifted.scale, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            ← Real.exp_nat_mul]
          congr 1; dsimp only [TipZoomShifted.γ]; field_simp [zs.q_pos.ne']; ring
        have hpf : ‖zs.pFn i (u i)‖ ^ q = Real.exp (-(p : ℝ) * a i) * ‖juliaEval (n i) (u i) / (B0 i : ℂ)‖ ^ q := by
          rw [TipZoomShifted.pFn, norm_mul, mul_pow, hsc_q]
        have hE_pow := pow_le_pow_left₀ (by positivity) hE_ge p
        rw [mul_pow, ← Real.exp_nat_mul] at hE_pow
        calc
          ‖juliaEval (n i) (u i) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) (w i)‖ ^ p
              ≤ ‖juliaEval (n i) (u i) / (B0 i : ℂ)‖ ^ q / ((Real.sin δ ^ 2 / 4) ^ p * Real.exp ((p : ℝ) * a i)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hE_pow
          _ = (4 / Real.sin δ ^ 2) ^ p * (Real.exp (-(p : ℝ) * a i) * ‖juliaEval (n i) (u i) / (B0 i : ℂ)‖ ^ q) := by
            rw [neg_mul, Real.exp_neg, div_pow, div_pow]
            field_simp [hsin.ne', (Real.exp_pos ((p : ℝ) * a i)).ne']
          _ = (4 / Real.sin δ ^ 2) ^ p * ‖zs.pFn i (u i)‖ ^ q := by rw [hpf]
      exact ⟨hfinish ((zs.coarse_vanish hsz_top hv).1.congr' (hx.mono fun i hi => congrArg (zs.pFn i) hi.1.symm)),
        hfinish ((zs.coarse_vanish hsz_top hv).2.congr' (hx.mono fun i hi => congrArg (zs.pFn i) hi.2.symm))⟩
    have hh : ∀ᶠ i in (l : Filter ℕ), t.s i 0 = s i ∨ t.s i ((Real.pi : ℂ) * I) = s i := by
      filter_upwards [hnorm, hs_ne] with i hi hi'
      apply real_axis_scale_shifted _ hi'
      simp [s, weldingMobius_im, hi]
    rcases Ultrafilter.eventually_or.mp hh with h | h
    · exact hcircle (v := 0) ⟨le_rfl, Real.pi_pos.le⟩ h
    · exact hcircle (v := (Real.pi : ℂ) * I) (by simp [Real.pi_pos.le]) h

private theorem exists_shifted_peak_rat (δ : ℝ) {X : ℂ → ℂ}
    (hX : DiffContOnCl ℂ X (ball 0 1)) (p q n : ℕ) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
      let M := max (‖juliaEval n (X v)‖ ^ q / ‖shiftedEdgeIn δ n v‖ ^ p)
        (‖juliaEval n (exp (X v))‖ ^ q / ‖shiftedEdgeIn δ n v‖ ^ p)
      ‖juliaEval n (X w)‖ ^ q / ‖shiftedEdgeIn δ n w‖ ^ p ≤ M ∧
      ‖juliaEval n (exp (X w))‖ ^ q / ‖shiftedEdgeIn δ n w‖ ^ p ≤ M := by
  let A (w : ℂ) := juliaEval n (X w) ^ q / shiftedEdgeIn δ n w ^ p
  let E (w : ℂ) := juliaEval n (exp (X w)) ^ q / shiftedEdgeIn δ n w ^ p
  have hE_cl : DiffContOnCl ℂ (exp ∘ X) (ball 0 1) := differentiable_exp.comp_diffContOnCl hX
  have hP : Differentiable ℂ (juliaEval n) := (juliaPoly n).differentiable
  have hEd : Differentiable ℂ (shiftedEdgeIn δ n) := shiftedEdgeIn_differentiable δ n
  have ha := hP.comp_diffContOnCl hX
  have he := hP.comp_diffContOnCl hE_cl
  have hA' : DiffContOnCl ℂ A (ball 0 1) :=
    DiffContOnCl.mk_ball
      ((ha.differentiableOn.pow q).div (hEd.differentiableOn.pow p) fun z hz =>
        pow_ne_zero p (shiftedEdgeIn_ne_zero δ n (mem_ball_zero_iff.mp hz).le))
      ((ha.continuousOn_ball.pow q).div (hEd.continuous.continuousOn.pow p) fun z hz =>
        pow_ne_zero p (shiftedEdgeIn_ne_zero δ n (mem_closedBall_zero_iff.mp hz)))
  have hE' : DiffContOnCl ℂ E (ball 0 1) :=
    DiffContOnCl.mk_ball
      ((he.differentiableOn.pow q).div (hEd.differentiableOn.pow p) fun z hz =>
        pow_ne_zero p (shiftedEdgeIn_ne_zero δ n (mem_ball_zero_iff.mp hz).le))
      ((he.continuousOn_ball.pow q).div (hEd.continuous.continuousOn.pow p) fun z hz =>
        pow_ne_zero p (shiftedEdgeIn_ne_zero δ n (mem_closedBall_zero_iff.mp hz)))
  let W (w : ℂ) := max ‖A w‖ ‖E w‖
  have hW : ContinuousOn W (sphere (0 : ℂ) 1) :=
    (continuous_max.comp_continuousOn (hA'.continuousOn_ball.norm.prodMk hE'.continuousOn_ball.norm)).mono
      sphere_subset_closedBall
  obtain ⟨v, hv, hv'⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩ hW
  refine ⟨v, mem_sphere_zero_iff_norm.mp hv, fun w hw => ?_⟩
  have hcl : w ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr hw
  have h1 : ‖A w‖ ≤ W v :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hA' (fun z hz =>
      (le_max_left _ _).trans (hv' (frontier_ball_subset_sphere hz))) hcl
  have h2 : ‖E w‖ ≤ W v :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hE' (fun z hz =>
      (le_max_right _ _).trans (hv' (frontier_ball_subset_sphere hz))) hcl
  simpa only [A, E, W, norm_div, norm_pow] using And.intro h1 h2

private theorem edge_weight_two_of_shifted {δ : ℝ} {n p q : ℕ} (hq : 0 < q) (hpq : p ≤ q)
    {w u : ℂ} {B : ℝ} (hB : 0 < B) (hw : ‖w‖ ≤ 1)
    (h : ‖u / (B : ℂ)‖ ^ q / ‖shiftedEdgeIn δ n w‖ ^ p ≤ 1) :
    ‖edgePoly δ w‖ * ‖u / ((18 * B : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
  have hE_pos : 0 < ‖shiftedEdgeIn δ n w‖ ^ p := pow_pos (shiftedEdgeIn_norm_pos δ n hw) p
  have hE_le : ‖shiftedEdgeIn δ n w‖ ≤ 9 := shiftedEdgeIn_norm_le δ n hw
  have h1 : ‖u / (B : ℂ)‖ ^ q ≤ (9 : ℝ) ^ q := by
    calc
      ‖u / (B : ℂ)‖ ^ q ≤ ‖shiftedEdgeIn δ n w‖ ^ p := (div_le_one hE_pos).mp h
      _ ≤ (9 : ℝ) ^ p := pow_le_pow_left₀ (norm_nonneg _) hE_le p
      _ ≤ (9 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hpq
  have h2 : ‖u / (B : ℂ)‖ ≤ 9 := le_of_pow_le_pow_left₀ hq.ne' (by norm_num) h1
  have hEp : ‖edgePoly δ w‖ ≤ 4 := by
    rw [edgePoly, norm_mul]
    have ha : ‖w - weldingUnit δ‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [weldingUnit_norm]; linarith)
    have hb : ‖w - conj (weldingUnit δ)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_conj, weldingUnit_norm]; linarith)
    nlinarith [norm_nonneg (w - weldingUnit δ), norm_nonneg (w - conj (weldingUnit δ))]
  have hdiv : ‖u / ((18 * B : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hB.le] at h2
    have h18 : ‖u‖ / (18 * B) = (‖u‖ / B) / 18 := by ring
    rw [h18]; linarith
  calc
    ‖edgePoly δ w‖ * ‖u / ((18 * B : ℝ) : ℂ)‖ ^ 2 ≤ 4 * (1 / 2) ^ 2 :=
      mul_le_mul hEp (pow_le_pow_left₀ (norm_nonneg _) hdiv 2) (by positivity) (by norm_num)
    _ = 1 := by norm_num

/-- **Uniform Shifted-Weight Edge Bound (Rational Exponent `p / q ∈ (0, tipLambda.re - 1/2)`):**
for every rational `p / q ∈ (0, tipLambda.re - 1/2)`, `‖juliaEval n (X w)‖^q / ‖shiftedEdgeIn δ n w‖^p`
and `‖juliaEval n (exp (X w))‖^q / ‖shiftedEdgeIn δ n w‖^p` are uniformly bounded in `n` and `‖w‖ ≤ 1`. -/
theorem LiftedCharts.uniform_shifted_edge_bound_rat {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hγ : (p : ℝ) / (q : ℝ) ∈ Ioo (0 : ℝ) (tipLambda.re - 1 / 2)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n w, ‖w‖ ≤ 1 →
      ‖juliaEval n (X w) / (B : ℂ)‖ ^ q / ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ p ≤ 1 ∧
      ‖juliaEval n (exp (X w)) / (B : ℂ)‖ ^ q / ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ p ≤ 1 := by
  classical
  let δ := stripLiftAngle upperFixedPoint F
  let Z := stripLift upperFixedPoint F
  obtain ⟨d⟩ := h.tipForm
  have hR := hc.regular h
  have hcontact := hc.strict_match_circle h
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpq : p ≤ q := by
    have hlt : (p : ℝ) / (q : ℝ) < 1 := hγ.2.trans (by linarith [tipDecayExp_bounds.2])
    have : (p : ℝ) < (q : ℝ) := (div_lt_one hq_pos).mp hlt
    exact_mod_cast this.le
  choose v hv hmax using fun n => exists_shifted_peak_rat δ hc.inside p q n
  let A (n : ℕ) (w : ℂ) := ‖juliaEval n (X w)‖ ^ q / ‖shiftedEdgeIn δ n w‖ ^ p
  let E (n : ℕ) (w : ℂ) := ‖juliaEval n (exp (X w))‖ ^ q / ‖shiftedEdgeIn δ n w‖ ^ p
  let M (n : ℕ) := max (A n (v n)) (E n (v n))
  have hM (n : ℕ) : 0 ≤ M n := (by dsimp [A]; positivity : 0 ≤ A n (v n)).trans (le_max_left _ _)
  have hnorm_div_ratio (u : ℂ) (d_w : ℝ) {B : ℝ} (hB : 0 < B) :
      ‖u / (B : ℂ)‖ ^ q / d_w = (‖u‖ ^ q / d_w) / B ^ q := by
    rw [norm_div, Complex.norm_of_nonneg hB.le, div_pow, div_right_comm]
  by_cases hbd : ∃ C : ℝ, ∀ n, M n ≤ C
  · obtain ⟨C, hC⟩ := hbd
    let W := max C 1
    have hW : 0 < W := zero_lt_one.trans_le (le_max_right _ _)
    let B := W ^ (1 / (q : ℝ))
    have hB : 0 < B := Real.rpow_pos_of_pos hW _
    have hBpow : B ^ q = W := by
      dsimp only [B]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hW.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    refine ⟨B, hB, fun n w hw => ?_⟩
    rw [hnorm_div_ratio _ _ hB, hnorm_div_ratio _ _ hB, hBpow, div_le_one hW, div_le_one hW]
    exact ⟨((hmax n w hw).1.trans (hC n)).trans (le_max_left _ _),
      ((hmax n w hw).2.trans (hC n)).trans (le_max_left _ _)⟩
  push_neg at hbd
  let cutoff (i : ℕ) := (∑ k ∈ Finset.range (i + 1), M k) + ((i : ℝ) + 1) ^ q
  choose n hn using fun i => hbd (cutoff i)
  have hn' (i : ℕ) : i ≤ n i := by
    by_contra! hni
    have hs : M (n i) ≤ ∑ k ∈ Finset.range (i + 1), M k :=
      Finset.single_le_sum (fun k _ => hM k) (Finset.mem_range.mpr (by omega))
    exact (hn i).not_ge (hs.trans (le_add_of_nonneg_right (by positivity)))
  let B0 (i : ℕ) := (M (n i)) ^ (1 / (q : ℝ))
  have hMpos (i : ℕ) : 0 < M (n i) :=
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => hM k) (by positivity)).trans (hn i)
  have hB0pos (i : ℕ) : 0 < B0 i := Real.rpow_pos_of_pos (hMpos i) _
  have hB0pow (i : ℕ) : (B0 i) ^ q = M (n i) := by
    dsimp only [B0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hMpos i).le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hB0i (i : ℕ) : (i : ℝ) ≤ B0 i := by
    apply le_of_pow_le_pow_left₀ hq.ne' (hB0pos i).le
    rw [hB0pow]
    have hh : ((i : ℝ) + 1) ^ q ≤ cutoff i := le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => hM k)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) q).trans
      (hh.trans (hn i).le)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hlt : Tendsto (fun i : ℕ => i) (l : Filter ℕ) atTop :=
    (tendsto_id (x := (atTop : Filter ℕ))).mono_left (Ultrafilter.of_le _)
  have hnl : Tendsto n (l : Filter ℕ) atTop := tendsto_atTop_mono hn' hlt
  have hB18l : Tendsto (fun i => 18 * B0 i) (l : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun i => by dsimp only [Function.comp_def]; linarith [hB0i i, hB0pos i])
      (tendsto_natCast_atTop_atTop.comp hlt)
  have hwm (i : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
      ‖juliaEval (n i) (X w) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) w‖ ^ p ≤ 1 ∧
      ‖juliaEval (n i) (exp (X w)) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) w‖ ^ p ≤ 1 := by
    rw [hnorm_div_ratio _ _ (hB0pos i), hnorm_div_ratio _ _ (hB0pos i),
      div_le_one (pow_pos (hB0pos i) q), div_le_one (pow_pos (hB0pos i) q), hB0pow]
    exact hmax (n i) w hw
  have hw2 (i : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (X w) / ((18 * B0 i : ℝ) : ℂ)‖ ^ 2 ≤ 1 ∧
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (exp (X w)) / ((18 * B0 i : ℝ) : ℂ)‖ ^ 2 ≤ 1 :=
    ⟨edge_weight_two_of_shifted hq hpq (hB0pos i) hw (hwm i w hw).1,
      edge_weight_two_of_shifted hq hpq (hB0pos i) hw (hwm i w hw).2⟩
  have hNorm := edge_normalization_of_weight hc hR hcontact hnl hB18l hw2
  let w (i : ℕ) := v (n i)
  have hwl : ∀ᶠ i in (l : Filter ℕ), ‖w i‖ = 1 := Eventually.of_forall fun i => hv (n i)
  have hmap : sphere (0 : ℂ) 1 ∈ l.map w :=
    Ultrafilter.mem_map.mpr (hwl.mono fun _ hi => mem_sphere_zero_iff_norm.mpr hi)
  obtain ⟨b, hb, hconv⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds' (l.map w) hmap
  have hconv' : Tendsto w (l : Filter ℕ) (𝓝 b) := hconv
  let A' (i : ℕ) := ‖juliaEval (n i) (X (w i)) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) (w i)‖ ^ p
  let E' (i : ℕ) := ‖juliaEval (n i) (exp (X (w i))) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) (w i)‖ ^ p
  have hpeak (i : ℕ) : max (A' i) (E' i) = 1 := by
    dsimp only [A', E']
    rw [hnorm_div_ratio _ _ (hB0pos i), hnorm_div_ratio _ _ (hB0pos i),
      max_div_div_right (pow_nonneg (hB0pos i).le q)]
    change M (n i) / (B0 i) ^ q = 1
    rw [← hB0pow, div_self (pow_pos (hB0pos i) q).ne']
  have hvan : Tendsto A' (l : Filter ℕ) (𝓝 0) ∧ Tendsto E' (l : Filter ℕ) (𝓝 0) := by
    by_cases hbu : b = weldingUnit δ
    · exact d.upper_tip_vanishes_shifted hp hq hγ hB0pos hnl hNorm hwm hwl (hbu ▸ hconv')
    by_cases hbv : b = conj (weldingUnit δ)
    · let u (i : ℕ) := conj (w i)
      have hu' : Tendsto u (l : Filter ℕ) (𝓝 (weldingUnit δ)) := by
        have h1 := continuous_conj.continuousAt.tendsto.comp (hbv ▸ hconv')
        rwa [conj_conj] at h1
      have hu1 : ∀ᶠ i in (l : Filter ℕ), ‖u i‖ = 1 := hwl.mono fun _ hi => (norm_conj _).trans hi
      obtain ⟨hx, he⟩ := d.upper_tip_vanishes_shifted hp hq hγ hB0pos hnl hNorm hwm hu1 hu'
      constructor
      · apply hx.congr'
        filter_upwards [hwl] with i hi
        dsimp only [A', u]
        rw [shiftedEdgeIn_conj, norm_conj, hc.xs _ hi.le, juliaEval_conj_shifted, norm_div, norm_conj, ← norm_div]
      · apply he.congr'
        filter_upwards [hwl] with i hi
        dsimp only [E', u]
        rw [shiftedEdgeIn_conj, norm_conj, hc.xs _ hi.le, exp_conj, juliaEval_conj_shifted, norm_div, norm_conj, ← norm_div]
    -- Regular boundary point `b ≠ u, conj u`
    have hbn : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
    have hY18 := hNorm.regular_peak hbn hbu hbv hconv' hwl
    have hY0 : Tendsto (fun i => juliaEval (n i) (Y (w i)) / (B0 i : ℂ)) (l : Filter ℕ) (𝓝 0) := by
      have h18 := hY18.const_mul (18 : ℂ); rw [mul_zero] at h18
      exact h18.congr' (Eventually.of_forall fun i => by dsimp only [Function.comp_def]; rw [ofReal_mul]; push_cast; field_simp)
    have hX : ContinuousAt X b := (hR.xin b hbn.le hbu hbv).1.continuousAt
    have hcore {T : ℂ → ℂ} (hT : ContinuousAt T b) (ht : T b ∈ liveCore X) :
        Tendsto (fun i => juliaEval (n i) (T (w i)) / (B0 i : ℂ)) (l : Filter ℕ) (𝓝 0) := by
      obtain ⟨hg, he⟩ := hNorm.vanishes (T b) ht
      have hf := hg.tendsto (hT.tendsto.comp hconv')
      rw [show germLim l (fun i v => juliaEval (n i) v / ((18 * B0 i : ℝ) : ℂ)) (T b) = 0 from he.limUnder_eq] at hf
      have h18 := hf.const_mul (18 : ℂ); rw [mul_zero] at h18
      exact h18.congr' (Eventually.of_forall fun i => by dsimp only [Function.comp_def]; rw [ofReal_mul]; push_cast; field_simp)
    have hmatch {T : ℂ → ℂ} (hT : ∀ᶠ z in 𝓝 b, 1 ≤ ‖z‖ → Y z = T z) :
        Tendsto (fun i => juliaEval (n i) (T (w i)) / (B0 i : ℂ)) (l : Filter ℕ) (𝓝 0) :=
      hY0.congr' (by filter_upwards [hconv'.eventually hT, hwl] with i hi hi'; exact congrArg (fun u => juliaEval (n i) u / (B0 i : ℂ)) (hi hi'.ge))
    have hE_lim : Tendsto (fun i => ‖shiftedEdgeIn δ (n i) (w i)‖ ^ p) (l : Filter ℕ) (𝓝 (‖edgePoly δ b‖ ^ p)) := by
      have hr : Tendsto (fun i => (shiftedRadiusIn (n i) : ℂ)) (l : Filter ℕ) (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
          simpa only [add_zero] using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        exact (h1.comp hnl).ofReal
      have h1 := ((hconv'.sub (hr.mul_const (weldingUnit δ))).mul
        (hconv'.sub (hr.mul_const (conj (weldingUnit δ))))).norm.pow p
      simpa only [shiftedEdgeIn, edgePoly, one_mul] using h1
    have hEb_ne : ‖edgePoly δ b‖ ^ p ≠ 0 := by
      apply pow_ne_zero p (norm_ne_zero_iff.mpr _)
      rw [edgePoly]; exact mul_ne_zero (sub_ne_zero.mpr hbu) (sub_ne_zero.mpr hbv)
    have hweight {T : ℂ → ℂ}
        (hT : Tendsto (fun i => juliaEval (n i) (T (w i)) / (B0 i : ℂ)) (l : Filter ℕ) (𝓝 0)) :
        Tendsto (fun i => ‖juliaEval (n i) (T (w i)) / (B0 i : ℂ)‖ ^ q / ‖shiftedEdgeIn δ (n i) (w i)‖ ^ p)
          (l : Filter ℕ) (𝓝 0) := by
      simpa only [norm_zero, zero_pow hq.ne', zero_div] using (hT.norm.pow q).div hE_lim hEb_ne
    rcases (hcontact b hbn hbu hbv).2 with ⟨hm', hc'⟩ | ⟨hm', hc'⟩
    · exact ⟨hweight (T := X) (hmatch (T := X) hm'),
        hweight (T := fun z => exp (X z)) (hcore (T := fun z => exp (X z)) hX.cexp hc')⟩
    · exact ⟨hweight (T := X) (hcore (T := X) hX hc'),
        hweight (T := fun z => exp (X z)) (hmatch (T := fun z => exp (X z)) hm')⟩
  have ht := hvan.1.max hvan.2; rw [max_self] at ht
  exact (zero_ne_one (tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hpeak i).symm)))).elim

/-- **Uniform Shifted-Weight Edge Bound (Arbitrary Real Exponent `γ ∈ (0, tipLambda.re - 1/2)`):**
for every `γ ∈ (0, tipLambda.re - 1/2)`, there exists `B > 0` such that for all `n` and `‖w‖ ≤ 1`,
`‖juliaEval n (X w)‖ ≤ B * ‖shiftedEdgeIn δ n w‖ ^ γ` and
`‖juliaEval n (exp (X w))‖ ≤ B * ‖shiftedEdgeIn δ n w‖ ^ γ`. -/
theorem LiftedCharts.uniform_shifted_edge_bound {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) (tipLambda.re - 1 / 2)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n w, ‖w‖ ≤ 1 →
      ‖juliaEval n (X w)‖ ≤ B * ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ γ ∧
      ‖juliaEval n (exp (X w))‖ ≤ B * ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ γ := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hγ.2
  have hr_pos : (0 : ℝ) < (r : ℝ) := hγ.1.trans hr1
  have hr_num_pos : 0 < r.num := Rat.num_pos.mpr (by exact_mod_cast hr_pos)
  let p : ℕ := r.num.toNat
  let q : ℕ := r.den
  have hp : 0 < p := Int.pos_iff_toNat_pos.mp hr_num_pos
  have hq : 0 < q := r.pos
  have hpq_eq : (p : ℝ) / (q : ℝ) = (r : ℝ) := by
    rw [Rat.cast_def]
    have : (p : ℝ) = (r.num : ℝ) := by
      dsimp only [p]; exact_mod_cast Int.toNat_of_nonneg hr_num_pos.le
    rw [this]
  have hγ_rat : (p : ℝ) / (q : ℝ) ∈ Ioo (0 : ℝ) (tipLambda.re - 1 / 2) := by
    rw [hpq_eq]; exact ⟨hr_pos, hr2⟩
  obtain ⟨B, hB, hb⟩ := hc.uniform_shifted_edge_bound_rat h hp hq hγ_rat
  let C : ℝ := B * (9 : ℝ) ^ ((r : ℝ) - γ)
  have hC : 0 < C := mul_pos hB (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C, hC, fun n w hw => ?_⟩
  have hE_pos : 0 < ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ :=
    shiftedEdgeIn_norm_pos _ n hw
  have hE_le : ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ≤ 9 :=
    shiftedEdgeIn_norm_le _ n hw
  have hstep {u : ℂ}
      (hu : ‖u / (B : ℂ)‖ ^ q / ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ p ≤ 1) :
      ‖u‖ ≤ C * ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ γ := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have h1 : ‖u / (B : ℂ)‖ ^ q ≤ ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ p :=
      (div_le_one (pow_pos hE_pos p)).mp hu
    have h2 : ‖u / (B : ℂ)‖ ≤ ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ (r : ℝ) := by
      apply le_of_pow_le_pow_left₀ hq.ne' (Real.rpow_nonneg hE_pos.le _)
      rw [← Real.rpow_natCast (_ ^ (r : ℝ)), ← Real.rpow_mul hE_pos.le,
        ← hpq_eq, div_mul_cancel₀ _ hq_pos.ne', Real.rpow_natCast]
      exact h1
    rw [norm_div, Complex.norm_of_nonneg hB.le, div_le_iff₀ hB, mul_comm _ B] at h2
    have hsplit : ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ (r : ℝ) =
        ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ ((r : ℝ) - γ) *
          ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ γ := by
      rw [← Real.rpow_add hE_pos, sub_add_cancel]
    rw [hsplit] at h2
    calc
      ‖u‖ ≤ B * (‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ ((r : ℝ) - γ) *
            ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ γ) := h2
      _ ≤ B * ((9 : ℝ) ^ ((r : ℝ) - γ) * ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ γ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hE_pos.le hE_le (by linarith)) (Real.rpow_nonneg hE_pos.le _)) hB.le
      _ = C * ‖shiftedEdgeIn (stripLiftAngle upperFixedPoint F) n w‖ ^ γ := by dsimp [C]; ring
  exact ⟨hstep (hb n w hw).1, hstep (hb n w hw).2⟩

/-- **Quantitative Tip Decay at the Upper Fixed Point:**
for every `ε > 0`, there exists `C > 0` such that
`‖juliaEval n upperFixedPoint‖ ≤ C * n ^ (-(tipLambda.re - 1 / 2 - ε))` for all `n ≥ 1`
(with `0.287 < tipLambda.re - 1 / 2`, proving `juliaEval n upperFixedPoint → 0`
at a quantitative polynomial rate!). -/
theorem juliaEval_upperFixedPoint_decay {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖juliaEval n upperFixedPoint‖ ≤ C * (n : ℝ) ^ (-(tipLambda.re - 1 / 2 - ε)) := by
  obtain ⟨F, h⟩ := upperFixedPoint_spec.exists_stripMap
  obtain ⟨X, Y, hc⟩ := (h.welding_lift upperFixedPoint_spec).charts
  let δ := stripLiftAngle upperFixedPoint F
  have hδ0 := hc.lift.pos
  have hδπ := hc.lift.lt
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ
  let γ : ℝ := max ((tipLambda.re - 1 / 2) / 2) (tipLambda.re - 1 / 2 - ε)
  have htd := tipDecayExp_bounds
  have hγ_mem : γ ∈ Ioo (0 : ℝ) (tipLambda.re - 1 / 2) := by
    dsimp only [γ]
    exact ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
  obtain ⟨B, hB, hb⟩ := hc.uniform_shifted_edge_bound h hγ_mem
  let C : ℝ := B * (3 : ℝ) ^ γ
  have hC : 0 < C := mul_pos hB (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C, hC, fun n hn => ?_⟩
  have hu_im : 0 ≤ (weldingUnit δ).im := by rw [weldingUnit_im]; exact hsin.le
  have hXu : X (weldingUnit δ) = upperFixedPoint := by
    rw [hc.xu _ hu_im (weldingUnit_norm _).le, liftUpper, if_pos rfl]
  have hbd := (hb n (weldingUnit δ) (weldingUnit_norm _).le).1
  rw [hXu] at hbd
  have hE_le : ‖shiftedEdgeIn δ n (weldingUnit δ)‖ ≤ 3 / (n : ℝ) := by
    have h1 : ‖weldingUnit δ - (shiftedRadiusIn n : ℂ) * weldingUnit δ‖ = 1 / ((n : ℝ) + 1) := by
      have heq : weldingUnit δ - (shiftedRadiusIn n : ℂ) * weldingUnit δ =
          (-(1 / ((n : ℝ) + 1) : ℝ) : ℂ) * weldingUnit δ := by
        unfold shiftedRadiusIn; push_cast; ring
      rw [heq, norm_mul, weldingUnit_norm, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have h2 : ‖weldingUnit δ - (shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)‖ ≤ 3 := by
      calc
        ‖weldingUnit δ - (shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)‖
            ≤ ‖weldingUnit δ‖ + ‖(shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)‖ := norm_sub_le _ _
        _ = 1 + shiftedRadiusIn n := by
            rw [weldingUnit_norm, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (shiftedRadiusIn_pos n).le, norm_conj, weldingUnit_norm, mul_one]
        _ ≤ 3 := by linarith [shiftedRadiusIn_le_two n]
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [shiftedEdgeIn, norm_mul, h1]
    calc
      1 / ((n : ℝ) + 1) * ‖weldingUnit δ - (shiftedRadiusIn n : ℂ) * conj (weldingUnit δ)‖
          ≤ (1 / (n : ℝ)) * 3 := mul_le_mul (one_div_le_one_div_of_le hnp (by linarith)) h2
            (norm_nonneg _) (by positivity)
      _ = 3 / (n : ℝ) := by ring
  have hE_pos : 0 < ‖shiftedEdgeIn δ n (weldingUnit δ)‖ :=
    shiftedEdgeIn_norm_pos δ n (weldingUnit_norm _).le
  have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow : ‖shiftedEdgeIn δ n (weldingUnit δ)‖ ^ γ ≤ (3 : ℝ) ^ γ * (n : ℝ) ^ (-γ) := by
    calc
      ‖shiftedEdgeIn δ n (weldingUnit δ)‖ ^ γ ≤ (3 / (n : ℝ)) ^ γ :=
        Real.rpow_le_rpow hE_pos.le hE_le hγ_mem.1.le
      _ = (3 : ℝ) ^ γ / (n : ℝ) ^ γ := Real.div_rpow (by norm_num) hnp.le γ
      _ = (3 : ℝ) ^ γ * (n : ℝ) ^ (-γ) := by rw [div_eq_mul_inv, Real.rpow_neg hnp.le]
  have hexp_mono : (n : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (-(tipLambda.re - 1 / 2 - ε)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (neg_le_neg (le_max_right _ _))
  calc
    ‖juliaEval n upperFixedPoint‖ ≤ B * ((3 : ℝ) ^ γ * (n : ℝ) ^ (-γ)) :=
      hbd.trans (mul_le_mul_of_nonneg_left hrpow hB.le)
    _ = C * (n : ℝ) ^ (-γ) := by dsimp [C]; ring
    _ ≤ C * (n : ℝ) ^ (-(tipLambda.re - 1 / 2 - ε)) := mul_le_mul_of_nonneg_left hexp_mono hC.le

/-! ## Section 5: Upgraded `β - 1 - 1/2` Residual Bounds, Harmonic Decay, and Tetration Rates -/

/-- **Upgraded Uniform Residual Bound with Positive Shifted-Edge Gain:**
for every `γ ∈ (0, tipLambda.re - 1/2)`, there exists `C > 0` such that
`‖residual (juliaEval n) (s.X w)‖ ≤ C * ‖w‖ ^ n * ‖shiftedEdgeIn s.δ n w‖ ^ γ`
for all `n ≥ 1` and all `‖w‖ ≤ 1`. -/
theorem residual_uniform_shifted_bound (s : WeldSystem) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) (tipLambda.re - 1 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖residual (juliaEval n) (s.X w)‖ ≤ C * ‖w‖ ^ n * ‖shiftedEdgeIn s.δ n w‖ ^ γ := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hγ.2
  have hr_pos : (0 : ℝ) < (r : ℝ) := hγ.1.trans hr1
  have hr_num_pos : 0 < r.num := Rat.num_pos.mpr (by exact_mod_cast hr_pos)
  let p : ℕ := r.num.toNat
  let q : ℕ := r.den
  have hp : 0 < p := Int.pos_iff_toNat_pos.mp hr_num_pos
  have hq : 0 < q := r.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpq_eq : (p : ℝ) / (q : ℝ) = (r : ℝ) := by
    rw [Rat.cast_def]
    have : (p : ℝ) = (r.num : ℝ) := by
      dsimp only [p]; exact_mod_cast Int.toNat_of_nonneg hr_num_pos.le
    rw [this]
  have hγ_rat : (p : ℝ) / (q : ℝ) ∈ Ioo (0 : ℝ) (tipLambda.re - 1 / 2) := by
    rw [hpq_eq]; exact ⟨hr_pos, hr2⟩
  obtain ⟨B, hB, hbound⟩ := s.charts.uniform_shifted_edge_bound_rat s.strip hp hq hγ_rat
  obtain ⟨C₀, hC₀, hres⟩ := shifted_edge_residual_bound (δ := s.δ) s.charts.inside s.charts.zero p q
  let C : ℝ := (9 : ℝ) ^ ((r : ℝ) - γ) * B * C₀ ^ (1 / (q : ℝ))
  have hC : 0 < C := by
    have h9 : 0 < (9 : ℝ) ^ ((r : ℝ) - γ) := Real.rpow_pos_of_pos (by norm_num) _
    have hC₀p : 0 < C₀ ^ (1 / (q : ℝ)) := Real.rpow_pos_of_pos hC₀ _
    dsimp [C]; positivity
  refine ⟨C, hC, fun n hn w hw => ?_⟩
  have hE_pos : 0 < ‖shiftedEdgeIn s.δ n w‖ := shiftedEdgeIn_norm_pos s.δ n hw
  have hE_le : ‖shiftedEdgeIn s.δ n w‖ ≤ 9 := shiftedEdgeIn_norm_le s.δ n hw
  rcases eq_or_ne w 0 with rfl | hw0
  · obtain ⟨_, _, g, _, hg⟩ := juliaPoly_system n
    have h0 : residual (juliaEval n) (s.X 0) = 0 := by
      rw [s.charts.zero]
      simpa [juliaEval, zero_pow (Nat.one_le_iff_ne_zero.mp hn)] using hg.self_of_nhds
    rw [h0, norm_zero]
    positivity
  · have hstep := hres n B (hbound n) w hw
    rw [edgeResidual_eq hw0] at hstep
    have hlin : residual (fun z => juliaEval n z / (B : ℂ)) (s.X w) =
        residual (juliaEval n) (s.X w) / (B : ℂ) := by
      rw [residual, residual, sub_div, mul_div_assoc]
    rw [hlin, norm_div, norm_div, norm_pow, Complex.norm_of_nonneg hB.le] at hstep
    have hwpow : 0 < ‖w‖ ^ n := pow_pos (norm_pos_iff.mpr hw0) n
    have hden : 0 < B ^ q * (‖w‖ ^ n) ^ q := mul_pos (pow_pos hB q) (pow_pos hwpow q)
    have hEp_pos : 0 < ‖shiftedEdgeIn s.δ n w‖ ^ p := pow_pos hE_pos p
    have hstep' : ‖residual (juliaEval n) (s.X w)‖ ^ q ≤
        C₀ * (B ^ q * (‖w‖ ^ n) ^ q) * ‖shiftedEdgeIn s.δ n w‖ ^ p := by
      rw [div_le_iff₀ hEp_pos, div_pow, div_pow, div_div, div_le_iff₀ hden] at hstep
      linarith
    have hpow_le : ‖residual (juliaEval n) (s.X w)‖ ^ q ≤
        (B * C₀ ^ (1 / (q : ℝ)) * ‖w‖ ^ n * ‖shiftedEdgeIn s.δ n w‖ ^ (r : ℝ)) ^ q := by
      rw [mul_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast (C₀ ^ (1 / (q : ℝ))), ← Real.rpow_mul hC₀.le,
        one_div_mul_cancel hq_pos.ne', Real.rpow_one,
        ← Real.rpow_natCast (‖shiftedEdgeIn s.δ n w‖ ^ (r : ℝ)), ← Real.rpow_mul hE_pos.le,
        ← hpq_eq, div_mul_cancel₀ _ hq_pos.ne', Real.rpow_natCast]
      linarith
    have hroot : ‖residual (juliaEval n) (s.X w)‖ ≤
        B * C₀ ^ (1 / (q : ℝ)) * ‖w‖ ^ n * ‖shiftedEdgeIn s.δ n w‖ ^ (r : ℝ) :=
      le_of_pow_le_pow_left₀ hq.ne' (by positivity) hpow_le
    have hsplit : ‖shiftedEdgeIn s.δ n w‖ ^ (r : ℝ) =
        ‖shiftedEdgeIn s.δ n w‖ ^ ((r : ℝ) - γ) * ‖shiftedEdgeIn s.δ n w‖ ^ γ := by
      rw [← Real.rpow_add hE_pos, sub_add_cancel]
    rw [hsplit] at hroot
    calc
      ‖residual (juliaEval n) (s.X w)‖
          ≤ B * C₀ ^ (1 / (q : ℝ)) * ‖w‖ ^ n *
              (‖shiftedEdgeIn s.δ n w‖ ^ ((r : ℝ) - γ) * ‖shiftedEdgeIn s.δ n w‖ ^ γ) := hroot
      _ ≤ B * C₀ ^ (1 / (q : ℝ)) * ‖w‖ ^ n *
            ((9 : ℝ) ^ ((r : ℝ) - γ) * ‖shiftedEdgeIn s.δ n w‖ ^ γ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hE_pos.le hE_le (by linarith)) (Real.rpow_nonneg hE_pos.le _))
            (by positivity)
      _ = C * ‖w‖ ^ n * ‖shiftedEdgeIn s.δ n w‖ ^ γ := by dsimp [C]; ring

/-- Upgraded polynomial decay exponent for the `k`-th Kneser harmonic error mode,
improving `sharpHarmonicRate` by the full `tipLambda.re - 1/2` tip-decay gain. -/
def betaHarmonicRate (k : ℕ) (ε : ℝ) : ℝ :=
  (k : ℝ) * (beta upperFixedPoint - 1) - 1 / 2 - ε

/-- Upgraded unconditional polynomial convergence exponent (`k = 1`). -/
def betaCauchyAbelRate (ε : ℝ) : ℝ := betaHarmonicRate 1 ε

theorem betaCauchyAbelRate_eq (ε : ℝ) :
    betaCauchyAbelRate ε = beta upperFixedPoint - 1 - 1 / 2 - ε := by
  simp [betaCauchyAbelRate, betaHarmonicRate]

/-- The limiting exponent `beta upperFixedPoint - 1 - 1 / 2` exceeds `2.946`. -/
theorem betaCauchyAbelRate_gt : (2.946 : ℝ) < beta upperFixedPoint - 1 - 1 / 2 := by
  have hβ := beta_upperFixedPoint_gt
  linarith

theorem betaHarmonicRate_pos_of_le_half {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    0 < betaHarmonicRate k ε := by
  have h := sharpHarmonicRate_pos_of_le_half hk hε
  have htd := tipDecayExp_bounds
  unfold sharpHarmonicRate at h
  unfold betaHarmonicRate
  linarith

namespace WeldSystem
variable (s : WeldSystem)

/-- Upgraded residual bound along `s.flatRay d t` with positive shifted-edge decay
`exp (-γ * t) + n ^ (-γ)` for every `γ ∈ (0, tipLambda.re - 1/2)`. -/
theorem flatRay_residual_bound_beta (d : TipForm (stripLift upperFixedPoint s.F))
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) (tipLambda.re - 1 / 2)) :
    ∃ T_ray c₀ C_r : ℝ, 2 ≤ T_ray ∧ 0 < c₀ ∧ 0 < C_r ∧
      ∀ t : ℝ, T_ray ≤ t → ∀ n : ℕ, 1 ≤ n →
        ‖residual (juliaEval n) (s.X (s.flatRay d t))‖ ≤
          C_r * (Real.exp (-γ * t) + (n : ℝ) ^ (-γ)) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by
  obtain ⟨C_res, hC_res, hres⟩ := residual_uniform_shifted_bound s hγ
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
  let C_r : ℝ := C_res * (24 * Real.exp (1 / 10)) ^ γ
  have hC_r : 0 < C_r := by
    have h24 : 0 < (24 * Real.exp (1 / 10)) ^ γ := Real.rpow_pos_of_pos (by positivity) γ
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
  have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE_upper : ‖shiftedEdgeIn s.δ n (s.flatRay d t)‖ ≤
      (12 * Real.exp (1 / 10)) * (Real.exp (-t) + (n : ℝ)⁻¹) := by
    have h1 : ‖shiftedEdgeIn s.δ n (s.flatRay d t)‖ ≤ 12 * (‖exp v‖ + 1 / ((n : ℝ) + 1)) :=
      shiftedEdgeIn_tipWindow_upper htw n
    have h2 : ‖exp v‖ ≤ Real.exp (1 / 10) * Real.exp (-t) := by
      rw [norm_exp, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : 1 / ((n : ℝ) + 1) ≤ Real.exp (1 / 10) * (n : ℝ)⁻¹ := by
      have ha : 1 / ((n : ℝ) + 1) ≤ (n : ℝ)⁻¹ := by
        rw [one_div]; exact inv_anti₀ hnp (by linarith)
      have hb : (1 : ℝ) ≤ Real.exp (1 / 10) := Real.one_le_exp (by norm_num)
      exact ha.trans (le_mul_of_one_le_left (inv_nonneg.mpr hnp.le) hb)
    calc
      ‖shiftedEdgeIn s.δ n (s.flatRay d t)‖ ≤ 12 * (‖exp v‖ + 1 / ((n : ℝ) + 1)) := h1
      _ ≤ 12 * (Real.exp (1 / 10) * Real.exp (-t) + Real.exp (1 / 10) * (n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by norm_num)
      _ = (12 * Real.exp (1 / 10)) * (Real.exp (-t) + (n : ℝ)⁻¹) := by ring
  have hsum_rpow : (Real.exp (-t) + (n : ℝ)⁻¹) ^ γ ≤
      (2 : ℝ) ^ γ * (Real.exp (-γ * t) + (n : ℝ) ^ (-γ)) := by
    have hmax_le : Real.exp (-t) + (n : ℝ)⁻¹ ≤ 2 * max (Real.exp (-t)) (n : ℝ)⁻¹ := by
      linarith [le_max_left (Real.exp (-t)) (n : ℝ)⁻¹, le_max_right (Real.exp (-t)) (n : ℝ)⁻¹]
    have hmax_pos : 0 < max (Real.exp (-t)) (n : ℝ)⁻¹ :=
      lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
    have h1 : (Real.exp (-t) + (n : ℝ)⁻¹) ^ γ ≤ (2 : ℝ) ^ γ * (max (Real.exp (-t)) (n : ℝ)⁻¹) ^ γ := by
      calc
        (Real.exp (-t) + (n : ℝ)⁻¹) ^ γ ≤ (2 * max (Real.exp (-t)) (n : ℝ)⁻¹) ^ γ :=
          Real.rpow_le_rpow (by positivity) hmax_le hγ.1.le
        _ = (2 : ℝ) ^ γ * (max (Real.exp (-t)) (n : ℝ)⁻¹) ^ γ :=
          Real.mul_rpow (by norm_num) hmax_pos.le
    have h2 : (max (Real.exp (-t)) (n : ℝ)⁻¹) ^ γ ≤ Real.exp (-γ * t) + (n : ℝ) ^ (-γ) := by
      rcases le_total (Real.exp (-t)) (n : ℝ)⁻¹ with hle | hle
      · rw [max_eq_right hle, Real.inv_rpow hnp.le, ← Real.rpow_neg hnp.le]
        linarith [Real.exp_pos (-γ * t)]
      · rw [max_eq_left hle, ← Real.exp_mul, show -t * γ = -γ * t by ring]
        linarith [Real.rpow_pos_of_pos hnp (-γ)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num) _))
  have hE_rpow : ‖shiftedEdgeIn s.δ n (s.flatRay d t)‖ ^ γ ≤
      (24 * Real.exp (1 / 10)) ^ γ * (Real.exp (-γ * t) + (n : ℝ) ^ (-γ)) := by
    calc
      ‖shiftedEdgeIn s.δ n (s.flatRay d t)‖ ^ γ
          ≤ ((12 * Real.exp (1 / 10)) * (Real.exp (-t) + (n : ℝ)⁻¹)) ^ γ :=
          Real.rpow_le_rpow (norm_nonneg _) hE_upper hγ.1.le
      _ = (12 * Real.exp (1 / 10)) ^ γ * (Real.exp (-t) + (n : ℝ)⁻¹) ^ γ :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (12 * Real.exp (1 / 10)) ^ γ * ((2 : ℝ) ^ γ * (Real.exp (-γ * t) + (n : ℝ) ^ (-γ))) :=
          mul_le_mul_of_nonneg_left hsum_rpow (Real.rpow_nonneg (by positivity) _)
      _ = ((12 * Real.exp (1 / 10)) ^ γ * (2 : ℝ) ^ γ) * (Real.exp (-γ * t) + (n : ℝ) ^ (-γ)) := by ring
      _ = (24 * Real.exp (1 / 10)) ^ γ * (Real.exp (-γ * t) + (n : ℝ) ^ (-γ)) := by
          rw [← Real.mul_rpow (by positivity) (by norm_num), show 12 * Real.exp (1 / 10) * 2 = 24 * Real.exp (1 / 10) by ring]
  have hres_pt := hres n hn (s.flatRay d t) hnorm_lt.le
  calc
    ‖residual (juliaEval n) (s.X (s.flatRay d t))‖
        ≤ C_res * ‖s.flatRay d t‖ ^ n * ‖shiftedEdgeIn s.δ n (s.flatRay d t)‖ ^ γ := hres_pt
    _ ≤ C_res * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) *
          ((24 * Real.exp (1 / 10)) ^ γ * (Real.exp (-γ * t) + (n : ℝ) ^ (-γ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hC_res.le) hE_rpow
          (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
    _ = C_r * (Real.exp (-γ * t) + (n : ℝ) ^ (-γ)) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by
        dsimp only [C_r]; ring

/-- Helper: the top cap integral vanishes exponentially as `M → ∞`. -/
private theorem upper_cauchy_abel_cap_tendsto_beta {d : TipForm (stripLift upperFixedPoint s.F)}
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

set_option maxHeartbeats 600000 in
/-- **Upgraded Master Upper-Half-Plane Cauchy–Abel Integral Bound (`betaHarmonicRate`):**
replaces `sharpHarmonicRate k ε` by `betaHarmonicRate k ε = k * (β - 1) - 1/2 - ε`
for every `ε > 0`. -/
theorem upper_cauchy_abel_bound_beta (w_star : ℂ) (hw_star : w_star ∈ weldInterior)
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
              C_m * C_W * (n : ℝ) ^ (-betaHarmonicRate k ε) := by
  have htd := tipDecayExp_bounds
  let δ_e : ℝ := min ε ((tipLambda.re - 1 / 2) / 2)
  have hδ_e_pos : 0 < δ_e := lt_min hε (by linarith)
  have hδ_e_le_ε : δ_e ≤ ε := min_le_left _ _
  have hδ_e_le_half : δ_e ≤ 1 / 2 := (min_le_right _ _).trans (by linarith)
  let γ : ℝ := tipLambda.re - 1 / 2 - δ_e
  have hγ_mem : γ ∈ Ioo (0 : ℝ) (tipLambda.re - 1 / 2) :=
    ⟨by dsimp [γ]; linarith [min_le_right ε ((tipLambda.re - 1 / 2) / 2)],
     by dsimp [γ]; linarith⟩
  obtain ⟨d⟩ := s.strip.tipForm
  obtain ⟨T_tip₀, _, _, C_Λ, C_J, C_v, R_x, _, _, _, hC_Λ, hC_J, hC_v, _,
    hstrip₀, hper₀, _⟩ := s.tip_asymptotics d
  obtain ⟨T_ray, c₀, C_r, _, hc₀, hC_r, hres_ray₀⟩ := s.flatRay_residual_bound_beta d hγ_mem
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
        C_r * (Real.exp (-γ * t) + (n : ℝ) ^ (-γ)) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := fun t ht =>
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
  let η₁ : ℝ := betaHarmonicRate k δ_e
  let η₂ : ℝ := (k : ℝ) * (beta upperFixedPoint - 1) - tipLambda.re
  have hη₁_pos : 0 < η₁ := betaHarmonicRate_pos_of_le_half hk hδ_e_le_half
  have hη₂_pos : 0 < η₂ := by
    have := harmonicRate_pos hk; dsimp only [harmonicRate, η₂] at *; linarith
  have hη_add : η₂ + γ = η₁ := by dsimp only [η₁, η₂, γ, betaHarmonicRate]; ring
  obtain ⟨C_geom, hC_geom, hgeom⟩ := geom_decay_le_rpow hr_seg0 hr_seg1 (η := η₁)
  let C_A := C_seg * B_JA * B_DA * C_geom
  let C_B := (C_r * C_J * C_Λ ^ k * C_v) *
    (c₀ ^ (-η₁) * Real.Gamma η₁ + c₀ ^ (-η₂) * Real.Gamma η₂)
  have hC_A_pos : 0 < C_A := by dsimp [C_A, B_JA, B_DA]; positivity
  have hC_B_pos : 0 < C_B := by
    have hΓ₁ := Real.Gamma_pos_of_pos hη₁_pos
    have hΓ₂ := Real.Gamma_pos_of_pos hη₂_pos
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
      C_A * C_W * (n : ℝ) ^ (-η₁) := by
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
      _ ≤ C_seg * (C_geom * (n : ℝ) ^ (-η₁)) * B_JA * C_W * B_DA := by
          have hB1 : 0 ≤ B_JA := le_trans zero_le_one (le_max_right _ _)
          have hB2 : 0 ≤ B_DA := le_trans zero_le_one (le_max_right _ _)
          have hgr := hgeom n hn
          gcongr
      _ = C_A * C_W * (n : ℝ) ^ (-η₁) := by dsimp [C_A]; ring
  have hPieceB (M : ℝ) (hM : T_tip ≤ M) :
      ‖G (s.weldTau (s.flatRay d M)) - G (s.weldTau w_end)‖ ≤
        C_B * C_W * (n : ℝ) ^ (-η₁) := by
    let φB : ℝ → ℂ := fun t => G (s.weldTau (s.flatRay d t))
    let gB1 : ℝ → ℝ := fun t => Real.exp (-η₁ * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t))
    let gB2 : ℝ → ℝ := fun t => Real.exp (-η₂ * t) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t))
    let gB : ℝ → ℝ := fun t =>
      (C_r * C_J * C_Λ ^ k * C_v * C_W) * (gB1 t + (n : ℝ) ^ (-γ) * gB2 t)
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
    have hgB1_int : IntegrableOn gB1 (Ioo T_tip M) :=
      (by unfold gB1; fun_prop : Continuous gB1).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hgB2_int : IntegrableOn gB2 (Ioo T_tip M) :=
      (by unfold gB2; fun_prop : Continuous gB2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hgB_int : IntegrableOn gB (Ioo T_tip M) :=
      (hgB1_int.add (hgB2_int.const_mul _)).const_mul _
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
              ≤ (C_r * (Real.exp (-γ * t) + (n : ℝ) ^ (-γ)) * Real.exp (-c₀ * (n : ℝ) * Real.exp (-t))) *
                  (C_J * Real.exp (tipLambda.re * t)) *
                  (C_W * C_Λ ^ k * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t)) * C_v := by
            exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
              h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity)
          _ = gB t := by
            have he2 : Real.exp (tipLambda.re * t) * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t) =
                Real.exp (-η₂ * t) := by
              rw [← Real.exp_add]; congr 1; dsimp only [η₂]; ring
            have he1 : Real.exp (-γ * t) * Real.exp (-η₂ * t) = Real.exp (-η₁ * t) := by
              rw [← Real.exp_add]; congr 1; linear_combination -t * hη_add
            dsimp only [gB, gB1, gB2]
            calc
              _ = (C_r * C_J * C_Λ ^ k * C_v * C_W) *
                    ((Real.exp (-γ * t) + (n : ℝ) ^ (-γ)) *
                      (Real.exp (tipLambda.re * t) * Real.exp (-(k : ℝ) * (beta upperFixedPoint - 1) * t))) *
                    Real.exp (-c₀ * (n : ℝ) * Real.exp (-t)) := by ring
              _ = (C_r * C_J * C_Λ ^ k * C_v * C_W) *
                    ((Real.exp (-γ * t) * Real.exp (-η₂ * t) + (n : ℝ) ^ (-γ) * Real.exp (-η₂ * t)) *
                      Real.exp (-c₀ * (n : ℝ) * Real.exp (-t))) := by rw [he2]; ring
              _ = _ := by rw [he1]; ring)
    have ⟨hfull1, htail1⟩ := integral_exp_neg_mul_exp_neg_exp_le hη₁_pos hc₀ (by omega : 0 < n) T_tip
    have ⟨hfull2, htail2⟩ := integral_exp_neg_mul_exp_neg_exp_le hη₂_pos hc₀ (by omega : 0 < n) T_tip
    have hmono1 : ∫ t in Ioo T_tip M, gB1 t ≤ (c₀ ^ (-η₁) * Real.Gamma η₁) * (n : ℝ) ^ (-η₁) :=
      (setIntegral_mono_set hfull1 (ae_of_all _ fun t => by dsimp [gB1]; positivity)
        (Eventually.of_forall fun t ht => ht.1)).trans htail1
    have hmono2 : ∫ t in Ioo T_tip M, gB2 t ≤ (c₀ ^ (-η₂) * Real.Gamma η₂) * (n : ℝ) ^ (-η₂) :=
      (setIntegral_mono_set hfull2 (ae_of_all _ fun t => by dsimp [gB2]; positivity)
        (Eventually.of_forall fun t ht => ht.1)).trans htail2
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_comb : (n : ℝ) ^ (-γ) * (n : ℝ) ^ (-η₂) = (n : ℝ) ^ (-η₁) := by
      rw [← Real.rpow_add hnp]; congr 1; linarith [hη_add]
    have hconst_pos : 0 ≤ C_r * C_J * C_Λ ^ k * C_v * C_W := by positivity
    calc
      ‖G (s.weldTau (s.flatRay d M)) - G (s.weldTau w_end)‖
          ≤ ∫ t in Ioo T_tip M, gB t := hle
      _ = (C_r * C_J * C_Λ ^ k * C_v * C_W) *
            ((∫ t in Ioo T_tip M, gB1 t) + (n : ℝ) ^ (-γ) * (∫ t in Ioo T_tip M, gB2 t)) := by
            dsimp only [gB]
            rw [integral_const_mul, integral_add hgB1_int (hgB2_int.const_mul _), integral_const_mul]
      _ ≤ (C_r * C_J * C_Λ ^ k * C_v * C_W) *
            ((c₀ ^ (-η₁) * Real.Gamma η₁) * (n : ℝ) ^ (-η₁) +
              (n : ℝ) ^ (-γ) * ((c₀ ^ (-η₂) * Real.Gamma η₂) * (n : ℝ) ^ (-η₂))) :=
            mul_le_mul_of_nonneg_left (add_le_add hmono1
              (mul_le_mul_of_nonneg_left hmono2 (Real.rpow_nonneg hnp.le _))) hconst_pos
      _ = C_B * C_W * (n : ℝ) ^ (-η₁) := by
            dsimp only [C_B]
            calc
              (C_r * C_J * C_Λ ^ k * C_v * C_W) *
                  ((c₀ ^ (-η₁) * Real.Gamma η₁) * (n : ℝ) ^ (-η₁) +
                    (n : ℝ) ^ (-γ) * ((c₀ ^ (-η₂) * Real.Gamma η₂) * (n : ℝ) ^ (-η₂)))
                  = (C_r * C_J * C_Λ ^ k * C_v * C_W) *
                      ((c₀ ^ (-η₁) * Real.Gamma η₁) * (n : ℝ) ^ (-η₁) +
                        (c₀ ^ (-η₂) * Real.Gamma η₂) * ((n : ℝ) ^ (-γ) * (n : ℝ) ^ (-η₂))) := by ring
              _ = (C_r * C_J * C_Λ ^ k * C_v * C_W) *
                      ((c₀ ^ (-η₁) * Real.Gamma η₁) * (n : ℝ) ^ (-η₁) +
                        (c₀ ^ (-η₂) * Real.Gamma η₂) * (n : ℝ) ^ (-η₁)) := by rw [hrpow_comb]
              _ = _ := by ring
  have hCap_tendsto : Tendsto (fun M : ℝ => ‖G (s.weldTau (s.flatRay d M))‖) atTop (𝓝 0) :=
    s.upper_cauchy_abel_cap_tendsto_beta hT_hi_ge hδ₀_lt1 hC_Λ hC_J hC_W hk
      hstrip hper hray_im_large hW_bound hF_deriv
  rw [hInt_eq]
  have hbound_M : ∀ᶠ M : ℝ in atTop,
      ‖G (s.weldTau w_star)‖ ≤
        (C_A + C_B) * C_W * (n : ℝ) ^ (-η₁) + ‖G (s.weldTau (s.flatRay d M))‖ := by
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
  have hlim := hCap_tendsto.const_add ((C_A + C_B) * C_W * (n : ℝ) ^ (-η₁))
  rw [add_zero] at hlim
  have hη₁_res : ‖G (s.weldTau w_star)‖ ≤ (C_A + C_B) * C_W * (n : ℝ) ^ (-η₁) :=
    ge_of_tendsto hlim hbound_M
  have hexp_mono : (n : ℝ) ^ (-η₁) ≤ (n : ℝ) ^ (-betaHarmonicRate k ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by dsimp [η₁, betaHarmonicRate]; linarith)
  exact hη₁_res.trans (mul_le_mul_of_nonneg_left hexp_mono (mul_pos (add_pos hC_A_pos hC_B_pos) hC_W).le)

end WeldSystem

private theorem rect_bottom_eq_top_sub_vert_beta {f : ℂ → ℂ} {a c d : ℝ}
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

/-- **Upgraded Harmonic Mode Decay (`O(n^{-(k(β - 1) - 1/2 - ε)})`):**
For every `k ≥ 1` and every `ε > 0`, `‖harmonicError k n‖ ≤ C * n ^ (-betaHarmonicRate k ε)`
for all `n ≥ 1`. -/
theorem harmonic_coeff_decay_beta (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖harmonicError k n‖ ≤ C * (n : ℝ) ^ (-betaHarmonicRate k ε) := by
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
  obtain ⟨δ₀, hδ₀, _, _, hmaster⟩ := s.upper_cauchy_abel_bound_beta w_star hw_star hε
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
  obtain ⟨C_g, hC_g, hgeom⟩ := geom_decay_le_rpow hr_b0.le hr_b1 (η := betaHarmonicRate k ε)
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
    have hr := rect_bottom_eq_top_sub_vert_beta hdiff' hi_r hi_l
    simpa only [neg_add_cancel, ofReal_zero, zero_mul, add_zero, ofReal_neg, ofReal_one] using hr
  have hvert_bound : ‖∫ y in (0 : ℝ)..δ₁,
      (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I))‖ ≤
      δ₁ * C_b * B_Jv * C_g * (n : ℝ) ^ (-betaHarmonicRate k ε) := by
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
      _ ≤ C_b * (C_g * (n : ℝ) ^ (-betaHarmonicRate k ε)) * B_Jv * δ₁ := by
          have hgr := hgeom n hn; gcongr
      _ = δ₁ * C_b * B_Jv * C_g * (n : ℝ) ^ (-betaHarmonicRate k ε) := by ring
  rw [harmonicError_eq_integral_of_pos hk n, norm_mul, norm_inv]
  change ‖deriv kneser 1‖⁻¹ * ‖∫ x in (-1 : ℝ)..0, f (x : ℂ)‖ ≤ _
  rw [hbot_eq]
  have htri : ‖(∫ u in (0 : ℝ)..1, f (((-1 : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ))) -
      I * ∫ y in (0 : ℝ)..δ₁, (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I))‖ ≤
      (C_m + δ₁ * C_b * B_Jv * C_g) * (n : ℝ) ^ (-betaHarmonicRate k ε) := by
    calc
      _ ≤ ‖∫ u in (0 : ℝ)..1, f (((-1 : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ))‖ +
          ‖I * ∫ y in (0 : ℝ)..δ₁, (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I))‖ :=
          norm_sub_le _ _
      _ = ‖∫ u in (0 : ℝ)..1, f (((-1 : ℂ) + (δ₁ : ℂ) * I) + (u : ℂ))‖ +
          ‖∫ y in (0 : ℝ)..δ₁, (f ((-1 : ℂ) + (y : ℂ) * I + 1) - f ((-1 : ℂ) + (y : ℂ) * I))‖ := by
          rw [norm_mul, norm_I, one_mul]
      _ ≤ C_m * (n : ℝ) ^ (-betaHarmonicRate k ε) +
          δ₁ * C_b * B_Jv * C_g * (n : ℝ) ^ (-betaHarmonicRate k ε) :=
          add_le_add htop_bound hvert_bound
      _ = (C_m + δ₁ * C_b * B_Jv * C_g) * (n : ℝ) ^ (-betaHarmonicRate k ε) := by ring
  calc
    ‖deriv kneser 1‖⁻¹ * _ ≤
        ‖deriv kneser 1‖⁻¹ * ((C_m + δ₁ * C_b * B_Jv * C_g) * (n : ℝ) ^ (-betaHarmonicRate k ε)) :=
      mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (norm_nonneg _))
    _ = C_tot * (n : ℝ) ^ (-betaHarmonicRate k ε) := by dsimp [C_tot]; ring

private theorem rect_pole_integral_beta {a b δ : ℝ} {z₀ : ℂ}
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

private theorem rect_pairedKernel_residue_beta {H : ℂ → ℂ} {a δ : ℝ} {m : ℤ} {τ₀ : ℂ}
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
  have hpole0 := rect_pole_integral_beta ha_0 hb_0 him_0
  have hpolem := rect_pole_integral_beta (δ := δ) (z₀ := (m : ℂ)) (by simpa using ha_m)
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

private theorem juliaAbel_rate_on_box_beta (s : WeldSystem) {a η δ₁ ε : ℝ} {m : ℤ}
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
          ‖juliaAbel n τ₀ - deriv kneser 1‖ ≤ C * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by
  have htop_ball : (a : ℂ) + (δ₁ : ℂ) * I ∈ ball (-1 : ℂ) ρ₀ :=
    hvert_ball δ₁ (by rw [abs_of_pos hδ₁])
  have htop_im : 0 < ((a : ℂ) + (δ₁ : ℂ) * I).im := by simpa using hδ₁
  let w_star := g ((a : ℂ) + (δ₁ : ℂ) * I)
  have hw_star : w_star ∈ weldInterior := ((hg _ htop_ball).2.2.2 htop_im).1
  have hτ_star : s.weldTau w_star = (a : ℂ) + (δ₁ : ℂ) * I := ((hg _ htop_ball).2.2.2 htop_im).2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, _, hmaster⟩ := s.upper_cauchy_abel_bound_beta w_star hw_star hε
  have hδ₀_lt1 : δ₀ < δ₁ := by simpa [hτ_star] using hδ₀_lt
  obtain ⟨C_m, hC_m, hbound_top⟩ := hmaster 1 le_rfl
  obtain ⟨C_K, hC_K, hK_props⟩ := pairedKernel_upper_props hδ₀_pos
  obtain ⟨C_b, hC_b, hres_b⟩ := s.residual_bound_of_norm_le hr_b0.le hr_b1
  obtain ⟨C_g, hC_g, hgeom⟩ := geom_decay_le_rpow hr_b0.le hr_b1 (η := betaCauchyAbelRate ε)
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
  have hres_id := rect_pairedKernel_residue_beta (H := juliaAbel n) (a := a) (δ := δ₁) (m := m) (τ₀ := τ₀)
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
      C_m * C_K * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by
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
      (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g) * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by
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
      _ ≤ C_b * (C_g * (n : ℝ) ^ (-betaCauchyAbelRate ε)) * B_Jv * B_Kv * (2 * δ₁) := by
          have hgr := hgeom n hn; gcongr
      _ = (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g) * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by ring
  have hnorm_id := congrArg norm hres_id
  have hft : ‖fullTurn‖ = 2 * Real.pi := by
    dsimp [fullTurn]
    rw [norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hft] at hnorm_id
  have hrhs_le : (2 * Real.pi) * ‖juliaAbel n τ₀ - deriv kneser 1‖ ≤
      (2 * (C_m * C_K) + (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g)) * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by
    rw [hnorm_id]
    calc
      ‖_ - _ + I * _‖ ≤ ‖_ - _‖ + ‖I * _‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := by rw [norm_mul, norm_I, one_mul]; gcongr; exact norm_sub_le _ _
      _ ≤ (C_m * C_K * (n : ℝ) ^ (-betaCauchyAbelRate ε) + C_m * C_K * (n : ℝ) ^ (-betaCauchyAbelRate ε)) +
          (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g) * (n : ℝ) ^ (-betaCauchyAbelRate ε) :=
          add_le_add (add_le_add hbot_b htop_b) hvert_b
      _ = _ := by ring
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  calc
    ‖juliaAbel n τ₀ - deriv kneser 1‖
        = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ‖juliaAbel n τ₀ - deriv kneser 1‖) := by
          field_simp [h2pi.ne']
    _ ≤ (2 * Real.pi)⁻¹ *
          ((2 * (C_m * C_K) + (2 * δ₁) * (C_b * B_Jv * B_Kv * C_g)) * (n : ℝ) ^ (-betaCauchyAbelRate ε)) :=
        mul_le_mul_of_nonneg_left hrhs_le (inv_nonneg.mpr h2pi.le)
    _ = C_box * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by dsimp [C_box]; ring

/-- **Upgraded Complex-Neighborhood Polynomial Convergence Rate (`> 2.946`):**
For every `ε > 0`, there exists a connected open complex neighborhood `U ⊆ ball 0 R` of `[0, 1]`
and `C > 0` such that `‖juliaEval n z - P z‖ ≤ C * n ^ (-betaCauchyAbelRate ε)` uniformly on `U`. -/
theorem julia_polynomial_rate_beta {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ U) ∧ U ⊆ ball (0 : ℂ) R ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ U,
        ‖juliaEval n z - P z‖ ≤ C * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by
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
  obtain ⟨δ₀₁, C₁, hδ₀₁, hδ₀₁_lt, hC₁, hbox1⟩ := juliaAbel_rate_on_box_beta s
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
  obtain ⟨δ₀₂, C₂, hδ₀₂, _, _, hbox2⟩ := juliaAbel_rate_on_box_beta s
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
      ‖juliaAbel n τ - deriv kneser 1‖ ≤ max C₁ C₂ * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by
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
          ≤ B_T * (max C₁ C₂ * (n : ℝ) ^ (-betaCauchyAbelRate ε)) :=
          mul_le_mul h1 h2 (norm_nonneg _) hB_T.le
      _ = (B_T * max C₁ C₂) * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by ring

/-- **Upgraded Uniform Polynomial Convergence Rate on `[0, 1]` (`> 2.946`):** -/
theorem julia_interval_polynomial_rate_beta {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖juliaEval n (x : ℂ) - P (x : ℂ)‖ ≤ C * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by
  obtain ⟨U, _, _, hIcc, _, C, hC, hbound⟩ := julia_polynomial_rate_beta hε
  exact ⟨C, hC, fun n hn x hx => hbound n hn (x : ℂ) (hIcc x hx)⟩

/-- **Upgraded Polynomial Convergence Rate for Every Fixed Taylor Coefficient (`> 2.946`):** -/
theorem julia_coeff_polynomial_rate_beta (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(juliaPoly n).coeff j - iteratedDeriv j P 0 / (j.factorial : ℂ)‖ ≤
        C * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by
  obtain ⟨U, hU_open, _, hIcc, hU_ball, C, hC, hbound⟩ := julia_polynomial_rate_beta hε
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
  have hf_bound : ∀ w ∈ sphere (0 : ℂ) 1, ‖f w‖ ≤ C * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by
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

private theorem abs_log_sub_log_le_beta {m u v : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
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

private theorem abs_exp_sub_exp_le_beta {M a b : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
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

private theorem iterate_exp_lipschitz_beta (K : ℕ) :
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
            abs_exp_sub_exp_le_beta hu_le hv_le
        _ ≤ Real.exp (Real.exp^[K] 1) * (L * |u - v|) :=
            mul_le_mul_of_nonneg_left (hL_bound K le_rfl u hu v hv) (Real.exp_pos _).le
        _ = L' * |u - v| := by dsimp [L']; ring

/-- **Upgraded Polynomial Convergence Rate for the Inverse Coordinate `root (coord (poly n))` (`> 2.946`):** -/
theorem root_polynomial_rate_beta {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ h ∈ Icc (0 : ℝ) 1,
      |Reconstruction.root (Reconstruction.coord (Reconstruction.poly n)) h -
        Reconstruction.root (fun x => Reconstruction.abel x + 1) h| ≤
        C * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by
  let γ : ℝ := min ε (1 / 2)
  have hγ_pos : 0 < γ := lt_min hε (by norm_num)
  have hγ_le_half : γ ≤ 1 / 2 := min_le_right _ _
  have hγ_le_ε : γ ≤ ε := min_le_left _ _
  obtain ⟨C₀, hC₀, hrate⟩ := julia_interval_polynomial_rate_beta hγ_pos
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
  have htend0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-betaCauchyAbelRate γ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (betaHarmonicRate_pos_of_le_half le_rfl hγ_le_half)).comp
      tendsto_natCast_atTop_atTop
  have hev_f : ∀ᶠ n : ℕ in atTop, C₀ * (n : ℝ) ^ (-betaCauchyAbelRate γ) ≤ m_f / 2 := by
    have h := (htend0.const_mul C₀).eventually (Iio_mem_nhds (by rw [mul_zero]; exact half_pos hm_f))
    exact h.mono fun n hn => hn.le
  have hev_M : ∀ᶠ n : ℕ in atTop, C_mass * (n : ℝ) ^ (-betaCauchyAbelRate γ) ≤ M₁ / 2 := by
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
      |Reconstruction.poly n x - Reconstruction.field x| ≤ C₀ * (n : ℝ) ^ (-betaCauchyAbelRate γ) := by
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
        C_mass * (n : ℝ) ^ (-betaCauchyAbelRate γ) := by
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
          ≤ (C₀ * (n : ℝ) ^ (-betaCauchyAbelRate γ)) / (m_f ^ 2 / 2) :=
          div_le_div₀ (by positivity) (hpoly_diff x hx) (by positivity) hden
      _ = C_mass * (n : ℝ) ^ (-betaCauchyAbelRate γ) := by dsimp [C_mass]; ring
  have hmass_diff (x : ℝ) (hx : x ∈ Reconstruction.J) :
      |Reconstruction.mass (Reconstruction.poly n) x -
        Reconstruction.mass Reconstruction.field x| ≤ C_mass * (n : ℝ) ^ (-betaCauchyAbelRate γ) := by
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
      (a := 0) (b := x) (C := C_mass * (n : ℝ) ^ (-betaCauchyAbelRate γ)) (by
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
        C_coord * (n : ℝ) ^ (-betaCauchyAbelRate γ) := by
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
        2 * M₁ * (C_mass * (n : ℝ) ^ (-betaCauchyAbelRate γ)) := by
      calc
        _ ≤ |(Reconstruction.mass (Reconstruction.poly n) x - Reconstruction.mass Reconstruction.field x) * M₁| +
            |Reconstruction.mass Reconstruction.field x * (M₁ - Reconstruction.mass (Reconstruction.poly n) 1)| :=
            abs_add_le _ _
        _ = |Reconstruction.mass (Reconstruction.poly n) x - Reconstruction.mass Reconstruction.field x| * M₁ +
            |Reconstruction.mass Reconstruction.field x| *
              |Reconstruction.mass (Reconstruction.poly n) 1 - M₁| := by
            rw [abs_mul, abs_mul, abs_of_pos hM1_pos, abs_sub_comm M₁]
        _ ≤ (C_mass * (n : ℝ) ^ (-betaCauchyAbelRate γ)) * M₁ +
            M₁ * (C_mass * (n : ℝ) ^ (-betaCauchyAbelRate γ)) :=
            add_le_add (mul_le_mul_of_nonneg_right (hmass_diff x hx) hM1_pos.le)
              (mul_le_mul (hmass_field_le x hx) hm1_diff (abs_nonneg _) hM1_pos.le)
        _ = 2 * M₁ * (C_mass * (n : ℝ) ^ (-betaCauchyAbelRate γ)) := by ring
    have hden : M₁ ^ 2 / 2 ≤ Reconstruction.mass (Reconstruction.poly n) 1 * M₁ := by
      have := mul_le_mul_of_nonneg_right hm1_lo hM1_pos.le
      linarith [sq M₁]
    calc
      _ ≤ (2 * M₁ * (C_mass * (n : ℝ) ^ (-betaCauchyAbelRate γ))) / (M₁ ^ 2 / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = C_coord * (n : ℝ) ^ (-betaCauchyAbelRate γ) := by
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
  have hle : s₀ * |xn - x0| ≤ C_coord * (n : ℝ) ^ (-betaCauchyAbelRate γ) :=
    hlip.trans (hcoord_diff xn hxn_mem)
  have hγ_bound : |xn - x0| ≤ C_root * (n : ℝ) ^ (-betaCauchyAbelRate γ) := by
    rw [show C_root * (n : ℝ) ^ (-betaCauchyAbelRate γ) = (C_coord * (n : ℝ) ^ (-betaCauchyAbelRate γ)) / s₀ by
      dsimp [C_root]; ring, le_div_iff₀ hs₀, mul_comm]
    exact hle
  have hexp_mono : (n : ℝ) ^ (-betaCauchyAbelRate γ) ≤ (n : ℝ) ^ (-betaCauchyAbelRate ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (by unfold betaCauchyAbelRate betaHarmonicRate; linarith)
  exact hγ_bound.trans (mul_le_mul_of_nonneg_left hexp_mono hC_root.le)

/-- **Upgraded Kneser Real Tetration Polynomial Convergence Rate (`> 2.946`):**
For every compact subset `H ⊆ (-2, ∞)` and every `ε > 0`, there exists `C > 0` such that
eventually `|Reconstruction.Tn n h - Reconstruction.T h| ≤ C * n ^ (-betaCauchyAbelRate ε)`
uniformly for all `h ∈ H`. -/
theorem tetration_polynomial_rate_beta (H : Set ℝ) (hH_comp : IsCompact H)
    (hH_sub : H ⊆ Ioi (-2 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ h ∈ H,
      |Reconstruction.Tn n h - Reconstruction.T h| ≤ C * (n : ℝ) ^ (-betaCauchyAbelRate ε) := by
  let γ : ℝ := min ε (1 / 2)
  have hγ_pos : 0 < γ := lt_min hε (by norm_num)
  have hγ_le_half : γ ≤ 1 / 2 := min_le_right _ _
  have hγ_le_ε : γ ≤ ε := min_le_left _ _
  obtain ⟨C_r, hC_r, hroot_rate⟩ := root_polynomial_rate_beta hγ_pos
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
  obtain ⟨L_exp, hL_exp, hL_bound⟩ := iterate_exp_lipschitz_beta K_max
  let C_H : ℝ := max (m⁻¹ * C_r) (L_exp * C_r)
  have hC_H : 0 < C_H := lt_of_lt_of_le (mul_pos (inv_pos.mpr hm_pos) hC_r) (le_max_left _ _)
  have htend0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-betaCauchyAbelRate γ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (betaHarmonicRate_pos_of_le_half le_rfl hγ_le_half)).comp
      tendsto_natCast_atTop_atTop
  have hev_m : ∀ᶠ n : ℕ in atTop, C_r * (n : ℝ) ^ (-betaCauchyAbelRate γ) ≤ m := by
    have h := (htend0.const_mul C_r).eventually (Iio_mem_nhds (by rw [mul_zero]; exact hm_pos))
    exact h.mono fun n hn => hn.le
  refine ⟨C_H, hC_H, ?_⟩
  filter_upwards [eventually_ge_atTop 1, Reconstruction.eventual_coord, hroot_rate, hev_m]
    with n hn hcoord_n hrr hm_n y hy
  have hexp_mono : (n : ℝ) ^ (-betaCauchyAbelRate γ) ≤ (n : ℝ) ^ (-betaCauchyAbelRate ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (by unfold betaCauchyAbelRate betaHarmonicRate; linarith)
  suffices hγ_bd : |Reconstruction.Tn n y - Reconstruction.T y| ≤ C_H * (n : ℝ) ^ (-betaCauchyAbelRate γ) from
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
          abs_log_sub_log_le_beta hm_pos hr_n_ge (by linarith)
      _ ≤ m⁻¹ * (C_r * (n : ℝ) ^ (-betaCauchyAbelRate γ)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hm_pos.le)
      _ = (m⁻¹ * C_r) * (n : ℝ) ^ (-betaCauchyAbelRate γ) := by ring
      _ ≤ C_H * (n : ℝ) ^ (-betaCauchyAbelRate γ) :=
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
      _ ≤ L_exp * (C_r * (n : ℝ) ^ (-betaCauchyAbelRate γ)) :=
          mul_le_mul_of_nonneg_left (hrr _ hfrac_J) hL_exp.le
      _ = (L_exp * C_r) * (n : ℝ) ^ (-betaCauchyAbelRate γ) := by ring
      _ ≤ C_H * (n : ℝ) ^ (-betaCauchyAbelRate γ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end
end FiniteJulia
