import FiniteJulia.Selection.WeldSystem
import FiniteJulia.Preprint.Geometry
import FiniteJulia.OpenQuestions.RotatedTipCoercivity
import FiniteJulia.OpenQuestions.ExteriorVanishing
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact Scalar Riemann–Hilbert Formula on `∂𝔻` and Miracles 1 & 2

We formalize the exact scalar Riemann–Hilbert representation of the finite Julia
welding quotients on the unit circle `∂𝔻`, together with Miracles 1 and 2:

1. **The Square-Root Factor `rhSqrt` Cut Along `Γ₋`:**
   Using the rotated Möbius map `rhMobius δ w := -weldingMobius δ w`, which maps
   `Γ₋ = {e^{iθ} | θ ∈ [δ, 2π - δ]}` onto `(-∞, 0]` (`Complex.slitPlaneᶜ`) and
   `ℂ \ Γ₋` into `Complex.slitPlane`, we define
   `rhSqrt δ w = (w - conj u) * exp ((log (rhMobius δ w) - (π - δ) * I) / 2)`
   (with value `0` at `w = u`). This function is analytic and nonvanishing on
   `ℂ \ closedGammaMinus δ`, satisfies `(rhSqrt δ w)^2 = edgePoly δ w`,
   `rhSqrt δ w / w → 1` as `w → ∞`, `rhSqrt δ 0 = 1`, and has explicit interior
   and exterior boundary traces `rhSqrtPlus` and `rhSqrtMinus` satisfying
   `S⁻ = S⁺` on `Γ₊` and `S⁻ = -S⁺` on `Γ₋`.

2. **Exact Scalar Riemann–Hilbert Identity (`scalar_rh_formula`):**
   For every `n ≥ 1` and every `w : ℂ` with `‖w‖ ≠ 1`, the welding quotient
   `rhPsi s n w / rhSqrt s.δ w` equals the exact Cauchy integral along `Γ₋` and
   `Γ₊` involving only `exp (-s.X ζ) * juliaEval n (exp (s.X ζ))` on `Γ₋` and
   `juliaEval n (s.X ζ)` on `Γ₊`.

3. **Miracle 1 (`scalar_rh_collapsed_limit` & `juliaLimitField_rh_collapsed`):**
   Replacing `juliaEval n` by any Julia-invariant field `Q` (in particular the
   canonical analytic continuation `juliaLimitField s` of `P`, whose `L¹`
   integrability follows from `uniform_edge_bound_rpow`) collapses both arc
   integrals into the single exterior-trace integral with `rhSqrtMinus`.

4. **Miracle 2 (`koenigs_quotient_analyticAt_tip`, `koenigs_rh_arc_deform`,
   `koenigs_rh_exponential_decay`, `rh_outer_annulus_exponential_decay`):**
   The Koenigs quotient `G_L(s.X w) / deriv s.X w` (and `G_L(s.Y w) / deriv s.Y w`)
   equals the explicit analytic function `koenigsTipQuotient s d w`, which is
   analytic at `s.u` with a simple zero (`deriv = tipLambda⁻¹ ≠ 0`). Deforming
   the local tip U-contour outward to `|ζ| = ρ > 1` proves exact `O(ρ^{-n})`
   exponential decay of the local Koenigs RH contribution.
-/

namespace FiniteJulia
open Bornology Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real Interval
noncomputable section

/-! ## Section 1: The Scalar RH Square-Root Factor Cut Along `Γ₋` -/

/-- The closed negative welding arc `Γ₋ = {e^{iθ} | θ ∈ [δ, 2π - δ]}` on the unit circle. -/
def closedGammaMinus (δ : ℝ) : Set ℂ :=
  (fun θ : ℝ => circleMap 0 1 θ) '' Icc δ (2 * Real.pi - δ)

/-- The Möbius coordinate `q_δ(w) = -weldingMobius δ w = -conj u · (w - u) / (w - conj u)`,
which maps `closedGammaMinus δ` onto `(-∞, 0]` and `ℂ \ closedGammaMinus δ` into `slitPlane`. -/
def rhMobius (δ : ℝ) (w : ℂ) : ℂ := -weldingMobius δ w

/-- The scalar Riemann–Hilbert square root `S(w) = √((w - u)(w - conj u))` cut along `Γ₋`,
normalized so that `rhSqrt δ w / w → 1` as `w → ∞`. -/
def rhSqrt (δ : ℝ) (w : ℂ) : ℂ := by
  classical
  exact if w = weldingUnit δ then 0
    else (w - conj (weldingUnit δ)) *
      Complex.exp ((Complex.log (rhMobius δ w) - ((Real.pi - δ : ℝ) : ℂ) * I) / 2)

/-- Interior analytic continuation of `rhSqrt δ` across `Γ₋`. -/
def rhSqrtInnerExt (δ : ℝ) (w : ℂ) : ℂ :=
  -(w - conj (weldingUnit δ)) *
    Complex.exp ((Complex.log (weldingMobius δ w) + (δ : ℂ) * I) / 2)

/-- Exterior analytic continuation of `rhSqrt δ` across `Γ₋`. -/
def rhSqrtOuterExt (δ : ℝ) (w : ℂ) : ℂ :=
  (w - conj (weldingUnit δ)) *
    Complex.exp ((Complex.log (weldingMobius δ w) + (δ : ℂ) * I) / 2)

/-- Interior boundary value `S⁺(e^{iθ}) = lim_{r ↑ 1} rhSqrt δ (r e^{iθ})`. -/
def rhSqrtPlus (δ : ℝ) (θ : ℝ) : ℂ := by
  classical
  exact if θ ∈ Ioo δ (2 * Real.pi - δ) then rhSqrtInnerExt δ (circleMap 0 1 θ)
    else rhSqrt δ (circleMap 0 1 θ)

/-- Exterior boundary value `S⁻(e^{iθ}) = lim_{R ↓ 1} rhSqrt δ (R e^{iθ})`. -/
def rhSqrtMinus (δ : ℝ) (θ : ℝ) : ℂ := by
  classical
  exact if θ ∈ Ioo δ (2 * Real.pi - δ) then rhSqrtOuterExt δ (circleMap 0 1 θ)
    else rhSqrt δ (circleMap 0 1 θ)

private theorem circleMap_zero_one (θ : ℝ) : circleMap 0 1 θ = Complex.exp ((θ : ℂ) * I) := by
  simp [circleMap]

private theorem circleMap_zero_r (r θ : ℝ) :
    circleMap 0 r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * I) := by
  simp [circleMap]

private theorem norm_circleMap_zero_one (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by
  rw [circleMap_zero_one, Complex.norm_exp_ofReal_mul_I]

private theorem circleMap_eq_weldingUnit (δ : ℝ) :
    circleMap 0 1 δ = weldingUnit δ := by
  rw [circleMap_zero_one, weldingUnit]

private theorem circleMap_eq_conj_weldingUnit (δ : ℝ) :
    circleMap 0 1 (-δ) = conj (weldingUnit δ) := by
  rw [circleMap_zero_one, weldingUnit_conj, ofReal_neg, neg_mul]

private theorem circleMap_two_pi_sub_eq_conj_weldingUnit (δ : ℝ) :
    circleMap 0 1 (2 * Real.pi - δ) = conj (weldingUnit δ) := by
  rw [circleMap_zero_one, weldingUnit_conj]
  have h : ((2 * Real.pi - δ : ℝ) : ℂ) * I = -(δ : ℂ) * I + 2 * Real.pi * I := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem weldingUnit_ne_conj {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    weldingUnit δ ≠ conj (weldingUnit δ) := by
  intro he
  have him := congrArg Complex.im he
  rw [conj_im, weldingUnit_im] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi hδ hπ]

private theorem weldingUnit_mem_closedGammaMinus {δ : ℝ} (hπ : δ < Real.pi) :
    weldingUnit δ ∈ closedGammaMinus δ :=
  ⟨δ, ⟨le_rfl, by linarith⟩, circleMap_eq_weldingUnit δ⟩

private theorem conj_weldingUnit_mem_closedGammaMinus {δ : ℝ} (hπ : δ < Real.pi) :
    conj (weldingUnit δ) ∈ closedGammaMinus δ :=
  ⟨2 * Real.pi - δ, ⟨by linarith, le_rfl⟩, circleMap_two_pi_sub_eq_conj_weldingUnit δ⟩

private theorem closedGammaMinus_isClosed (δ : ℝ) : IsClosed (closedGammaMinus δ) :=
  (isCompact_Icc.image (continuous_circleMap 0 1)).isClosed

private theorem sin_half_sub_identity (a b : ℝ) :
    Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      Complex.exp ((((a + b) / 2 : ℝ) : ℂ) * I) * (2 * I * (Real.sin ((a - b) / 2) : ℂ)) := by
  have h1 : (a : ℂ) * I = (((a + b) / 2 : ℝ) : ℂ) * I + (((a - b) / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have h2 : (b : ℂ) * I = (((a + b) / 2 : ℝ) : ℂ) * I + -((((a - b) / 2 : ℝ) : ℂ) * I) := by
    push_cast; ring
  have hsin : Complex.exp ((((a - b) / 2 : ℝ) : ℂ) * I) -
      Complex.exp (-((((a - b) / 2 : ℝ) : ℂ) * I)) = 2 * I * (Real.sin ((a - b) / 2) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    field_simp [I_ne_zero]
    linear_combination (Complex.exp ((((a - b) / 2 : ℝ) : ℂ) * I) -
      Complex.exp (-((((a - b) / 2 : ℝ) : ℂ) * I))) * hI2
  rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub, hsin]

/-- Exact trigonometric formula for `weldingMobius δ` on the unit circle `e^{iθ}`. -/
theorem weldingMobius_circleMap (δ θ : ℝ) :
    weldingMobius δ (circleMap 0 1 θ) =
      ((Real.sin ((θ - δ) / 2) / Real.sin ((θ + δ) / 2) : ℝ) : ℂ) := by
  have hnum : conj (weldingUnit δ) * circleMap 0 1 θ - 1 =
      Complex.exp ((((θ - δ) / 2 : ℝ) : ℂ) * I) * (2 * I * (Real.sin ((θ - δ) / 2) : ℂ)) := by
    have h0 := sin_half_sub_identity (θ - δ) 0
    simp only [sub_zero, add_zero, ofReal_zero, zero_mul, Complex.exp_zero] at h0
    rw [← h0, weldingUnit_conj, circleMap_zero_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hden : circleMap 0 1 θ - conj (weldingUnit δ) =
      Complex.exp ((((θ - δ) / 2 : ℝ) : ℂ) * I) * (2 * I * (Real.sin ((θ + δ) / 2) : ℂ)) := by
    have h0 := sin_half_sub_identity θ (-δ)
    rw [show θ + -δ = θ - δ by ring, show θ - -δ = θ + δ by ring] at h0
    rw [circleMap_zero_one, weldingUnit_conj, show -(δ : ℂ) * I = ((-δ : ℝ) : ℂ) * I by push_cast; ring]
    exact h0
  rw [weldingMobius, hnum, hden, ← mul_assoc _ (2 * I), ← mul_assoc _ (2 * I)]
  have hfac : Complex.exp ((((θ - δ) / 2 : ℝ) : ℂ) * I) * (2 * I) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero two_ne_zero I_ne_zero)
  rw [mul_div_mul_left _ _ hfac, Complex.ofReal_div]

/-- On `Γ₊` (`θ ∈ (-δ, δ)`), `weldingMobius δ (e^{iθ})` is a strictly negative real number. -/
theorem weldingMobius_circleMap_neg_on_gammaPlus {δ θ : ℝ} (hπ : δ < Real.pi)
    (hθ : θ ∈ Ioo (-δ) δ) :
    (weldingMobius δ (circleMap 0 1 θ)).im = 0 ∧ (weldingMobius δ (circleMap 0 1 θ)).re < 0 := by
  have h1 : 0 < Real.sin ((θ + δ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, hπ])
  have h2 : Real.sin ((θ - δ) / 2) < 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := (δ - θ) / 2) (by linarith [hθ.2]) (by linarith [hθ.1, hπ])
    have heq : (θ - δ) / 2 = -((δ - θ) / 2) := by ring
    rw [heq, Real.sin_neg]
    linarith
  rw [weldingMobius_circleMap, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_neg_of_neg_of_pos h2 h1⟩

/-- On `Γ₋` (`θ ∈ (δ, 2π - δ)`), `weldingMobius δ (e^{iθ})` is a strictly positive real number. -/
theorem weldingMobius_circleMap_pos_on_gammaMinus {δ θ : ℝ} (hδ : 0 < δ)
    (hθ : θ ∈ Ioo δ (2 * Real.pi - δ)) :
    (weldingMobius δ (circleMap 0 1 θ)).im = 0 ∧ 0 < (weldingMobius δ (circleMap 0 1 θ)).re := by
  have h1 : 0 < Real.sin ((θ + δ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, hδ]) (by linarith [hθ.2])
  have h2 : 0 < Real.sin ((θ - δ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, hδ])
  rw [weldingMobius_circleMap, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_pos h2 h1⟩

/-- For every `w ∉ closedGammaMinus δ`, `rhMobius δ w` lies in `Complex.slitPlane`. -/
theorem rhMobius_mem_slitPlane {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ}
    (hw : w ∉ closedGammaMinus δ) : rhMobius δ w ∈ slitPlane := by
  have hw_ne_conj : w ≠ conj (weldingUnit δ) := fun he =>
    hw (he ▸ conj_weldingUnit_mem_closedGammaMinus hπ)
  by_cases hnorm : ‖w‖ = 1
  · have hw0 : w ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ zero_lt_one)
    let θ := Complex.arg w
    have hθ_eq : circleMap 0 1 θ = w := by
      rw [circleMap_zero_one]
      have := Complex.exp_log hw0
      rw [Complex.log, hnorm, Real.log_one, ofReal_zero, zero_add] at this
      exact this
    have hθ_range : θ ∈ Ioo (-δ) δ := by
      by_contra hnot
      have harg_lo := Complex.neg_pi_lt_arg w
      have harg_hi := Complex.arg_le_pi w
      rcases le_or_gt δ θ with hge | hlt
      · exact hw ⟨θ, ⟨hge, by linarith⟩, hθ_eq⟩
      · have hle : θ ≤ -δ := by
          by_contra hgt
          push_neg at hgt
          exact hnot ⟨hgt, hlt⟩
        refine hw ⟨θ + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only
        rw [circleMap_zero_one, show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * Real.pi * I by
          push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, ← circleMap_zero_one, hθ_eq]
    have hneg := weldingMobius_circleMap_neg_on_gammaPlus hπ hθ_range
    rw [hθ_eq] at hneg
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [rhMobius, neg_re]; linarith [hneg.2]))
  · apply Complex.mem_slitPlane_iff.mpr
    right
    rw [rhMobius, neg_im, weldingMobius_im]
    have hsin : Real.sin δ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hδ hπ).ne'
    have hnsq : Complex.normSq (w - conj (weldingUnit δ)) ≠ 0 :=
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr hw_ne_conj)).ne'
    have hsub : 1 - ‖w‖ ^ 2 ≠ 0 := by
      intro hz
      have h1 : ‖w‖ ^ 2 = 1 ^ 2 := by linarith
      exact hnorm ((sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp h1)
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hsin hsub) hnsq)

/-- Exact square identity: `(rhSqrt δ w) ^ 2 = edgePoly δ w` for ALL `w : ℂ`. -/
theorem rhSqrt_sq (δ : ℝ) (w : ℂ) : rhSqrt δ w ^ 2 = edgePoly δ w := by
  classical
  by_cases h1 : w = weldingUnit δ
  · subst h1
    simp [rhSqrt, edgePoly]
  by_cases h2 : w = conj (weldingUnit δ)
  · subst h2
    simp [rhSqrt, edgePoly]
  rw [rhSqrt, if_neg h1, mul_pow, ← Complex.exp_nat_mul]
  have hmul2 : (2 : ℕ) * ((Complex.log (rhMobius δ w) - ((Real.pi - δ : ℝ) : ℂ) * I) / 2) =
      Complex.log (rhMobius δ w) - ((Real.pi - δ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hmul2, Complex.exp_sub]
  have hhc : conj (weldingUnit δ) * weldingUnit δ = 1 := by
    rw [mul_comm, Complex.mul_conj', weldingUnit_norm, ofReal_one, one_pow]
  have hnum : conj (weldingUnit δ) * w - 1 = conj (weldingUnit δ) * (w - weldingUnit δ) := by
    rw [mul_sub, hhc]
  have hmob : rhMobius δ w = -(conj (weldingUnit δ) * (w - weldingUnit δ)) / (w - conj (weldingUnit δ)) := by
    rw [rhMobius, weldingMobius, hnum, neg_div]
  have hmob_ne : rhMobius δ w ≠ 0 := by
    rw [hmob]
    have hc_ne : conj (weldingUnit δ) ≠ 0 := norm_ne_zero_iff.mp
      (by rw [norm_conj, weldingUnit_norm]; exact one_ne_zero)
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc_ne (sub_ne_zero.mpr h1))) (sub_ne_zero.mpr h2)
  rw [Complex.exp_log hmob_ne]
  have hexp_pid : Complex.exp (((Real.pi - δ : ℝ) : ℂ) * I) = -conj (weldingUnit δ) := by
    rw [show ((Real.pi - δ : ℝ) : ℂ) * I = (Real.pi : ℂ) * I + (-(δ : ℂ) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, ← weldingUnit_conj]
    ring
  rw [hexp_pid, hmob, edgePoly]
  have hc_ne : conj (weldingUnit δ) ≠ 0 := norm_ne_zero_iff.mp
    (by rw [norm_conj, weldingUnit_norm]; exact one_ne_zero)
  have hden : w - conj (weldingUnit δ) ≠ 0 := sub_ne_zero.mpr h2
  field_simp [hc_ne, hden]

theorem rhSqrt_norm (δ : ℝ) (w : ℂ) : ‖rhSqrt δ w‖ = Real.sqrt ‖edgePoly δ w‖ := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity)
  · rw [Real.sq_sqrt (norm_nonneg _), ← norm_pow, rhSqrt_sq]
  · rw [Real.sq_sqrt (norm_nonneg _), ← norm_pow, rhSqrt_sq]

theorem rhSqrt_ne_zero {δ : ℝ} {w : ℂ} (hw₁ : w ≠ weldingUnit δ) (hw₂ : w ≠ conj (weldingUnit δ)) :
    rhSqrt δ w ≠ 0 := by
  intro hz
  have h := rhSqrt_sq δ w
  rw [hz, zero_pow two_ne_zero] at h
  exact edgePoly_ne_zero hw₁ hw₂ h.symm

theorem rhMobius_analyticAt {δ : ℝ} {w : ℂ} (hw : w ≠ conj (weldingUnit δ)) :
    AnalyticAt ℂ (rhMobius δ) w :=
  (((analyticAt_const.fun_mul analyticAt_id).fun_sub analyticAt_const).div
    (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr hw)).neg

/-- `rhSqrt δ` is analytic at every point of `ℂ \ closedGammaMinus δ`. -/
theorem rhSqrt_analyticAt {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ}
    (hw : w ∉ closedGammaMinus δ) : AnalyticAt ℂ (rhSqrt δ) w := by
  have hwu : w ≠ weldingUnit δ := fun he => hw (he ▸ weldingUnit_mem_closedGammaMinus hπ)
  have hwuc : w ≠ conj (weldingUnit δ) := fun he =>
    hw (he ▸ conj_weldingUnit_mem_closedGammaMinus hπ)
  have hslit := rhMobius_mem_slitPlane hδ hπ hw
  have hbase : AnalyticAt ℂ (fun z => (z - conj (weldingUnit δ)) *
      Complex.exp ((Complex.log (rhMobius δ z) - ((Real.pi - δ : ℝ) : ℂ) * I) / 2)) w :=
    (analyticAt_id.fun_sub analyticAt_const).fun_mul
      (analyticAt_cexp.comp'
        ((((analyticAt_clog hslit).comp' (rhMobius_analyticAt hwuc)).fun_sub
          analyticAt_const).div analyticAt_const two_ne_zero))
  apply hbase.congr
  filter_upwards [isOpen_ne.mem_nhds hwu] with z hz
  classical
  exact (if_neg hz).symm

/-- Normalization at infinity: `rhSqrt δ w / w → 1` as `w → ∞`. -/
theorem rhSqrt_div_id_tendsto_one {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    Tendsto (fun w : ℂ => rhSqrt δ w / w) (cobounded ℂ) (𝓝 1) := by
  have hmob : Tendsto (rhMobius δ) (cobounded ℂ) (𝓝 (-conj (weldingUnit δ))) := by
    rw [Metric.cobounded_eq_cocompact]
    exact (weldingMobius_tendsto_infinity δ).neg
  have hlim_eq : -conj (weldingUnit δ) = Complex.exp (((Real.pi - δ : ℝ) : ℂ) * I) := by
    rw [show ((Real.pi - δ : ℝ) : ℂ) * I = (Real.pi : ℂ) * I + (-(δ : ℂ) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, ← weldingUnit_conj]
    ring
  have hlim_slit : -conj (weldingUnit δ) ∈ slitPlane := by
    rw [hlim_eq, Complex.mem_slitPlane_iff]
    right
    rw [Complex.exp_ofReal_mul_I_im]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hlog_val : Complex.log (-conj (weldingUnit δ)) = ((Real.pi - δ : ℝ) : ℂ) * I := by
    rw [hlim_eq, Complex.log_exp]
    · simp only [mul_I_im, ofReal_re]; linarith
    · simp only [mul_I_im, ofReal_re]; linarith
  have hexp_lim : Tendsto
      (fun w : ℂ => Complex.exp ((Complex.log (rhMobius δ w) - ((Real.pi - δ : ℝ) : ℂ) * I) / 2))
      (cobounded ℂ) (𝓝 1) := by
    have h1 := ((analyticAt_clog hlim_slit).continuousAt.tendsto.comp hmob).sub_const
      (((Real.pi - δ : ℝ) : ℂ) * I)
    rw [hlog_val, sub_self] at h1
    simpa only [zero_div, Complex.exp_zero] using (h1.div_const (2 : ℂ)).cexp
  have hlin : Tendsto (fun w : ℂ => (w - conj (weldingUnit δ)) / w) (cobounded ℂ) (𝓝 1) := by
    have h1 : Tendsto (fun w : ℂ => (1 : ℂ) - conj (weldingUnit δ) * w⁻¹) (cobounded ℂ) (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv₀_cobounded (α := ℂ)))
    apply h1.congr'
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with w hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp hw
    field_simp [hw0]
  have hprod := hlin.mul hexp_lim
  rw [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with w hw
  have hwu : w ≠ weldingUnit δ := fun he => hw.ne' (he ▸ weldingUnit_norm δ)
  classical
  simp only [rhSqrt, if_neg hwu, mul_div_right_comm]

theorem rhSqrt_at_zero {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) : rhSqrt δ 0 = 1 := by
  classical
  have h0u : (0 : ℂ) ≠ weldingUnit δ := fun he =>
    one_ne_zero ((weldingUnit_norm δ).symm.trans (he ▸ norm_zero))
  rw [rhSqrt, if_neg h0u, rhMobius, weldingMobius_at_zero]
  have heq : -weldingUnit δ = Complex.exp (((δ - Real.pi : ℝ) : ℂ) * I) := by
    rw [show ((δ - Real.pi : ℝ) : ℂ) * I = (δ : ℂ) * I - (Real.pi : ℂ) * I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I, ← weldingUnit]
    ring
  rw [heq, Complex.log_exp (by simp only [mul_I_im, ofReal_re]; linarith)
    (by simp only [mul_I_im, ofReal_re]; linarith)]
  rw [show (((δ - Real.pi : ℝ) : ℂ) * I - ((Real.pi - δ : ℝ) : ℂ) * I) / 2 =
      ((δ - Real.pi : ℝ) : ℂ) * I by push_cast; ring, ← heq]
  have hhc : conj (weldingUnit δ) * weldingUnit δ = 1 := by
    rw [mul_comm, Complex.mul_conj', weldingUnit_norm, ofReal_one, one_pow]
  linear_combination hhc

private theorem log_neg_of_im_pos {v : ℂ} (hv : 0 < v.im) :
    Complex.log (-v) = Complex.log v - (Real.pi : ℂ) * I := by
  have hv0 : v ≠ 0 := fun he => hv.ne' (he ▸ zero_im)
  have harg_pos : 0 < v.arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hv.le) fun h =>
      hv.ne' (Complex.arg_eq_zero_iff.mp h.symm).2
  have harg_lt : v.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hv.ne')
  have hexp : Complex.exp (Complex.log v - (Real.pi : ℂ) * I) = -v := by
    rw [Complex.exp_sub, Complex.exp_log hv0, Complex.exp_pi_mul_I, div_neg_eq_neg_div, div_one]
  rw [← hexp, Complex.log_exp]
  · simp only [sub_im, log_im, mul_I_im, ofReal_re]; linarith
  · simp only [sub_im, log_im, mul_I_im, ofReal_re]; linarith

private theorem log_neg_of_im_neg {v : ℂ} (hv : v.im < 0) :
    Complex.log (-v) = Complex.log v + (Real.pi : ℂ) * I := by
  have hv0 : v ≠ 0 := fun he => hv.ne (he ▸ zero_im)
  have harg_neg : v.arg < 0 := Complex.arg_neg_iff.mpr hv
  have harg_gt : -Real.pi < v.arg := Complex.neg_pi_lt_arg v
  have hexp : Complex.exp (Complex.log v + (Real.pi : ℂ) * I) = -v := by
    rw [Complex.exp_add, Complex.exp_log hv0, Complex.exp_pi_mul_I, mul_neg_one]
  rw [← hexp, Complex.log_exp]
  · simp only [add_im, log_im, mul_I_im, ofReal_re]; linarith
  · simp only [add_im, log_im, mul_I_im, ofReal_re]; linarith

theorem rhSqrtOuterExt_eq_neg_innerExt (δ : ℝ) (w : ℂ) :
    rhSqrtOuterExt δ w = -rhSqrtInnerExt δ w := by
  unfold rhSqrtOuterExt rhSqrtInnerExt
  ring

/-- Inside the unit disk `‖w‖ < 1`, `rhSqrt δ` coincides with `rhSqrtInnerExt δ`. -/
theorem rhSqrt_eq_innerExt {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ} (hw : ‖w‖ < 1) :
    rhSqrt δ w = rhSqrtInnerExt δ w := by
  classical
  have hwu : w ≠ weldingUnit δ := fun he => hw.ne (he ▸ weldingUnit_norm δ)
  have hwuc : w ≠ conj (weldingUnit δ) := fun he => hw.ne (he ▸ (norm_conj _).trans (weldingUnit_norm δ))
  have him : 0 < (weldingMobius δ w).im := by
    rw [weldingMobius_im]
    apply div_pos
    · exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hδ hπ)
        (sub_pos.mpr (by nlinarith [norm_nonneg w]))
    · exact Complex.normSq_pos.mpr (sub_ne_zero.mpr hwuc)
  rw [rhSqrt, if_neg hwu, rhMobius, log_neg_of_im_pos him, rhSqrtInnerExt]
  have hsplit : (Complex.log (weldingMobius δ w) - (Real.pi : ℂ) * I - ((Real.pi - δ : ℝ) : ℂ) * I) / 2 =
      (Complex.log (weldingMobius δ w) + (δ : ℂ) * I) / 2 - (Real.pi : ℂ) * I := by
    push_cast; ring
  rw [hsplit, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

/-- Outside the unit disk `1 < ‖w‖`, `rhSqrt δ` coincides with `rhSqrtOuterExt δ`. -/
theorem rhSqrt_eq_outerExt {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ} (hw : 1 < ‖w‖) :
    rhSqrt δ w = rhSqrtOuterExt δ w := by
  classical
  have hwu : w ≠ weldingUnit δ := fun he => hw.ne' (he ▸ weldingUnit_norm δ)
  have hwuc : w ≠ conj (weldingUnit δ) := fun he => hw.ne' (he ▸ (norm_conj _).trans (weldingUnit_norm δ))
  have him : (weldingMobius δ w).im < 0 := by
    rw [weldingMobius_im]
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi hδ hπ)
        (sub_neg.mpr (by nlinarith [norm_nonneg w]))
    · exact Complex.normSq_pos.mpr (sub_ne_zero.mpr hwuc)
  rw [rhSqrt, if_neg hwu, rhMobius, log_neg_of_im_neg him, rhSqrtOuterExt]
  have hsplit : (Complex.log (weldingMobius δ w) + (Real.pi : ℂ) * I - ((Real.pi - δ : ℝ) : ℂ) * I) / 2 =
      (Complex.log (weldingMobius δ w) + (δ : ℂ) * I) / 2 := by
    push_cast; ring
  rw [hsplit]

theorem rhSqrtInnerExt_analyticAt_gammaMinus {δ θ : ℝ} (hδ : 0 < δ)
    (hθ : θ ∈ Ioo δ (2 * Real.pi - δ)) :
    AnalyticAt ℂ (rhSqrtInnerExt δ) (circleMap 0 1 θ) := by
  have hpos := weldingMobius_circleMap_pos_on_gammaMinus hδ hθ
  have hslit : weldingMobius δ (circleMap 0 1 θ) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hpos.2)
  have hne : circleMap 0 1 θ ≠ conj (weldingUnit δ) := by
    intro he
    rw [he, weldingMobius, sub_self, div_zero, zero_re] at hpos
    exact lt_irrefl _ hpos.2
  have hmob : AnalyticAt ℂ (weldingMobius δ) (circleMap 0 1 θ) :=
    (rhMobius_analyticAt hne).neg.congr (Eventually.of_forall fun w => by simp [rhMobius])
  exact (analyticAt_id.fun_sub analyticAt_const).neg.fun_mul
    (analyticAt_cexp.comp'
      ((((analyticAt_clog hslit).comp' hmob).fun_add analyticAt_const).div
        analyticAt_const two_ne_zero))

theorem rhSqrtOuterExt_analyticAt_gammaMinus {δ θ : ℝ} (hδ : 0 < δ)
    (hθ : θ ∈ Ioo δ (2 * Real.pi - δ)) :
    AnalyticAt ℂ (rhSqrtOuterExt δ) (circleMap 0 1 θ) := by
  have h := (rhSqrtInnerExt_analyticAt_gammaMinus hδ hθ).neg
  exact h.congr (Eventually.of_forall fun w => by
    change -rhSqrtInnerExt δ w = rhSqrtOuterExt δ w
    exact (rhSqrtOuterExt_eq_neg_innerExt δ w).symm)

theorem rhSqrtMinus_eq_neg_plus_on_gammaMinus {δ θ : ℝ} (hθ : θ ∈ Ioo δ (2 * Real.pi - δ)) :
    rhSqrtMinus δ θ = -rhSqrtPlus δ θ := by
  classical
  rw [rhSqrtMinus, rhSqrtPlus, if_pos hθ, if_pos hθ, rhSqrtOuterExt_eq_neg_innerExt]

theorem rhSqrtMinus_eq_plus_on_gammaPlus {δ θ : ℝ} (hθ : θ ∈ Ioo (-δ) δ) :
    rhSqrtMinus δ θ = rhSqrtPlus δ θ := by
  classical
  have hnot : θ ∉ Ioo δ (2 * Real.pi - δ) := fun h => not_lt_of_ge h.1.le hθ.2
  rw [rhSqrtMinus, rhSqrtPlus, if_neg hnot, if_neg hnot]

theorem circleMap_not_mem_closedGammaMinus {δ θ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    (hθ : θ ∈ Ioo (-δ) δ) : circleMap 0 1 θ ∉ closedGammaMinus δ := by
  rintro ⟨φ, hφ, heq⟩
  dsimp only at heq
  rw [circleMap_zero_one, circleMap_zero_one, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hk' : φ = θ + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp only [add_im, mul_im, ofReal_re, ofReal_im, intCast_re, intCast_im, zero_mul,
      re_ofNat, im_ofNat, mul_zero, I_re, I_im, mul_one, add_zero, mul_re, sub_zero] at this
    linarith
  have hk_lo : -(1 : ℝ) < (k : ℝ) := by
    have : (k : ℝ) * (2 * Real.pi) = φ - θ := by linarith
    have : -2 * Real.pi < (k : ℝ) * (2 * Real.pi) := by linarith [hφ.1, hθ.2, hδ, hπ]
    nlinarith [Real.pi_pos]
  have hk_hi : (k : ℝ) < 1 := by
    have : (k : ℝ) * (2 * Real.pi) = φ - θ := by linarith
    have : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hφ.2, hθ.1, hδ, hπ]
    nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_lo
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_hi
    omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at hk'
  linarith [hφ.1, hθ.2]

/-- Radial interior boundary limit: `rhSqrt δ (r e^{iθ}) → rhSqrtPlus δ θ` as `r ↑ 1`. -/
theorem rhSqrt_tendsto_plus {δ θ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    (hθ : θ ∈ Ioo (-δ) δ ∪ Ioo δ (2 * Real.pi - δ)) :
    Tendsto (fun r : ℝ => rhSqrt δ (circleMap 0 r θ)) (𝓝[<] 1) (𝓝 (rhSqrtPlus δ θ)) := by
  have hrad : Tendsto (fun r : ℝ => circleMap 0 r θ) (𝓝[<] 1) (𝓝 (circleMap 0 1 θ)) := by
    have hc : Continuous (fun r : ℝ => circleMap 0 r θ) := by
      simp only [circleMap_zero_r]; fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rcases hθ with hplus | hminus
  · have hnot : θ ∉ Ioo δ (2 * Real.pi - δ) := fun h => not_lt_of_ge h.1.le hplus.2
    classical
    rw [rhSqrtPlus, if_neg hnot]
    exact (rhSqrt_analyticAt hδ hπ (circleMap_not_mem_closedGammaMinus hδ hπ hplus)).continuousAt.tendsto.comp hrad
  · classical
    rw [rhSqrtPlus, if_pos hminus]
    have ht := (rhSqrtInnerExt_analyticAt_gammaMinus hδ hminus).continuousAt.tendsto.comp hrad
    apply ht.congr'
    filter_upwards [eventually_mem_nhdsWithin (s := Iio (1 : ℝ)),
      nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r hr hr0
    have hr1 : ‖circleMap 0 r θ‖ < 1 := by
      rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg (le_of_lt hr0),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr
    exact (rhSqrt_eq_innerExt hδ hπ hr1).symm

/-- Radial exterior boundary limit: `rhSqrt δ (R e^{iθ}) → rhSqrtMinus δ θ` as `R ↓ 1`. -/
theorem rhSqrt_tendsto_minus {δ θ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    (hθ : θ ∈ Ioo (-δ) δ ∪ Ioo δ (2 * Real.pi - δ)) :
    Tendsto (fun r : ℝ => rhSqrt δ (circleMap 0 r θ)) (𝓝[>] 1) (𝓝 (rhSqrtMinus δ θ)) := by
  have hrad : Tendsto (fun r : ℝ => circleMap 0 r θ) (𝓝[>] 1) (𝓝 (circleMap 0 1 θ)) := by
    have hc : Continuous (fun r : ℝ => circleMap 0 r θ) := by
      simp only [circleMap_zero_r]; fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rcases hθ with hplus | hminus
  · have hnot : θ ∉ Ioo δ (2 * Real.pi - δ) := fun h => not_lt_of_ge h.1.le hplus.2
    classical
    rw [rhSqrtMinus, if_neg hnot]
    exact (rhSqrt_analyticAt hδ hπ (circleMap_not_mem_closedGammaMinus hδ hπ hplus)).continuousAt.tendsto.comp hrad
  · classical
    rw [rhSqrtMinus, if_pos hminus]
    have ht := (rhSqrtOuterExt_analyticAt_gammaMinus hδ hminus).continuousAt.tendsto.comp hrad
    apply ht.congr'
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))] with r hr
    have hr1 : 1 < ‖circleMap 0 r θ‖ := by
      rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg (zero_lt_one.trans hr).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr
    exact (rhSqrt_eq_outerExt hδ hπ hr1).symm

theorem rhSqrtPlus_sq {δ θ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    (hθ : θ ∈ Ioo (-δ) δ ∪ Ioo δ (2 * Real.pi - δ)) :
    rhSqrtPlus δ θ ^ 2 = edgePoly δ (circleMap 0 1 θ) := by
  have h1 := (rhSqrt_tendsto_plus hδ hπ hθ).pow 2
  have h2 : Tendsto (fun r : ℝ => edgePoly δ (circleMap 0 r θ)) (𝓝[<] 1)
      (𝓝 (edgePoly δ (circleMap 0 1 θ))) := by
    have hc : Continuous (fun r : ℝ => edgePoly δ (circleMap 0 r θ)) := by
      unfold edgePoly; simp only [circleMap_zero_r]; fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1' : Tendsto (fun r : ℝ => edgePoly δ (circleMap 0 r θ)) (𝓝[<] 1)
      (𝓝 (rhSqrtPlus δ θ ^ 2)) :=
    h1.congr' (Eventually.of_forall fun r => rhSqrt_sq δ (circleMap 0 r θ))
  exact tendsto_nhds_unique h1' h2

theorem rhSqrtMinus_sq {δ θ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    (hθ : θ ∈ Ioo (-δ) δ ∪ Ioo δ (2 * Real.pi - δ)) :
    rhSqrtMinus δ θ ^ 2 = edgePoly δ (circleMap 0 1 θ) := by
  rcases hθ with hplus | hminus
  · rw [rhSqrtMinus_eq_plus_on_gammaPlus hplus]
    exact rhSqrtPlus_sq hδ hπ (Or.inl hplus)
  · rw [rhSqrtMinus_eq_neg_plus_on_gammaMinus hminus, neg_sq]
    exact rhSqrtPlus_sq hδ hπ (Or.inr hminus)

theorem rhSqrtPlus_norm {δ θ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    (hθ : θ ∈ Ioo (-δ) δ ∪ Ioo δ (2 * Real.pi - δ)) :
    ‖rhSqrtPlus δ θ‖ = Real.sqrt ‖edgePoly δ (circleMap 0 1 θ)‖ := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity)
  · rw [Real.sq_sqrt (norm_nonneg _), ← norm_pow, rhSqrtPlus_sq hδ hπ hθ]
  · rw [Real.sq_sqrt (norm_nonneg _), ← norm_pow, rhSqrtPlus_sq hδ hπ hθ]

theorem rhSqrtMinus_norm {δ θ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    (hθ : θ ∈ Ioo (-δ) δ ∪ Ioo δ (2 * Real.pi - δ)) :
    ‖rhSqrtMinus δ θ‖ = Real.sqrt ‖edgePoly δ (circleMap 0 1 θ)‖ := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity)
  · rw [Real.sq_sqrt (norm_nonneg _), ← norm_pow, rhSqrtMinus_sq hδ hπ hθ]
  · rw [Real.sq_sqrt (norm_nonneg _), ← norm_pow, rhSqrtMinus_sq hδ hπ hθ]

/-- Explicit closed-form formula for `rhSqrtPlus δ θ` on `Γ₋`. -/
theorem rhSqrtPlus_eq_explicit {δ θ : ℝ} (hδ : 0 < δ)
    (hθ : θ ∈ Ioo δ (2 * Real.pi - δ)) :
    rhSqrtPlus δ θ = -2 * I * Complex.exp (((θ / 2 : ℝ) : ℂ) * I) *
      ((Real.sqrt (Real.sin ((θ - δ) / 2) * Real.sin ((θ + δ) / 2)) : ℝ) : ℂ) := by
  classical
  have hs1 : 0 < Real.sin ((θ + δ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, hδ]) (by linarith [hθ.2])
  have hs2 : 0 < Real.sin ((θ - δ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, hδ])
  rw [rhSqrtPlus, if_pos hθ, rhSqrtInnerExt, weldingMobius_circleMap]
  have hlog : Complex.log ((Real.sin ((θ - δ) / 2) / Real.sin ((θ + δ) / 2) : ℝ) : ℂ) =
      (Real.log (Real.sin ((θ - δ) / 2) / Real.sin ((θ + δ) / 2)) : ℂ) :=
    (Complex.ofReal_log (div_pos hs2 hs1).le).symm
  rw [hlog]
  have hden : circleMap 0 1 θ - conj (weldingUnit δ) =
      Complex.exp ((((θ - δ) / 2 : ℝ) : ℂ) * I) * (2 * I * (Real.sin ((θ + δ) / 2) : ℂ)) := by
    have h0 := sin_half_sub_identity θ (-δ)
    rw [show θ + -δ = θ - δ by ring, show θ - -δ = θ + δ by ring] at h0
    rw [circleMap_zero_one, weldingUnit_conj, show -(δ : ℂ) * I = ((-δ : ℝ) : ℂ) * I by push_cast; ring]
    exact h0
  rw [hden]
  have hexp_split :
      Complex.exp (((Real.log (Real.sin ((θ - δ) / 2) / Real.sin ((θ + δ) / 2)) : ℂ) + (δ : ℂ) * I) / 2) =
      ((Real.sqrt (Real.sin ((θ - δ) / 2) / Real.sin ((θ + δ) / 2)) : ℝ) : ℂ) *
        Complex.exp (((δ / 2 : ℝ) : ℂ) * I) := by
    rw [add_div, Complex.exp_add]
    congr 1
    · rw [show (Real.log (Real.sin ((θ - δ) / 2) / Real.sin ((θ + δ) / 2)) : ℂ) / 2 =
          ((Real.log (Real.sin ((θ - δ) / 2) / Real.sin ((θ + δ) / 2)) / 2 : ℝ) : ℂ) by
          push_cast; rfl, ← Complex.ofReal_exp, Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos (div_pos hs2 hs1), div_eq_mul_inv, one_div]
    · congr 1; push_cast; ring
  rw [hexp_split]
  have hcomb : Complex.exp ((((θ - δ) / 2 : ℝ) : ℂ) * I) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsqrt : Real.sin ((θ + δ) / 2) * Real.sqrt (Real.sin ((θ - δ) / 2) / Real.sin ((θ + δ) / 2)) =
      Real.sqrt (Real.sin ((θ - δ) / 2) * Real.sin ((θ + δ) / 2)) := by
    rw [Real.sqrt_div hs2.le, Real.sqrt_mul hs2.le, ← mul_div_assoc,
      mul_comm (Real.sin ((θ + δ) / 2)), mul_div_assoc, Real.div_sqrt]
  calc
    -(Complex.exp ((((θ - δ) / 2 : ℝ) : ℂ) * I) * (2 * I * (Real.sin ((θ + δ) / 2) : ℂ))) *
        (((Real.sqrt (Real.sin ((θ - δ) / 2) / Real.sin ((θ + δ) / 2)) : ℝ) : ℂ) *
          Complex.exp (((δ / 2 : ℝ) : ℂ) * I))
      = -2 * I * (Complex.exp ((((θ - δ) / 2 : ℝ) : ℂ) * I) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I)) *
          ((Real.sin ((θ + δ) / 2) * Real.sqrt (Real.sin ((θ - δ) / 2) / Real.sin ((θ + δ) / 2)) : ℝ) : ℂ) := by
        push_cast; ring
    _ = -2 * I * Complex.exp (((θ / 2 : ℝ) : ℂ) * I) *
          ((Real.sqrt (Real.sin ((θ - δ) / 2) * Real.sin ((θ + δ) / 2)) : ℝ) : ℂ) := by
        rw [hcomb, hsqrt]

/-! ## Section 2: Arc Seam Matching, Global Derivative Bounds, and Edge-Weight Integrability -/

private theorem circleMap_ne_tips {δ θ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    (hθ : θ ∈ Ioo (-δ) δ ∪ Ioo δ (2 * Real.pi - δ)) :
    circleMap 0 1 θ ≠ weldingUnit δ ∧ circleMap 0 1 θ ≠ conj (weldingUnit δ) := by
  have hsub (φ : ℝ) (hφ : φ ∈ Ioo (-δ) δ ∪ Ioo δ (2 * Real.pi - δ)) (α : ℝ)
      (hα : α ∈ ({δ, -δ, 2 * Real.pi - δ} : Set ℝ)) :
      circleMap 0 1 φ ≠ circleMap 0 1 α := by
    intro heq
    rw [circleMap_zero_one, circleMap_zero_one, Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    have hk' : φ = α + (k : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simp only [add_im, mul_im, ofReal_re, ofReal_im, intCast_re, intCast_im, zero_mul,
        re_ofNat, im_ofNat, mul_zero, I_re, I_im, mul_one, add_zero, mul_re, sub_zero] at this
      linarith
    have hdiff_ne : φ ≠ α := by
      rcases hφ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hα with rfl | rfl | rfl <;> linarith
    have hk0 : k ≠ 0 := by
      intro h0; subst h0; simp at hk'; exact hdiff_ne hk'
    have hlow : -2 * Real.pi < φ - α := by
      rcases hφ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hα with rfl | rfl | rfl <;> linarith
    have hhigh : φ - α < 2 * Real.pi := by
      rcases hφ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hα with rfl | rfl | rfl <;> linarith
    have hk_lo : (-1 : ℤ) < k := by
      have : -(1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hk_hi : k < (1 : ℤ) := by
      have : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    omega
  exact ⟨by rw [← circleMap_eq_weldingUnit]; exact hsub θ hθ δ (by simp),
    by rw [← circleMap_eq_conj_weldingUnit]; exact hsub θ hθ (-δ) (by simp)⟩

private theorem not_eventuallyEq_exp_comp_of_deriv_ne {f : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hfd : deriv f p ≠ 0) :
    ¬ (f =ᶠ[𝓝 p] fun z => Complex.exp (f z)) := by
  intro heq
  have hd : deriv f =ᶠ[𝓝 p] fun z => Complex.exp (f z) * deriv f z := by
    filter_upwards [heq.eventually_nhds, hf.eventually_analyticAt] with z hz hfz
    have h1 := Filter.EventuallyEq.deriv_eq hz
    have h2 := ((Complex.hasDerivAt_exp (f z)).comp z hfz.differentiableAt.hasDerivAt).deriv
    exact h1.trans h2
  have h1 : f =ᶠ[𝓝 p] fun _ => (1 : ℂ) := by
    filter_upwards [heq, hd, hf.deriv.continuousAt.eventually_ne hfd] with z hze hzd hzn
    have : Complex.exp (f z) = 1 := mul_right_cancel₀ hzn (by rw [one_mul]; exact hzd.symm)
    exact hze.trans this
  have h0 : deriv f p = 0 := by
    rw [h1.deriv_eq, deriv_const]
  exact hfd h0

/-- On `Γ₋`, `s.Y = s.X` in an exterior neighborhood of every point `e^{iθ}`, and
`exp (s.X (e^{iθ})) ∈ liveCore s.X`. -/
theorem seam_match_gammaMinus (s : WeldSystem) {θ : ℝ}
    (hθ : θ ∈ Ioo s.δ (2 * Real.pi - s.δ)) :
    (∀ᶠ w in 𝓝 (circleMap 0 1 θ), 1 ≤ ‖w‖ → s.Y w = s.X w) ∧
    Complex.exp (s.X (circleMap 0 1 θ)) ∈ liveCore s.X := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  let ζ := circleMap 0 1 θ
  have hζn : ‖ζ‖ = 1 := norm_circleMap_zero_one θ
  obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ (Or.inr hθ)
  have hR := s.charts.regular s.strip
  have hX := hR.xin ζ hζn.le hζu hζuc
  rcases (s.charts.strict_match_circle s.strip ζ hζn hζu hζuc).2 with h1 | ⟨h2, _⟩
  · exact h1
  · exfalso
    rcases le_or_gt 0 ζ.im with him | him
    · have hre := (weldingMobius_circleMap_pos_on_gammaMinus hδ hθ).2
      have hcont : ContinuousAt (fun w => (weldingMobius s.δ w).re) ζ :=
        continuous_re.continuousAt.comp (weldingMobius_analyticAt hδ hπ him).continuousAt
      have heq_arc : ∀ᶠ w in 𝓝 ζ, 0 ≤ w.im → ‖w‖ = 1 → s.X w = Complex.exp (s.X w) := by
        filter_upwards [h2, hcont.eventually (lt_mem_nhds hre)] with w hw2 hwre hwi hwn
        have hY1 : s.Y w = s.X w := by
          rw [s.charts.yu w hwi hwn.ge, s.charts.xu w hwi hwn.le]
          exact (s.charts.lift.seam_pos hwi hwn hwre).choose_spec.2.2
        exact hY1.symm.trans (hw2 hwn.ge)
      exact not_eventuallyEq_exp_comp_of_deriv_ne hX.1 hX.2
        (upper_arc_identity hζn him hX.1 (analyticAt_cexp.comp hX.1) heq_arc)
    · have hθ' : 2 * Real.pi - θ ∈ Ioo s.δ (2 * Real.pi - s.δ) :=
        ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      have hconj_eq : conj ζ = circleMap 0 1 (2 * Real.pi - θ) := by
        rw [show ζ = circleMap 0 1 θ from rfl, circleMap_zero_one, circleMap_zero_one,
          ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        have : ((2 * Real.pi - θ : ℝ) : ℂ) * I = (θ : ℂ) * -I + 2 * Real.pi * I := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hre : 0 < (weldingMobius s.δ (conj ζ)).re := by
        rw [hconj_eq]; exact (weldingMobius_circleMap_pos_on_gammaMinus hδ hθ').2
      have hc_im : 0 ≤ (conj ζ).im := by rw [conj_im]; linarith
      have hcont : ContinuousAt (fun w => (weldingMobius s.δ (conj w)).re) ζ :=
        continuous_re.continuousAt.comp
          ((weldingMobius_analyticAt hδ hπ hc_im).continuousAt.comp continuous_conj.continuousAt)
      have heq_arc : ∀ᶠ w in 𝓝 ζ, w.im ≤ 0 → ‖w‖ = 1 → s.X w = Complex.exp (s.X w) := by
        filter_upwards [h2, hcont.eventually (lt_mem_nhds hre)] with w hw2 hwre hwi hwn
        have hY1 : s.Y (conj w) = s.X (conj w) := by
          rw [s.charts.yu (conj w) (by rw [conj_im]; linarith) (by rw [norm_conj, hwn]),
            s.charts.xu (conj w) (by rw [conj_im]; linarith) (by rw [norm_conj, hwn])]
          exact (s.charts.lift.seam_pos (by rw [conj_im]; linarith) (by rwa [norm_conj]) hwre).choose_spec.2.2
        have hYw : s.Y w = s.X w := (starRingEnd ℂ).injective (by
          rw [← s.charts.ys w hwn.ge, ← s.charts.xs w hwn.le]; exact hY1)
        exact hYw.symm.trans (hw2 hwn.ge)
      exact not_eventuallyEq_exp_comp_of_deriv_ne hX.1 hX.2
        (lower_arc_identity hζn him.le hX.1 (analyticAt_cexp.comp hX.1) heq_arc)

/-- On `Γ₊`, `s.Y = exp ∘ s.X` in an exterior neighborhood of every point `e^{iθ}`, and
`s.X (e^{iθ}) ∈ liveCore s.X`. -/
theorem seam_match_gammaPlus (s : WeldSystem) {θ : ℝ}
    (hθ : θ ∈ Ioo (-s.δ) s.δ) :
    (∀ᶠ w in 𝓝 (circleMap 0 1 θ), 1 ≤ ‖w‖ → s.Y w = Complex.exp (s.X w)) ∧
    s.X (circleMap 0 1 θ) ∈ liveCore s.X := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  let ζ := circleMap 0 1 θ
  have hζn : ‖ζ‖ = 1 := norm_circleMap_zero_one θ
  obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ (Or.inl hθ)
  have hR := s.charts.regular s.strip
  have hX := hR.xin ζ hζn.le hζu hζuc
  rcases (s.charts.strict_match_circle s.strip ζ hζn hζu hζuc).2 with ⟨h1, _⟩ | h2
  · exfalso
    rcases le_or_gt 0 ζ.im with him | him
    · have hre := (weldingMobius_circleMap_neg_on_gammaPlus hπ hθ).2
      have hcont : ContinuousAt (fun w => (weldingMobius s.δ w).re) ζ :=
        continuous_re.continuousAt.comp (weldingMobius_analyticAt hδ hπ him).continuousAt
      have heq_arc : ∀ᶠ w in 𝓝 ζ, 0 ≤ w.im → ‖w‖ = 1 → s.X w = Complex.exp (s.X w) := by
        filter_upwards [h1, hcont.eventually (gt_mem_nhds hre)] with w hw1 hwre hwi hwn
        have hY1 : s.Y w = Complex.exp (s.X w) := by
          rw [s.charts.yu w hwi hwn.ge, s.charts.xu w hwi hwn.le]
          exact (s.charts.lift.seam_neg hwi hwn hwre).choose_spec.2.2
        exact (hw1 hwn.ge).symm.trans hY1
      exact not_eventuallyEq_exp_comp_of_deriv_ne hX.1 hX.2
        (upper_arc_identity hζn him hX.1 (analyticAt_cexp.comp hX.1) heq_arc)
    · have hθ' : -θ ∈ Ioo (-s.δ) s.δ := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      have hconj_eq : conj ζ = circleMap 0 1 (-θ) := by
        rw [show ζ = circleMap 0 1 θ from rfl, circleMap_zero_one, circleMap_zero_one,
          ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ofReal_neg]
        ring_nf
      have hre : (weldingMobius s.δ (conj ζ)).re < 0 := by
        rw [hconj_eq]; exact (weldingMobius_circleMap_neg_on_gammaPlus hπ hθ').2
      have hc_im : 0 ≤ (conj ζ).im := by rw [conj_im]; linarith
      have hcont : ContinuousAt (fun w => (weldingMobius s.δ (conj w)).re) ζ :=
        continuous_re.continuousAt.comp
          ((weldingMobius_analyticAt hδ hπ hc_im).continuousAt.comp continuous_conj.continuousAt)
      have heq_arc : ∀ᶠ w in 𝓝 ζ, w.im ≤ 0 → ‖w‖ = 1 → s.X w = Complex.exp (s.X w) := by
        filter_upwards [h1, hcont.eventually (gt_mem_nhds hre)] with w hw1 hwre hwi hwn
        have hY1 : s.Y (conj w) = Complex.exp (s.X (conj w)) := by
          rw [s.charts.yu (conj w) (by rw [conj_im]; linarith) (by rw [norm_conj, hwn]),
            s.charts.xu (conj w) (by rw [conj_im]; linarith) (by rw [norm_conj, hwn])]
          exact (s.charts.lift.seam_neg (by rw [conj_im]; linarith) (by rwa [norm_conj]) hwre).choose_spec.2.2
        have hYw : s.Y w = Complex.exp (s.X w) := (starRingEnd ℂ).injective (by
          rw [← s.charts.ys w hwn.ge, ← Complex.exp_conj, ← s.charts.xs w hwn.le]; exact hY1)
        exact (hw1 hwn.ge).symm.trans hYw
      exact not_eventuallyEq_exp_comp_of_deriv_ne hX.1 hX.2
        (lower_arc_identity hζn him.le hX.1 (analyticAt_cexp.comp hX.1) heq_arc)
  · exact h2

theorem deriv_Y_tendsto_gammaMinus (s : WeldSystem) {θ : ℝ}
    (hθ : θ ∈ Ioo s.δ (2 * Real.pi - s.δ)) :
    Tendsto (fun r : ℝ => deriv s.Y (circleMap 0 r θ)) (𝓝[>] 1)
      (𝓝 (deriv s.X (circleMap 0 1 θ))) := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  let ζ := circleMap 0 1 θ
  obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ (Or.inr hθ)
  have hX := (s.charts.regular s.strip).xin ζ (norm_circleMap_zero_one θ).le hζu hζuc
  have hmatch := (seam_match_gammaMinus s hθ).1
  have hrad : Tendsto (fun r : ℝ => circleMap 0 r θ) (𝓝[>] 1) (𝓝 ζ) := by
    have hc : Continuous (fun r : ℝ => circleMap 0 r θ) := by
      simp only [circleMap_zero_r]; fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ => deriv s.X (circleMap 0 r θ)) (𝓝[>] 1) (𝓝 (deriv s.X ζ)) :=
    hX.1.deriv.continuousAt.tendsto.comp hrad
  apply hlim.congr'
  filter_upwards [hrad.eventually hmatch.eventually_nhds,
    eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))] with r hr_nhds hr1
  have hnorm : 1 < ‖circleMap 0 r θ‖ := by
    rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg (zero_lt_one.trans hr1).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have heq : s.Y =ᶠ[𝓝 (circleMap 0 r θ)] s.X := by
    filter_upwards [hr_nhds, continuous_norm.continuousAt.eventually (lt_mem_nhds hnorm)] with z hz hz1
    exact hz hz1.le
  exact heq.deriv_eq.symm

theorem deriv_Y_tendsto_gammaPlus (s : WeldSystem) {θ : ℝ}
    (hθ : θ ∈ Ioo (-s.δ) s.δ) :
    Tendsto (fun r : ℝ => deriv s.Y (circleMap 0 r θ)) (𝓝[>] 1)
      (𝓝 (Complex.exp (s.X (circleMap 0 1 θ)) * deriv s.X (circleMap 0 1 θ))) := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  let ζ := circleMap 0 1 θ
  obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ (Or.inl hθ)
  have hX := (s.charts.regular s.strip).xin ζ (norm_circleMap_zero_one θ).le hζu hζuc
  have hmatch := (seam_match_gammaPlus s hθ).1
  have hrad : Tendsto (fun r : ℝ => circleMap 0 r θ) (𝓝[>] 1) (𝓝 ζ) := by
    have hc : Continuous (fun r : ℝ => circleMap 0 r θ) := by
      simp only [circleMap_zero_r]; fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ => Complex.exp (s.X (circleMap 0 r θ)) *
      deriv s.X (circleMap 0 r θ)) (𝓝[>] 1) (𝓝 (Complex.exp (s.X ζ) * deriv s.X ζ)) :=
    ((hX.1.continuousAt.cexp).mul hX.1.deriv.continuousAt).tendsto.comp hrad
  apply hlim.congr'
  filter_upwards [hrad.eventually hmatch.eventually_nhds,
    hrad.eventually hX.1.eventually_analyticAt,
    eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))] with r hr_nhds hr_ana hr1
  have hnorm : 1 < ‖circleMap 0 r θ‖ := by
    rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg (zero_lt_one.trans hr1).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have heq : s.Y =ᶠ[𝓝 (circleMap 0 r θ)] fun z => Complex.exp (s.X z) := by
    filter_upwards [hr_nhds, continuous_norm.continuousAt.eventually (lt_mem_nhds hnorm)] with z hz hz1
    exact hz hz1.le
  have hd := ((Complex.hasDerivAt_exp (s.X (circleMap 0 r θ))).comp (circleMap 0 r θ)
    hr_ana.differentiableAt.hasDerivAt).deriv
  exact (heq.deriv_eq.trans hd).symm

/-- Global uniform bound on `‖(deriv s.X w)⁻¹‖` across the closed unit disk away from the tips. -/
theorem exists_bound_inv_deriv_X (s : WeldSystem) :
    ∃ M : ℝ, 0 < M ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ s.u → w ≠ conj s.u →
      ‖(deriv s.X w)⁻¹‖ ≤ M := by
  classical
  have hR := s.charts.regular s.strip
  let g (w : ℂ) : ℂ := if w = s.u ∨ w = conj s.u then 0 else (deriv s.X w)⁻¹
  have hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1) := by
    intro p hp
    have hpn : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp hp
    by_cases htip : p = s.u ∨ p = conj s.u
    · have hp_mem : p ∈ ({s.u, conj s.u} : Set ℂ) := by
        rcases htip with rfl | rfl <;> simp
      have hxt := hR.xtip p hp_mem
      have hgp : g p = 0 := if_pos htip
      rw [ContinuousWithinAt, hgp]
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hxt' := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hxt ε hε)
      filter_upwards [hxt'.filter_mono nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin (s := closedBall (0 : ℂ) 1)] with w hw hwb
      by_cases hwt : w = s.u ∨ w = conj s.u
      · simp only [g, if_pos hwt, dist_self]; exact hε
      · have hwp : w ≠ p := by
          rcases htip with rfl | rfl
          · exact fun h => hwt (Or.inl h)
          · exact fun h => hwt (Or.inr h)
        simpa only [g, if_neg hwt] using hw ⟨mem_closedBall_zero_iff.mp hwb, hwp⟩
    · push_neg at htip
      have hX := hR.xin p hpn htip.1 htip.2
      have hca : ContinuousAt (fun w => (deriv s.X w)⁻¹) p :=
        hX.1.deriv.continuousAt.inv₀ hX.2
      have heq : g =ᶠ[𝓝 p] fun w => (deriv s.X w)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds htip.1, isOpen_ne.mem_nhds htip.2] with w hw1 hw2
        simp only [g, if_neg (not_or.mpr ⟨hw1, hw2⟩)]
      exact (hca.congr heq.symm).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg_cont
  refine ⟨max M 1, lt_max_of_lt_right one_pos, fun w hw hwu hwuc => ?_⟩
  have h := hM w (mem_closedBall_zero_iff.mpr hw)
  simp only [g, if_neg (not_or.mpr ⟨hwu, hwuc⟩)] at h
  exact h.trans (le_max_left _ _)

/-- Global uniform bound on `‖(deriv s.Y w)⁻¹‖` on the exterior annulus `1 < ‖w‖ ≤ 2`. -/
theorem exists_bound_inv_deriv_Y (s : WeldSystem) :
    ∃ M : ℝ, 0 < M ∧ ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ 2 → ‖(deriv s.Y w)⁻¹‖ ≤ M := by
  classical
  have hR := s.charts.regular s.strip
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  let A : Set ℂ := {w : ℂ | 1 ≤ ‖w‖} ∩ closedBall (0 : ℂ) 2
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : ℂ) 2).inter_left (isClosed_le continuous_const continuous_norm)
  -- Local boundedness around every point `p ∈ A`
  have hloc (p : ℂ) (hp : p ∈ A) :
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ w ∈ ball p r, 1 < ‖w‖ → ‖(deriv s.Y w)⁻¹‖ ≤ C := by
    by_cases hp1 : 1 < ‖p‖
    · have hY := hR.yout p hp1
      have hcont : ContinuousAt (fun w => ‖(deriv s.Y w)⁻¹‖) p :=
        (hY.1.deriv.continuousAt.inv₀ hY.2).norm
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        (hcont.eventually (ge_mem_nhds (lt_add_one ‖(deriv s.Y p)⁻¹‖)))
      exact ⟨r, hr, ‖(deriv s.Y p)⁻¹‖ + 1, by positivity, fun w hw _ => hball hw⟩
    · have hpn : ‖p‖ = 1 := le_antisymm (le_of_not_gt hp1) hp.1
      by_cases htip : p = s.u ∨ p = conj s.u
      · have hp_mem : p ∈ ({s.u, conj s.u} : Set ℂ) := by
          rcases htip with rfl | rfl <;> simp
        have hyt := hR.ytip p hp_mem
        have hev := eventually_nhdsWithin_iff.mp
          (hyt.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using one_pos : ‖(0 : ℂ)‖ < 1)))
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
        exact ⟨r, hr, 1, zero_le_one, fun w hw hw1 => (hball hw hw1).le⟩
      · push_neg at htip
        have hX := hR.xin p hpn.le htip.1 htip.2
        rcases (s.charts.strict_match_circle s.strip p hpn htip.1 htip.2).2 with ⟨hm, _⟩ | ⟨hm, _⟩
        · have hcont : ContinuousAt (fun w => ‖(deriv s.X w)⁻¹‖) p :=
            (hX.1.deriv.continuousAt.inv₀ hX.2).norm
          obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
            (hm.eventually_nhds.and (hcont.eventually (ge_mem_nhds (lt_add_one ‖(deriv s.X p)⁻¹‖))))
          refine ⟨r, hr, ‖(deriv s.X p)⁻¹‖ + 1, by positivity, fun w hw hw1 => ?_⟩
          have heq : s.Y =ᶠ[𝓝 w] s.X := by
            filter_upwards [(hball hw).1,
              continuous_norm.continuousAt.eventually (lt_mem_nhds hw1)] with z hz hz1
            exact hz hz1.le
          rw [heq.deriv_eq]
          exact (hball hw).2
        · have hcont : ContinuousAt (fun w => ‖(Complex.exp (s.X w) * deriv s.X w)⁻¹‖) p :=
            ((hX.1.continuousAt.cexp.mul hX.1.deriv.continuousAt).inv₀
              (mul_ne_zero (Complex.exp_ne_zero _) hX.2)).norm
          obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
            (hm.eventually_nhds.and (hX.1.eventually_analyticAt.and
              (hcont.eventually (ge_mem_nhds (lt_add_one ‖(Complex.exp (s.X p) * deriv s.X p)⁻¹‖)))))
          refine ⟨r, hr, ‖(Complex.exp (s.X p) * deriv s.X p)⁻¹‖ + 1, by positivity,
            fun w hw hw1 => ?_⟩
          have heq : s.Y =ᶠ[𝓝 w] fun z => Complex.exp (s.X z) := by
            filter_upwards [(hball hw).1,
              continuous_norm.continuousAt.eventually (lt_mem_nhds hw1)] with z hz hz1
            exact hz hz1.le
          have hd : deriv (fun z => Complex.exp (s.X z)) w = Complex.exp (s.X w) * deriv s.X w :=
            ((Complex.hasDerivAt_exp (s.X w)).comp w
              (hball hw).2.1.differentiableAt.hasDerivAt).deriv
          rw [heq.deriv_eq, hd]
          exact (hball hw).2.2
  choose r hr C hC hball using fun (p : A) => hloc p.1 p.2
  obtain ⟨t, ht⟩ := hA_comp.elim_finite_subcover (fun p : A => ball p.1 (r p))
    (fun _ => isOpen_ball) (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hr ⟨p, hp⟩)⟩)
  refine ⟨(∑ i ∈ t, C i) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hC i) one_pos, fun w hw1 hw2 => ?_⟩
  obtain ⟨i, hit, hwi⟩ := mem_iUnion₂.mp (ht ⟨hw1.le, mem_closedBall_zero_iff.mpr hw2⟩)
  exact (hball i w hwi hw1).trans
    ((Finset.single_le_sum (fun j _ => hC j) hit).trans (le_add_of_nonneg_right zero_le_one))

/-- Elementary radial-to-circle distance bound: for `r ≥ 0`,
`‖r e^{iθ} - e^{iα}‖² = (r - 1)² + r ‖e^{iθ} - e^{iα}‖² ≥ r ‖e^{iθ} - e^{iα}‖²`. -/
theorem norm_circleMap_sub_ge {r θ α : ℝ} (hr : 0 ≤ r) :
    Real.sqrt r * ‖circleMap 0 1 θ - circleMap 0 1 α‖ ≤
      ‖circleMap 0 r θ - circleMap 0 1 α‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt hr]
  have h1 (s : ℝ) : ‖circleMap 0 s θ - circleMap 0 1 α‖ ^ 2 =
      s ^ 2 + 1 - 2 * s * Real.cos (θ - α) := by
    rw [circleMap_zero_r, circleMap_zero_one, Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, sub_im, mul_im, add_zero]
    rw [Real.cos_sub]
    have hcs1 := Real.cos_sq_add_sin_sq θ
    have hcs2 := Real.cos_sq_add_sin_sq α
    nlinarith only [hcs1, hcs2]
  have h2 : ‖circleMap 0 1 θ - circleMap 0 1 α‖ ^ 2 =
      2 - 2 * Real.cos (θ - α) := by
    have := h1 1
    linarith [this]
  rw [h1 r, h2]
  nlinarith [sq_nonneg (r - 1)]

theorem norm_edgePoly_circleMap_ge {δ r θ : ℝ} (hr : 0 ≤ r) :
    r * ‖edgePoly δ (circleMap 0 1 θ)‖ ≤ ‖edgePoly δ (circleMap 0 r θ)‖ := by
  rw [edgePoly, edgePoly, norm_mul, norm_mul, ← circleMap_eq_conj_weldingUnit,
    ← circleMap_eq_weldingUnit]
  have h1 := norm_circleMap_sub_ge (r := r) (θ := θ) (α := δ) hr
  have h2 := norm_circleMap_sub_ge (r := r) (θ := θ) (α := -δ) hr
  have hmul := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  calc
    r * (‖circleMap 0 1 θ - circleMap 0 1 δ‖ * ‖circleMap 0 1 θ - circleMap 0 1 (-δ)‖)
      = (Real.sqrt r * ‖circleMap 0 1 θ - circleMap 0 1 δ‖) *
        (Real.sqrt r * ‖circleMap 0 1 θ - circleMap 0 1 (-δ)‖) := by
          rw [mul_mul_mul_comm, Real.mul_self_sqrt hr]
    _ ≤ _ := hmul

theorem norm_edgePoly_circleMap_eq (δ θ : ℝ) :
    ‖edgePoly δ (circleMap 0 1 θ)‖ =
      4 * |Real.sin ((θ - δ) / 2)| * |Real.sin ((θ + δ) / 2)| := by
  rw [edgePoly, norm_mul, ← circleMap_eq_conj_weldingUnit, ← circleMap_eq_weldingUnit,
    circleMap_zero_one, circleMap_zero_one, circleMap_zero_one,
    sin_half_sub_identity θ δ, sin_half_sub_identity θ (-δ)]
  rw [show θ - -δ = θ + δ by ring]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  ring

private theorem sin_lower_jordan {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) :
    (2 / Real.pi) * min t (Real.pi - t) ≤ Real.sin t := by
  rcases le_total t (Real.pi / 2) with h | h
  · rw [min_eq_left (by linarith)]
    exact Real.mul_le_sin ht0 h
  · rw [min_eq_right (by linarith), ← Real.sin_pi_sub]
    exact Real.mul_le_sin (by linarith) (by linarith)

/-- For any exponent `p ∈ [0, 1)`, `‖edgePoly δ (circleMap 0 1 θ)‖ ^ (-p)` is
`IntervalIntegrable` on `(-δ)..(2π - δ)`. -/
theorem intervalIntegrable_edgePoly_rpow {δ p : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IntervalIntegrable (fun θ : ℝ => ‖edgePoly δ (circleMap 0 1 θ)‖ ^ (-p))
      volume (-δ) (2 * Real.pi - δ) := by
  have hc_ep : Continuous (fun θ : ℝ => ‖edgePoly δ (circleMap 0 1 θ)‖) := by
    unfold edgePoly; simp only [circleMap_zero_one]; fun_prop
  have hmeas : AEStronglyMeasurable (fun θ : ℝ => ‖edgePoly δ (circleMap 0 1 θ)‖ ^ (-p)) volume :=
    (hc_ep.measurable.pow_const (-p)).aestronglyMeasurable
  -- Helper: if `c * d(θ) ≤ ‖edgePoly δ (e^{iθ})‖` on `Ioo a b` with `0 < c`, then integrable
  have hpiece_right (a b c : ℝ) (hab : a ≤ b) (hc : 0 < c)
      (hlow : ∀ θ ∈ Ioo a b, c * (θ - a) ≤ ‖edgePoly δ (circleMap 0 1 θ)‖) :
      IntervalIntegrable (fun θ : ℝ => ‖edgePoly δ (circleMap 0 1 θ)‖ ^ (-p)) volume a b := by
    have hdom : IntervalIntegrable (fun θ : ℝ => c ^ (-p) * (θ - a) ^ (-p)) volume a b := by
      have hr : IntervalIntegrable (fun x : ℝ => x ^ (-p)) volume (a - a) (b - a) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa only [sub_add_cancel] using (hr.comp_sub_right a).const_mul (c ^ (-p))
    refine hdom.mono_fun' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton b))]
      with θ hθ hθb
    rw [uIoc_of_le hab] at hθ
    have hθ_oo : θ ∈ Ioo a b := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθb⟩
    have hpos1 : 0 < c * (θ - a) := mul_pos hc (sub_pos.mpr hθ_oo.1)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc
      ‖edgePoly δ (circleMap 0 1 θ)‖ ^ (-p) ≤ (c * (θ - a)) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hpos1 (hlow θ hθ_oo) (neg_nonpos.mpr hp0)
      _ = c ^ (-p) * (θ - a) ^ (-p) := Real.mul_rpow hc.le (sub_pos.mpr hθ_oo.1).le
  have hpiece_left (a b c : ℝ) (hab : a ≤ b) (hc : 0 < c)
      (hlow : ∀ θ ∈ Ioo a b, c * (b - θ) ≤ ‖edgePoly δ (circleMap 0 1 θ)‖) :
      IntervalIntegrable (fun θ : ℝ => ‖edgePoly δ (circleMap 0 1 θ)‖ ^ (-p)) volume a b := by
    have hdom : IntervalIntegrable (fun θ : ℝ => c ^ (-p) * (b - θ) ^ (-p)) volume a b := by
      have hr : IntervalIntegrable (fun x : ℝ => x ^ (-p)) volume (b - b) (b - a) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hsub : IntervalIntegrable (fun θ : ℝ => c ^ (-p) * (b - θ) ^ (-p)) volume b a := by
        simpa only [sub_self, sub_zero, sub_sub_cancel] using (hr.comp_sub_left b).const_mul (c ^ (-p))
      exact hsub.symm
    refine hdom.mono_fun' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton b))]
      with θ hθ hθb
    rw [uIoc_of_le hab] at hθ
    have hθ_oo : θ ∈ Ioo a b := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθb⟩
    have hpos1 : 0 < c * (b - θ) := mul_pos hc (sub_pos.mpr hθ_oo.2)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc
      ‖edgePoly δ (circleMap 0 1 θ)‖ ^ (-p) ≤ (c * (b - θ)) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hpos1 (hlow θ hθ_oo) (neg_nonpos.mpr hp0)
      _ = c ^ (-p) * (b - θ) ^ (-p) := Real.mul_rpow hc.le (sub_pos.mpr hθ_oo.2).le
  -- Constant lower bounds for the nonvanishing sine factor on each sub-interval
  have hmin_pos1 : 0 < min (δ / 2) (Real.pi - δ) := lt_min (by linarith) (by linarith)
  have hmin_pos2 : 0 < min ((Real.pi - δ) / 2) δ := lt_min (by linarith) hδ
  have h1 : IntervalIntegrable (fun θ : ℝ => ‖edgePoly δ (circleMap 0 1 θ)‖ ^ (-p)) volume (-δ) 0 := by
    apply hpiece_right (-δ) 0 (4 * ((2 / Real.pi) * min (δ / 2) (Real.pi - δ)) * (1 / Real.pi))
      (by linarith) (by positivity)
    intro θ hθ
    rw [norm_edgePoly_circleMap_eq]
    have hs1 : (2 / Real.pi) * min (δ / 2) (Real.pi - δ) ≤ |Real.sin ((θ - δ) / 2)| := by
      have heq : |Real.sin ((θ - δ) / 2)| = Real.sin ((δ - θ) / 2) := by
        rw [show (θ - δ) / 2 = -((δ - θ) / 2) by ring, Real.sin_neg, abs_neg,
          abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2, hδ]) (by linarith [hθ.1, hπ]))]
      rw [heq]
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
        (sin_lower_jordan (by linarith [hθ.2, hδ]) (by linarith [hθ.1, hπ]))
      exact le_min (le_trans (min_le_left _ _) (by linarith [hθ.2]))
        (le_trans (min_le_right _ _) (by linarith [hθ.1]))
    have hs2 : (1 / Real.pi) * (θ - -δ) ≤ |Real.sin ((θ + δ) / 2)| := by
      have hsp : 0 < Real.sin ((θ + δ) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, hπ])
      rw [abs_of_pos hsp]
      have hj := Real.mul_le_sin (x := (θ + δ) / 2) (by linarith [hθ.1]) (by linarith [hθ.2, hπ])
      linarith [show (2 / Real.pi) * ((θ + δ) / 2) = (1 / Real.pi) * (θ - -δ) by ring]
    have hmul := mul_le_mul hs1 hs2 (mul_nonneg (by positivity) (by linarith [hθ.1])) (abs_nonneg _)
    nlinarith [abs_nonneg (Real.sin ((θ - δ) / 2)), abs_nonneg (Real.sin ((θ + δ) / 2))]
  have h2 : IntervalIntegrable (fun θ : ℝ => ‖edgePoly δ (circleMap 0 1 θ)‖ ^ (-p)) volume 0 δ := by
    apply hpiece_left 0 δ (4 * (1 / Real.pi) * ((2 / Real.pi) * min (δ / 2) (Real.pi - δ)))
      hδ.le (by positivity)
    intro θ hθ
    rw [norm_edgePoly_circleMap_eq]
    have hs1 : (1 / Real.pi) * (δ - θ) ≤ |Real.sin ((θ - δ) / 2)| := by
      have heq : |Real.sin ((θ - δ) / 2)| = Real.sin ((δ - θ) / 2) := by
        rw [show (θ - δ) / 2 = -((δ - θ) / 2) by ring, Real.sin_neg, abs_neg,
          abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1, hπ]))]
      rw [heq]
      have hj := Real.mul_le_sin (x := (δ - θ) / 2) (by linarith [hθ.2]) (by linarith [hθ.1, hπ])
      linarith [show (2 / Real.pi) * ((δ - θ) / 2) = (1 / Real.pi) * (δ - θ) by ring]
    have hs2 : (2 / Real.pi) * min (δ / 2) (Real.pi - δ) ≤ |Real.sin ((θ + δ) / 2)| := by
      have hsp : 0 < Real.sin ((θ + δ) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, hδ]) (by linarith [hθ.2, hπ])
      rw [abs_of_pos hsp]
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
        (sin_lower_jordan (by linarith [hθ.1, hδ]) (by linarith [hθ.2, hπ]))
      exact le_min (le_trans (min_le_left _ _) (by linarith [hθ.1]))
        (le_trans (min_le_right _ _) (by linarith [hθ.2]))
    have hmul := mul_le_mul hs1 hs2 (mul_nonneg (by positivity) (by linarith [hθ.1])) (abs_nonneg _)
    nlinarith [abs_nonneg (Real.sin ((θ - δ) / 2)), abs_nonneg (Real.sin ((θ + δ) / 2))]
  have h3 : IntervalIntegrable (fun θ : ℝ => ‖edgePoly δ (circleMap 0 1 θ)‖ ^ (-p)) volume δ Real.pi := by
    apply hpiece_right δ Real.pi (4 * (1 / Real.pi) * ((2 / Real.pi) * min ((Real.pi - δ) / 2) δ))
      hπ.le (by positivity)
    intro θ hθ
    rw [norm_edgePoly_circleMap_eq]
    have hs1 : (1 / Real.pi) * (θ - δ) ≤ |Real.sin ((θ - δ) / 2)| := by
      have hsp : 0 < Real.sin ((θ - δ) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, hδ])
      rw [abs_of_pos hsp]
      have hj := Real.mul_le_sin (x := (θ - δ) / 2) (by linarith [hθ.1]) (by linarith [hθ.2, hδ])
      linarith [show (2 / Real.pi) * ((θ - δ) / 2) = (1 / Real.pi) * (θ - δ) by ring]
    have hs2 : (2 / Real.pi) * min ((Real.pi - δ) / 2) δ ≤ |Real.sin ((θ + δ) / 2)| := by
      have hsp : 0 < Real.sin ((θ + δ) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, hδ]) (by linarith [hθ.2, hπ])
      rw [abs_of_pos hsp]
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
        (sin_lower_jordan (by linarith [hθ.1, hδ]) (by linarith [hθ.2, hπ]))
      exact le_min (le_trans (min_le_right _ _) (by linarith [hθ.1]))
        (le_trans (min_le_left _ _) (by linarith [hθ.2]))
    have hmul := mul_le_mul hs1 hs2 (mul_nonneg (by positivity) (by linarith [hθ.1])) (abs_nonneg _)
    nlinarith [abs_nonneg (Real.sin ((θ - δ) / 2)), abs_nonneg (Real.sin ((θ + δ) / 2))]
  have h4 : IntervalIntegrable (fun θ : ℝ => ‖edgePoly δ (circleMap 0 1 θ)‖ ^ (-p))
      volume Real.pi (2 * Real.pi - δ) := by
    apply hpiece_left Real.pi (2 * Real.pi - δ)
      (4 * ((2 / Real.pi) * min ((Real.pi - δ) / 2) δ) * (1 / Real.pi))
      (by linarith) (by positivity)
    intro θ hθ
    rw [norm_edgePoly_circleMap_eq]
    have hs1 : (2 / Real.pi) * min ((Real.pi - δ) / 2) δ ≤ |Real.sin ((θ - δ) / 2)| := by
      have hsp : 0 < Real.sin ((θ - δ) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, hπ]) (by linarith [hθ.2, hδ])
      rw [abs_of_pos hsp]
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
        (sin_lower_jordan (by linarith [hθ.1, hπ]) (by linarith [hθ.2, hδ]))
      exact le_min (le_trans (min_le_left _ _) (by linarith [hθ.1]))
        (le_trans (min_le_right _ _) (by linarith [hθ.2]))
    have hs2 : (1 / Real.pi) * (2 * Real.pi - δ - θ) ≤ |Real.sin ((θ + δ) / 2)| := by
      have hsp : 0 < Real.sin ((θ + δ) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, hδ]) (by linarith [hθ.2])
      rw [abs_of_pos hsp, ← Real.sin_pi_sub]
      have hj := Real.mul_le_sin (x := Real.pi - (θ + δ) / 2) (by linarith [hθ.2]) (by linarith [hθ.1, hδ])
      linarith [show (2 / Real.pi) * (Real.pi - (θ + δ) / 2) = (1 / Real.pi) * (2 * Real.pi - δ - θ) by ring]
    have hmul := mul_le_mul hs1 hs2 (mul_nonneg (by positivity) (by linarith [hθ.2])) (abs_nonneg _)
    nlinarith [abs_nonneg (Real.sin ((θ - δ) / 2)), abs_nonneg (Real.sin ((θ + δ) / 2))]
  exact ((h1.trans h2).trans h3).trans h4

/-! ## Section 3: Exact Scalar Riemann–Hilbert Formula and Miracle 1 -/

/-- The scalar Riemann–Hilbert piecewise welding quotient `Ψ_n(w)` (with the removable
singularity at `w = 0` filled via `edgeResidual s.X n 1`). For `0 < ‖w‖ < 1` this equals
`residual (juliaEval n) (s.X w) / (w ^ n * deriv s.X w)`. -/
def rhPsi (s : WeldSystem) (n : ℕ) (w : ℂ) : ℂ :=
  if ‖w‖ < 1 then edgeResidual s.X n 1 w / deriv s.X w
  else juliaEval n (s.Y w) / (w ^ n * deriv s.Y w)

theorem rhPsi_eq_of_lt_one (s : WeldSystem) (n : ℕ) {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    rhPsi s n w = residual (juliaEval n) (s.X w) / (w ^ n * deriv s.X w) := by
  rw [rhPsi, if_pos hw1, edgeResidual_eq hw0]
  have hres : residual (fun z => juliaEval n z / ((1 : ℝ) : ℂ)) (s.X w) =
      residual (juliaEval n) (s.X w) := by
    simp [residual]
  rw [hres, div_div]

theorem rhPsi_eq_of_gt_one (s : WeldSystem) (n : ℕ) {w : ℂ} (hw1 : 1 < ‖w‖) :
    rhPsi s n w = juliaEval n (s.Y w) / (w ^ n * deriv s.Y w) := by
  rw [rhPsi, if_neg hw1.not_gt]

/-- The `Γ₋` arc integrand in the scalar RH formula for a function `Q`. -/
def rhGammaMinusIntegrand (s : WeldSystem) (n : ℕ) (w : ℂ) (Q : ℂ → ℂ) (θ : ℝ) : ℂ :=
  (circleMap 0 1 θ) ^ (-(n : ℤ)) *
    (Complex.exp (-s.X (circleMap 0 1 θ)) * Q (Complex.exp (s.X (circleMap 0 1 θ)))) /
    (deriv s.X (circleMap 0 1 θ) * rhSqrtPlus s.δ θ * (circleMap 0 1 θ - w)) *
    (I * circleMap 0 1 θ)

/-- The `Γ₊` arc integrand in the scalar RH formula for a function `Q`. -/
def rhGammaPlusIntegrand (s : WeldSystem) (n : ℕ) (w : ℂ) (Q : ℂ → ℂ) (θ : ℝ) : ℂ :=
  (circleMap 0 1 θ) ^ (-(n : ℤ)) * Q (s.X (circleMap 0 1 θ)) /
    (deriv s.X (circleMap 0 1 θ) * rhSqrtPlus s.δ θ * (circleMap 0 1 θ - w)) *
    (I * circleMap 0 1 θ)

/-- The collapsed exterior-trace integrand using `rhSqrtMinus`. -/
def rhCollapsedIntegrand (s : WeldSystem) (n : ℕ) (w : ℂ) (Q : ℂ → ℂ) (θ : ℝ) : ℂ :=
  -((circleMap 0 1 θ) ^ (-(n : ℤ)) * Q (s.X (circleMap 0 1 θ)) /
    (deriv s.X (circleMap 0 1 θ) * rhSqrtMinus s.δ θ * (circleMap 0 1 θ - w)) *
    (I * circleMap 0 1 θ))

/-- Interior Cauchy integral formula on a circle `|ζ| = r < 1`. -/
private theorem cauchy_interior_circle {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {w : ℂ} (hw : ‖w‖ ≠ r) :
    (1 / (2 * Real.pi * I)) * (∮ ζ in C(0, r), F ζ / (ζ - w)) =
      if ‖w‖ < r then F w else 0 := by
  have hcb_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have hF_diff : DifferentiableOn ℂ F (closedBall (0 : ℂ) r) :=
    (hF.mono hcb_sub).differentiableOn
  by_cases hwr : ‖w‖ < r
  · rw [if_pos hwr]
    have hcauchy := hF_diff.circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr hwr)
    have hEq : (∮ ζ in C(0, r), F ζ / (ζ - w)) = ∮ ζ in C(0, r), (ζ - w)⁻¹ • F ζ := by
      congr 1; funext ζ; rw [smul_eq_mul, div_eq_inv_mul]
    rw [hEq, hcauchy, smul_eq_mul]
    have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    field_simp [h2pi]
  · rw [if_neg hwr]
    have hrw : r < ‖w‖ := lt_of_le_of_ne (le_of_not_gt hwr) hw.symm
    have hdiv : DifferentiableOn ℂ (fun ζ => F ζ / (ζ - w)) (closedBall (0 : ℂ) r) := by
      intro ζ hζ
      have hne : ζ - w ≠ 0 := by
        intro heq
        have h1 : ‖ζ‖ = ‖w‖ := by rw [sub_eq_zero.mp heq]
        linarith [mem_closedBall_zero_iff.mp hζ]
      exact (hF_diff ζ hζ).div (differentiableWithinAt_id.sub (differentiableWithinAt_const w)) hne
    have hzero : (∮ ζ in C(0, r), F ζ / (ζ - w)) = 0 :=
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr0.le countable_empty
        hdiv.continuousOn fun ζ hζ =>
          hdiv.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds hζ.1) ball_subset_closedBall)
    rw [hzero, mul_zero]

/-- Exterior Cauchy integral formula via inversion `v = ζ⁻¹` for a function analytic on
`{z | 1 < ‖z‖}` vanishing at `∞`. -/
private theorem cauchy_exterior_circle {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | 1 < ‖z‖})
    (hF_inf : Tendsto F (cobounded ℂ) (𝓝 0))
    {R : ℝ} (hR : 1 < R) {w : ℂ} (hw : ‖w‖ ≠ R) :
    -((1 / (2 * Real.pi * I)) * (∮ ζ in C(0, R), F ζ / (ζ - w))) =
      if R < ‖w‖ then F w else 0 := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hRpos
  have hRinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  let G (v : ℂ) : ℂ := if v = 0 then 0 else F v⁻¹
  have hinv_cob : Tendsto (fun v : ℂ => v⁻¹) (𝓝[≠] (0 : ℂ)) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm : Tendsto (fun v : ℂ => ‖v‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [norm_zero] using
          (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
      · exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun v hv => norm_pos_iff.mpr hv)
    exact (tendsto_inv_nhdsGT_zero.comp hnorm).congr fun v => (norm_inv v).symm
  have hG_lim0 : Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    apply (hF_inf.comp hinv_cob).congr'
    filter_upwards [eventually_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with v hv
    have hv' : v ≠ 0 := hv
    simp only [G, if_neg hv', Function.comp_apply]
  have hG_diff_punc : DifferentiableOn ℂ G (ball (0 : ℂ) 1 \ {0}) := by
    intro v hv
    have hv0 : v ≠ 0 := hv.2
    have hvinv : 1 < ‖v⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hv0)).mpr (mem_ball_zero_iff.mp hv.1)
    have hana : AnalyticAt ℂ (fun z => F z⁻¹) v :=
      (hF v⁻¹ hvinv).comp (analyticAt_id.inv hv0)
    have heq : (fun z => F z⁻¹) =ᶠ[𝓝 v] G := by
      filter_upwards [isOpen_ne.mem_nhds hv0] with z hz
      simp only [G, if_neg hz]
    exact (hana.congr heq).differentiableAt.differentiableWithinAt
  have hG_ana : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1) := by
    have hsmall : (fun v => G v - G 0) =o[𝓝[≠] (0 : ℂ)] fun v => (v - 0)⁻¹ := by
      apply Asymptotics.isLittleO_of_tendsto'
      · filter_upwards [eventually_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with v hv hzero
        exact (inv_ne_zero (by simpa using hv) hzero).elim
      · have hprod : Tendsto (fun v : ℂ => v * G v) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
          simpa only [id_eq, zero_mul] using
            ((continuousAt_id (x := (0 : ℂ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))).mul hG_lim0
        apply hprod.congr'
        exact Eventually.of_forall fun v => by
          simp only [G, if_pos rfl, sub_zero, div_inv_eq_mul, mul_comm]
    have hupd := Complex.differentiableOn_update_limUnder_of_isLittleO
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hG_diff_punc hsmall
    have hupd_eq : Function.update G 0 (limUnder (𝓝[≠] (0 : ℂ)) G) = G := by
      ext v
      by_cases hv : v = 0
      · subst hv; simp [G, hG_lim0.limUnder_eq]
      · rw [Function.update_of_ne hv]
    rw [hupd_eq] at hupd
    exact hupd.analyticOnNhd isOpen_ball
  have hG0 : G 0 = 0 := if_pos rfl
  have hdslope_diff : DifferentiableOn ℂ (dslope G 0) (closedBall (0 : ℂ) R⁻¹) :=
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
      hG_ana.differentiableOn).mono (closedBall_subset_ball hRinv_lt)
  -- Change of variable `ζ = v⁻¹` in the circle integral
  have hcov : (∮ ζ in C(0, R), F ζ / (ζ - w)) =
      ∮ v in C(0, R⁻¹), dslope G 0 v / (1 - w * v) := by
    unfold circleIntegral
    have hsub : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 R) θ • (F (circleMap 0 R θ) / (circleMap 0 R θ - w))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 R⁻¹) (2 * Real.pi - θ) •
          (dslope G 0 (circleMap 0 R⁻¹ (2 * Real.pi - θ)) /
            (1 - w * circleMap 0 R⁻¹ (2 * Real.pi - θ))) := by
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [smul_eq_mul, deriv_circleMap]
      have hζ_ne : circleMap 0 R θ ≠ 0 := by
        rw [circleMap_zero_r]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hRpos.ne') (Complex.exp_ne_zero _)
      have hv_eq : circleMap 0 R⁻¹ (2 * Real.pi - θ) = (circleMap 0 R θ)⁻¹ := by
        rw [circleMap_zero_r, circleMap_zero_r, mul_inv, Complex.ofReal_inv, ← Complex.exp_neg]
        congr 1
        rw [show ((2 * Real.pi - θ : ℝ) : ℂ) * I = -((θ : ℂ) * I) + 2 * Real.pi * I by
          push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hv_eq]
      have hv_ne : (circleMap 0 R θ)⁻¹ ≠ 0 := inv_ne_zero hζ_ne
      have hFG : F (circleMap 0 R θ) = (circleMap 0 R θ)⁻¹ * dslope G 0 (circleMap 0 R θ)⁻¹ := by
        have h1 : G (circleMap 0 R θ)⁻¹ = F (circleMap 0 R θ) := by
          simp only [G, if_neg hv_ne, inv_inv]
        rw [← h1]
        simpa only [sub_zero, smul_eq_mul, hG0] using (sub_smul_dslope G 0 (circleMap 0 R θ)⁻¹).symm
      rw [hFG]
      have hden_eq : (1 - w * (circleMap 0 R θ)⁻¹) = (circleMap 0 R θ - w) * (circleMap 0 R θ)⁻¹ := by
        field_simp [hζ_ne]
      rw [hden_eq]
      by_cases hzw : circleMap 0 R θ - w = 0
      · simp [hzw]
      · field_simp [hζ_ne, hzw]
    rw [hsub]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun φ : ℝ => deriv (circleMap 0 R⁻¹) φ •
        (dslope G 0 (circleMap 0 R⁻¹ φ) / (1 - w * circleMap 0 R⁻¹ φ)))
      (a := (0 : ℝ)) (b := 2 * Real.pi) (d := 2 * Real.pi)
    simpa only [sub_self, sub_zero] using hcomp
  rw [hcov]
  by_cases hRw : R < ‖w‖
  · rw [if_pos hRw]
    have hw0 : w ≠ 0 := norm_pos_iff.mp (hRpos.trans hRw)
    have hwinv_mem : w⁻¹ ∈ ball (0 : ℂ) R⁻¹ := by
      rw [mem_ball_zero_iff, norm_inv]
      exact (inv_lt_inv₀ (hRpos.trans hRw) hRpos).mpr hRw
    have hH_diff : DifferentiableOn ℂ (fun v => -w⁻¹ * dslope G 0 v) (closedBall (0 : ℂ) R⁻¹) :=
      (differentiableOn_const _).mul hdslope_diff
    have hcauchy := hH_diff.circleIntegral_sub_inv_smul hwinv_mem
    have hEq : (∮ v in C(0, R⁻¹), dslope G 0 v / (1 - w * v)) =
        ∮ v in C(0, R⁻¹), (v - w⁻¹)⁻¹ • (-w⁻¹ * dslope G 0 v) := by
      congr 1; funext v
      rw [smul_eq_mul]
      have hden : 1 - w * v = -w * (v - w⁻¹) := by field_simp [hw0]; ring
      rw [hden]
      by_cases hvw : v - w⁻¹ = 0
      · simp [hvw]
      · field_simp [hw0, hvw]
    rw [hEq, hcauchy, smul_eq_mul]
    have hval : w⁻¹ * dslope G 0 w⁻¹ = F w := by
      have h1 : G w⁻¹ = F w := by simp only [G, if_neg (inv_ne_zero hw0), inv_inv]
      rw [← h1]
      simpa only [sub_zero, smul_eq_mul, hG0] using sub_smul_dslope G 0 w⁻¹
    have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    calc
      -((1 / (2 * Real.pi * I)) * (2 * Real.pi * I * (-w⁻¹ * dslope G 0 w⁻¹)))
        = w⁻¹ * dslope G 0 w⁻¹ := by field_simp [h2pi]
      _ = F w := hval
  · rw [if_neg hRw]
    have hwR : ‖w‖ < R := lt_of_le_of_ne (le_of_not_gt hRw) hw
    have hdiv : DifferentiableOn ℂ (fun v => dslope G 0 v / (1 - w * v)) (closedBall (0 : ℂ) R⁻¹) := by
      intro v hv
      have hne : 1 - w * v ≠ 0 := by
        intro heq
        have h1 : ‖w * v‖ = 1 := by
          have : w * v = 1 := (sub_eq_zero.mp heq).symm
          rw [this, norm_one]
        rw [norm_mul] at h1
        have hvn : ‖v‖ ≤ R⁻¹ := mem_closedBall_zero_iff.mp hv
        have hlt : ‖w‖ * ‖v‖ < 1 := by
          calc
            ‖w‖ * ‖v‖ ≤ ‖w‖ * R⁻¹ := mul_le_mul_of_nonneg_left hvn (norm_nonneg w)
            _ < R * R⁻¹ := mul_lt_mul_of_pos_right hwR hRinv_pos
            _ = 1 := mul_inv_cancel₀ hRpos.ne'
        linarith
      exact (hdslope_diff v hv).div
        ((differentiableWithinAt_const 1).sub
          ((differentiableWithinAt_const w).mul differentiableWithinAt_id)) hne
    have hzero : (∮ v in C(0, R⁻¹), dslope G 0 v / (1 - w * v)) = 0 :=
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hRinv_pos.le countable_empty
        hdiv.continuousOn fun v hv =>
          hdiv.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds hv.1) ball_subset_closedBall)
    rw [hzero, mul_zero, neg_zero]

/-- Shifting a circle integral from `0..(2π)` to `(-δ)..(2π - δ)` by `2π`-periodicity. -/
private theorem circleIntegral_eq_shifted (f : ℂ → ℂ) (r δ : ℝ) :
    (∮ ζ in C(0, r), f ζ) =
      ∫ θ in (-δ)..(2 * Real.pi - δ), f (circleMap 0 r θ) * (I * circleMap 0 r θ) := by
  unfold circleIntegral
  have hper : Function.Periodic
      (fun θ : ℝ => deriv (circleMap 0 r) θ • f (circleMap 0 r θ)) (2 * Real.pi) := by
    intro θ
    simp only [deriv_circleMap, smul_eq_mul, circleMap_zero_r]
    have h : (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = (θ : ℂ) * I + 2 * Real.pi * I := by
      push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift := hper.intervalIntegral_add_eq (t := -δ) (s := 0)
  rw [zero_add, show -δ + 2 * Real.pi = 2 * Real.pi - δ by ring] at hshift
  rw [← hshift]
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [deriv_circleMap, smul_eq_mul]
  ring

private theorem F_out_tendsto_zero (s : WeldSystem) (n : ℕ) :
    Tendsto (fun w : ℂ => juliaEval n (s.Y w) / (w ^ n * deriv s.Y w * rhSqrt s.δ w))
      (cobounded ℂ) (𝓝 0) := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  obtain ⟨c, hc, hYdiv, hYderiv⟩ := exists_exterior_pole_coeff s
  have hsqrt := rhSqrt_div_id_tendsto_one hδ hπ
  -- `juliaEval n (s.Y w) / w ^ n → (juliaPoly n).coeff n * c ^ n`
  have hpoly : Tendsto (fun w : ℂ => juliaEval n (s.Y w) / w ^ n) (cobounded ℂ)
      (𝓝 ((juliaPoly n).coeff n * c ^ n)) := by
    have hsum : Tendsto
        (fun w : ℂ => ∑ k ∈ Finset.range (n + 1),
          (juliaPoly n).coeff k * (w⁻¹) ^ (n - k) * (s.Y w / w) ^ k)
        (cobounded ℂ)
        (𝓝 (∑ k ∈ Finset.range (n + 1),
          (juliaPoly n).coeff k * (0 : ℂ) ^ (n - k) * c ^ k)) := by
      apply tendsto_finset_sum
      intro k _
      exact ((tendsto_const_nhds.mul ((tendsto_inv₀_cobounded (α := ℂ)).pow (n - k))).mul
        (hYdiv.pow k))
    have hsum_eq : (∑ k ∈ Finset.range (n + 1),
        (juliaPoly n).coeff k * (0 : ℂ) ^ (n - k) * c ^ k) = (juliaPoly n).coeff n * c ^ n := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro k hk hkn
        have hpos : 0 < n - k :=
          Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hkn)
        rw [zero_pow hpos.ne', mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
    rw [hsum_eq] at hsum
    apply hsum.congr'
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with w hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp hw
    rw [juliaEval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1),
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hpow : w ^ n = w ^ (n - k) * w ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [div_pow, inv_pow, hpow]
    field_simp [hw0]
  have hprod := (hpoly.mul (hYderiv.inv₀ hc)).mul
    ((hsqrt.inv₀ one_ne_zero).mul (tendsto_inv₀_cobounded (α := ℂ)))
  simp only [inv_one, mul_zero] at hprod
  apply hprod.congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with w hw
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hwu : w ≠ s.u := fun he => hw.ne' (he ▸ s.unit)
  have hwuc : w ≠ conj s.u := fun he => hw.ne' (he ▸ (norm_conj _).trans s.unit)
  have hS0 : rhSqrt s.δ w ≠ 0 := rhSqrt_ne_zero hwu hwuc
  have hY0 : deriv s.Y w ≠ 0 := (s.charts.regular s.strip).yout w hw |>.2
  field_simp [hw0, hS0, hY0]

private theorem ae_arcs_uIoc {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∀ᵐ θ ∂volume, θ ∈ Ι (-δ) (2 * Real.pi - δ) →
      θ ∈ Ioo (-δ) δ ∪ Ioo δ (2 * Real.pi - δ) := by
  filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton δ),
    compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (2 * Real.pi - δ))] with θ h1 h2 hmem
  rw [uIoc_of_le (by linarith : -δ ≤ 2 * Real.pi - δ)] at hmem
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact Or.inl ⟨hmem.1, hlt⟩
  · exact Or.inr ⟨hgt, lt_of_le_of_ne hmem.2 h2⟩

private theorem rh_inner_boundary_limit (s : WeldSystem) (n : ℕ) {w : ℂ} (hw : ‖w‖ ≠ 1) :
    let Fin := fun z : ℂ => edgeResidual s.X n 1 z / (deriv s.X z * rhSqrt s.δ z)
    let B_in := fun θ : ℝ => edgeResidual s.X n 1 (circleMap 0 1 θ) /
      (deriv s.X (circleMap 0 1 θ) * rhSqrtPlus s.δ θ * (circleMap 0 1 θ - w)) *
      (I * circleMap 0 1 θ)
    IntervalIntegrable B_in volume (-s.δ) (2 * Real.pi - s.δ) ∧
    Tendsto
      (fun r : ℝ => ∫ θ in (-s.δ)..(2 * Real.pi - s.δ),
        Fin (circleMap 0 r θ) / (circleMap 0 r θ - w) * (I * circleMap 0 r θ))
      (𝓝[<] 1) (𝓝 (∫ θ in (-s.δ)..(2 * Real.pi - s.δ), B_in θ)) := by
  intro Fin B_in
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hR := s.charts.regular s.strip
  let η : ℝ := min (1 / 2) (|1 - ‖w‖| / 2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hw.symm)))
  have hFin_ana : AnalyticOnNhd ℂ Fin (ball (0 : ℂ) 1) := by
    intro z hz
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hzu : z ≠ s.u := fun he => hzn.ne (he ▸ s.unit)
    have hzuc : z ≠ conj s.u := fun he => hzn.ne (he ▸ (norm_conj _).trans s.unit)
    have hnot : z ∉ closedGammaMinus s.δ := by
      rintro ⟨φ, _, rfl⟩; exact hzn.ne (norm_circleMap_zero_one φ)
    have hX := hR.xin z hzn.le hzu hzuc
    have hER : AnalyticAt ℂ (edgeResidual s.X n 1) z :=
      ((edgeResidual_diffCont s.charts.inside s.charts.zero n 1).differentiableOn.analyticOnNhd
        isOpen_ball) z hz
    exact hER.div (hX.1.deriv.fun_mul (rhSqrt_analyticAt hδ hπ hnot))
      (mul_ne_zero hX.2 (rhSqrt_ne_zero hzu hzuc))
  have hsep_in : ∀ r ∈ Ioo (1 - η) 1, ∀ θ : ℝ, η ≤ ‖circleMap 0 r θ - w‖ := by
    intro r hr θ
    have hr0 : 0 < r := by linarith [hr.1, min_le_left (1 / 2 : ℝ) (|1 - ‖w‖| / 2)]
    have hnorm : ‖circleMap 0 r θ‖ = r := by
      rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg hr0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have htri : |r - ‖w‖| ≤ ‖circleMap 0 r θ - w‖ := by
      simpa only [hnorm] using abs_norm_sub_norm_le (circleMap 0 r θ) w
    have h1 : |1 - ‖w‖| - |1 - r| ≤ |r - ‖w‖| := by
      have := abs_sub_abs_le_abs_sub (1 - ‖w‖) (1 - r)
      have heq : (1 - ‖w‖) - (1 - r) = r - ‖w‖ := by ring
      rw [heq] at this; linarith
    have h2 : |1 - r| = 1 - r := abs_of_pos (by linarith [hr.2])
    have h3 : η ≤ |1 - ‖w‖| / 2 := min_le_right _ _
    linarith [hr.1]
  obtain ⟨M_er, hM_er⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (edgeResidual_diffCont s.charts.inside s.charts.zero n 1).continuousOn_ball
  obtain ⟨M_dX, hM_dX_pos, hM_dX⟩ := exists_bound_inv_deriv_X s
  have hM_er_nn : 0 ≤ M_er := (norm_nonneg _).trans (hM_er 0 (mem_closedBall_self zero_le_one))
  have hdom_int : IntervalIntegrable (fun θ : ℝ => ‖edgePoly s.δ (circleMap 0 1 θ)‖ ^ (-(1 / 2 : ℝ)))
      volume (-s.δ) (2 * Real.pi - s.δ) :=
    intervalIntegrable_edgePoly_rpow hδ hπ (by norm_num) (by norm_num)
  have hae_arcs := ae_arcs_uIoc hδ hπ
  have hF_meas : ∀ᶠ r : ℝ in 𝓝[<] 1,
      AEStronglyMeasurable (fun θ : ℝ => Fin (circleMap 0 r θ) / (circleMap 0 r θ - w) *
        (I * circleMap 0 r θ)) (volume.restrict (Ι (-s.δ) (2 * Real.pi - s.δ))) := by
    filter_upwards [eventually_mem_nhdsWithin (s := Iio (1 : ℝ)),
      nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : 1 - η < 1))] with r hr1 hr_lo
    have hr1' : r < 1 := hr1
    have hr_lo' : 1 - η < r := hr_lo
    have hr0 : 0 < r := by linarith [min_le_left (1 / 2 : ℝ) (|1 - ‖w‖| / 2)]
    have hcont : Continuous (fun θ : ℝ =>
        Fin (circleMap 0 r θ) / (circleMap 0 r θ - w) * (I * circleMap 0 r θ)) := by
      refine Continuous.mul ?_ (by simp only [circleMap_zero_r]; fun_prop)
      refine Continuous.div ?_ (by simp only [circleMap_zero_r]; fun_prop) ?_
      · exact hFin_ana.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => by
          rw [mem_ball_zero_iff, circleMap_zero_r, norm_mul, Complex.norm_of_nonneg hr0.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1'
      · intro θ; exact norm_pos_iff.mp (hη.trans_le (hsep_in r ⟨hr_lo', hr1'⟩ θ))
    exact hcont.aestronglyMeasurable
  have hF_lim : ∀ᵐ θ ∂volume, θ ∈ Ι (-s.δ) (2 * Real.pi - s.δ) →
      Tendsto (fun r : ℝ => Fin (circleMap 0 r θ) / (circleMap 0 r θ - w) * (I * circleMap 0 r θ))
        (𝓝[<] 1) (𝓝 (B_in θ)) := by
    filter_upwards [hae_arcs] with θ hθ_arc hθ_mem
    have hθ := hθ_arc hθ_mem
    obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ hθ
    let ζ := circleMap 0 1 θ
    have hζn : ‖ζ‖ = 1 := norm_circleMap_zero_one θ
    have hX := hR.xin ζ hζn.le hζu hζuc
    have hrad : Tendsto (fun r : ℝ => circleMap 0 r θ) (𝓝[<] 1) (𝓝 ζ) := by
      have hc : Continuous (fun r : ℝ => circleMap 0 r θ) := by
        simp only [circleMap_zero_r]; fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hrad_cb : Tendsto (fun r : ℝ => circleMap 0 r θ) (𝓝[<] 1) (𝓝[closedBall 0 1] ζ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hrad, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin (s := Iio (1 : ℝ)),
        nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r hr1 hr0
      have hr1' : r < 1 := hr1
      have hr0' : 0 < r := hr0
      rw [mem_closedBall_zero_iff, circleMap_zero_r, norm_mul, Complex.norm_of_nonneg hr0'.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1'.le
    have h1 := ((edgeResidual_diffCont s.charts.inside s.charts.zero n 1).continuousOn_ball ζ
      (mem_closedBall_zero_iff.mpr hζn.le)).tendsto.comp hrad_cb
    have h2 := hX.1.deriv.continuousAt.tendsto.comp hrad
    have h3 := rhSqrt_tendsto_plus hδ hπ hθ
    have h4 := hrad.sub (tendsto_const_nhds (x := w))
    have h5 := (tendsto_const_nhds (x := I)).mul hrad
    have hS_ne : rhSqrtPlus s.δ θ ≠ 0 := by
      intro hz
      have hsq := rhSqrtPlus_sq hδ hπ hθ
      rw [hz, zero_pow two_ne_zero] at hsq
      exact edgePoly_ne_zero hζu hζuc hsq.symm
    have hzw_ne : ζ - w ≠ 0 := fun heq => hw (by rw [← sub_eq_zero.mp heq, hζn])
    exact ((h1.div ((h2.mul h3).mul h4)
      (mul_ne_zero (mul_ne_zero hX.2 hS_ne) hzw_ne)).mul h5).congr'
      (Eventually.of_forall fun r => by
        change (edgeResidual s.X n 1 (circleMap 0 r θ) /
            (deriv s.X (circleMap 0 r θ) * rhSqrt s.δ (circleMap 0 r θ) * (circleMap 0 r θ - w))) *
            (I * circleMap 0 r θ) =
          Fin (circleMap 0 r θ) / (circleMap 0 r θ - w) * (I * circleMap 0 r θ)
        simp only [Fin, div_eq_mul_inv, mul_inv]; ring)
  have hB_meas : AEStronglyMeasurable B_in (volume.restrict (Ι (-s.δ) (2 * Real.pi - s.δ))) := by
    let seq (k : ℕ) : ℝ := 1 - η / ((k : ℝ) + 2)
    have hseq_lt : ∀ k : ℕ, seq k ∈ Ioo (1 - η) 1 := by
      intro k
      have hk1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_lt : η / ((k : ℝ) + 2) < η := div_lt_self hη hk1
      have hdiv_pos : 0 < η / ((k : ℝ) + 2) := div_pos hη (by positivity)
      exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
    have hseq_lim : Tendsto seq atTop (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => (hseq_lt k).2⟩
      have h0 : Tendsto (fun k : ℕ => η / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k θ => Fin (circleMap 0 (seq k) θ) / (circleMap 0 (seq k) θ - w) *
        (I * circleMap 0 (seq k) θ)) (fun k => ?_) ?_
    · have hk := hseq_lt k
      have hr0 : 0 < seq k := by linarith [hk.1, min_le_left (1 / 2 : ℝ) (|1 - ‖w‖| / 2)]
      have hcont : Continuous (fun θ : ℝ =>
          Fin (circleMap 0 (seq k) θ) / (circleMap 0 (seq k) θ - w) *
            (I * circleMap 0 (seq k) θ)) := by
        refine Continuous.mul ?_ (by simp only [circleMap_zero_r]; fun_prop)
        refine Continuous.div ?_ (by simp only [circleMap_zero_r]; fun_prop) ?_
        · exact hFin_ana.continuousOn.comp_continuous (continuous_circleMap 0 (seq k)) fun θ => by
            rw [mem_ball_zero_iff, circleMap_zero_r, norm_mul, Complex.norm_of_nonneg hr0.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hk.2
        · intro θ; exact norm_pos_iff.mp (hη.trans_le (hsep_in (seq k) hk θ))
      exact hcont.aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hF_lim] with θ hθ hmem
      exact (hθ hmem).comp hseq_lim
  have hB_int : IntervalIntegrable B_in volume (-s.δ) (2 * Real.pi - s.δ) := by
    refine (hdom_int.const_mul (M_er * M_dX / η)).mono_fun' hB_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae_arcs] with θ hθ_mem hθ_arc
    have hθ := hθ_arc hθ_mem
    obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ hθ
    let ζ := circleMap 0 1 θ
    have hζn : ‖ζ‖ = 1 := norm_circleMap_zero_one θ
    have h1 : ‖edgeResidual s.X n 1 ζ‖ ≤ M_er := hM_er _ (mem_closedBall_zero_iff.mpr hζn.le)
    have h2 : ‖(deriv s.X ζ)⁻¹‖ ≤ M_dX := hM_dX _ hζn.le hζu hζuc
    have h3 : ‖(rhSqrtPlus s.δ θ)⁻¹‖ = ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) := by
      rw [norm_inv, rhSqrtPlus_norm hδ hπ hθ, Real.sqrt_eq_rpow, ← Real.rpow_neg (norm_nonneg _)]
    have h4 : ‖(ζ - w)⁻¹‖ ≤ η⁻¹ := by
      rw [norm_inv]
      have htri : |1 - ‖w‖| ≤ ‖ζ - w‖ := by simpa only [hζn] using abs_norm_sub_norm_le ζ w
      exact inv_anti₀ hη ((min_le_right _ _).trans (by linarith [abs_nonneg (1 - ‖w‖)]))
    have h5 : ‖I * ζ‖ = 1 := by rw [norm_mul, Complex.norm_I, one_mul, hζn]
    have hrew : B_in θ = edgeResidual s.X n 1 ζ * (deriv s.X ζ)⁻¹ * (rhSqrtPlus s.δ θ)⁻¹ *
        (ζ - w)⁻¹ * (I * ζ) := by
      simp only [B_in, ζ, div_eq_mul_inv, mul_inv]; ring
    rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul, h3, h5, mul_one]
    calc
      ‖edgeResidual s.X n 1 ζ‖ * ‖(deriv s.X ζ)⁻¹‖ *
          ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) * ‖(ζ - w)⁻¹‖
        ≤ M_er * M_dX * ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) * η⁻¹ := by gcongr
      _ = (M_er * M_dX / η) * ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) := by ring
  refine ⟨hB_int, ?_⟩
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun θ => (M_er * M_dX * Real.sqrt 2 / η) * ‖edgePoly s.δ (circleMap 0 1 θ)‖ ^ (-(1 / 2 : ℝ)))
    hF_meas _ (hdom_int.const_mul _) hF_lim
  filter_upwards [eventually_mem_nhdsWithin (s := Iio (1 : ℝ)),
    nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : 1 - η < 1))] with r hr1 hr_lo
  have hr1' : r < 1 := hr1
  have hr_lo' : 1 - η < r := hr_lo
  have hr_half : 1 / 2 ≤ r := by linarith [min_le_left (1 / 2 : ℝ) (|1 - ‖w‖| / 2)]
  have hr0 : 0 < r := by linarith
  filter_upwards [hae_arcs] with θ hθ_arc hθ_mem
  have hθ := hθ_arc hθ_mem
  obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ hθ
  have hζ_ep_pos : 0 < ‖edgePoly s.δ (circleMap 0 1 θ)‖ :=
    norm_pos_iff.mpr (edgePoly_ne_zero hζu hζuc)
  have hrn : ‖circleMap 0 r θ‖ = r := by
    rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hru : circleMap 0 r θ ≠ s.u := fun he => hr1'.ne (hrn ▸ he ▸ s.unit)
  have hruc : circleMap 0 r θ ≠ conj s.u := fun he =>
    hr1'.ne (hrn ▸ he ▸ (norm_conj _).trans s.unit)
  have h1 : ‖edgeResidual s.X n 1 (circleMap 0 r θ)‖ ≤ M_er :=
    hM_er _ (mem_closedBall_zero_iff.mpr (hrn.symm ▸ hr1'.le))
  have h2 : ‖(deriv s.X (circleMap 0 r θ))⁻¹‖ ≤ M_dX :=
    hM_dX _ (hrn.symm ▸ hr1'.le) hru hruc
  have h3 : ‖(rhSqrt s.δ (circleMap 0 r θ))⁻¹‖ ≤
      Real.sqrt 2 * ‖edgePoly s.δ (circleMap 0 1 θ)‖ ^ (-(1 / 2 : ℝ)) := by
    rw [norm_inv, rhSqrt_norm]
    have hep := norm_edgePoly_circleMap_ge (δ := s.δ) (r := r) (θ := θ) hr0.le
    have hhalf : (1 / 2 : ℝ) * ‖edgePoly s.δ (circleMap 0 1 θ)‖ ≤
        ‖edgePoly s.δ (circleMap 0 r θ)‖ :=
      (mul_le_mul_of_nonneg_right hr_half (norm_nonneg _)).trans hep
    have hsqrt_le : Real.sqrt (1 / 2) * Real.sqrt ‖edgePoly s.δ (circleMap 0 1 θ)‖ ≤
        Real.sqrt ‖edgePoly s.δ (circleMap 0 r θ)‖ := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hhalf
    have hpos_lhs : 0 < Real.sqrt (1 / 2) * Real.sqrt ‖edgePoly s.δ (circleMap 0 1 θ)‖ :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hζ_ep_pos)
    calc
      (Real.sqrt ‖edgePoly s.δ (circleMap 0 r θ)‖)⁻¹
        ≤ (Real.sqrt (1 / 2) * Real.sqrt ‖edgePoly s.δ (circleMap 0 1 θ)‖)⁻¹ :=
          inv_anti₀ hpos_lhs hsqrt_le
      _ = Real.sqrt 2 * ‖edgePoly s.δ (circleMap 0 1 θ)‖ ^ (-(1 / 2 : ℝ)) := by
          rw [mul_inv, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv,
            Real.sqrt_eq_rpow ‖edgePoly s.δ (circleMap 0 1 θ)‖, ← Real.rpow_neg (norm_nonneg _)]
  have h4 : ‖(circleMap 0 r θ - w)⁻¹‖ ≤ η⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ hη (hsep_in r ⟨hr_lo', hr1'⟩ θ)
  have h5 : ‖I * circleMap 0 r θ‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, hrn]; exact hr1'.le
  have hrew : Fin (circleMap 0 r θ) / (circleMap 0 r θ - w) * (I * circleMap 0 r θ) =
      edgeResidual s.X n 1 (circleMap 0 r θ) * (deriv s.X (circleMap 0 r θ))⁻¹ *
        (rhSqrt s.δ (circleMap 0 r θ))⁻¹ * (circleMap 0 r θ - w)⁻¹ * (I * circleMap 0 r θ) := by
    dsimp only [Fin]; ring
  rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul]
  calc
    ‖edgeResidual s.X n 1 (circleMap 0 r θ)‖ * ‖(deriv s.X (circleMap 0 r θ))⁻¹‖ *
        ‖(rhSqrt s.δ (circleMap 0 r θ))⁻¹‖ * ‖(circleMap 0 r θ - w)⁻¹‖ *
        ‖I * circleMap 0 r θ‖
      ≤ M_er * M_dX * (Real.sqrt 2 * ‖edgePoly s.δ (circleMap 0 1 θ)‖ ^ (-(1 / 2 : ℝ))) *
          η⁻¹ * 1 := by gcongr
    _ = (M_er * M_dX * Real.sqrt 2 / η) * ‖edgePoly s.δ (circleMap 0 1 θ)‖ ^ (-(1 / 2 : ℝ)) := by
        ring

private theorem rh_outer_boundary_limit (s : WeldSystem) (n : ℕ) {w : ℂ} (hw : ‖w‖ ≠ 1) :
    let Fout := fun z : ℂ => juliaEval n (s.Y z) / (z ^ n * deriv s.Y z * rhSqrt s.δ z)
    let B_out := fun θ : ℝ =>
      if θ ∈ Ioo s.δ (2 * Real.pi - s.δ) then
        juliaEval n (s.X (circleMap 0 1 θ)) /
          ((circleMap 0 1 θ) ^ n * deriv s.X (circleMap 0 1 θ) * rhSqrtMinus s.δ θ *
            (circleMap 0 1 θ - w)) * (I * circleMap 0 1 θ)
      else
        juliaEval n (Complex.exp (s.X (circleMap 0 1 θ))) /
          ((circleMap 0 1 θ) ^ n * (Complex.exp (s.X (circleMap 0 1 θ)) * deriv s.X (circleMap 0 1 θ)) *
            rhSqrtMinus s.δ θ * (circleMap 0 1 θ - w)) * (I * circleMap 0 1 θ)
    IntervalIntegrable B_out volume (-s.δ) (2 * Real.pi - s.δ) ∧
    Tendsto
      (fun R : ℝ => ∫ θ in (-s.δ)..(2 * Real.pi - s.δ),
        Fout (circleMap 0 R θ) / (circleMap 0 R θ - w) * (I * circleMap 0 R θ))
      (𝓝[>] 1) (𝓝 (∫ θ in (-s.δ)..(2 * Real.pi - s.δ), B_out θ)) := by
  intro Fout B_out
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hR := s.charts.regular s.strip
  let η : ℝ := min (1 / 2) (|1 - ‖w‖| / 2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hw.symm)))
  have hFout_ana : AnalyticOnNhd ℂ Fout {z : ℂ | 1 < ‖z‖} := by
    intro z hz
    have hz1 : 1 < ‖z‖ := hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
    have hzu : z ≠ s.u := fun he => hz1.ne' (he ▸ s.unit)
    have hzuc : z ≠ conj s.u := fun he => hz1.ne' (he ▸ (norm_conj _).trans s.unit)
    have hnot : z ∉ closedGammaMinus s.δ := by
      rintro ⟨φ, _, rfl⟩; exact hz1.ne' (norm_circleMap_zero_one φ)
    have hY := hR.yout z hz1
    have hp : AnalyticAt ℂ (fun v => juliaEval n (s.Y v)) z :=
      (((juliaPoly n).differentiable.differentiableOn.analyticOnNhd isOpen_univ) _ (mem_univ _)).comp hY.1
    exact hp.div (((analyticAt_id.pow n).fun_mul hY.1.deriv).fun_mul (rhSqrt_analyticAt hδ hπ hnot))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero n hz0) hY.2) (rhSqrt_ne_zero hzu hzuc))
  have hsep_out : ∀ R ∈ Ioo 1 (1 + η), ∀ θ : ℝ, η ≤ ‖circleMap 0 R θ - w‖ := by
    intro R hR θ
    have hR0 : 0 < R := zero_lt_one.trans hR.1
    have hnorm : ‖circleMap 0 R θ‖ = R := by
      rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg hR0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have htri : |R - ‖w‖| ≤ ‖circleMap 0 R θ - w‖ := by
      simpa only [hnorm] using abs_norm_sub_norm_le (circleMap 0 R θ) w
    have h1 : |1 - ‖w‖| - |R - 1| ≤ |R - ‖w‖| := by
      have := abs_sub_abs_le_abs_sub (1 - ‖w‖) (1 - R)
      have heq1 : (1 - ‖w‖) - (1 - R) = R - ‖w‖ := by ring
      have heq2 : |1 - R| = |R - 1| := abs_sub_comm _ _
      rw [heq1, heq2] at this; linarith
    have h2 : |R - 1| = R - 1 := abs_of_pos (by linarith [hR.1])
    have h3 : η ≤ |1 - ‖w‖| / 2 := min_le_right _ _
    linarith [hR.2]
  obtain ⟨M_dX, hM_dX_pos, hM_dX⟩ := exists_bound_inv_deriv_X s
  obtain ⟨M_dY, hM_dY_pos, hM_dY⟩ := exists_bound_inv_deriv_Y s
  let Ann : Set ℂ := {z : ℂ | 1 ≤ ‖z‖} ∩ closedBall (0 : ℂ) 2
  have hAnn_comp : IsCompact Ann :=
    (isCompact_closedBall (0 : ℂ) 2).inter_left (isClosed_le continuous_const continuous_norm)
  have hY_cont : ContinuousOn (fun z => juliaEval n (s.Y z)) Ann :=
    ((juliaPoly n).differentiable.continuous.continuousOn.comp
      (s.charts.outside.continuousOn.mono (fun _ hz => hz.1)) (mapsTo_univ _ _))
  obtain ⟨M_pY, hM_pY⟩ := hAnn_comp.exists_bound_of_continuousOn hY_cont
  have hM_pY_nn : 0 ≤ M_pY := (norm_nonneg _).trans
    (hM_pY 1 ⟨by simp, mem_closedBall_zero_iff.mpr (by norm_num)⟩)
  obtain ⟨M_exp, hM_exp⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_exp.continuousOn.comp s.charts.inside.continuousOn_ball.neg (mapsTo_univ _ _))
  have hdom_int : IntervalIntegrable (fun θ : ℝ => ‖edgePoly s.δ (circleMap 0 1 θ)‖ ^ (-(1 / 2 : ℝ)))
      volume (-s.δ) (2 * Real.pi - s.δ) :=
    intervalIntegrable_edgePoly_rpow hδ hπ (by norm_num) (by norm_num)
  have hae_arcs := ae_arcs_uIoc hδ hπ
  have hF_meas : ∀ᶠ R : ℝ in 𝓝[>] 1,
      AEStronglyMeasurable (fun θ : ℝ => Fout (circleMap 0 R θ) / (circleMap 0 R θ - w) *
        (I * circleMap 0 R θ)) (volume.restrict (Ι (-s.δ) (2 * Real.pi - s.δ))) := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : 1 < 1 + η))] with R hR1 hR_hi
    have hR1' : 1 < R := hR1
    have hR_hi' : R < 1 + η := hR_hi
    have hR0 : 0 < R := zero_lt_one.trans hR1'
    have hcont : Continuous (fun θ : ℝ =>
        Fout (circleMap 0 R θ) / (circleMap 0 R θ - w) * (I * circleMap 0 R θ)) := by
      refine Continuous.mul ?_ (by simp only [circleMap_zero_r]; fun_prop)
      refine Continuous.div ?_ (by simp only [circleMap_zero_r]; fun_prop) ?_
      · exact hFout_ana.continuousOn.comp_continuous (continuous_circleMap 0 R) fun θ => by
          change 1 < ‖circleMap 0 R θ‖
          rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg hR0.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hR1'
      · intro θ; exact norm_pos_iff.mp (hη.trans_le (hsep_out R ⟨hR1', hR_hi'⟩ θ))
    exact hcont.aestronglyMeasurable
  have hF_lim : ∀ᵐ θ ∂volume, θ ∈ Ι (-s.δ) (2 * Real.pi - s.δ) →
      Tendsto (fun R : ℝ => Fout (circleMap 0 R θ) / (circleMap 0 R θ - w) * (I * circleMap 0 R θ))
        (𝓝[>] 1) (𝓝 (B_out θ)) := by
    filter_upwards [hae_arcs] with θ hθ_arc hθ_mem
    have hθ := hθ_arc hθ_mem
    obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ hθ
    let ζ := circleMap 0 1 θ
    have hζn : ‖ζ‖ = 1 := norm_circleMap_zero_one θ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (hζn.symm ▸ zero_lt_one)
    have hX := hR.xin ζ hζn.le hζu hζuc
    have hrad : Tendsto (fun R : ℝ => circleMap 0 R θ) (𝓝[>] 1) (𝓝 ζ) := by
      have hc : Continuous (fun R : ℝ => circleMap 0 R θ) := by
        simp only [circleMap_zero_r]; fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hrad_ext : Tendsto (fun R : ℝ => circleMap 0 R θ) (𝓝[>] 1) (𝓝[{z : ℂ | 1 ≤ ‖z‖}] ζ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hrad, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))] with R hR1
      have hR1' : 1 < R := hR1
      change 1 ≤ ‖circleMap 0 R θ‖
      rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg (zero_lt_one.trans hR1').le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hR1'.le
    have hS_ne : rhSqrtMinus s.δ θ ≠ 0 := by
      intro hz
      have hsq := rhSqrtMinus_sq hδ hπ hθ
      rw [hz, zero_pow two_ne_zero] at hsq
      exact edgePoly_ne_zero hζu hζuc hsq.symm
    have hzw_ne : ζ - w ≠ 0 := fun heq => hw (by rw [← sub_eq_zero.mp heq, hζn])
    have h3 := rhSqrt_tendsto_minus hδ hπ hθ
    have h4 := hrad.sub (tendsto_const_nhds (x := w))
    have h5 := (tendsto_const_nhds (x := I)).mul hrad
    have hpow := hrad.pow n
    rcases hθ with hplus | hminus
    · have hnot : θ ∉ Ioo s.δ (2 * Real.pi - s.δ) := fun h => not_lt_of_ge h.1.le hplus.2
      have hYval : s.Y ζ = Complex.exp (s.X ζ) :=
        (seam_match_gammaPlus s hplus).1.self_of_nhds hζn.ge
      have h1 : Tendsto (fun R : ℝ => juliaEval n (s.Y (circleMap 0 R θ))) (𝓝[>] 1)
          (𝓝 (juliaEval n (Complex.exp (s.X ζ)))) := by
        rw [← hYval]
        exact ((juliaPoly n).differentiable.continuous.continuousAt.tendsto).comp
          ((s.charts.outside.continuousOn ζ hζn.ge).tendsto.comp hrad_ext)
      have h2 := deriv_Y_tendsto_gammaPlus s hplus
      have hden_ne : ζ ^ n * (Complex.exp (s.X ζ) * deriv s.X ζ) * rhSqrtMinus s.δ θ * (ζ - w) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero n hζ0)
          (mul_ne_zero (Complex.exp_ne_zero _) hX.2)) hS_ne) hzw_ne
      simp only [B_out, if_neg hnot]
      exact ((h1.div (((hpow.mul h2).mul h3).mul h4) hden_ne).mul h5).congr'
        (Eventually.of_forall fun R => by
          change (juliaEval n (s.Y (circleMap 0 R θ)) /
              ((circleMap 0 R θ) ^ n * deriv s.Y (circleMap 0 R θ) *
                rhSqrt s.δ (circleMap 0 R θ) * (circleMap 0 R θ - w))) *
              (I * circleMap 0 R θ) =
            Fout (circleMap 0 R θ) / (circleMap 0 R θ - w) * (I * circleMap 0 R θ)
          simp only [Fout, div_eq_mul_inv, mul_inv]; ring)
    · have hYval : s.Y ζ = s.X ζ :=
        (seam_match_gammaMinus s hminus).1.self_of_nhds hζn.ge
      have h1 : Tendsto (fun R : ℝ => juliaEval n (s.Y (circleMap 0 R θ))) (𝓝[>] 1)
          (𝓝 (juliaEval n (s.X ζ))) := by
        rw [← hYval]
        exact ((juliaPoly n).differentiable.continuous.continuousAt.tendsto).comp
          ((s.charts.outside.continuousOn ζ hζn.ge).tendsto.comp hrad_ext)
      have h2 := deriv_Y_tendsto_gammaMinus s hminus
      have hden_ne : ζ ^ n * deriv s.X ζ * rhSqrtMinus s.δ θ * (ζ - w) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero n hζ0) hX.2) hS_ne) hzw_ne
      simp only [B_out, if_pos hminus]
      exact ((h1.div (((hpow.mul h2).mul h3).mul h4) hden_ne).mul h5).congr'
        (Eventually.of_forall fun R => by
          change (juliaEval n (s.Y (circleMap 0 R θ)) /
              ((circleMap 0 R θ) ^ n * deriv s.Y (circleMap 0 R θ) *
                rhSqrt s.δ (circleMap 0 R θ) * (circleMap 0 R θ - w))) *
              (I * circleMap 0 R θ) =
            Fout (circleMap 0 R θ) / (circleMap 0 R θ - w) * (I * circleMap 0 R θ)
          simp only [Fout, div_eq_mul_inv, mul_inv]; ring)
  have hB_meas : AEStronglyMeasurable B_out (volume.restrict (Ι (-s.δ) (2 * Real.pi - s.δ))) := by
    let seq (k : ℕ) : ℝ := 1 + η / ((k : ℝ) + 2)
    have hseq_gt : ∀ k : ℕ, seq k ∈ Ioo 1 (1 + η) := by
      intro k
      have hk1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_lt : η / ((k : ℝ) + 2) < η := div_lt_self hη hk1
      have hdiv_pos : 0 < η / ((k : ℝ) + 2) := div_pos hη (by positivity)
      exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
    have hseq_lim : Tendsto seq atTop (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => (hseq_gt k).1⟩
      have h0 : Tendsto (fun k : ℕ => η / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using tendsto_const_nhds.add h0
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k θ => Fout (circleMap 0 (seq k) θ) / (circleMap 0 (seq k) θ - w) *
        (I * circleMap 0 (seq k) θ)) (fun k => ?_) ?_
    · have hk := hseq_gt k
      have hR0 : 0 < seq k := zero_lt_one.trans hk.1
      have hcont : Continuous (fun θ : ℝ =>
          Fout (circleMap 0 (seq k) θ) / (circleMap 0 (seq k) θ - w) *
            (I * circleMap 0 (seq k) θ)) := by
        refine Continuous.mul ?_ (by simp only [circleMap_zero_r]; fun_prop)
        refine Continuous.div ?_ (by simp only [circleMap_zero_r]; fun_prop) ?_
        · exact hFout_ana.continuousOn.comp_continuous (continuous_circleMap 0 (seq k)) fun θ => by
            change 1 < ‖circleMap 0 (seq k) θ‖
            rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg hR0.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hk.1
        · intro θ; exact norm_pos_iff.mp (hη.trans_le (hsep_out (seq k) hk θ))
      exact hcont.aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hF_lim] with θ hθ hmem
      exact (hθ hmem).comp hseq_lim
  have hB_int : IntervalIntegrable B_out volume (-s.δ) (2 * Real.pi - s.δ) := by
    refine (hdom_int.const_mul (M_pY * max M_exp 1 * M_dX / η)).mono_fun' hB_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae_arcs] with θ hθ_mem hθ_arc
    have hθ := hθ_arc hθ_mem
    obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ hθ
    let ζ := circleMap 0 1 θ
    have hζn : ‖ζ‖ = 1 := norm_circleMap_zero_one θ
    have h2 : ‖(deriv s.X ζ)⁻¹‖ ≤ M_dX := hM_dX _ hζn.le hζu hζuc
    have h3 : ‖(rhSqrtMinus s.δ θ)⁻¹‖ = ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) := by
      rw [norm_inv, rhSqrtMinus_norm hδ hπ hθ, Real.sqrt_eq_rpow, ← Real.rpow_neg (norm_nonneg _)]
    have h4 : ‖(ζ - w)⁻¹‖ ≤ η⁻¹ := by
      rw [norm_inv]
      have htri : |1 - ‖w‖| ≤ ‖ζ - w‖ := by simpa only [hζn] using abs_norm_sub_norm_le ζ w
      exact inv_anti₀ hη ((min_le_right _ _).trans (by linarith [abs_nonneg (1 - ‖w‖)]))
    have h5 : ‖I * ζ‖ = 1 := by rw [norm_mul, Complex.norm_I, one_mul, hζn]
    have hpow1 : ‖(ζ ^ n)⁻¹‖ = 1 := by rw [norm_inv, norm_pow, hζn, one_pow, inv_one]
    rcases hθ with hplus | hminus
    · have hnot : θ ∉ Ioo s.δ (2 * Real.pi - s.δ) := fun h => not_lt_of_ge h.1.le hplus.2
      have hYval : s.Y ζ = Complex.exp (s.X ζ) :=
        (seam_match_gammaPlus s hplus).1.self_of_nhds hζn.ge
      have h1 : ‖juliaEval n (Complex.exp (s.X ζ))‖ ≤ M_pY := by
        rw [← hYval]; exact hM_pY ζ ⟨hζn.ge, mem_closedBall_zero_iff.mpr (by linarith)⟩
      have he : ‖Complex.exp (-s.X ζ)‖ ≤ max M_exp 1 :=
        (hM_exp ζ (mem_closedBall_zero_iff.mpr hζn.le)).trans (le_max_left _ _)
      have hrew : B_out θ = juliaEval n (Complex.exp (s.X ζ)) * Complex.exp (-s.X ζ) *
          (ζ ^ n)⁻¹ * (deriv s.X ζ)⁻¹ * (rhSqrtMinus s.δ θ)⁻¹ * (ζ - w)⁻¹ * (I * ζ) := by
        simp only [B_out, if_neg hnot, ζ, Complex.exp_neg, div_eq_mul_inv, mul_inv]; ring
      rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hpow1, h3, h5, mul_one, mul_one]
      calc
        ‖juliaEval n (Complex.exp (s.X ζ))‖ * ‖Complex.exp (-s.X ζ)‖ * ‖(deriv s.X ζ)⁻¹‖ *
            ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) * ‖(ζ - w)⁻¹‖
          ≤ M_pY * max M_exp 1 * M_dX * ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) * η⁻¹ := by gcongr
        _ = (M_pY * max M_exp 1 * M_dX / η) * ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) := by ring
    · have hYval : s.Y ζ = s.X ζ :=
        (seam_match_gammaMinus s hminus).1.self_of_nhds hζn.ge
      have h1 : ‖juliaEval n (s.X ζ)‖ ≤ M_pY := by
        rw [← hYval]; exact hM_pY ζ ⟨hζn.ge, mem_closedBall_zero_iff.mpr (by linarith)⟩
      have hrew : B_out θ = juliaEval n (s.X ζ) * (ζ ^ n)⁻¹ * (deriv s.X ζ)⁻¹ *
          (rhSqrtMinus s.δ θ)⁻¹ * (ζ - w)⁻¹ * (I * ζ) := by
        simp only [B_out, if_pos hminus, ζ, div_eq_mul_inv, mul_inv]; ring
      rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hpow1, h3, h5, mul_one, mul_one]
      have hle1 : (1 : ℝ) ≤ max M_exp 1 := le_max_right _ _
      calc
        ‖juliaEval n (s.X ζ)‖ * ‖(deriv s.X ζ)⁻¹‖ *
            ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) * ‖(ζ - w)⁻¹‖
          ≤ M_pY * M_dX * ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) * η⁻¹ := by gcongr
        _ ≤ M_pY * max M_exp 1 * M_dX * ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) * η⁻¹ := by
            have : M_pY * M_dX ≤ M_pY * max M_exp 1 * M_dX := by
              nlinarith [mul_nonneg hM_pY_nn hM_dX_pos.le]
            gcongr
        _ = (M_pY * max M_exp 1 * M_dX / η) * ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) := by ring
  refine ⟨hB_int, ?_⟩
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun θ => (2 * M_pY * M_dY / η) * ‖edgePoly s.δ (circleMap 0 1 θ)‖ ^ (-(1 / 2 : ℝ)))
    hF_meas _ (hdom_int.const_mul _) hF_lim
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : 1 < 1 + η))] with R hR1 hR_hi
  have hR1' : 1 < R := hR1
  have hR_hi' : R < 1 + η := hR_hi
  have hR_le2 : R ≤ 2 := by linarith [min_le_left (1 / 2 : ℝ) (|1 - ‖w‖| / 2)]
  have hR0 : 0 < R := zero_lt_one.trans hR1'
  filter_upwards [hae_arcs] with θ hθ_arc hθ_mem
  have hθ := hθ_arc hθ_mem
  obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ hθ
  have hζ_ep_pos : 0 < ‖edgePoly s.δ (circleMap 0 1 θ)‖ :=
    norm_pos_iff.mpr (edgePoly_ne_zero hζu hζuc)
  have hRn : ‖circleMap 0 R θ‖ = R := by
    rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg hR0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 : ‖juliaEval n (s.Y (circleMap 0 R θ))‖ ≤ M_pY :=
    hM_pY _ ⟨show 1 ≤ ‖circleMap 0 R θ‖ by rw [hRn]; exact hR1'.le,
      mem_closedBall_zero_iff.mpr (by rw [hRn]; exact hR_le2)⟩
  have h2 : ‖((circleMap 0 R θ) ^ n)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow, hRn]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hR1'.le)
  have h3 : ‖(deriv s.Y (circleMap 0 R θ))⁻¹‖ ≤ M_dY :=
    hM_dY _ (hRn.symm ▸ hR1') (hRn.symm ▸ hR_le2)
  have h4 : ‖(rhSqrt s.δ (circleMap 0 R θ))⁻¹‖ ≤
      ‖edgePoly s.δ (circleMap 0 1 θ)‖ ^ (-(1 / 2 : ℝ)) := by
    rw [norm_inv, rhSqrt_norm]
    have hep := (le_mul_of_one_le_left (norm_nonneg _) hR1'.le).trans
      (norm_edgePoly_circleMap_ge (δ := s.δ) (r := R) (θ := θ) hR0.le)
    calc
      (Real.sqrt ‖edgePoly s.δ (circleMap 0 R θ)‖)⁻¹
        ≤ (Real.sqrt ‖edgePoly s.δ (circleMap 0 1 θ)‖)⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr hζ_ep_pos) (Real.sqrt_le_sqrt hep)
      _ = ‖edgePoly s.δ (circleMap 0 1 θ)‖ ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (norm_nonneg _)]
  have h5 : ‖(circleMap 0 R θ - w)⁻¹‖ ≤ η⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ hη (hsep_out R ⟨hR1', hR_hi'⟩ θ)
  have h6 : ‖I * circleMap 0 R θ‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, hRn]; exact hR_le2
  have hrew : Fout (circleMap 0 R θ) / (circleMap 0 R θ - w) * (I * circleMap 0 R θ) =
      juliaEval n (s.Y (circleMap 0 R θ)) * ((circleMap 0 R θ) ^ n)⁻¹ *
        (deriv s.Y (circleMap 0 R θ))⁻¹ * (rhSqrt s.δ (circleMap 0 R θ))⁻¹ *
        (circleMap 0 R θ - w)⁻¹ * (I * circleMap 0 R θ) := by
    dsimp only [Fout]; ring
  rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  calc
    ‖juliaEval n (s.Y (circleMap 0 R θ))‖ * ‖((circleMap 0 R θ) ^ n)⁻¹‖ *
        ‖(deriv s.Y (circleMap 0 R θ))⁻¹‖ * ‖(rhSqrt s.δ (circleMap 0 R θ))⁻¹‖ *
        ‖(circleMap 0 R θ - w)⁻¹‖ * ‖I * circleMap 0 R θ‖
      ≤ M_pY * 1 * M_dY * ‖edgePoly s.δ (circleMap 0 1 θ)‖ ^ (-(1 / 2 : ℝ)) * η⁻¹ * 2 := by gcongr
    _ = (2 * M_pY * M_dY / η) * ‖edgePoly s.δ (circleMap 0 1 θ)‖ ^ (-(1 / 2 : ℝ)) := by ring

/-- **Exact Scalar Riemann–Hilbert Formula on `∂𝔻`:**
For every `n ≥ 1` and every `w : ℂ` with `‖w‖ ≠ 1`, `rhPsi s n w / rhSqrt s.δ w` equals the
exact Cauchy integral along `Γ₋` and `Γ₊` involving only `exp (-s.X ζ) * juliaEval n (exp (s.X ζ))`
on `Γ₋` and `juliaEval n (s.X ζ)` on `Γ₊`. -/
theorem scalar_rh_formula (s : WeldSystem) {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : ‖w‖ ≠ 1) :
    rhPsi s n w / rhSqrt s.δ w =
      (1 / (2 * Real.pi * I)) *
        (∫ θ in s.δ..(2 * Real.pi - s.δ),
          (circleMap 0 1 θ) ^ (-(n : ℤ)) *
            (Complex.exp (-s.X (circleMap 0 1 θ)) * juliaEval n (Complex.exp (s.X (circleMap 0 1 θ)))) /
            (deriv s.X (circleMap 0 1 θ) * rhSqrtPlus s.δ θ * (circleMap 0 1 θ - w)) *
            (I * circleMap 0 1 θ)) -
      (1 / (2 * Real.pi * I)) *
        (∫ θ in (-s.δ)..s.δ,
          (circleMap 0 1 θ) ^ (-(n : ℤ)) *
            juliaEval n (s.X (circleMap 0 1 θ)) /
            (deriv s.X (circleMap 0 1 θ) * rhSqrtPlus s.δ θ * (circleMap 0 1 θ - w)) *
            (I * circleMap 0 1 θ)) := by
  have _ := hn
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hR := s.charts.regular s.strip
  let Fin (z : ℂ) : ℂ := edgeResidual s.X n 1 z / (deriv s.X z * rhSqrt s.δ z)
  let Fout (z : ℂ) : ℂ := juliaEval n (s.Y z) / (z ^ n * deriv s.Y z * rhSqrt s.δ z)
  let B_in (θ : ℝ) : ℂ :=
    edgeResidual s.X n 1 (circleMap 0 1 θ) /
      (deriv s.X (circleMap 0 1 θ) * rhSqrtPlus s.δ θ * (circleMap 0 1 θ - w)) *
      (I * circleMap 0 1 θ)
  let B_out (θ : ℝ) : ℂ :=
    if θ ∈ Ioo s.δ (2 * Real.pi - s.δ) then
      juliaEval n (s.X (circleMap 0 1 θ)) /
        ((circleMap 0 1 θ) ^ n * deriv s.X (circleMap 0 1 θ) * rhSqrtMinus s.δ θ *
          (circleMap 0 1 θ - w)) * (I * circleMap 0 1 θ)
    else
      juliaEval n (Complex.exp (s.X (circleMap 0 1 θ))) /
        ((circleMap 0 1 θ) ^ n * (Complex.exp (s.X (circleMap 0 1 θ)) * deriv s.X (circleMap 0 1 θ)) *
          rhSqrtMinus s.δ θ * (circleMap 0 1 θ - w)) * (I * circleMap 0 1 θ)
  have hFin_ana : AnalyticOnNhd ℂ Fin (ball (0 : ℂ) 1) := by
    intro z hz
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hzu : z ≠ s.u := fun he => hzn.ne (he ▸ s.unit)
    have hzuc : z ≠ conj s.u := fun he => hzn.ne (he ▸ (norm_conj _).trans s.unit)
    have hnot : z ∉ closedGammaMinus s.δ := by
      rintro ⟨φ, _, rfl⟩; exact hzn.ne (norm_circleMap_zero_one φ)
    have hX := hR.xin z hzn.le hzu hzuc
    have hER : AnalyticAt ℂ (edgeResidual s.X n 1) z :=
      ((edgeResidual_diffCont s.charts.inside s.charts.zero n 1).differentiableOn.analyticOnNhd
        isOpen_ball) z hz
    exact hER.div (hX.1.deriv.fun_mul (rhSqrt_analyticAt hδ hπ hnot))
      (mul_ne_zero hX.2 (rhSqrt_ne_zero hzu hzuc))
  have hFout_ana : AnalyticOnNhd ℂ Fout {z : ℂ | 1 < ‖z‖} := by
    intro z hz
    have hz1 : 1 < ‖z‖ := hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
    have hzu : z ≠ s.u := fun he => hz1.ne' (he ▸ s.unit)
    have hzuc : z ≠ conj s.u := fun he => hz1.ne' (he ▸ (norm_conj _).trans s.unit)
    have hnot : z ∉ closedGammaMinus s.δ := by
      rintro ⟨φ, _, rfl⟩; exact hz1.ne' (norm_circleMap_zero_one φ)
    have hY := hR.yout z hz1
    have hp : AnalyticAt ℂ (fun v => juliaEval n (s.Y v)) z :=
      (((juliaPoly n).differentiable.differentiableOn.analyticOnNhd isOpen_univ) _ (mem_univ _)).comp hY.1
    exact hp.div (((analyticAt_id.pow n).fun_mul hY.1.deriv).fun_mul (rhSqrt_analyticAt hδ hπ hnot))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero n hz0) hY.2) (rhSqrt_ne_zero hzu hzuc))
  let η : ℝ := min (1 / 2) (|1 - ‖w‖| / 2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hw.symm)))
  have hcauchy_in_const : ∀ r ∈ Ioo (1 - η) 1,
      (1 / (2 * Real.pi * I)) *
        (∫ θ in (-s.δ)..(2 * Real.pi - s.δ),
          Fin (circleMap 0 r θ) / (circleMap 0 r θ - w) * (I * circleMap 0 r θ)) =
      if ‖w‖ < 1 then rhPsi s n w / rhSqrt s.δ w else 0 := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1, min_le_left (1 / 2 : ℝ) (|1 - ‖w‖| / 2)]
    have hne : ‖w‖ ≠ r := by
      intro heq
      have h3 : η ≤ |1 - ‖w‖| / 2 := min_le_right _ _
      rw [heq, abs_of_pos (by linarith [hr.2])] at h3
      linarith [hr.1, hr.2]
    rw [← circleIntegral_eq_shifted (fun ζ => Fin ζ / (ζ - w)) r s.δ,
      cauchy_interior_circle hFin_ana hr0 hr.2 hne]
    by_cases hw1 : ‖w‖ < 1
    · have hwr : ‖w‖ < r := by
        have h3 : η ≤ |1 - ‖w‖| / 2 := min_le_right _ _
        rw [abs_of_pos (by linarith)] at h3; linarith [hr.1]
      rw [if_pos hwr, if_pos hw1]
      simp only [Fin, rhPsi, if_pos hw1, div_div]
    · rw [if_neg (by linarith [hr.2] : ¬ ‖w‖ < r), if_neg hw1]
  have hcauchy_out_const : ∀ R ∈ Ioo 1 (1 + η),
      -((1 / (2 * Real.pi * I)) *
        (∫ θ in (-s.δ)..(2 * Real.pi - s.δ),
          Fout (circleMap 0 R θ) / (circleMap 0 R θ - w) * (I * circleMap 0 R θ))) =
      if 1 < ‖w‖ then rhPsi s n w / rhSqrt s.δ w else 0 := by
    intro R hR
    have hne : ‖w‖ ≠ R := by
      intro heq
      have h3 : η ≤ |1 - ‖w‖| / 2 := min_le_right _ _
      rw [heq, abs_of_neg (by linarith [hR.1])] at h3
      linarith [hR.1, hR.2]
    rw [← circleIntegral_eq_shifted (fun ζ => Fout ζ / (ζ - w)) R s.δ,
      cauchy_exterior_circle hFout_ana (F_out_tendsto_zero s n) hR.1 hne]
    by_cases hw1 : 1 < ‖w‖
    · have hRw : R < ‖w‖ := by
        have h3 : η ≤ |1 - ‖w‖| / 2 := min_le_right _ _
        rw [abs_of_neg (by linarith)] at h3; linarith [hR.2]
      rw [if_pos hRw, if_pos hw1]
      simp only [Fout, rhPsi, if_neg hw1.not_gt, div_div]
    · rw [if_neg (by linarith [hR.1] : ¬ R < ‖w‖), if_neg hw1]
  obtain ⟨hBin_int, hlim_in⟩ := rh_inner_boundary_limit s n hw
  obtain ⟨hBout_int, hlim_out⟩ := rh_outer_boundary_limit s n hw
  have hEq_in : (1 / (2 * Real.pi * I)) * (∫ θ in (-s.δ)..(2 * Real.pi - s.δ), B_in θ) =
      if ‖w‖ < 1 then rhPsi s n w / rhSqrt s.δ w else 0 := by
    have h1 := hlim_in.const_mul (1 / (2 * Real.pi * I))
    have h2 : Tendsto (fun r : ℝ => (1 / (2 * Real.pi * I)) *
        (∫ θ in (-s.δ)..(2 * Real.pi - s.δ),
          Fin (circleMap 0 r θ) / (circleMap 0 r θ - w) * (I * circleMap 0 r θ)))
        (𝓝[<] 1) (𝓝 (if ‖w‖ < 1 then rhPsi s n w / rhSqrt s.δ w else 0)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_mem_nhdsWithin (s := Iio (1 : ℝ)),
        nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : 1 - η < 1))] with r hr1 hr_lo
      exact (hcauchy_in_const r ⟨hr_lo, hr1⟩).symm
    exact tendsto_nhds_unique h1 h2
  have hEq_out : -((1 / (2 * Real.pi * I)) * (∫ θ in (-s.δ)..(2 * Real.pi - s.δ), B_out θ)) =
      if 1 < ‖w‖ then rhPsi s n w / rhSqrt s.δ w else 0 := by
    have h1 := (hlim_out.const_mul (1 / (2 * Real.pi * I))).neg
    have h2 : Tendsto (fun R : ℝ => -((1 / (2 * Real.pi * I)) *
        (∫ θ in (-s.δ)..(2 * Real.pi - s.δ),
          Fout (circleMap 0 R θ) / (circleMap 0 R θ - w) * (I * circleMap 0 R θ))))
        (𝓝[>] 1) (𝓝 (if 1 < ‖w‖ then rhPsi s n w / rhSqrt s.δ w else 0)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ)),
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : 1 < 1 + η))] with R hR1 hR_hi
      exact (hcauchy_out_const R ⟨hR1, hR_hi⟩).symm
    exact tendsto_nhds_unique h1 h2
  have hsum_val : rhPsi s n w / rhSqrt s.δ w =
      (1 / (2 * Real.pi * I)) * (∫ θ in (-s.δ)..(2 * Real.pi - s.δ), B_in θ) -
      (1 / (2 * Real.pi * I)) * (∫ θ in (-s.δ)..(2 * Real.pi - s.δ), B_out θ) := by
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · rw [hEq_in, if_pos hlt]
      have h0 : -((1 / (2 * Real.pi * I)) * (∫ θ in (-s.δ)..(2 * Real.pi - s.δ), B_out θ)) = 0 := by
        rw [hEq_out, if_neg hlt.not_gt]
      linear_combination -h0
    · rw [hEq_in, if_neg hgt.not_gt]
      have h0 : -((1 / (2 * Real.pi * I)) * (∫ θ in (-s.δ)..(2 * Real.pi - s.δ), B_out θ)) =
          rhPsi s n w / rhSqrt s.δ w := by
        rw [hEq_out, if_pos hgt]
      linear_combination -h0
  have hsub_int : IntervalIntegrable (fun θ => B_in θ - B_out θ) volume (-s.δ) (2 * Real.pi - s.δ) :=
    hBin_int.sub hBout_int
  have hsub_left : IntervalIntegrable (fun θ => B_in θ - B_out θ) volume (-s.δ) s.δ :=
    hsub_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
  have hsub_right : IntervalIntegrable (fun θ => B_in θ - B_out θ) volume s.δ (2 * Real.pi - s.δ) :=
    hsub_int.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩) right_mem_uIcc)
  rw [hsum_val, ← mul_sub, ← intervalIntegral.integral_sub hBin_int hBout_int,
    ← intervalIntegral.integral_add_adjacent_intervals hsub_left hsub_right]
  have hcongr_minus :
      (∫ θ in s.δ..(2 * Real.pi - s.δ), B_in θ - B_out θ) =
      ∫ θ in s.δ..(2 * Real.pi - s.δ), rhGammaMinusIntegrand s n w (juliaEval n) θ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (2 * Real.pi - s.δ))]
      with θ hne2 hmem
    rw [uIoc_of_le (by linarith : s.δ ≤ 2 * Real.pi - s.δ)] at hmem
    have hθ : θ ∈ Ioo s.δ (2 * Real.pi - s.δ) := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne2⟩
    let ζ := circleMap 0 1 θ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp ((norm_circleMap_zero_one θ).symm ▸ zero_lt_one)
    simp only [B_in, B_out, if_pos hθ, rhGammaMinusIntegrand]
    rw [edgeResidual_eq hζ0, rhSqrtMinus_eq_neg_plus_on_gammaMinus hθ, zpow_neg, zpow_natCast]
    have hres : residual (fun z => juliaEval n z / ((1 : ℝ) : ℂ)) (s.X ζ) =
        Complex.exp (-s.X ζ) * juliaEval n (Complex.exp (s.X ζ)) - juliaEval n (s.X ζ) := by
      simp [residual]
    rw [hres]
    simp only [ζ, div_eq_mul_inv, mul_inv, inv_neg]
    ring
  have hcongr_plus :
      (∫ θ in (-s.δ)..s.δ, B_in θ - B_out θ) =
      -(∫ θ in (-s.δ)..s.δ, rhGammaPlusIntegrand s n w (juliaEval n) θ) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton s.δ)] with θ hne1 hmem
    rw [uIoc_of_le (by linarith : -s.δ ≤ s.δ)] at hmem
    have hθ : θ ∈ Ioo (-s.δ) s.δ := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne1⟩
    have hnot : θ ∉ Ioo s.δ (2 * Real.pi - s.δ) := fun h => not_lt_of_ge h.1.le hθ.2
    let ζ := circleMap 0 1 θ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp ((norm_circleMap_zero_one θ).symm ▸ zero_lt_one)
    simp only [B_in, B_out, if_neg hnot, rhGammaPlusIntegrand]
    rw [edgeResidual_eq hζ0, rhSqrtMinus_eq_plus_on_gammaPlus hθ, zpow_neg, zpow_natCast]
    have hres : residual (fun z => juliaEval n z / ((1 : ℝ) : ℂ)) (s.X ζ) =
        Complex.exp (-s.X ζ) * juliaEval n (Complex.exp (s.X ζ)) - juliaEval n (s.X ζ) := by
      simp [residual]
    rw [hres]
    have hexp_inv : Complex.exp (s.X ζ) ≠ 0 := Complex.exp_ne_zero _
    rw [Complex.exp_neg]
    by_cases hd0 : deriv s.X ζ * rhSqrtPlus s.δ θ * (ζ - w) = 0
    · have h1 : ζ ^ n * (Complex.exp (s.X ζ) * deriv s.X ζ) * rhSqrtPlus s.δ θ * (ζ - w) = 0 := by
        calc
          ζ ^ n * (Complex.exp (s.X ζ) * deriv s.X ζ) * rhSqrtPlus s.δ θ * (ζ - w)
            = ζ ^ n * Complex.exp (s.X ζ) * (deriv s.X ζ * rhSqrtPlus s.δ θ * (ζ - w)) := by ring
          _ = 0 := by rw [hd0, mul_zero]
      rw [h1, hd0]
      simp
    · have hX0 : deriv s.X ζ ≠ 0 := fun h => hd0 (by simp [h])
      have hS0 : rhSqrtPlus s.δ θ ≠ 0 := fun h => hd0 (by simp [h])
      have hzw0 : ζ - w ≠ 0 := fun h => hd0 (by simp [h])
      field_simp [hζ0, hexp_inv, hX0, hS0, hzw0]
      ring
  rw [hcongr_plus, hcongr_minus]
  dsimp only [rhGammaMinusIntegrand, rhGammaPlusIntegrand]
  ring

/-! ### Miracle 1: Exact Arc Collapse for Any Julia-Invariant Field & Canonical `juliaLimitField` -/

/-- **Miracle 1 (Pointwise Arc Collapse on `Γ₋`):**
If `Q` satisfies the Julia functional equation `residual Q (s.X ζ) = 0` on `Γ₋`, then the
`Γ₋` RH integrand equals `rhCollapsedIntegrand s n w Q θ`. -/
theorem rhGammaMinusIntegrand_eq_collapsed (s : WeldSystem) (n : ℕ) (w : ℂ) (Q : ℂ → ℂ)
    {θ : ℝ} (hθ : θ ∈ Ioo s.δ (2 * Real.pi - s.δ))
    (hQ : residual Q (s.X (circleMap 0 1 θ)) = 0) :
    rhGammaMinusIntegrand s n w Q θ = rhCollapsedIntegrand s n w Q θ := by
  have hinv : Complex.exp (-s.X (circleMap 0 1 θ)) * Q (Complex.exp (s.X (circleMap 0 1 θ))) =
      Q (s.X (circleMap 0 1 θ)) := sub_eq_zero.mp hQ
  unfold rhGammaMinusIntegrand rhCollapsedIntegrand
  rw [hinv, rhSqrtMinus_eq_neg_plus_on_gammaMinus hθ, mul_neg, neg_mul, div_neg, neg_mul, neg_neg]

/-- **Miracle 1 (Pointwise Arc Collapse on `Γ₊`):**
On `Γ₊`, `-rhGammaPlusIntegrand s n w Q θ = rhCollapsedIntegrand s n w Q θ`. -/
theorem neg_rhGammaPlusIntegrand_eq_collapsed (s : WeldSystem) (n : ℕ) (w : ℂ) (Q : ℂ → ℂ)
    {θ : ℝ} (hθ : θ ∈ Ioo (-s.δ) s.δ) :
    -rhGammaPlusIntegrand s n w Q θ = rhCollapsedIntegrand s n w Q θ := by
  unfold rhGammaPlusIntegrand rhCollapsedIntegrand
  rw [rhSqrtMinus_eq_plus_on_gammaPlus hθ]

/-- **Miracle 1 (Exact Scalar RH Arc Collapse):**
Replacing `juliaEval n` by any Julia-invariant field `Q` collapses both arc integrals
(`Γ₋` and `Γ₊`) into the single exterior-trace integral with `rhSqrtMinus`. -/
theorem scalar_rh_collapsed_limit (s : WeldSystem) (n : ℕ) (w : ℂ) (Q : ℂ → ℂ)
    (hQ : ∀ θ ∈ Ioo s.δ (2 * Real.pi - s.δ), residual Q (s.X (circleMap 0 1 θ)) = 0)
    (hint : IntervalIntegrable (rhCollapsedIntegrand s n w Q) volume (-s.δ) (2 * Real.pi - s.δ)) :
    (1 / (2 * Real.pi * I)) * (∫ θ in s.δ..(2 * Real.pi - s.δ), rhGammaMinusIntegrand s n w Q θ) -
    (1 / (2 * Real.pi * I)) * (∫ θ in (-s.δ)..s.δ, rhGammaPlusIntegrand s n w Q θ) =
      -(1 / (2 * Real.pi * I)) *
        ∫ θ in (-s.δ)..(2 * Real.pi - s.δ),
          (circleMap 0 1 θ) ^ (-(n : ℤ)) * Q (s.X (circleMap 0 1 θ)) /
            (deriv s.X (circleMap 0 1 θ) * rhSqrtMinus s.δ θ * (circleMap 0 1 θ - w)) *
            (I * circleMap 0 1 θ) := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hleft : IntervalIntegrable (rhCollapsedIntegrand s n w Q) volume (-s.δ) s.δ :=
    hint.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
  have hright : IntervalIntegrable (rhCollapsedIntegrand s n w Q) volume s.δ (2 * Real.pi - s.δ) :=
    hint.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩) right_mem_uIcc)
  have hm : (∫ θ in s.δ..(2 * Real.pi - s.δ), rhGammaMinusIntegrand s n w Q θ) =
      ∫ θ in s.δ..(2 * Real.pi - s.δ), rhCollapsedIntegrand s n w Q θ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (2 * Real.pi - s.δ))]
      with θ hne hmem
    rw [uIoc_of_le (by linarith : s.δ ≤ 2 * Real.pi - s.δ)] at hmem
    have hθ : θ ∈ Ioo s.δ (2 * Real.pi - s.δ) := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    exact rhGammaMinusIntegrand_eq_collapsed s n w Q hθ (hQ θ hθ)
  have hp : -(∫ θ in (-s.δ)..s.δ, rhGammaPlusIntegrand s n w Q θ) =
      ∫ θ in (-s.δ)..s.δ, rhCollapsedIntegrand s n w Q θ := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton s.δ)] with θ hne hmem
    rw [uIoc_of_le (by linarith : -s.δ ≤ s.δ)] at hmem
    have hθ : θ ∈ Ioo (-s.δ) s.δ := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    exact neg_rhGammaPlusIntegrand_eq_collapsed s n w Q hθ
  have hcomb :
      (1 / (2 * Real.pi * I)) * (∫ θ in s.δ..(2 * Real.pi - s.δ), rhGammaMinusIntegrand s n w Q θ) -
      (1 / (2 * Real.pi * I)) * (∫ θ in (-s.δ)..s.δ, rhGammaPlusIntegrand s n w Q θ) =
      (1 / (2 * Real.pi * I)) * (∫ θ in (-s.δ)..(2 * Real.pi - s.δ), rhCollapsedIntegrand s n w Q θ) := by
    rw [sub_eq_add_neg, hm, ← mul_neg, hp, ← mul_add, add_comm,
      intervalIntegral.integral_add_adjacent_intervals hleft hright]
  rw [hcomb]
  have hneg_int : (∫ θ in (-s.δ)..(2 * Real.pi - s.δ), rhCollapsedIntegrand s n w Q θ) =
      -(∫ θ in (-s.δ)..(2 * Real.pi - s.δ),
        (circleMap 0 1 θ) ^ (-(n : ℤ)) * Q (s.X (circleMap 0 1 θ)) /
          (deriv s.X (circleMap 0 1 θ) * rhSqrtMinus s.δ θ * (circleMap 0 1 θ - w)) *
          (I * circleMap 0 1 θ)) := by
    rw [← intervalIntegral.integral_neg]; rfl
  rw [hneg_int]
  ring

/-- Canonical analytic continuation of the Kneser–Julia limit `P` to `liveCore s.X` and
the negative seam `s.X '' Γ₋` via `exp (-z) * limUnder (juliaEval n (exp z))`. -/
def juliaLimitField (s : WeldSystem) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ liveCore s.X then limUnder atTop (fun n => juliaEval n z)
    else Complex.exp (-z) * limUnder atTop (fun n => juliaEval n (Complex.exp z))

private theorem tendsto_of_forall_ultrafilter_le_atTop {α : Type*} [TopologicalSpace α]
    {f : ℕ → α} {x : α}
    (h : ∀ l : Ultrafilter ℕ, (l : Filter ℕ) ≤ atTop → Tendsto f (l : Filter ℕ) (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  intro t ht
  by_contra hnt
  haveI hne : (atTop ⊓ 𝓟 (f ⁻¹' t)ᶜ).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro u hu
    by_contra hemp
    apply hnt
    show f ⁻¹' t ∈ atTop
    exact mem_of_superset hu fun n hn => by_contra fun hnt' => hemp ⟨n, hn, hnt'⟩
  let l := Ultrafilter.of (atTop ⊓ 𝓟 (f ⁻¹' t)ᶜ)
  have hl : (l : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have h1 : f ⁻¹' t ∈ (l : Filter ℕ) := h l hl ht
  have h2 : (f ⁻¹' t)ᶜ ∈ (l : Filter ℕ) :=
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)
  exact l.neBot.ne (empty_mem_iff_bot.mp (by simpa using inter_mem h1 h2))

/-- On `liveCore s.X`, `juliaEval n` converges pointwise to `juliaLimitField s`, which is
analytic on `liveCore s.X`, satisfies `residual = 0` on `s.X '' ball 0 1`, and agrees with `P`
in a neighborhood of `0`. -/
theorem juliaLimitField_spec (s : WeldSystem) :
    AnalyticOnNhd ℂ (juliaLimitField s) (liveCore s.X) ∧
    (juliaLimitField s =ᶠ[𝓝 (0 : ℂ)] P) ∧
    (∀ z ∈ s.X '' ball (0 : ℂ) 1, residual (juliaLimitField s) z = 0) ∧
    (∀ z ∈ liveCore s.X, Tendsto (fun n => juliaEval n z) atTop (𝓝 (juliaLimitField s z))) := by
  obtain ⟨B, hB, hbound⟩ := s.charts.uniform_edge_bound s.strip
  have hR := s.charts.regular s.strip
  have hpre : IsPreconnected (liveCore s.X) := Preprint.core_connected s
  have h0_mem : (0 : ℂ) ∈ liveCore s.X := Or.inl ⟨0, mem_ball_self zero_lt_one, s.charts.zero⟩
  -- Pick one ultrafilter limit `f₀` on `liveCore s.X`
  let l₀ := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨f₀, hf₀_ana, hf₀_0, hf₀_J, hf₀_R, hf₀_B, hf₀_lim⟩ :=
    core_ultrafilter_limit hR s.charts.inside s.charts.zero
      (tendsto_id.mono_left (Ultrafilter.of_le (atTop : Filter ℕ))) hB hbound
  have hf₀_P : f₀ =ᶠ[𝓝 (0 : ℂ)] P := s.core_unique ⟨hf₀_ana, hf₀_0, hf₀_J, hf₀_R, hf₀_B⟩
  -- Every ultrafilter limit agrees with `f₀` on all of `liveCore s.X` by identity theorem
  have hconv (z : ℂ) (hz : z ∈ liveCore s.X) :
      Tendsto (fun n => juliaEval n z) atTop (𝓝 (f₀ z)) := by
    apply tendsto_of_forall_ultrafilter_le_atTop
    intro l hl
    obtain ⟨f, hf_ana, hf_0, hf_J, hf_R, hf_B, hf_lim⟩ :=
      core_ultrafilter_limit hR s.charts.inside s.charts.zero
        (tendsto_id.mono_left hl) hB hbound
    have hf_P : f =ᶠ[𝓝 (0 : ℂ)] P := s.core_unique ⟨hf_ana, hf_0, hf_J, hf_R, hf_B⟩
    have heq : EqOn f f₀ (liveCore s.X) :=
      hf_ana.eqOn_of_preconnected_of_eventuallyEq hf₀_ana hpre h0_mem (hf_P.trans hf₀_P.symm)
    simpa only [heq hz] using hf_lim z hz
  have hEq_core : EqOn (juliaLimitField s) f₀ (liveCore s.X) := by
    intro z hz
    classical
    rw [juliaLimitField, if_pos hz]
    exact (hconv z hz).limUnder_eq
  have hopen : IsOpen (liveCore s.X) := by
    have hX (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : AnalyticAt ℂ s.X w ∧ deriv s.X w ≠ 0 := by
      have hn := mem_ball_zero_iff.mp hw
      exact hR.xin w hn.le (fun he => hn.ne (he ▸ s.unit))
        (fun he => hn.ne (he ▸ (norm_conj _).trans s.unit))
    have himg {G : ℂ → ℂ} (hG : ∀ w ∈ ball (0 : ℂ) 1, AnalyticAt ℂ G w ∧ deriv G w ≠ 0) :
        IsOpen (G '' ball (0 : ℂ) 1) := by
      apply isOpen_iff_mem_nhds.mpr
      rintro _ ⟨w, hw, rfl⟩
      exact map_nhds_of_analytic_regular (hG w hw).1 (hG w hw).2
        (Filter.image_mem_map (isOpen_ball.mem_nhds hw))
    refine (himg hX).union (himg fun w hw => ?_)
    have hx := hX w hw
    have hd := (Complex.hasDerivAt_exp (s.X w)).comp w hx.1.differentiableAt.hasDerivAt
    exact ⟨analyticAt_cexp.comp hx.1, hd.deriv ▸ mul_ne_zero (Complex.exp_ne_zero _) hx.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (hf₀_ana z hz).congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun u hu => (hEq_core hu).symm)
  · exact (Filter.eventuallyEq_of_mem (hopen.mem_nhds h0_mem) fun u hu => hEq_core hu).trans hf₀_P
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    have h1 : s.X w ∈ liveCore s.X := Or.inl ⟨w, hw, rfl⟩
    have h2 : Complex.exp (s.X w) ∈ liveCore s.X := Or.inr ⟨w, hw, rfl⟩
    rw [residual, hEq_core h1, hEq_core h2, hf₀_J (s.X w) ⟨w, hw, rfl⟩, ← mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_mul, sub_self]
  · intro z hz
    rw [hEq_core hz]
    exact hconv z hz

/-- On `Γ₋`, `juliaLimitField s` satisfies the exact Julia functional equation `residual = 0`. -/
theorem juliaLimitField_residual_zero_gammaMinus (s : WeldSystem) {θ : ℝ}
    (hθ : θ ∈ Ioo s.δ (2 * Real.pi - s.δ)) :
    residual (juliaLimitField s) (s.X (circleMap 0 1 θ)) = 0 := by
  classical
  let ζ := circleMap 0 1 θ
  have hexp_mem : Complex.exp (s.X ζ) ∈ liveCore s.X := (seam_match_gammaMinus s hθ).2
  obtain ⟨hana, _, hres_in, hconv⟩ := juliaLimitField_spec s
  by_cases hmem : s.X ζ ∈ liveCore s.X
  · -- Continuity from inside `ball 0 1`
    have hrad : Tendsto (fun r : ℝ => circleMap 0 r θ) (𝓝[<] 1) (𝓝 ζ) := by
      have hc : Continuous (fun r : ℝ => circleMap 0 r θ) := by
        simp only [circleMap_zero_r]; fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hδ := s.charts.lift.pos
    have hπ := s.charts.lift.lt
    obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ (Or.inr hθ)
    have hX := (s.charts.regular s.strip).xin ζ (norm_circleMap_zero_one θ).le hζu hζuc
    have hXrad : Tendsto (fun r : ℝ => s.X (circleMap 0 r θ)) (𝓝[<] 1) (𝓝 (s.X ζ)) :=
      hX.1.continuousAt.tendsto.comp hrad
    have h1 : Tendsto (fun r : ℝ => residual (juliaLimitField s) (s.X (circleMap 0 r θ)))
        (𝓝[<] 1) (𝓝 (residual (juliaLimitField s) (s.X ζ))) :=
      ((hXrad.neg.cexp).mul ((hana _ hexp_mem).continuousAt.tendsto.comp (hXrad.cexp))).sub
        ((hana _ hmem).continuousAt.tendsto.comp hXrad)
    have h0 : Tendsto (fun r : ℝ => residual (juliaLimitField s) (s.X (circleMap 0 r θ)))
        (𝓝[<] 1) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_mem_nhdsWithin (s := Iio (1 : ℝ)),
        nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r hr1 hr0
      have hrb : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, circleMap_zero_r, norm_mul, Complex.norm_of_nonneg (le_of_lt hr0),
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
      exact (hres_in _ ⟨circleMap 0 r θ, hrb, rfl⟩).symm
    exact tendsto_nhds_unique h1 h0
  · rw [residual, juliaLimitField, if_pos hexp_mem, juliaLimitField, if_neg hmem, sub_self]

/-- **Miracle 1 Applied to the Canonical Kneser–Julia Limit Field `juliaLimitField s`:**
Using `uniform_edge_bound_rpow` with `γ₀ = 1/8` (giving integrable exponent `-5/8 > -1`),
the RH integrand for `juliaLimitField s` is unconditionally `IntervalIntegrable` on `∂𝔻`
and both arc integrals collapse into the single exterior-trace integral with `rhSqrtMinus`. -/
theorem juliaLimitField_rh_collapsed (s : WeldSystem) (n : ℕ) {w : ℂ} (hw : ‖w‖ ≠ 1) :
    IntervalIntegrable (rhCollapsedIntegrand s n w (juliaLimitField s)) volume
      (-s.δ) (2 * Real.pi - s.δ) ∧
    (1 / (2 * Real.pi * I)) *
      (∫ θ in s.δ..(2 * Real.pi - s.δ), rhGammaMinusIntegrand s n w (juliaLimitField s) θ) -
    (1 / (2 * Real.pi * I)) *
      (∫ θ in (-s.δ)..s.δ, rhGammaPlusIntegrand s n w (juliaLimitField s) θ) =
      -(1 / (2 * Real.pi * I)) *
        ∫ θ in (-s.δ)..(2 * Real.pi - s.δ),
          (circleMap 0 1 θ) ^ (-(n : ℤ)) * juliaLimitField s (s.X (circleMap 0 1 θ)) /
            (deriv s.X (circleMap 0 1 θ) * rhSqrtMinus s.δ θ * (circleMap 0 1 θ - w)) *
            (I * circleMap 0 1 θ) := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hR := s.charts.regular s.strip
  obtain ⟨hana, _, _, hconv⟩ := juliaLimitField_spec s
  obtain ⟨B, hB, hbound⟩ := s.charts.uniform_edge_bound_rpow s.strip (γ₀ := 1 / 8) (by norm_num)
  obtain ⟨M_dX, hM_dX_pos, hM_dX⟩ := exists_bound_inv_deriv_X s
  obtain ⟨M_exp, hM_exp⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_exp.continuousOn.comp s.charts.inside.continuousOn_ball.neg (mapsTo_univ _ _))
  have hM_exp_nn : 0 ≤ M_exp := (norm_nonneg _).trans (hM_exp 0 (mem_closedBall_self zero_le_one))
  let η := |1 - ‖w‖|
  have hη : 0 < η := abs_pos.mpr (sub_ne_zero.mpr hw.symm)
  have hdom : IntervalIntegrable (fun θ : ℝ => ‖edgePoly s.δ (circleMap 0 1 θ)‖ ^ (-(5 / 8 : ℝ)))
      volume (-s.δ) (2 * Real.pi - s.δ) :=
    intervalIntegrable_edgePoly_rpow hδ hπ (by norm_num) (by norm_num)
  have hae_arcs : ∀ᵐ θ ∂volume, θ ∈ Ι (-s.δ) (2 * Real.pi - s.δ) →
      θ ∈ Ioo (-s.δ) s.δ ∪ Ioo s.δ (2 * Real.pi - s.δ) := by
    filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton s.δ),
      compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (2 * Real.pi - s.δ))] with θ h1 h2 hmem
    rw [uIoc_of_le (by linarith : -s.δ ≤ 2 * Real.pi - s.δ)] at hmem
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact Or.inl ⟨hmem.1, hlt⟩
    · exact Or.inr ⟨hgt, lt_of_le_of_ne hmem.2 h2⟩
  -- Strong measurability via continuous-on-open pieces `Γ₊` and `Γ₋`
  have hcont_plus : ContinuousOn (rhCollapsedIntegrand s n w (juliaLimitField s)) (Ioo (-s.δ) s.δ) := by
    intro θ hθ
    have hζn : ‖circleMap 0 1 θ‖ = 1 := norm_circleMap_zero_one θ
    have hζ0 : circleMap 0 1 θ ≠ 0 := norm_pos_iff.mp (hζn.symm ▸ zero_lt_one)
    obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ (Or.inl hθ)
    have hX := hR.xin (circleMap 0 1 θ) hζn.le hζu hζuc
    have hXmem : s.X (circleMap 0 1 θ) ∈ liveCore s.X := (seam_match_gammaPlus s hθ).2
    have hc1 : ContinuousAt (circleMap 0 1) θ := (continuous_circleMap 0 1).continuousAt
    have hc_X : ContinuousAt (fun φ : ℝ => s.X (circleMap 0 1 φ)) θ :=
      ContinuousAt.comp (g := s.X) (f := circleMap 0 1) hX.1.continuousAt hc1
    have hc_dX : ContinuousAt (fun φ : ℝ => deriv s.X (circleMap 0 1 φ)) θ :=
      ContinuousAt.comp (g := deriv s.X) (f := circleMap 0 1) hX.1.deriv.continuousAt hc1
    have hc_Q : ContinuousAt (fun φ : ℝ => juliaLimitField s (s.X (circleMap 0 1 φ))) θ :=
      ContinuousAt.comp (g := juliaLimitField s) (f := fun φ => s.X (circleMap 0 1 φ))
        (hana _ hXmem).continuousAt hc_X
    have hc_S : ContinuousAt (rhSqrtMinus s.δ) θ := by
      have hana_S := rhSqrt_analyticAt hδ hπ (circleMap_not_mem_closedGammaMinus hδ hπ hθ)
      refine (ContinuousAt.comp (g := rhSqrt s.δ) (f := circleMap 0 1) hana_S.continuousAt hc1).congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with φ hφ
      classical
      have hnot : φ ∉ Ioo s.δ (2 * Real.pi - s.δ) := fun h => not_lt_of_ge h.1.le hφ.2
      exact (if_neg hnot).symm
    have hS_ne : rhSqrtMinus s.δ θ ≠ 0 := by
      intro hz
      have hsq := rhSqrtMinus_sq hδ hπ (Or.inl hθ)
      rw [hz, zero_pow two_ne_zero] at hsq
      exact edgePoly_ne_zero hζu hζuc hsq.symm
    have hzw_ne : circleMap 0 1 θ - w ≠ 0 := fun heq => hw (by rw [← sub_eq_zero.mp heq, hζn])
    have hc_all : ContinuousAt (rhCollapsedIntegrand s n w (juliaLimitField s)) θ := by
      unfold rhCollapsedIntegrand
      exact (((((hc1.zpow₀ (-(n : ℤ)) (Or.inl hζ0)).mul hc_Q).div
        ((hc_dX.mul hc_S).mul (hc1.sub continuousAt_const))
        (mul_ne_zero (mul_ne_zero hX.2 hS_ne) hzw_ne)).mul (continuousAt_const.mul hc1)).neg)
    exact hc_all.continuousWithinAt
  have hcont_minus : ContinuousOn (rhCollapsedIntegrand s n w (juliaLimitField s))
      (Ioo s.δ (2 * Real.pi - s.δ)) := by
    intro θ hθ
    have hζn : ‖circleMap 0 1 θ‖ = 1 := norm_circleMap_zero_one θ
    have hζ0 : circleMap 0 1 θ ≠ 0 := norm_pos_iff.mp (hζn.symm ▸ zero_lt_one)
    obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ (Or.inr hθ)
    have hX := hR.xin (circleMap 0 1 θ) hζn.le hζu hζuc
    have hexp_mem : Complex.exp (s.X (circleMap 0 1 θ)) ∈ liveCore s.X := (seam_match_gammaMinus s hθ).2
    have hc1 : ContinuousAt (circleMap 0 1) θ := (continuous_circleMap 0 1).continuousAt
    have hc_X : ContinuousAt (fun φ : ℝ => s.X (circleMap 0 1 φ)) θ :=
      ContinuousAt.comp (g := s.X) (f := circleMap 0 1) hX.1.continuousAt hc1
    have hc_dX : ContinuousAt (fun φ : ℝ => deriv s.X (circleMap 0 1 φ)) θ :=
      ContinuousAt.comp (g := deriv s.X) (f := circleMap 0 1) hX.1.deriv.continuousAt hc1
    have hc_Q : ContinuousAt (fun φ : ℝ => juliaLimitField s (s.X (circleMap 0 1 φ))) θ := by
      have hc_alt : ContinuousAt
          (fun φ : ℝ => Complex.exp (-s.X (circleMap 0 1 φ)) *
            juliaLimitField s (Complex.exp (s.X (circleMap 0 1 φ)))) θ :=
        (hc_X.neg.cexp).mul
          (ContinuousAt.comp (g := juliaLimitField s) (f := fun φ => Complex.exp (s.X (circleMap 0 1 φ)))
            (hana _ hexp_mem).continuousAt hc_X.cexp)
      refine hc_alt.congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with φ hφ
      exact sub_eq_zero.mp (juliaLimitField_residual_zero_gammaMinus s hφ)
    have hc_S : ContinuousAt (rhSqrtMinus s.δ) θ := by
      have hana_S := rhSqrtOuterExt_analyticAt_gammaMinus hδ hθ
      refine (ContinuousAt.comp (g := rhSqrtOuterExt s.δ) (f := circleMap 0 1) hana_S.continuousAt hc1).congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with φ hφ
      classical
      exact (if_pos hφ).symm
    have hS_ne : rhSqrtMinus s.δ θ ≠ 0 := by
      intro hz
      have hsq := rhSqrtMinus_sq hδ hπ (Or.inr hθ)
      rw [hz, zero_pow two_ne_zero] at hsq
      exact edgePoly_ne_zero hζu hζuc hsq.symm
    have hzw_ne : circleMap 0 1 θ - w ≠ 0 := fun heq => hw (by rw [← sub_eq_zero.mp heq, hζn])
    have hc_all : ContinuousAt (rhCollapsedIntegrand s n w (juliaLimitField s)) θ := by
      unfold rhCollapsedIntegrand
      exact (((((hc1.zpow₀ (-(n : ℤ)) (Or.inl hζ0)).mul hc_Q).div
        ((hc_dX.mul hc_S).mul (hc1.sub continuousAt_const))
        (mul_ne_zero (mul_ne_zero hX.2 hS_ne) hzw_ne)).mul (continuousAt_const.mul hc1)).neg)
    exact hc_all.continuousWithinAt
  have hmeas_union : AEStronglyMeasurable (rhCollapsedIntegrand s n w (juliaLimitField s))
      (volume.restrict (Ι (-s.δ) (2 * Real.pi - s.δ))) := by
    have hU : IsOpen (Ioo (-s.δ) s.δ ∪ Ioo s.δ (2 * Real.pi - s.δ)) := isOpen_Ioo.union isOpen_Ioo
    have hcont_U : ContinuousOn (rhCollapsedIntegrand s n w (juliaLimitField s))
        (Ioo (-s.δ) s.δ ∪ Ioo s.δ (2 * Real.pi - s.δ)) := by
      intro θ hθ
      rcases hθ with h1 | h2
      · exact ((hcont_plus θ h1).continuousAt (isOpen_Ioo.mem_nhds h1)).continuousWithinAt
      · exact ((hcont_minus θ h2).continuousAt (isOpen_Ioo.mem_nhds h2)).continuousWithinAt
    have hmU : AEStronglyMeasurable (rhCollapsedIntegrand s n w (juliaLimitField s))
        (volume.restrict (Ioo (-s.δ) s.δ ∪ Ioo s.δ (2 * Real.pi - s.δ))) :=
      hcont_U.aestronglyMeasurable hU.measurableSet
    have hset_ae : (Ι (-s.δ) (2 * Real.pi - s.δ) : Set ℝ) =ᵐ[volume]
        ((Ioo (-s.δ) s.δ ∪ Ioo s.δ (2 * Real.pi - s.δ)) : Set ℝ) := by
      filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton s.δ),
        compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (2 * Real.pi - s.δ))] with θ h1 h2
      change (θ ∈ Ι (-s.δ) (2 * Real.pi - s.δ)) = (θ ∈ Ioo (-s.δ) s.δ ∪ Ioo s.δ (2 * Real.pi - s.δ))
      rw [eq_iff_iff, uIoc_of_le (by linarith : -s.δ ≤ 2 * Real.pi - s.δ)]
      constructor
      · rintro ⟨ha, hb⟩
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · exact Or.inl ⟨ha, hlt⟩
        · exact Or.inr ⟨hgt, lt_of_le_of_ne hb h2⟩
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact ⟨ha, by linarith⟩
        · exact ⟨by linarith, hb.le⟩
    rw [Measure.restrict_congr_set hset_ae]
    exact hmU
  -- Pointwise domination by `C * ‖edgePoly s.δ ζ‖ ^ (-5/8)`
  have hint : IntervalIntegrable (rhCollapsedIntegrand s n w (juliaLimitField s)) volume
      (-s.δ) (2 * Real.pi - s.δ) := by
    refine (hdom.const_mul (max M_exp 1 * B * M_dX / η)).mono_fun' hmeas_union ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae_arcs] with θ hθ_mem hθ_arc
    have hθ := hθ_arc hθ_mem
    obtain ⟨hζu, hζuc⟩ := circleMap_ne_tips hδ hπ hθ
    let ζ := circleMap 0 1 θ
    have hζn : ‖ζ‖ = 1 := norm_circleMap_zero_one θ
    have hep_pos : 0 < ‖edgePoly s.δ ζ‖ := norm_pos_iff.mpr (edgePoly_ne_zero hζu hζuc)
    have hQ_bd : ‖edgePoly s.δ ζ‖ ^ (1 / 8 : ℝ) * ‖juliaLimitField s (s.X ζ)‖ ≤ max M_exp 1 * B := by
      rcases hθ with hplus | hminus
      · have hmem := (seam_match_gammaPlus s hplus).2
        have ht := ((hconv _ hmem).norm).const_mul (‖edgePoly s.δ ζ‖ ^ (1 / 8 : ℝ))
        have hle := le_of_tendsto ht (Eventually.of_forall fun k => (hbound k ζ hζn.le).1)
        exact hle.trans (le_mul_of_one_le_left hB.le (le_max_right _ _))
      · have hmem := (seam_match_gammaMinus s hminus).2
        have hres := sub_eq_zero.mp (juliaLimitField_residual_zero_gammaMinus s hminus)
        rw [← hres, norm_mul]
        have ht := ((hconv _ hmem).norm).const_mul (‖edgePoly s.δ ζ‖ ^ (1 / 8 : ℝ))
        have hle := le_of_tendsto ht (Eventually.of_forall fun k => (hbound k ζ hζn.le).2)
        have he : ‖Complex.exp (-s.X ζ)‖ ≤ max M_exp 1 :=
          (hM_exp ζ (mem_closedBall_zero_iff.mpr hζn.le)).trans (le_max_left M_exp 1)
        calc
          ‖edgePoly s.δ ζ‖ ^ (1 / 8 : ℝ) *
              (‖Complex.exp (-s.X ζ)‖ * ‖juliaLimitField s (Complex.exp (s.X ζ))‖)
            = ‖Complex.exp (-s.X ζ)‖ *
                (‖edgePoly s.δ ζ‖ ^ (1 / 8 : ℝ) * ‖juliaLimitField s (Complex.exp (s.X ζ))‖) := by ring
          _ ≤ max M_exp 1 * B := mul_le_mul he hle (by positivity) (by positivity)
    have hQ_div : ‖juliaLimitField s (s.X ζ)‖ ≤
        max M_exp 1 * B * ‖edgePoly s.δ ζ‖ ^ (-(1 / 8 : ℝ)) := by
      have h1 := (le_div_iff₀' (Real.rpow_pos_of_pos hep_pos (1 / 8 : ℝ))).mpr hQ_bd
      rwa [div_eq_mul_inv, ← Real.rpow_neg hep_pos.le] at h1
    have h2 : ‖(deriv s.X ζ)⁻¹‖ ≤ M_dX := hM_dX _ hζn.le hζu hζuc
    have h3 : ‖(rhSqrtMinus s.δ θ)⁻¹‖ = ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) := by
      rw [norm_inv, rhSqrtMinus_norm hδ hπ hθ, Real.sqrt_eq_rpow, ← Real.rpow_neg (norm_nonneg _)]
    have h4 : ‖(ζ - w)⁻¹‖ ≤ η⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hη (by simpa only [η, hζn] using abs_norm_sub_norm_le ζ w)
    have h5 : ‖I * ζ‖ = 1 := by rw [norm_mul, Complex.norm_I, one_mul, hζn]
    have hpow1 : ‖ζ ^ (-(n : ℤ))‖ = 1 := by rw [norm_zpow, hζn, one_zpow]
    have hrew : rhCollapsedIntegrand s n w (juliaLimitField s) θ =
        -(ζ ^ (-(n : ℤ)) * juliaLimitField s (s.X ζ) * (deriv s.X ζ)⁻¹ *
          (rhSqrtMinus s.δ θ)⁻¹ * (ζ - w)⁻¹ * (I * ζ)) := by
      simp only [rhCollapsedIntegrand, ζ, div_eq_mul_inv, mul_inv]; ring
    rw [hrew, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hpow1, one_mul, h3, h5, mul_one]
    have hrpow_mul : ‖edgePoly s.δ ζ‖ ^ (-(1 / 8 : ℝ)) * ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) =
        ‖edgePoly s.δ ζ‖ ^ (-(5 / 8 : ℝ)) := by
      rw [← Real.rpow_add hep_pos]; congr 1; norm_num
    calc
      ‖juliaLimitField s (s.X ζ)‖ * ‖(deriv s.X ζ)⁻¹‖ *
          ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) * ‖(ζ - w)⁻¹‖
        ≤ (max M_exp 1 * B * ‖edgePoly s.δ ζ‖ ^ (-(1 / 8 : ℝ))) * M_dX *
            ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ)) * η⁻¹ := by gcongr
      _ = (max M_exp 1 * B * M_dX / η) *
            (‖edgePoly s.δ ζ‖ ^ (-(1 / 8 : ℝ)) * ‖edgePoly s.δ ζ‖ ^ (-(1 / 2 : ℝ))) := by ring
      _ = (max M_exp 1 * B * M_dX / η) * ‖edgePoly s.δ ζ‖ ^ (-(5 / 8 : ℝ)) := by rw [hrpow_mul]
  exact ⟨hint, scalar_rh_collapsed_limit s n w (juliaLimitField s)
    (fun _ hθ => juliaLimitField_residual_zero_gammaMinus s hθ) hint⟩

/-! ## Section 4: Miracle 2 — Holomorphicity of `G_L(X)/X'` at the Tip & Exact `O(ρ^{-n})` Decay -/

/-- The local Koenigs map `χ` at `L = upperFixedPoint`, obtained as the local analytic
inverse of `d.ψ` from a `TipForm`. -/
def koenigsMap {Z : ℂ → ℂ} (d : TipForm Z) : ℂ → ℂ :=
  (analytic_local_inverse_of_deriv_ne d.hol d.reg).choose

/-- The local Koenigs field `G_L(z) = χ(z) / χ'(z)`. -/
def koenigsField (χ : ℂ → ℂ) (z : ℂ) : ℂ := χ z / deriv χ z

theorem koenigsMap_spec {Z : ℂ → ℂ} (d : TipForm Z) :
    AnalyticAt ℂ (koenigsMap d) upperFixedPoint ∧
    koenigsMap d upperFixedPoint = 0 ∧
    deriv (koenigsMap d) upperFixedPoint ≠ 0 ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), koenigsMap d (d.ψ z) = z) ∧
    (∀ᶠ z in 𝓝 upperFixedPoint, d.ψ (koenigsMap d z) = z) ∧
    (∀ᶠ z in 𝓝 upperFixedPoint,
      koenigsMap d (Complex.exp z) = upperFixedPoint * koenigsMap d z) := by
  obtain ⟨hχ_ana, hχ_L, hL_inv, hR_inv⟩ := (analytic_local_inverse_of_deriv_ne d.hol d.reg).choose_spec
  change AnalyticAt ℂ (koenigsMap d) (d.ψ 0) at hχ_ana
  change koenigsMap d (d.ψ 0) = 0 at hχ_L
  change ∀ᶠ z in 𝓝 (0 : ℂ), koenigsMap d (d.ψ z) = z at hL_inv
  change ∀ᶠ z in 𝓝 (d.ψ 0), d.ψ (koenigsMap d z) = z at hR_inv
  rw [d.base] at hχ_ana hχ_L hR_inv
  have hχ_deriv : deriv (koenigsMap d) upperFixedPoint * deriv d.ψ 0 = 1 := by
    have hχd : HasDerivAt (koenigsMap d) (deriv (koenigsMap d) upperFixedPoint) (d.ψ 0) :=
      d.base.symm ▸ hχ_ana.differentiableAt.hasDerivAt
    have hd := (hχd.comp (0 : ℂ) d.hol.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (hL_inv.mono fun z hz => hz.symm)
    have h1 := hd.deriv
    rw [deriv_id''] at h1
    exact h1.symm
  have hχ_dne : deriv (koenigsMap d) upperFixedPoint ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hχ_deriv; exact zero_ne_one hχ_deriv
  have hχ_conj : ∀ᶠ z in 𝓝 upperFixedPoint,
      koenigsMap d (Complex.exp z) = upperFixedPoint * koenigsMap d z := by
    have ht0 : Tendsto (koenigsMap d) (𝓝 upperFixedPoint) (𝓝 0) := by
      simpa only [hχ_L] using hχ_ana.continuousAt.tendsto
    have htL : Tendsto (fun z => upperFixedPoint * koenigsMap d z) (𝓝 upperFixedPoint) (𝓝 0) := by
      simpa only [mul_zero] using ht0.const_mul upperFixedPoint
    filter_upwards [hR_inv, ht0.eventually d.koenigs, htL.eventually hL_inv] with z hzR hzk hzL
    calc
      koenigsMap d (Complex.exp z) = koenigsMap d (Complex.exp (d.ψ (koenigsMap d z))) := by rw [hzR]
      _ = koenigsMap d (d.ψ (upperFixedPoint * koenigsMap d z)) := by rw [hzk]
      _ = upperFixedPoint * koenigsMap d z := hzL
  exact ⟨hχ_ana, hχ_L, hχ_dne, hL_inv, hR_inv, hχ_conj⟩

/-- `koenigsField (koenigsMap d)` is analytic at `L` with value `0`, derivative `1`,
and satisfies `G_L(d.ψ z) = z * deriv d.ψ z` near `0` and `residual G_L = 0` near `L`. -/
theorem koenigsField_spec {Z : ℂ → ℂ} (d : TipForm Z) :
    AnalyticAt ℂ (koenigsField (koenigsMap d)) upperFixedPoint ∧
    koenigsField (koenigsMap d) upperFixedPoint = 0 ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), koenigsField (koenigsMap d) (d.ψ z) = z * deriv d.ψ z) ∧
    (∀ᶠ z in 𝓝 upperFixedPoint, residual (koenigsField (koenigsMap d)) z = 0) := by
  obtain ⟨hχ_ana, hχ_L, hχ_dne, hL_inv, _, hχ_conj⟩ := koenigsMap_spec d
  have hG_ana : AnalyticAt ℂ (koenigsField (koenigsMap d)) upperFixedPoint :=
    hχ_ana.div hχ_ana.deriv hχ_dne
  have hG_L : koenigsField (koenigsMap d) upperFixedPoint = 0 := by
    rw [koenigsField, hχ_L, zero_div]
  have hcomp : ∀ᶠ z in 𝓝 (0 : ℂ), koenigsField (koenigsMap d) (d.ψ z) = z * deriv d.ψ z := by
    have ht : Tendsto d.ψ (𝓝 0) (𝓝 upperFixedPoint) := by
      simpa only [d.base] using d.hol.continuousAt.tendsto
    filter_upwards [hL_inv, hL_inv.eventually_nhds, d.hol.eventually_analyticAt,
      ht.eventually hχ_ana.eventually_analyticAt] with z hz hz_nhd hψz hχz
    have hd : HasDerivAt (fun v => koenigsMap d (d.ψ v))
        (deriv (koenigsMap d) (d.ψ z) * deriv d.ψ z) z :=
      hχz.differentiableAt.hasDerivAt.comp z hψz.differentiableAt.hasDerivAt
    have hd1 : deriv (koenigsMap d) (d.ψ z) * deriv d.ψ z = 1 := by
      have h := (hd.congr_of_eventuallyEq (Filter.EventuallyEq.symm hz_nhd)).deriv
      rw [deriv_id''] at h; exact h.symm
    have hχ'ne : deriv (koenigsMap d) (d.ψ z) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hd1; exact zero_ne_one hd1
    rw [koenigsField, hz, div_eq_iff hχ'ne, mul_assoc, mul_comm (deriv d.ψ z), hd1, mul_one]
  have hres : ∀ᶠ z in 𝓝 upperFixedPoint, residual (koenigsField (koenigsMap d)) z = 0 := by
    have hL_ne : upperFixedPoint ≠ 0 := by
      intro h0; have := upperFixedPoint_spec.pos; rw [h0, zero_im] at this; exact lt_irrefl _ this
    have hexp_lim : Tendsto Complex.exp (𝓝 upperFixedPoint) (𝓝 upperFixedPoint) := by
      simpa only [upperFixedPoint_spec.fixed] using
        (Complex.continuous_exp.continuousAt (x := upperFixedPoint)).tendsto
    filter_upwards [hχ_conj, hχ_conj.eventually_nhds, hχ_ana.eventually_analyticAt,
      hexp_lim.eventually hχ_ana.eventually_analyticAt,
      hχ_ana.deriv.continuousAt.eventually_ne hχ_dne] with z hz hz_nhd hχz hχez hχ'ne
    have hd_lhs : HasDerivAt (fun v => koenigsMap d (Complex.exp v))
        (deriv (koenigsMap d) (Complex.exp z) * Complex.exp z) z :=
      hχez.differentiableAt.hasDerivAt.comp z (Complex.hasDerivAt_exp z)
    have hd_rhs : HasDerivAt (fun v => upperFixedPoint * koenigsMap d v)
        (upperFixedPoint * deriv (koenigsMap d) z) z :=
      hχz.differentiableAt.hasDerivAt.const_mul upperFixedPoint
    have hd_eq : deriv (koenigsMap d) (Complex.exp z) * Complex.exp z =
        upperFixedPoint * deriv (koenigsMap d) z :=
      (hd_lhs.congr_of_eventuallyEq (Filter.EventuallyEq.symm hz_nhd)).unique hd_rhs
    have hχ'ez_ne : deriv (koenigsMap d) (Complex.exp z) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hd_eq
      exact mul_ne_zero hL_ne hχ'ne hd_eq.symm
    rw [residual, koenigsField, koenigsField, hz, Complex.exp_neg, sub_eq_zero]
    have h1 : Complex.exp z * deriv (koenigsMap d) (Complex.exp z) =
        upperFixedPoint * deriv (koenigsMap d) z := by rw [mul_comm]; exact hd_eq
    field_simp [Complex.exp_ne_zero z, hχ'ez_ne, hχ'ne]
    linear_combination (koenigsMap d z) * h1.symm
  exact ⟨hG_ana, hG_L, hcomp, hres⟩

/-- The explicit analytic quotient at the upper tip `s.u`:
`koenigsTipQuotient s d w = W(w) * d.g(W(w)) / (W'(w) * (tipLambda * d.g(W(w)) + W(w) * d.g'(W(w))))`. -/
def koenigsTipQuotient (s : WeldSystem) (d : TipForm (stripLift upperFixedPoint s.F)) (w : ℂ) : ℂ :=
  let W := weldingMobius s.δ
  (W w * d.g (W w)) /
    (deriv W w * (tipLambda * d.g (W w) + W w * deriv d.g (W w)))

private theorem tip_model_deriv_local {A W P g ψ : ℂ → ℂ} {κ w : ℂ}
    (hA : AnalyticAt ℂ A w) (hW : AnalyticAt ℂ W w) (hP : AnalyticAt ℂ P w)
    (hPd : HasDerivAt P (deriv W w / W w) w) (hWn : W w ≠ 0)
    (hg : AnalyticAt ℂ g (W w))
    (hψ : AnalyticAt ℂ ψ (Complex.exp (κ * P w) * g (W w)))
    (he : ∃ᶠ v in 𝓝[≠] w, A v = ψ (Complex.exp (κ * P v) * g (W v))) :
    deriv A w = deriv ψ (Complex.exp (κ * P w) * g (W w)) *
      (Complex.exp (κ * P w) / W w) * deriv W w * (κ * g (W w) + W w * deriv g (W w)) := by
  let R (v : ℂ) := Complex.exp (κ * P v) * g (W v)
  have hE : AnalyticAt ℂ (fun v => Complex.exp (κ * P v)) w :=
    analyticAt_cexp.comp' (analyticAt_const.fun_mul hP)
  have hR : AnalyticAt ℂ R w := hE.fun_mul (hg.comp' hW)
  have hEr := (Complex.hasDerivAt_exp _).comp w (hPd.const_mul κ)
  have hgr := hg.differentiableAt.hasDerivAt.comp w hW.differentiableAt.hasDerivAt
  have hψr : HasDerivAt (fun v => ψ (R v))
      (deriv ψ (R w) * (Complex.exp (κ * P w) * (κ * (deriv W w / W w)) * g (W w) +
        Complex.exp (κ * P w) * (deriv g (W w) * deriv W w))) w :=
    hψ.differentiableAt.hasDerivAt.comp w (hEr.mul hgr)
  have hψR : AnalyticAt ℂ (fun v => ψ (R v)) w := hψ.comp' (f := R) hR
  have heq : A =ᶠ[𝓝 w] (fun v => ψ (R v)) := (hA.frequently_eq_iff_eventually_eq hψR).mp he
  rw [heq.deriv_eq, hψr.deriv]
  dsimp only [R]
  field_simp

private theorem tip_comp_frequently_local {Z A W P g ψ : ℂ → ℂ} {w κ : ℂ} {a : ℝ}
    {S : Set ℂ} (hP : AnalyticAt ℂ P w) (hcut : (P w).re < a)
    (hfreq : ∃ᶠ v in 𝓝[≠] w, v ∈ S)
    (hpatch : ∀ᶠ v in 𝓝 w, v ∈ S → A v = Z (P v) ∧ P v ∈ leftBand ∧ Complex.exp (P v) = W v)
    (hf : ∀ q ∈ leftBand, q.re < a → Z q = ψ (Complex.exp (κ * q) * g (Complex.exp q))) :
    ∃ᶠ v in 𝓝[≠] w, A v = ψ (Complex.exp (κ * P v) * g (W v)) := by
  have hnear : ∀ᶠ v in 𝓝 w, (P v).re < a :=
    (continuous_re.continuousAt.comp hP.continuousAt).eventually (gt_mem_nhds hcut)
  exact (hfreq.and_eventually ((hpatch.and hnear).filter_mono nhdsWithin_le_nhds)).mono
    fun v ⟨hv, hp, hvc⟩ => by
      obtain ⟨he, hb, hw⟩ := hp hv
      rw [he, hf _ hb hvc, hw]

private theorem exp_mul_tip_zero_local {l : Filter ℂ} {q : ℂ → ℂ} {κ : ℂ}
    (hκ : 0 < κ.re) (hRe : Tendsto (fun w => (q w).re) l atBot)
    (hband : ∀ᶠ w in l, q w ∈ leftBand) :
    Tendsto (fun w => Complex.exp (κ * q w)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Complex.norm_exp]
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot.mpr
  intro a
  filter_upwards [tendsto_atBot.mp (hRe.const_mul_atBot hκ) (a - |κ.im| * Real.pi), hband]
    with w hw hb
  have hm : |κ.im * (q w).im| ≤ |κ.im| * Real.pi := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hb.2.1, hb.2.2⟩) (abs_nonneg _)
  rw [Complex.mul_re]
  linarith [neg_le_abs (κ.im * (q w).im)]

/-- **Miracle 2A (Holomorphicity & Simple Zero of `G_L(X)/X'` and `G_L(Y)/Y'` at the Tip):**
`koenigsTipQuotient s d` is analytic at `s.u`, vanishes at `s.u` with exact derivative
`tipLambda⁻¹ ≠ 0`, and agrees identically near `s.u` with `koenigsField (koenigsMap d) (s.X w) / deriv s.X w`
(on `‖w‖ ≤ 1, w ≠ s.u`) and `koenigsField (koenigsMap d) (s.Y w) / deriv s.Y w` (on `1 < ‖w‖`). -/
theorem koenigs_quotient_analyticAt_tip (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F)) :
    AnalyticAt ℂ (koenigsTipQuotient s d) s.u ∧
    koenigsTipQuotient s d s.u = 0 ∧
    deriv (koenigsTipQuotient s d) s.u = tipLambda⁻¹ ∧
    (∀ᶠ w in 𝓝[{w : ℂ | ‖w‖ ≤ 1 ∧ w ≠ s.u}] s.u,
      koenigsField (koenigsMap d) (s.X w) / deriv s.X w = koenigsTipQuotient s d w) ∧
    (∀ᶠ w in 𝓝[{w : ℂ | 1 < ‖w‖}] s.u,
      koenigsField (koenigsMap d) (s.Y w) / deriv s.Y w = koenigsTipQuotient s d w) := by
  let δ := s.δ
  let W := weldingMobius δ
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hu_im : 0 < s.u.im := s.height
  have hW_ana : AnalyticAt ℂ W s.u := weldingMobius_analyticAt hδ hπ hu_im.le
  have hW_zero : W s.u = 0 := weldingMobius_at_unit δ
  have hW_dne : deriv W s.u ≠ 0 := weldingMobius_deriv_ne_zero hδ hπ hu_im.le
  have hgW : AnalyticAt ℂ (fun w => d.g (W w)) s.u := d.unitHol.comp_of_eq hW_ana hW_zero
  have hdgW : AnalyticAt ℂ (fun w => deriv d.g (W w)) s.u :=
    d.unitHol.deriv.comp_of_eq hW_ana hW_zero
  let Num (w : ℂ) : ℂ := W w * d.g (W w)
  let Den (w : ℂ) : ℂ := deriv W w * (tipLambda * d.g (W w) + W w * deriv d.g (W w))
  have hNum_ana : AnalyticAt ℂ Num s.u := hW_ana.fun_mul hgW
  have hDen_ana : AnalyticAt ℂ Den s.u :=
    hW_ana.deriv.fun_mul ((analyticAt_const.fun_mul hgW).fun_add (hW_ana.fun_mul hdgW))
  have hDen_val : Den s.u = deriv W s.u * (tipLambda * d.g 0) := by
    simp [Den, hW_zero]
  have hDen_ne : Den s.u ≠ 0 := by
    rw [hDen_val]; exact mul_ne_zero hW_dne (mul_ne_zero tipLambda_ne d.unit)
  have hQ_ana : AnalyticAt ℂ (koenigsTipQuotient s d) s.u := hNum_ana.div hDen_ana hDen_ne
  have hQ_zero : koenigsTipQuotient s d s.u = 0 := by
    simp [koenigsTipQuotient]
  have hQ_deriv : deriv (koenigsTipQuotient s d) s.u = tipLambda⁻¹ := by
    have hNum_d : HasDerivAt Num (deriv W s.u * d.g 0) s.u := by
      have h1 := hW_ana.differentiableAt.hasDerivAt.mul hgW.differentiableAt.hasDerivAt
      simpa only [hW_zero, zero_mul, add_zero] using h1
    have hDen_d := hDen_ana.differentiableAt.hasDerivAt
    have hdiv := hNum_d.div hDen_d hDen_ne
    have hEq := hdiv.deriv
    change deriv (koenigsTipQuotient s d) s.u = _ at hEq
    rw [hEq]
    have hNum0 : Num s.u = 0 := by simp [Num, hW_zero]
    rw [hNum0, zero_mul, sub_zero, hDen_val]
    field_simp [hW_dne, tipLambda_ne, d.unit]
  -- Agreement with `koenigsField (koenigsMap d) (s.X w) / deriv s.X w` and `s.Y w`
  obtain ⟨_, _, hG_psi, _⟩ := koenigsField_spec d
  have hκ0 : 0 < tipLambda.re := by linarith [tipLambda_re.1]
  have hu_nc : s.u ≠ conj s.u := weldingUnit_ne_conj hδ hπ
  have hnear : ∀ᶠ w in 𝓝 s.u, 0 ≤ w.im ∧ w ≠ conj s.u :=
    ((continuous_im.continuousAt.eventually (lt_mem_nhds hu_im)).mono fun _ h => h.le).and
      (isOpen_ne.mem_nhds hu_nc)
  -- Common cancellation lemma
  have hcancel {l : Filter ℂ} {A q : ℂ → ℂ} (hl : l ≤ 𝓝 s.u)
      (hq : ∀ᶠ w in l, q w ∈ leftBand ∧ Complex.exp (q w) = W w)
      (hval : ∀ᶠ w in l, (q w).re < d.A →
        A w = d.ψ (Complex.exp (tipLambda * q w) * d.g (W w)))
      (hder : ∀ᶠ w in l, (q w).re < d.A → AnalyticAt ℂ d.g (W w) →
        AnalyticAt ℂ d.ψ (Complex.exp (tipLambda * q w) * d.g (W w)) →
        deriv A w = deriv d.ψ (Complex.exp (tipLambda * q w) * d.g (W w)) *
          (Complex.exp (tipLambda * q w) / W w) * deriv W w *
          (tipLambda * d.g (W w) + W w * deriv d.g (W w))) :
      ∀ᶠ w in l, koenigsField (koenigsMap d) (A w) / deriv A w = koenigsTipQuotient s d w := by
    have hWlim : Tendsto W l (𝓝 0) := hW_zero ▸ hW_ana.continuousAt.tendsto.mono_left hl
    have hWnorm : Tendsto (fun w => ‖W w‖) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [norm_zero] using hWlim.norm, ?_⟩
      exact hq.mono fun w hw => norm_pos_iff.mpr (hw.2 ▸ Complex.exp_ne_zero _)
    have hqRe : Tendsto (fun w => (q w).re) l atBot := by
      apply (Real.tendsto_log_nhdsGT_zero.comp hWnorm).congr'
      filter_upwards [hq] with w hw
      simp only [Function.comp_apply, ← hw.2, Complex.norm_exp, Real.log_exp]
    have hE : Tendsto (fun w => Complex.exp (tipLambda * q w)) l (𝓝 0) :=
      exp_mul_tip_zero_local hκ0 hqRe (hq.mono fun _ h => h.1)
    have hR : Tendsto (fun w => Complex.exp (tipLambda * q w) * d.g (W w)) l (𝓝 0) := by
      simpa only [zero_mul] using hE.mul (d.unitHol.continuousAt.tendsto.comp hWlim)
    have hcut : ∀ᶠ w in l, (q w).re < d.A :=
      (tendsto_atBot.mp hqRe (d.A - 1)).mono fun _ hw => by linarith
    filter_upwards [hq, hval, hder, hcut,
      hWlim.eventually d.unitHol.eventually_analyticAt,
      hR.eventually d.hol.eventually_analyticAt,
      hR.eventually hG_psi,
      hR.eventually (d.hol.deriv.continuousAt.eventually_ne d.reg),
      (hDen_ana.continuousAt.eventually_ne hDen_ne).filter_mono hl]
      with w hwq hAw hAd hwa hgw hψw hGw hψ'ne hDne
    have hWne : W w ≠ 0 := hwq.2 ▸ Complex.exp_ne_zero _
    have hEne : Complex.exp (tipLambda * q w) ≠ 0 := Complex.exp_ne_zero _
    rw [hAw hwa, hGw, hAd hwa hgw hψw]
    dsimp only [koenigsTipQuotient, W, δ]
    have hDne' : deriv (weldingMobius s.δ) w *
        (tipLambda * d.g (weldingMobius s.δ w) + weldingMobius s.δ w * deriv d.g (weldingMobius s.δ w)) ≠ 0 :=
      hDne
    have hWd_ne : deriv (weldingMobius s.δ) w ≠ 0 := fun h0 => hDne' (by simp [h0])
    have hfac_ne : tipLambda * d.g (weldingMobius s.δ w) +
        weldingMobius s.δ w * deriv d.g (weldingMobius s.δ w) ≠ 0 := fun h0 => hDne' (by simp [h0])
    have hWne' : weldingMobius s.δ w ≠ 0 := hWne
    have hψ'ne' : deriv d.ψ (Complex.exp (tipLambda * q w) * d.g (weldingMobius s.δ w)) ≠ 0 := hψ'ne
    field_simp [hψ'ne', hEne, hWne', hWd_ne, hfac_ne]
  -- Apply `hcancel` to `s.X` and `s.Y`
  let Sx := {w : ℂ | ‖w‖ ≤ 1 ∧ w ≠ s.u}
  let Sy := {w : ℂ | 1 < ‖w‖}
  have hxnear : ∀ᶠ w in 𝓝[Sx] s.u, 0 ≤ w.im ∧ ‖w‖ ≤ 1 ∧ w ≠ s.u ∧ w ≠ conj s.u := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin (s := Sx)]
      with w hn hw
    exact ⟨hn.1, hw.1, hw.2, hn.2⟩
  have hynear : ∀ᶠ w in 𝓝[Sy] s.u, 0 ≤ w.im ∧ 1 < ‖w‖ ∧ w ≠ s.u := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin (s := Sy)]
      with w hn hw
    have hw1 : 1 < ‖w‖ := hw
    exact ⟨hn.1, hw1, fun he => hw1.ne (by rw [he]; exact s.unit.symm)⟩
  have hX_eq : ∀ᶠ w in 𝓝[Sx] s.u,
      koenigsField (koenigsMap d) (s.X w) / deriv s.X w = koenigsTipQuotient s d w := by
    apply hcancel (q := fun w => weldingLogUpper δ w w) nhdsWithin_le_nhds
    · filter_upwards [hxnear] with w ⟨hwi, hwn, hwnp, _⟩
      exact ⟨(upper_log_band hδ hπ hwi hwnp hwn).1,
        (weldingMobius_logs hδ hπ hwi hwnp).2.2.self_of_nhds.1⟩
    · filter_upwards [hxnear] with w ⟨hwi, hwn, hwnp, _⟩ hwa
      have hband := (upper_log_band hδ hπ hwi hwnp hwn).1
      have hexp := (weldingMobius_logs hδ hπ hwi hwnp).2.2.self_of_nhds.1
      rw [s.charts.xu w hwi hwn, liftUpper, if_neg hwnp, d.chart _ hband hwa, hexp]
    · filter_upwards [hxnear] with w ⟨hwi, hwn, hwnp, hwnc⟩ hwa hgw hψw
      let P := weldingLogUpper δ w
      have hP := (weldingMobius_logs hδ hπ hwi hwnp).1
      have hPd := (welding_logs_hasDerivAt hδ hπ hwi hwnp).1
      have hf : ∃ᶠ v in 𝓝[≠] w, s.X v = d.ψ (Complex.exp (tipLambda * P v) * d.g (W v)) := by
        apply tip_comp_frequently_local (Z := stripLift upperFixedPoint s.F) hP hwa
          (frequently_upper_closedDisk hwi hwn) _ d.chart
        filter_upwards [weldingLogs_diagonal hδ hπ hwi hwnp,
          (weldingMobius_logs hδ hπ hwi hwnp).2.2] with v hv hlog hvS
        have he := (hv.2 hvS.1).1 hvS.2
        rw [s.charts.xu _ hvS.1 hvS.2, liftUpper, if_neg hv.1, he]
        exact ⟨rfl, he ▸ (upper_log_band hδ hπ hvS.1 hv.1 hvS.2).1, hlog.1⟩
      exact tip_model_deriv_local (P := P) (s.charts.inner_analyticAt hwn hwnp hwnc)
        (weldingMobius_analyticAt hδ hπ hwi) hP hPd
        ((weldingMobius_eq_zero_iff hδ hπ hwi).not.mpr hwnp) hgw hψw hf
  have hY_eq : ∀ᶠ w in 𝓝[Sy] s.u,
      koenigsField (koenigsMap d) (s.Y w) / deriv s.Y w = koenigsTipQuotient s d w := by
    apply hcancel (q := fun w => weldingLogLower δ w w) nhdsWithin_le_nhds
    · filter_upwards [hynear] with w ⟨hwi, hwn, hwnp⟩
      exact ⟨(lower_log_band hδ hπ hwi hwnp hwn.le).1,
        (weldingMobius_logs hδ hπ hwi hwnp).2.2.self_of_nhds.2.1⟩
    · filter_upwards [hynear] with w ⟨hwi, hwn, hwnp⟩ hwa
      have hband := (lower_log_band hδ hπ hwi hwnp hwn.le).1
      have hexp := (weldingMobius_logs hδ hπ hwi hwnp).2.2.self_of_nhds.2.1
      rw [s.charts.yu w hwi hwn.le, liftLower, if_neg hwnp, d.chart _ hband hwa, hexp]
    · filter_upwards [hynear] with w ⟨hwi, hwn, hwnp⟩ hwa hgw hψw
      let P := weldingLogLower δ w
      have hP := (weldingMobius_logs hδ hπ hwi hwnp).2.1
      have hPd := (welding_logs_hasDerivAt hδ hπ hwi hwnp).2
      have hf : ∃ᶠ v in 𝓝[≠] w, s.Y v = d.ψ (Complex.exp (tipLambda * P v) * d.g (W v)) := by
        apply tip_comp_frequently_local (Z := stripLift upperFixedPoint s.F) hP hwa
          (frequently_upper_exterior hwi hwn.le) _ d.chart
        filter_upwards [weldingLogs_diagonal hδ hπ hwi hwnp,
          (weldingMobius_logs hδ hπ hwi hwnp).2.2] with v hv hlog hvS
        have he := (hv.2 hvS.1).2 hvS.2.le
        rw [s.charts.yu _ hvS.1 hvS.2.le, liftLower, if_neg hv.1, he]
        exact ⟨rfl, he ▸ (lower_log_band hδ hπ hvS.1 hv.1 hvS.2.le).1, hlog.2.1⟩
      exact tip_model_deriv_local (P := P) (s.charts.outside.analyticAt hwn)
        (weldingMobius_analyticAt hδ hπ hwi) hP hPd
        ((weldingMobius_eq_zero_iff hδ hπ hwi).not.mpr hwnp) hgw hψw hf
  exact ⟨hQ_ana, hQ_zero, hQ_deriv, hX_eq, hY_eq⟩

/-! ### Miracle 2B: Pinched Exterior Contour Deformation & Pure `O(ρ^{-n})` Exponential Decay -/

/-- The Koenigs RH integrand in the `w`-plane: `ζ^{-n} * koenigsTipQuotient s d ζ / (rhSqrt s.δ ζ * (ζ - w))`. -/
def koenigsRHIntegrand (s : WeldSystem) (d : TipForm (stripLift upperFixedPoint s.F))
    (n : ℕ) (w ζ : ℂ) : ℂ :=
  ζ ^ (-(n : ℤ)) * koenigsTipQuotient s d ζ / (rhSqrt s.δ ζ * (ζ - w))

/-- The pullback of `koenigsRHIntegrand s d n w` to log-polar `s`-coordinates `ζ = W(e^z)`:
`koenigsRHIntegrand s d n w (W(e^z)) * (W'(e^z) * e^z)`. -/
def koenigsLogIntegrand (s : WeldSystem) (d : TipForm (stripLift upperFixedPoint s.F))
    (n : ℕ) (w z : ℂ) : ℂ :=
  koenigsRHIntegrand s d n w (weldingMobius s.δ (Complex.exp z)) *
    (deriv (weldingMobius s.δ) (Complex.exp z) * Complex.exp z)

/-- **Miracle 2B (Pinched Exterior Sector Deformation & Pure `O(ρ^{-n})` Exponential Decay):**
For any tilt angle `θ₀ ∈ (0, π/2)`, there exist a small radius `t₀ > 0`, a strict exponential
decay rate `ρ > 1`, and a uniform constant `C > 0` such that for every `w ∈ ball 0 1` and
every `n : ℕ`:
1. The Koenigs log-integrand is integrable along both tilted exterior rays `γ₊(θ₀)` (`φ = -π + θ₀`)
   and `γ₋(θ₀)` (`φ = -θ₀`) over `x ∈ (-∞, log t₀]`.
2. Their difference equals the exterior circular arc integral at `x = log t₀` (zero `O(1/n)` artifact!):
   `(∫ x in Iic (Real.log t₀), I(x + (-π + θ₀) i)) - (∫ x in Iic (Real.log t₀), I(x - θ₀ i)) =
    -i * ∫ φ in (-π + θ₀)..(-θ₀), I(log t₀ + φ i)`.
3. Consequently, for every `n : ℕ`, the pinched Koenigs integral decays **purely exponentially**:
   `‖...‖ ≤ (C / (1 - ‖w‖)) * ρ ^ (-(n : ℤ))`! -/
theorem koenigs_rh_exponential_decay (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F))
    {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ ρ : ℝ, 1 < ρ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (w : ℂ), ‖w‖ < 1 → ∀ (n : ℕ),
        IntegrableOn (fun x : ℝ => koenigsLogIntegrand s d n w ((x : ℂ) + ((-Real.pi + θ₀ : ℝ) : ℂ) * I))
          (Iic (Real.log t₀)) volume ∧
        IntegrableOn (fun x : ℝ => koenigsLogIntegrand s d n w ((x : ℂ) + ((-θ₀ : ℝ) : ℂ) * I))
          (Iic (Real.log t₀)) volume ∧
        (∫ x in Iic (Real.log t₀), koenigsLogIntegrand s d n w ((x : ℂ) + ((-Real.pi + θ₀ : ℝ) : ℂ) * I)) -
        (∫ x in Iic (Real.log t₀), koenigsLogIntegrand s d n w ((x : ℂ) + ((-θ₀ : ℝ) : ℂ) * I)) =
          -I * (∫ φ in (-Real.pi + θ₀)..(-θ₀),
            koenigsLogIntegrand s d n w ((Real.log t₀ : ℂ) + (φ : ℂ) * I)) ∧
        ‖(∫ x in Iic (Real.log t₀), koenigsLogIntegrand s d n w ((x : ℂ) + ((-Real.pi + θ₀ : ℝ) : ℂ) * I)) -
         (∫ x in Iic (Real.log t₀), koenigsLogIntegrand s d n w ((x : ℂ) + ((-θ₀ : ℝ) : ℂ) * I))‖ ≤
          (C / (1 - ‖w‖)) * ρ ^ (-(n : ℤ)) := by
  let δ := s.δ
  let W := weldingMobius δ
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hsep_pos : 0 < tipSep δ := tipSep_pos hδ hπ
  obtain ⟨hQ_ana, hQ_zero, _, _, _⟩ := koenigs_quotient_analyticAt_tip s d
  have hW_ana0 : AnalyticAt ℂ W 0 := weldingMobius_analyticAt hδ hπ le_rfl
  have hW0 : W 0 = s.u := weldingMobius_at_zero δ
  have hQW_ana : AnalyticAt ℂ (fun z => koenigsTipQuotient s d (W z)) 0 :=
    hQ_ana.comp_of_eq hW_ana0 hW0
  -- Choose `t₀ > 0` small enough that on `closedBall 0 t₀`:
  -- `TipWindow δ z`, `AnalyticAt ℂ W z`, `AnalyticAt ℂ (Q ∘ W) z`, and Lipschitz/deriv bounds hold
  obtain ⟨r1, hr1, hr1_sub⟩ := Metric.mem_nhds_iff.mp (tipWindow_nhds hδ hπ)
  obtain ⟨r2, hr2, hr2_sub⟩ := Metric.mem_nhds_iff.mp hQW_ana.eventually_analyticAt
  obtain ⟨r3, hr3, hr3_sub⟩ := Metric.mem_nhds_iff.mp hW_ana0.eventually_analyticAt
  let t₀ : ℝ := min (min r1 r2) (min r3 (1 / 2)) / 2
  have ht₀_pos : 0 < t₀ := by
    dsimp only [t₀]
    have h1 : 0 < min r1 r2 := lt_min hr1 hr2
    have h2 : 0 < min r3 (1 / 2) := lt_min hr3 (by norm_num)
    exact half_pos (lt_min h1 h2)
  have ht₀_r1 : t₀ < r1 := by
    have : t₀ < min (min r1 r2) (min r3 (1 / 2)) := half_lt_self (by positivity)
    exact this.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht₀_r2 : t₀ < r2 := by
    have : t₀ < min (min r1 r2) (min r3 (1 / 2)) := half_lt_self (by positivity)
    exact this.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht₀_r3 : t₀ < r3 := by
    have : t₀ < min (min r1 r2) (min r3 (1 / 2)) := half_lt_self (by positivity)
    exact this.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hcb_tw : ∀ z ∈ closedBall (0 : ℂ) t₀, TipWindow δ z := fun z hz =>
    hr1_sub (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt ht₀_r1))
  have hcb_QW : ∀ z ∈ closedBall (0 : ℂ) t₀, AnalyticAt ℂ (fun v => koenigsTipQuotient s d (W v)) z :=
    fun z hz => hr2_sub (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt ht₀_r2))
  have hcb_W : ∀ z ∈ closedBall (0 : ℂ) t₀, AnalyticAt ℂ W z := fun z hz =>
    hr3_sub (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt ht₀_r3))
  -- Bounds on `‖dslope (Q ∘ W) 0 z‖` and `‖deriv W z‖` on `closedBall 0 t₀`
  have hQW_diff_cb : DifferentiableOn ℂ (fun v => koenigsTipQuotient s d (W v)) (ball 0 r2) :=
    fun z hz => (hr2_sub hz).differentiableAt.differentiableWithinAt
  have hdslope_cont : ContinuousOn (dslope (fun v => koenigsTipQuotient s d (W v)) 0)
      (closedBall (0 : ℂ) t₀) :=
    (((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hr2))).mpr
      hQW_diff_cb).mono (closedBall_subset_ball ht₀_r2)).continuousOn
  obtain ⟨M_Q, hM_Q⟩ := (isCompact_closedBall (0 : ℂ) t₀).exists_bound_of_continuousOn hdslope_cont
  have hM_Q_nn : 0 ≤ M_Q := (norm_nonneg _).trans (hM_Q 0 (mem_closedBall_self ht₀_pos.le))
  have hQ_lip : ∀ z ∈ closedBall (0 : ℂ) t₀, ‖koenigsTipQuotient s d (W z)‖ ≤ M_Q * ‖z‖ := by
    intro z hz
    have h0 : koenigsTipQuotient s d (W 0) = 0 := by rw [hW0, hQ_zero]
    have hEq : koenigsTipQuotient s d (W z) = z * dslope (fun v => koenigsTipQuotient s d (W v)) 0 z := by
      simpa only [sub_zero, smul_eq_mul, h0] using
        (sub_smul_dslope (fun v => koenigsTipQuotient s d (W v)) 0 z).symm
    rw [hEq, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM_Q z hz) (norm_nonneg z)
  have hW_deriv_cont : ContinuousOn (deriv W) (closedBall (0 : ℂ) t₀) :=
    fun z hz => (hcb_W z hz).deriv.continuousAt.continuousWithinAt
  obtain ⟨M_W, hM_W⟩ := (isCompact_closedBall (0 : ℂ) t₀).exists_bound_of_continuousOn hW_deriv_cont
  have hM_W_nn : 0 ≤ M_W := (norm_nonneg _).trans (hM_W 0 (mem_closedBall_self ht₀_pos.le))
  -- Exterior radius `ρ > 1` on the outer circular arc `|z| = t₀`, `φ ∈ [-π + θ₀, -θ₀]`
  have hsin_θ₀ : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith)
  let ρ : ℝ := Real.sqrt (1 + t₀ * Real.sin θ₀ * tipSep δ ^ 2 / Real.sin δ)
  have hρ_gt1 : 1 < ρ := by
    dsimp only [ρ]
    rw [Real.lt_sqrt zero_le_one, one_pow]
    linarith [show 0 < t₀ * Real.sin θ₀ * tipSep δ ^ 2 / Real.sin δ by positivity]
  have hsin_neg : ∀ φ ∈ Icc (-Real.pi + θ₀) (-θ₀), Real.sin φ ≤ -Real.sin θ₀ := by
    intro φ hφ
    have h1 : Real.sin (-φ) ≥ Real.sin θ₀ := by
      have hpos1 : θ₀ ≤ -φ := by linarith [hφ.2]
      have hpos2 : -φ ≤ Real.pi - θ₀ := by linarith [hφ.1]
      rcases le_total (-φ) (Real.pi / 2) with hle | hge
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle hpos1
      · rw [← Real.sin_pi_sub (-φ)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_neg] at h1; linarith
  -- Key properties on the exterior sector `x ≤ log t₀`, `φ ∈ [-π + θ₀, -θ₀]`
  have hsector_norm_gt : ∀ x ≤ Real.log t₀, ∀ φ ∈ Icc (-Real.pi + θ₀) (-θ₀),
      1 < ‖W (Complex.exp ((x : ℂ) + (φ : ℂ) * I))‖ := by
    intro x hx φ hφ
    let z := Complex.exp ((x : ℂ) + (φ : ℂ) * I)
    have hz_norm : ‖z‖ ≤ t₀ := by
      rw [show z = Complex.exp ((x : ℂ) + (φ : ℂ) * I) from rfl, Complex.norm_exp]
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      exact (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log ht₀_pos)
    have htw := hcb_tw z (mem_closedBall_zero_iff.mpr hz_norm)
    have hz_im : z.im < 0 := by
      rw [show z = Complex.exp ((x : ℂ) + (φ : ℂ) * I) from rfl, Complex.exp_im]
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im, zero_add]
      exact mul_neg_of_pos_of_neg (Real.exp_pos x) (lt_of_le_of_lt (hsin_neg φ hφ) (neg_lt_zero.mpr hsin_θ₀))
    have hrad := htw.radial
    have hden_pos : 0 < ‖W z - conj (weldingUnit δ)‖ ^ 2 := pow_pos htw.den 2
    have hgt1 : 1 < ‖W z‖ ^ 2 := by
      rw [hrad]
      have : z.im * ‖W z - conj (weldingUnit δ)‖ ^ 2 / Real.sin δ < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hz_im hden_pos) hsinδ
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by simpa using hgt1)
  have harc_norm_ge : ∀ φ ∈ Icc (-Real.pi + θ₀) (-θ₀),
      ρ ≤ ‖W (Complex.exp ((Real.log t₀ : ℂ) + (φ : ℂ) * I))‖ := by
    intro φ hφ
    let z := Complex.exp ((Real.log t₀ : ℂ) + (φ : ℂ) * I)
    have hz_norm : ‖z‖ = t₀ := by
      rw [show z = Complex.exp ((Real.log t₀ : ℂ) + (φ : ℂ) * I) from rfl, Complex.norm_exp]
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      exact Real.exp_log ht₀_pos
    have htw := hcb_tw z (mem_closedBall_zero_iff.mpr hz_norm.le)
    have hz_im : z.im ≤ -(t₀ * Real.sin θ₀) := by
      rw [show z = Complex.exp ((Real.log t₀ : ℂ) + (φ : ℂ) * I) from rfl, Complex.exp_im]
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im, zero_add,
        Real.exp_log ht₀_pos]
      have := mul_le_mul_of_nonneg_left (hsin_neg φ hφ) ht₀_pos.le
      linarith
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Real.sq_sqrt (by positivity), htw.radial]
    have hsep_sq : tipSep δ ^ 2 ≤ ‖W z - conj (weldingUnit δ)‖ ^ 2 :=
      pow_le_pow_left₀ hsep_pos.le htw.sep.le 2
    have hneg_im_pos : 0 ≤ -z.im := by nlinarith [ht₀_pos, hsin_θ₀, hz_im]
    have hmul : t₀ * Real.sin θ₀ * tipSep δ ^ 2 ≤ (-z.im) * ‖W z - conj (weldingUnit δ)‖ ^ 2 :=
      mul_le_mul (by linarith) hsep_sq (sq_nonneg _) hneg_im_pos
    have hdiv := div_le_div_of_nonneg_right hmul hsinδ.le
    linarith [show (-z.im) * ‖W z - conj (weldingUnit δ)‖ ^ 2 / Real.sin δ =
      -(z.im * ‖W z - conj (weldingUnit δ)‖ ^ 2 / Real.sin δ) by ring]
  -- Unified pointwise bound with explicit exterior radius `r_min ≥ 1`
  let K0 : ℝ := M_Q * M_W / tipSep δ
  have hK0_nn : 0 ≤ K0 := by dsimp [K0]; positivity
  have hpoint_bound_gen : ∀ (w : ℂ), ‖w‖ < 1 → ∀ (n : ℕ), ∀ (r_min : ℝ), 1 ≤ r_min →
      ∀ x ≤ Real.log t₀, ∀ φ ∈ Icc (-Real.pi + θ₀) (-θ₀),
      r_min ≤ ‖W (Complex.exp ((x : ℂ) + (φ : ℂ) * I))‖ →
      ‖koenigsLogIntegrand s d n w ((x : ℂ) + (φ : ℂ) * I)‖ ≤
        (K0 / (1 - ‖w‖)) * Real.exp ((3 / 2 : ℝ) * x) * r_min ^ (-(n : ℤ)) := by
    intro w hw n r_min hr_min x hx φ hφ hW_ge
    have h1w : 0 < 1 - ‖w‖ := by linarith
    have hr_pos : 0 < r_min := zero_lt_one.trans_le hr_min
    let z := Complex.exp ((x : ℂ) + (φ : ℂ) * I)
    have hz_norm : ‖z‖ = Real.exp x := by
      rw [show z = Complex.exp ((x : ℂ) + (φ : ℂ) * I) from rfl, Complex.norm_exp]
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    have hz_le : ‖z‖ ≤ t₀ := hz_norm ▸ (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log ht₀_pos)
    have htw := hcb_tw z (mem_closedBall_zero_iff.mpr hz_le)
    have hW_gt1 : 1 < ‖W z‖ := hsector_norm_gt x hx φ hφ
    have h1 : ‖(W z) ^ (-(n : ℤ))‖ ≤ r_min ^ (-(n : ℤ)) := by
      rw [norm_zpow, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hr_pos n) (pow_le_pow_left₀ hr_pos.le hW_ge n)
    have h2 : ‖koenigsTipQuotient s d (W z)‖ ≤ M_Q * Real.exp x :=
      hz_norm ▸ hQ_lip z (mem_closedBall_zero_iff.mpr hz_le)
    have h3 : ‖(rhSqrt δ (W z))⁻¹‖ ≤ (tipSep δ)⁻¹ * Real.exp (-x / 2) := by
      rw [norm_inv, rhSqrt_norm]
      have hsep_w := htw.sep_weight
      rw [hz_norm] at hsep_w
      have hsq : Real.sqrt (Real.exp x) * tipSep δ ≤ Real.sqrt ‖edgePoly δ (W z)‖ := by
        rw [← Real.sqrt_sq hsep_pos.le, ← Real.sqrt_mul (Real.exp_pos x).le]
        exact Real.sqrt_le_sqrt hsep_w
      have hpos : 0 < Real.sqrt (Real.exp x) * tipSep δ :=
        mul_pos (Real.sqrt_pos.mpr (Real.exp_pos x)) hsep_pos
      calc
        (Real.sqrt ‖edgePoly δ (W z)‖)⁻¹ ≤ (Real.sqrt (Real.exp x) * tipSep δ)⁻¹ :=
          inv_anti₀ hpos hsq
        _ = (tipSep δ)⁻¹ * Real.exp (-x / 2) := by
            rw [mul_inv, mul_comm, Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg]
            congr 2; ring
    have h4 : ‖(W z - w)⁻¹‖ ≤ (1 - ‖w‖)⁻¹ := by
      rw [norm_inv]
      have htri : ‖W z‖ - ‖w‖ ≤ ‖W z - w‖ := by
        have := norm_sub_norm_le (W z) w; linarith
      exact inv_anti₀ h1w (by linarith)
    have h5 : ‖deriv W z * z‖ ≤ M_W * Real.exp x := by
      rw [norm_mul, hz_norm]
      exact mul_le_mul_of_nonneg_right (hM_W z (mem_closedBall_zero_iff.mpr hz_le)) (Real.exp_pos x).le
    have hrew : koenigsLogIntegrand s d n w ((x : ℂ) + (φ : ℂ) * I) =
        (W z) ^ (-(n : ℤ)) * koenigsTipQuotient s d (W z) * (rhSqrt δ (W z))⁻¹ *
          (W z - w)⁻¹ * (deriv W z * z) := by
      simp only [koenigsLogIntegrand, koenigsRHIntegrand, z, W, δ, div_eq_mul_inv, mul_inv]; ring
    rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul]
    have hr_inv_nn : 0 ≤ r_min ^ (-(n : ℤ)) := by
      rw [zpow_neg, zpow_natCast]; exact inv_nonneg.mpr (pow_nonneg hr_pos.le n)
    have hexp_comb : Real.exp x * Real.exp (-x / 2) * Real.exp x = Real.exp ((3 / 2 : ℝ) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hm1 : ‖(W z) ^ (-(n : ℤ))‖ * ‖koenigsTipQuotient s d (W z)‖ ≤
        r_min ^ (-(n : ℤ)) * (M_Q * Real.exp x) :=
      mul_le_mul h1 h2 (norm_nonneg _) hr_inv_nn
    have hm2 : ‖(W z) ^ (-(n : ℤ))‖ * ‖koenigsTipQuotient s d (W z)‖ * ‖(rhSqrt δ (W z))⁻¹‖ ≤
        r_min ^ (-(n : ℤ)) * (M_Q * Real.exp x) * ((tipSep δ)⁻¹ * Real.exp (-x / 2)) :=
      mul_le_mul hm1 h3 (norm_nonneg _) (by positivity)
    have hm3 : ‖(W z) ^ (-(n : ℤ))‖ * ‖koenigsTipQuotient s d (W z)‖ * ‖(rhSqrt δ (W z))⁻¹‖ *
        ‖(W z - w)⁻¹‖ ≤ r_min ^ (-(n : ℤ)) * (M_Q * Real.exp x) * ((tipSep δ)⁻¹ * Real.exp (-x / 2)) *
        (1 - ‖w‖)⁻¹ :=
      mul_le_mul hm2 h4 (norm_nonneg _) (by positivity)
    have hm4 := mul_le_mul hm3 h5 (norm_nonneg _) (by positivity)
    refine hm4.trans_eq ?_
    dsimp only [K0]
    calc
      r_min ^ (-(n : ℤ)) * (M_Q * Real.exp x) * ((tipSep δ)⁻¹ * Real.exp (-x / 2)) *
          (1 - ‖w‖)⁻¹ * (M_W * Real.exp x)
        = (M_Q * M_W / tipSep δ / (1 - ‖w‖)) *
            (Real.exp x * Real.exp (-x / 2) * Real.exp x) * r_min ^ (-(n : ℤ)) := by ring
      _ = (M_Q * M_W / tipSep δ / (1 - ‖w‖)) * Real.exp ((3 / 2 : ℝ) * x) * r_min ^ (-(n : ℤ)) := by
            rw [hexp_comb]
  have hpoint_bound : ∀ (w : ℂ), ‖w‖ < 1 → ∀ (n : ℕ), ∀ x ≤ Real.log t₀,
      ∀ φ ∈ Icc (-Real.pi + θ₀) (-θ₀),
      ‖koenigsLogIntegrand s d n w ((x : ℂ) + (φ : ℂ) * I)‖ ≤
        (K0 / (1 - ‖w‖)) * Real.exp ((3 / 2 : ℝ) * x) := by
    intro w hw n x hx φ hφ
    simpa only [one_zpow, mul_one] using
      hpoint_bound_gen w hw n 1 le_rfl x hx φ hφ (hsector_norm_gt x hx φ hφ).le
  -- Stronger bound on the outer circular arc `x = log t₀` with the `ρ ^ (-n)` factor
  let C_arc : ℝ := Real.pi * (K0 * Real.exp ((3 / 2 : ℝ) * Real.log t₀) + 1)
  have hC_arc_pos : 0 < C_arc := by dsimp [C_arc]; positivity
  refine ⟨t₀, ht₀_pos, ρ, hρ_gt1, C_arc, hC_arc_pos, fun w hw n => ?_⟩
  have h1w : 0 < 1 - ‖w‖ := by linarith
  -- Holomorphicity of `koenigsLogIntegrand` on the half-strip `x ≤ log t₀`, `φ ∈ [-π + θ₀, -θ₀]`
  have hhol_strip : ∀ z : ℂ, z.re ≤ Real.log t₀ → z.im ∈ Icc (-Real.pi + θ₀) (-θ₀) →
      DifferentiableAt ℂ (koenigsLogIntegrand s d n w) z := by
    intro z hzr hzi
    have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
    have hW_gt1 : 1 < ‖W (Complex.exp z)‖ := by
      rw [hz_eq]; exact hsector_norm_gt z.re hzr z.im hzi
    have hW_ne0 : W (Complex.exp z) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hW_gt1)
    have hW_not : W (Complex.exp z) ∉ closedGammaMinus δ := by
      rintro ⟨α, _, heq⟩; exact hW_gt1.ne' (heq ▸ norm_circleMap_zero_one α)
    have hW_ne_u : W (Complex.exp z) ≠ s.u := fun he => hW_gt1.ne' (he ▸ s.unit)
    have hW_ne_uc : W (Complex.exp z) ≠ conj s.u := fun he => hW_gt1.ne' (he ▸ (norm_conj _).trans s.unit)
    have hzw_ne : W (Complex.exp z) - w ≠ 0 := by
      intro heq; have : ‖W (Complex.exp z)‖ = ‖w‖ := by rw [sub_eq_zero.mp heq]
      linarith
    have hexp_cb : Complex.exp z ∈ closedBall (0 : ℂ) t₀ := by
      rw [mem_closedBall_zero_iff, Complex.norm_exp]
      exact (Real.exp_le_exp.mpr hzr).trans_eq (Real.exp_log ht₀_pos)
    have ha_exp : AnalyticAt ℂ Complex.exp z := analyticAt_cexp
    have ha_W : AnalyticAt ℂ (fun v => W (Complex.exp v)) z := (hcb_W _ hexp_cb).comp ha_exp
    have ha_QW : AnalyticAt ℂ (fun v => koenigsTipQuotient s d (W (Complex.exp v))) z :=
      (hcb_QW _ hexp_cb).comp ha_exp
    have ha_S : AnalyticAt ℂ (fun v => rhSqrt δ (W (Complex.exp v))) z :=
      AnalyticAt.comp (g := rhSqrt δ) (f := fun v => W (Complex.exp v))
        (rhSqrt_analyticAt hδ hπ hW_not) ha_W
    have ha_dW : AnalyticAt ℂ (fun v => deriv W (Complex.exp v)) z :=
      (hcb_W _ hexp_cb).deriv.comp ha_exp
    have ha_pow : AnalyticAt ℂ (fun v => (W (Complex.exp v)) ^ (-(n : ℤ))) z := by
      have : (fun v => (W (Complex.exp v)) ^ (-(n : ℤ))) = fun v => ((W (Complex.exp v)) ^ n)⁻¹ := by
        ext v; rw [zpow_neg, zpow_natCast]
      rw [this]
      exact (ha_W.pow n).inv (pow_ne_zero n hW_ne0)
    have ha_all : AnalyticAt ℂ (koenigsLogIntegrand s d n w) z := by
      unfold koenigsLogIntegrand koenigsRHIntegrand
      exact ((ha_pow.fun_mul ha_QW).div (ha_S.fun_mul (ha_W.fun_sub analyticAt_const))
        (mul_ne_zero (rhSqrt_ne_zero hW_ne_u hW_ne_uc) hzw_ne)).fun_mul (ha_dW.fun_mul ha_exp)
    exact ha_all.differentiableAt
  -- Integrability along any ray `φ ∈ [-π + θ₀, -θ₀]` over `Iic (Real.log t₀)`
  have hray_int (φ : ℝ) (hφ : φ ∈ Icc (-Real.pi + θ₀) (-θ₀)) :
      IntegrableOn (fun x : ℝ => koenigsLogIntegrand s d n w ((x : ℂ) + (φ : ℂ) * I))
        (Iic (Real.log t₀)) volume := by
    have hcont : ContinuousOn (fun x : ℝ => koenigsLogIntegrand s d n w ((x : ℂ) + (φ : ℂ) * I))
        (Iic (Real.log t₀)) := by
      intro x hx
      have hd := hhol_strip ((x : ℂ) + (φ : ℂ) * I) (by simpa using hx) (by simpa using hφ)
      have hc_lin : ContinuousAt (fun y : ℝ => (y : ℂ) + (φ : ℂ) * I) x :=
        (Complex.continuous_ofReal.add continuous_const).continuousAt
      exact (ContinuousAt.comp (g := koenigsLogIntegrand s d n w)
        (f := fun y : ℝ => (y : ℂ) + (φ : ℂ) * I) hd.continuousAt hc_lin).continuousWithinAt
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ => koenigsLogIntegrand s d n w ((x : ℂ) + (φ : ℂ) * I))
        (volume.restrict (Iic (Real.log t₀))) :=
      hcont.aestronglyMeasurable measurableSet_Iic
    have hexp_int : IntegrableOn (fun x : ℝ => (K0 / (1 - ‖w‖)) * Real.exp ((3 / 2 : ℝ) * x))
        (Iic (Real.log t₀)) volume :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 3 / 2) (Real.log t₀)).const_mul _
    refine hexp_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    exact hpoint_bound w hw n x hx φ hφ
  have hint_top := hray_int (-Real.pi + θ₀) (left_mem_Icc.mpr (by linarith))
  have hint_bot := hray_int (-θ₀) (right_mem_Icc.mpr (by linarith))
  -- Exact Cauchy rectangle identity on `[x₀, log t₀] × [-π + θ₀, -θ₀]` and limit `x₀ → -∞`
  have hrect (x₀ : ℝ) (hx₀ : x₀ ≤ Real.log t₀) :
      (∫ x in x₀..(Real.log t₀), koenigsLogIntegrand s d n w ((x : ℂ) + ((-Real.pi + θ₀ : ℝ) : ℂ) * I)) -
      (∫ x in x₀..(Real.log t₀), koenigsLogIntegrand s d n w ((x : ℂ) + ((-θ₀ : ℝ) : ℂ) * I)) +
      I * (∫ φ in (-Real.pi + θ₀)..(-θ₀), koenigsLogIntegrand s d n w ((Real.log t₀ : ℂ) + (φ : ℂ) * I)) -
      I * (∫ φ in (-Real.pi + θ₀)..(-θ₀), koenigsLogIntegrand s d n w ((x₀ : ℂ) + (φ : ℂ) * I)) = 0 := by
    have hdiff_rect : DifferentiableOn ℂ (koenigsLogIntegrand s d n w)
        ([[x₀, Real.log t₀]] ×ℂ [[-Real.pi + θ₀, -θ₀]]) := by
      intro z hz
      rw [Complex.mem_reProdIm, uIcc_of_le hx₀, uIcc_of_le (by linarith : -Real.pi + θ₀ ≤ -θ₀)] at hz
      exact (hhol_strip z hz.1.2 hz.2).differentiableWithinAt
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (koenigsLogIntegrand s d n w) ((x₀ : ℂ) + ((-Real.pi + θ₀ : ℝ) : ℂ) * I)
      ((Real.log t₀ : ℂ) + ((-θ₀ : ℝ) : ℂ) * I)
      (by simpa only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im,
        mul_I_im, zero_add] using hdiff_rect)
    simpa only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im,
      mul_I_im, zero_add, smul_eq_mul] using hcauchy
  -- Inner arc at `x₀` tends to `0` as `x₀ → -∞`
  have hinner_zero : Tendsto
      (fun x₀ : ℝ => I * (∫ φ in (-Real.pi + θ₀)..(-θ₀),
        koenigsLogIntegrand s d n w ((x₀ : ℂ) + (φ : ℂ) * I)))
      atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom_lim : Tendsto
        (fun x₀ : ℝ => ((K0 / (1 - ‖w‖)) * Real.exp ((3 / 2 : ℝ) * x₀)) * Real.pi) atBot (𝓝 0) := by
      have h1 : Tendsto (fun x₀ : ℝ => Real.exp ((3 / 2 : ℝ) * x₀)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 3 / 2))
      simpa only [mul_zero, zero_mul] using (h1.const_mul (K0 / (1 - ‖w‖))).mul_const Real.pi
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom_lim
    filter_upwards [eventually_le_atBot (Real.log t₀)] with x₀ hx₀
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (K0 / (1 - ‖w‖)) * Real.exp ((3 / 2 : ℝ) * x₀)) (fun φ hφ => by
        rw [uIoc_of_le (by linarith : -Real.pi + θ₀ ≤ -θ₀)] at hφ
        exact hpoint_bound w hw n x₀ hx₀ φ ⟨hφ.1.le, hφ.2⟩)
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_of_nonneg (by linarith : 0 ≤ -θ₀ - (-Real.pi + θ₀))]
    linarith
  -- Rays `[x₀, log t₀]` tend to `Iic (log t₀)` as `x₀ → -∞`
  have hray_lim (φ : ℝ) (hint : IntegrableOn (fun x : ℝ =>
      koenigsLogIntegrand s d n w ((x : ℂ) + (φ : ℂ) * I)) (Iic (Real.log t₀)) volume) :
      Tendsto (fun x₀ : ℝ => ∫ x in x₀..(Real.log t₀),
        koenigsLogIntegrand s d n w ((x : ℂ) + (φ : ℂ) * I))
        atBot (𝓝 (∫ x in Iic (Real.log t₀), koenigsLogIntegrand s d n w ((x : ℂ) + (φ : ℂ) * I))) :=
    intervalIntegral_tendsto_integral_Iic (Real.log t₀) hint tendsto_id
  -- Exact identity by passing `x₀ → -∞`
  have hdeform :
      (∫ x in Iic (Real.log t₀), koenigsLogIntegrand s d n w ((x : ℂ) + ((-Real.pi + θ₀ : ℝ) : ℂ) * I)) -
      (∫ x in Iic (Real.log t₀), koenigsLogIntegrand s d n w ((x : ℂ) + ((-θ₀ : ℝ) : ℂ) * I)) =
        -I * (∫ φ in (-Real.pi + θ₀)..(-θ₀),
          koenigsLogIntegrand s d n w ((Real.log t₀ : ℂ) + (φ : ℂ) * I)) := by
    have hlim := (((hray_lim _ hint_top).sub (hray_lim _ hint_bot)).add
      (tendsto_const_nhds (x := I * (∫ φ in (-Real.pi + θ₀)..(-θ₀),
        koenigsLogIntegrand s d n w ((Real.log t₀ : ℂ) + (φ : ℂ) * I))))).sub hinner_zero
    rw [sub_zero] at hlim
    have hzero : Tendsto (fun x₀ : ℝ =>
        (∫ x in x₀..(Real.log t₀), koenigsLogIntegrand s d n w ((x : ℂ) + ((-Real.pi + θ₀ : ℝ) : ℂ) * I)) -
        (∫ x in x₀..(Real.log t₀), koenigsLogIntegrand s d n w ((x : ℂ) + ((-θ₀ : ℝ) : ℂ) * I)) +
        I * (∫ φ in (-Real.pi + θ₀)..(-θ₀), koenigsLogIntegrand s d n w ((Real.log t₀ : ℂ) + (φ : ℂ) * I)) -
        I * (∫ φ in (-Real.pi + θ₀)..(-θ₀), koenigsLogIntegrand s d n w ((x₀ : ℂ) + (φ : ℂ) * I)))
        atBot (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_le_atBot (Real.log t₀)] with x₀ hx₀
      exact (hrect x₀ hx₀).symm
    have hsum0 := tendsto_nhds_unique hlim hzero
    linear_combination hsum0
  -- Pure exponential `O(ρ^{-n})` bound on the outer circular arc `x = log t₀`
  have hdecay :
      ‖(∫ x in Iic (Real.log t₀), koenigsLogIntegrand s d n w ((x : ℂ) + ((-Real.pi + θ₀ : ℝ) : ℂ) * I)) -
       (∫ x in Iic (Real.log t₀), koenigsLogIntegrand s d n w ((x : ℂ) + ((-θ₀ : ℝ) : ℂ) * I))‖ ≤
        (C_arc / (1 - ‖w‖)) * ρ ^ (-(n : ℤ)) := by
    rw [hdeform, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hρp : 0 ≤ ρ ^ (-(n : ℤ)) := by
      rw [zpow_neg, zpow_natCast]; exact inv_nonneg.mpr (pow_nonneg (zero_lt_one.trans hρ_gt1).le n)
    have hbound_arc : ∀ φ ∈ Ι (-Real.pi + θ₀) (-θ₀),
        ‖koenigsLogIntegrand s d n w ((Real.log t₀ : ℂ) + (φ : ℂ) * I)‖ ≤
          (K0 / (1 - ‖w‖)) * Real.exp ((3 / 2 : ℝ) * Real.log t₀) * ρ ^ (-(n : ℤ)) := by
      intro φ hφ
      rw [uIoc_of_le (by linarith : -Real.pi + θ₀ ≤ -θ₀)] at hφ
      exact hpoint_bound_gen w hw n ρ hρ_gt1.le (Real.log t₀) le_rfl φ ⟨hφ.1.le, hφ.2⟩
        (harc_norm_ge φ ⟨hφ.1.le, hφ.2⟩)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound_arc
    have hlen : |-θ₀ - (-Real.pi + θ₀)| ≤ Real.pi := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hcoef_nn : 0 ≤ (K0 / (1 - ‖w‖)) * Real.exp ((3 / 2 : ℝ) * Real.log t₀) * ρ ^ (-(n : ℤ)) :=
      by positivity
    have hstep1 := hle.trans (mul_le_mul_of_nonneg_left hlen hcoef_nn)
    refine hstep1.trans ?_
    have hK : K0 * Real.exp ((3 / 2 : ℝ) * Real.log t₀) * Real.pi ≤ C_arc := by
      dsimp only [C_arc]; nlinarith [Real.pi_pos]
    have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK h1w.le) hρp
    linarith [show (K0 / (1 - ‖w‖)) * Real.exp ((3 / 2 : ℝ) * Real.log t₀) *
        ρ ^ (-(n : ℤ)) * Real.pi =
      (K0 * Real.exp ((3 / 2 : ℝ) * Real.log t₀) * Real.pi / (1 - ‖w‖)) * ρ ^ (-(n : ℤ)) by ring]
  exact ⟨hint_top, hint_bot, hdeform, hdecay⟩

/-- **Global Exterior Annulus Exponential Decay (`rh_outer_annulus_exponential_decay`):**
For ANY function `H : ℂ → ℂ` analytic on an outer annulus `{ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ < ρ₁}` (`1 < ρ₁`)
whose radial traces `H (R e^{iθ})` converge a.e. as `R ↓ 1` to `H_bdy θ` dominated by an
`IntervalIntegrable` bound `g`, the full-circle Fourier–Cauchy integral decays exponentially
as `C * ρ ^ (-n)` for every `ρ ∈ (1, ρ₁)`. -/
theorem rh_outer_annulus_exponential_decay {H : ℂ → ℂ} {H_bdy : ℝ → ℂ} {g : ℝ → ℝ} {ρ₁ ρ : ℝ}
    (hρ_gt1 : 1 < ρ) (hρ_lt : ρ < ρ₁)
    (hH_ana : AnalyticOnNhd ℂ H {ζ : ℂ | 1 < ‖ζ‖ ∧ ‖ζ‖ < ρ₁})
    (hg_int : IntervalIntegrable g volume 0 (2 * Real.pi))
    (h_bound : ∀ᶠ R : ℝ in 𝓝[>] 1, ∀ᵐ θ ∂volume, θ ∈ Ι 0 (2 * Real.pi) →
      ‖H (circleMap 0 R θ)‖ ≤ g θ)
    (h_lim : ∀ᵐ θ ∂volume, θ ∈ Ι 0 (2 * Real.pi) →
      Tendsto (fun R : ℝ => H (circleMap 0 R θ)) (𝓝[>] 1) (𝓝 (H_bdy θ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (circleMap 0 1 θ) ^ (-(n : ℤ)) * H_bdy θ * (I * circleMap 0 1 θ)‖ ≤
        C * ρ ^ (-(n : ℤ)) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have hsp_sub : sphere (0 : ℂ) ρ ⊆ {ζ : ℂ | 1 < ‖ζ‖ ∧ ‖ζ‖ < ρ₁} := fun ζ hζ => by
    rw [mem_sphere_zero_iff_norm] at hζ; exact ⟨hζ ▸ hρ_gt1, hζ ▸ hρ_lt⟩
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hH_ana.continuousOn.mono hsp_sub)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans
    (hM (circleMap 0 ρ 0) (by
      rw [mem_sphere_zero_iff_norm, circleMap_zero_r, norm_mul, Complex.norm_of_nonneg hρ_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]))
  refine ⟨2 * Real.pi * ρ * (M + 1), by positivity, fun n => ?_⟩
  -- For every `R ∈ (1, ρ)`, the circle integral on `|ζ| = R` equals the circle integral on `|ζ| = ρ`
  have hcircle_eq (R : ℝ) (hR1 : 1 < R) (hRρ : R < ρ) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (circleMap 0 R θ) ^ (-(n : ℤ)) * H (circleMap 0 R θ) * (I * circleMap 0 R θ)) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (circleMap 0 ρ θ) ^ (-(n : ℤ)) * H (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ)) := by
    let f (ζ : ℂ) : ℂ := ζ * (ζ ^ n)⁻¹ * H ζ
    have hf_ana : AnalyticOnNhd ℂ f {ζ : ℂ | 1 < ‖ζ‖ ∧ ‖ζ‖ < ρ₁} := by
      intro ζ hζ
      have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ.1)
      exact (analyticAt_id.fun_mul ((analyticAt_id.pow n).inv (pow_ne_zero n hζ0))).fun_mul (hH_ana ζ hζ)
    have hann_sub : closedBall (0 : ℂ) ρ \ ball (0 : ℂ) R ⊆ {ζ : ℂ | 1 < ‖ζ‖ ∧ ‖ζ‖ < ρ₁} := by
      intro ζ hζ
      have h1 : ‖ζ‖ ≤ ρ := mem_closedBall_zero_iff.mp hζ.1
      have h2 : R ≤ ‖ζ‖ := by
        have := hζ.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
      exact ⟨hR1.trans_le h2, h1.trans_lt hρ_lt⟩
    have hcauchy := Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
      (c := (0 : ℂ)) (r := R) (R := ρ) (zero_lt_one.trans hR1) hRρ.le countable_empty
      (hf_ana.continuousOn.mono hann_sub)
      (fun ζ hζ => (hf_ana ζ (hann_sub ⟨ball_subset_closedBall hζ.1.1,
        fun h => hζ.1.2 (ball_subset_closedBall h)⟩)).differentiableAt)
    have hrew (r : ℝ) (hr : 0 < r) :
        (∮ ζ in C(0, r), (ζ - 0)⁻¹ • f ζ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (circleMap 0 r θ) ^ (-(n : ℤ)) * H (circleMap 0 r θ) * (I * circleMap 0 r θ) := by
      unfold circleIntegral
      apply intervalIntegral.integral_congr
      intro θ _
      have hζ0 : circleMap 0 r θ ≠ 0 := by
        rw [circleMap_zero_r]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
      simp only [smul_eq_mul, sub_zero, deriv_circleMap, f, zpow_neg, zpow_natCast]
      field_simp [hζ0]
    rw [← hrew R (zero_lt_one.trans hR1), ← hrew ρ hρ_pos]
    exact hcauchy.symm
  -- Pass `R ↓ 1` by Dominated Convergence
  have hlim : Tendsto
      (fun R : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (circleMap 0 R θ) ^ (-(n : ℤ)) * H (circleMap 0 R θ) * (I * circleMap 0 R θ))
      (𝓝[>] 1)
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (circleMap 0 1 θ) ^ (-(n : ℤ)) * H_bdy θ * (I * circleMap 0 1 θ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun θ => ρ * g θ)
    · filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ)),
        nhdsWithin_le_nhds (Iio_mem_nhds hρ_gt1)] with R hR1 hRρ
      have hR1' : 1 < R := hR1
      have hRρ' : R < ρ := hRρ
      have hR0 : 0 < R := zero_lt_one.trans hR1'
      have hcont : Continuous (fun θ : ℝ =>
          (circleMap 0 R θ) ^ (-(n : ℤ)) * H (circleMap 0 R θ) * (I * circleMap 0 R θ)) := by
        have hc1 : Continuous (fun θ : ℝ => (circleMap 0 R θ) ^ (-(n : ℤ))) := by
          have : (fun θ : ℝ => (circleMap 0 R θ) ^ (-(n : ℤ))) =
              fun θ => ((circleMap 0 R θ) ^ n)⁻¹ := by
            ext θ; rw [zpow_neg, zpow_natCast]
          rw [this]
          exact ((continuous_circleMap 0 R).pow n).inv₀ fun θ => by
            apply pow_ne_zero; rw [circleMap_zero_r]
            exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hR0.ne') (Complex.exp_ne_zero _)
        have hc2 : Continuous (fun θ : ℝ => H (circleMap 0 R θ)) :=
          hH_ana.continuousOn.comp_continuous (continuous_circleMap 0 R) fun θ => by
            change 1 < ‖circleMap 0 R θ‖ ∧ ‖circleMap 0 R θ‖ < ρ₁
            rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg hR0.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact ⟨hR1', hRρ'.trans hρ_lt⟩
        exact (hc1.mul hc2).mul (continuous_const.mul (continuous_circleMap 0 R))
      exact hcont.aestronglyMeasurable
    · filter_upwards [h_bound, eventually_mem_nhdsWithin (s := Ioi (1 : ℝ)),
        nhdsWithin_le_nhds (Iio_mem_nhds hρ_gt1)] with R hR_bd hR1 hRρ
      have hR1' : 1 < R := hR1
      have hRρ' : R < ρ := hRρ
      have hR0 : 0 < R := zero_lt_one.trans hR1'
      filter_upwards [hR_bd] with θ hθ_bd hθ_mem
      have hRn : ‖circleMap 0 R θ‖ = R := by
        rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg hR0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1 : ‖(circleMap 0 R θ) ^ (-(n : ℤ))‖ ≤ 1 := by
        rw [norm_zpow, zpow_neg, zpow_natCast, hRn]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hR1'.le)
      have h2 : ‖H (circleMap 0 R θ)‖ ≤ g θ := hθ_bd hθ_mem
      have hg_nn : 0 ≤ g θ := (norm_nonneg _).trans h2
      have h3 : ‖I * circleMap 0 R θ‖ ≤ ρ := by
        rw [norm_mul, Complex.norm_I, one_mul, hRn]; exact hRρ'.le
      rw [norm_mul, norm_mul]
      calc
        ‖(circleMap 0 R θ) ^ (-(n : ℤ))‖ * ‖H (circleMap 0 R θ)‖ * ‖I * circleMap 0 R θ‖
          ≤ 1 * g θ * ρ := by gcongr
        _ = ρ * g θ := by ring
    · exact hg_int.const_mul ρ
    · filter_upwards [h_lim] with θ hθ_lim hθ_mem
      have hrad : Tendsto (fun R : ℝ => circleMap 0 R θ) (𝓝[>] 1) (𝓝 (circleMap 0 1 θ)) := by
        have hc : Continuous (fun R : ℝ => circleMap 0 R θ) := by
          simp only [circleMap_zero_r]; fun_prop
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hζ0 : circleMap 0 1 θ ≠ 0 := norm_pos_iff.mp ((norm_circleMap_zero_one θ).symm ▸ zero_lt_one)
      have hpow : Tendsto (fun R : ℝ => (circleMap 0 R θ) ^ (-(n : ℤ))) (𝓝[>] 1)
          (𝓝 ((circleMap 0 1 θ) ^ (-(n : ℤ)))) := by
        have : (fun R : ℝ => (circleMap 0 R θ) ^ (-(n : ℤ))) =
            fun R => ((circleMap 0 R θ) ^ n)⁻¹ := by
          ext R; rw [zpow_neg, zpow_natCast]
        rw [this, zpow_neg, zpow_natCast]
        exact (hrad.pow n).inv₀ (pow_ne_zero n hζ0)
      exact (hpow.mul (hθ_lim hθ_mem)).mul (tendsto_const_nhds.mul hrad)
  have hconst_lim : Tendsto
      (fun R : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (circleMap 0 R θ) ^ (-(n : ℤ)) * H (circleMap 0 R θ) * (I * circleMap 0 R θ))
      (𝓝[>] 1)
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (circleMap 0 ρ θ) ^ (-(n : ℤ)) * H (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds hρ_gt1)] with R hR1 hRρ
    exact (hcircle_eq R hR1 hRρ).symm
  have heq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (circleMap 0 1 θ) ^ (-(n : ℤ)) * H_bdy θ * (I * circleMap 0 1 θ)) =
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (circleMap 0 ρ θ) ^ (-(n : ℤ)) * H (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ)) :=
    tendsto_nhds_unique hlim hconst_lim
  rw [heq]
  have hρp : 0 ≤ ρ ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast]; exact inv_nonneg.mpr (pow_nonneg hρ_pos.le n)
  have hle : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      (circleMap 0 ρ θ) ^ (-(n : ℤ)) * H (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ)‖ ≤
      (ρ ^ (-(n : ℤ)) * M * ρ) * |2 * Real.pi - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    have hρn : ‖circleMap 0 ρ θ‖ = ρ := by
      rw [circleMap_zero_r, norm_mul, Complex.norm_of_nonneg hρ_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 : ‖(circleMap 0 ρ θ) ^ (-(n : ℤ))‖ = ρ ^ (-(n : ℤ)) := by
      rw [norm_zpow, hρn]
    have h2 : ‖H (circleMap 0 ρ θ)‖ ≤ M := hM _ (mem_sphere_zero_iff_norm.mpr hρn)
    have h3 : ‖I * circleMap 0 ρ θ‖ = ρ := by rw [norm_mul, Complex.norm_I, one_mul, hρn]
    rw [norm_mul, norm_mul, h1, h3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hρp) hρ_pos.le
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hle
  calc
    ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (circleMap 0 ρ θ) ^ (-(n : ℤ)) * H (circleMap 0 ρ θ) * (I * circleMap 0 ρ θ)‖
      ≤ ρ ^ (-(n : ℤ)) * M * ρ * (2 * Real.pi) := hle
    _ ≤ 2 * Real.pi * ρ * (M + 1) * ρ ^ (-(n : ℤ)) := by
        nlinarith [mul_nonneg (mul_nonneg Real.two_pi_pos.le hρ_pos.le) hρp]

end
end FiniteJulia

