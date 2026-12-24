import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Half-Plane Exponential-Decay Rigidity (Carlson / Phragmén–Lindelöf)

We prove a self-contained rigidity principle on the closed right half-plane
`{z : ℂ | 0 ≤ z.re}`:

1. `halfPlane_exp_decay_zero`: if `F : ℂ → ℂ` is continuous on `{z | 0 ≤ z.re}`,
   differentiable on `{z | 0 < z.re}`, bounded on `{z | 0 ≤ z.re}`, and decays
   exponentially along the imaginary axis (`‖F (I * y)‖ ≤ C * exp (-a * |y|)` with `a > 0`),
   then `F z = 0` for all `z` with `0 ≤ z.re`.

   The proof uses a direct Phragmén–Lindelöf boost with the explicit rational barrier
   `z ↦ exp (2 * a * z / (1 + ε * z)) / (1 + δ * z)` on finite half-disks
   `{z | 0 < z.re ∧ ‖z‖ < R}`:
   - `Re (2 * a * z / (1 + ε * z)) ≤ 2 * a / ε` on `{0 ≤ z.re}`,
   - `Re (2 * a * (I * y) / (1 + ε * (I * y))) = 2 * a * ε * y^2 / (1 + ε^2 * y^2) ≤ a * |y|`
     on `i ℝ` by AM–GM,
   yielding `‖F z‖ ≤ C * exp (-2 * a * z.re)` as `δ → 0⁺` and `ε → 0⁺`. Iterating on
   `z ↦ F z * exp (2 * n * a * z)` gives `‖F z‖ ≤ C * exp (-2 * n * a * z.re)` for all `n : ℕ`,
   forcing `F = 0`.

2. `halfPlane_poly_asymmetric_type_zero` and `halfPlane_poly_exp_decay_zero`:
   polynomial-growth and asymmetric exponential-type (`a₂ < a₁`) corollaries on `{z | 0 ≤ z.re}`
   (for Theorem B2 / `ExactGrowthRate.lean`).

3. `wideStrip_doubleExp_decay_zero` and `entire_wideStrip_doubleExp_decay_zero`:
   double-exponential decay on a horizontal strip `{v | R₀ ≤ v.re ∧ y₁ ≤ v.im ∧ v.im ≤ y₂}`
   of width `y₂ - y₁ > π` forces vanishing (for Theorem B1 Step 3 / `HarmonicOscillation.lean`).

4. `rotatedHalfPlane_exp_decay_zero`: rotated/translated half-plane wrapper.
-/

open Complex Filter Metric Set Topology

namespace FiniteJulia
noncomputable section

/-! ### Elementary algebraic bounds for the rational barrier -/

private lemma one_add_mul_ne_zero {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : 0 ≤ z.re) :
    (1 : ℂ) + (ε : ℂ) * z ≠ 0 := by
  intro h
  have hre : ((1 : ℂ) + (ε : ℂ) * z).re = 0 := by rw [h]; simp
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hre
  nlinarith

private lemma one_le_norm_one_add_mul {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 ≤ z.re) :
    1 ≤ ‖(1 : ℂ) + (δ : ℂ) * z‖ := by
  have hre : 1 ≤ ((1 : ℂ) + (δ : ℂ) * z).re := by
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  exact hre.trans (Complex.re_le_norm _)

private lemma mul_norm_le_norm_one_add_mul {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 ≤ z.re) :
    δ * ‖z‖ ≤ ‖(1 : ℂ) + (δ : ℂ) * z‖ := by
  have hsq : (δ * ‖z‖) ^ 2 ≤ ‖(1 : ℂ) + (δ : ℂ) * z‖ ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_im, one_im, mul_im, zero_add]
    nlinarith
  have h1 : 0 ≤ δ * ‖z‖ := mul_nonneg hδ.le (norm_nonneg z)
  have h2 : 0 ≤ ‖(1 : ℂ) + (δ : ℂ) * z‖ := norm_nonneg _
  nlinarith

private lemma barrier_re_le_inv {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : 0 ≤ z.re) :
    (z / ((1 : ℂ) + (ε : ℂ) * z)).re ≤ ε⁻¹ := by
  have hne : (1 : ℂ) + (ε : ℂ) * z ≠ 0 := one_add_mul_ne_zero hε hz
  have hns : 0 < Complex.normSq ((1 : ℂ) + (ε : ℂ) * z) := Complex.normSq_pos.mpr hne
  rw [Complex.div_re, ← add_div, div_le_iff₀ hns, inv_mul_eq_div, le_div_iff₀ hε]
  rw [Complex.normSq_apply]
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    add_im, one_im, mul_im, zero_add]
  nlinarith

private lemma barrier_re_imag_le {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ((Complex.I * (y : ℂ)) / ((1 : ℂ) + (ε : ℂ) * (Complex.I * (y : ℂ)))).re ≤ |y| / 2 := by
  have hz : 0 ≤ (Complex.I * (y : ℂ)).re := by simp
  have hne : (1 : ℂ) + (ε : ℂ) * (Complex.I * (y : ℂ)) ≠ 0 := one_add_mul_ne_zero hε hz
  have hns : 0 < Complex.normSq ((1 : ℂ) + (ε : ℂ) * (Complex.I * (y : ℂ))) :=
    Complex.normSq_pos.mpr hne
  rw [Complex.div_re, ← add_div, div_le_iff₀ hns, Complex.normSq_apply]
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, mul_zero,
    one_mul, add_im, one_im, mul_im, zero_add, add_zero, sub_self]
  have hy2 : |y| * |y| = y * y := by rw [← sq, sq_abs, sq]
  have hdiff : |y| / 2 * (1 + ε * y * (ε * y)) - y * (ε * y) =
      |y| / 2 * (1 - ε * |y|) ^ 2 := by
    have : y * y = |y| * |y| := hy2.symm
    linear_combination (|y| / 2 * ε ^ 2 - ε) * this
  have hnonneg : 0 ≤ |y| / 2 * (1 - ε * |y|) ^ 2 :=
    mul_nonneg (div_nonneg (abs_nonneg y) zero_le_two) (sq_nonneg _)
  linarith

/-! ### One-step Phragmén–Lindelöf boost and main rigidity theorem -/

private lemma halfPlane_one_step_boost {F : ℂ → ℂ} {C a : ℝ} (ha : 0 < a)
    (hCont : ContinuousOn F {z : ℂ | 0 ≤ z.re})
    (hDiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hBound : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ C)
    (hDecay : ∀ y : ℝ, ‖F (Complex.I * y)‖ ≤ C * Real.exp (-a * |y|)) :
    ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ C * Real.exp (-2 * a * z.re) := by
  have hC : 0 ≤ C := (norm_nonneg (F 0)).trans (hBound 0 (by simp))
  intro z₀ hz₀
  rcases hz₀.eq_or_lt with hre0 | hrePos
  · simpa [← hre0] using hBound z₀ hz₀
  -- First show `‖F z₀‖ * exp (Re (2 a z₀ / (1 + ε z₀))) ≤ C` for every `ε > 0`.
  have hEps : ∀ ε : ℝ, 0 < ε →
      ‖F z₀‖ * Real.exp (((2 * (a : ℂ) * z₀) / ((1 : ℂ) + (ε : ℂ) * z₀)).re) ≤ C := by
    intro ε hε
    let H : ℂ → ℂ := fun z => (2 * (a : ℂ) * z) / ((1 : ℂ) + (ε : ℂ) * z)
    have hHre : ∀ z : ℂ, 0 ≤ z.re → (H z).re ≤ 2 * a / ε := by
      intro z hz
      have hEq : H z = ((2 * a : ℝ) : ℂ) * (z / ((1 : ℂ) + (ε : ℂ) * z)) := by
        simp only [H, ofReal_mul, ofReal_ofNat]
        ring
      rw [hEq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hb := barrier_re_le_inv hε hz
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    have hHimag : ∀ y : ℝ, (H (Complex.I * y)).re ≤ a * |y| := by
      intro y
      have hEq : H (Complex.I * y) =
          ((2 * a : ℝ) : ℂ) *
            ((Complex.I * (y : ℂ)) / ((1 : ℂ) + (ε : ℂ) * (Complex.I * (y : ℂ)))) := by
        simp only [H, ofReal_mul, ofReal_ofNat]
        ring
      rw [hEq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hb := barrier_re_imag_le hε y
      nlinarith [mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 * a by positivity)]
    have hHdiff : DifferentiableOn ℂ H {z : ℂ | 0 ≤ z.re} := by
      refine (differentiableOn_const _ |>.mul differentiableOn_id).div
        (differentiableOn_const _ |>.add (differentiableOn_const _ |>.mul differentiableOn_id)) ?_
      intro z hz
      exact one_add_mul_ne_zero hε hz
    -- For every `δ > 0`, apply the maximum modulus principle on `{0 < z.re ∧ ‖z‖ < R}`.
    have hDelta : ∀ δ : ℝ, 0 < δ →
        ‖F z₀‖ * Real.exp ((H z₀).re) ≤ C * ‖(1 : ℂ) + (δ : ℂ) * z₀‖ := by
      intro δ hδ
      let R : ℝ := max (‖z₀‖ + 1) (Real.exp (2 * a / ε) / δ + 1)
      have hRz₀ : ‖z₀‖ < R := lt_of_lt_of_le (lt_add_one ‖z₀‖) (le_max_left _ _)
      have hRexp : Real.exp (2 * a / ε) / δ ≤ R :=
        le_trans (le_of_lt (lt_add_one _)) (le_max_right _ _)
      have hRpos : 0 < R := (norm_nonneg z₀).trans_lt hRz₀
      let U : Set ℂ := {z : ℂ | 0 < z.re ∧ ‖z‖ < R}
      have hUopen : IsOpen U :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt continuous_norm continuous_const)
      have hUbdd : Bornology.IsBounded U :=
        isBounded_ball.subset (fun z hz => mem_ball_zero_iff.mpr hz.2)
      have hClSub : closure U ⊆ {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} := by
        refine closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩) ?_
        exact (isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_le continuous_norm continuous_const)
      have hClHalf : closure U ⊆ {z : ℂ | 0 ≤ z.re} := fun z hz => (hClSub hz).1
      let Q : ℂ → ℂ := fun z => F z * Complex.exp (H z) / ((1 : ℂ) + (δ : ℂ) * z)
      have hQdiff : DifferentiableOn ℂ Q U := by
        have hUsub0 : U ⊆ {z : ℂ | 0 ≤ z.re} := fun z hz => hz.1.le
        have hUsubPos : U ⊆ {z : ℂ | 0 < z.re} := fun z hz => hz.1
        refine ((hDiff.mono hUsubPos).mul
          (Complex.differentiable_exp.comp_differentiableOn (hHdiff.mono hUsub0))).div
          (differentiableOn_const _ |>.add (differentiableOn_const _ |>.mul differentiableOn_id)) ?_
        intro z hz
        exact one_add_mul_ne_zero hδ hz.1.le
      have hQcont : ContinuousOn Q (closure U) := by
        refine ((hCont.mono hClHalf).mul
          (Complex.continuous_exp.comp_continuousOn (hHdiff.continuousOn.mono hClHalf))).div
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
        intro z hz
        exact one_add_mul_ne_zero hδ (hClHalf hz)
      have hQfrontier : ∀ w ∈ frontier U, ‖Q w‖ ≤ C := by
        intro w hw
        have hwCl : 0 ≤ w.re ∧ ‖w‖ ≤ R := hClSub hw.1
        have hwNotU : ¬ (0 < w.re ∧ ‖w‖ < R) := by
          have : w ∉ interior U := hw.2
          rwa [hUopen.interior_eq] at this
        have hdenPos : 0 < ‖(1 : ℂ) + (δ : ℂ) * w‖ :=
          norm_pos_iff.mpr (one_add_mul_ne_zero hδ hwCl.1)
        simp only [Q, norm_div, norm_mul, Complex.norm_exp]
        by_cases hreW : w.re = 0
        · have hwEq : w = Complex.I * (w.im : ℂ) := by
            apply Complex.ext <;> simp [hreW]
          have h1 : 1 ≤ ‖(1 : ℂ) + (δ : ℂ) * w‖ := one_le_norm_one_add_mul hδ hwCl.1
          have hFw : ‖F w‖ ≤ C * Real.exp (-a * |w.im|) := by
            calc ‖F w‖ = ‖F (Complex.I * (w.im : ℂ))‖ := by rw [← hwEq]
              _ ≤ C * Real.exp (-a * |w.im|) := hDecay w.im
          have hHw : Real.exp ((H w).re) ≤ Real.exp (a * |w.im|) := by
            calc Real.exp ((H w).re) = Real.exp ((H (Complex.I * (w.im : ℂ))).re) := by rw [← hwEq]
              _ ≤ Real.exp (a * |w.im|) := Real.exp_le_exp.mpr (hHimag w.im)
          have hnum : ‖F w‖ * Real.exp ((H w).re) ≤ C := by
            calc ‖F w‖ * Real.exp ((H w).re)
                ≤ (C * Real.exp (-a * |w.im|)) * Real.exp (a * |w.im|) :=
                  mul_le_mul hFw hHw (Real.exp_pos _).le (by positivity)
              _ = C * (Real.exp (-a * |w.im|) * Real.exp (a * |w.im|)) := by ring
              _ = C * Real.exp (-a * |w.im| + a * |w.im|) := by rw [← Real.exp_add]
              _ = C := by simp
          exact (div_le_iff₀ hdenPos).mpr (hnum.trans (le_mul_of_one_le_right hC h1))
        · have hwPos : 0 < w.re := lt_of_le_of_ne hwCl.1 (Ne.symm hreW)
          have hwNorm : ‖w‖ = R := by
            have hnotlt : ¬ ‖w‖ < R := fun hlt => hwNotU ⟨hwPos, hlt⟩
            exact le_antisymm hwCl.2 (not_lt.mp hnotlt)
          have hden : Real.exp (2 * a / ε) ≤ ‖(1 : ℂ) + (δ : ℂ) * w‖ := by
            calc Real.exp (2 * a / ε)
                ≤ δ * R := (div_le_iff₀ hδ).mp hRexp |>.trans_eq (mul_comm R δ)
              _ = δ * ‖w‖ := by rw [hwNorm]
              _ ≤ ‖(1 : ℂ) + (δ : ℂ) * w‖ := mul_norm_le_norm_one_add_mul hδ hwCl.1
          have hnum : ‖F w‖ * Real.exp ((H w).re) ≤ C * Real.exp (2 * a / ε) :=
            mul_le_mul (hBound w hwCl.1) (Real.exp_le_exp.mpr (hHre w hwCl.1))
              (Real.exp_pos _).le hC
          exact (div_le_iff₀ hdenPos).mpr
            (hnum.trans (mul_le_mul_of_nonneg_left hden hC))
      have hz₀Cl : z₀ ∈ closure U := subset_closure ⟨hrePos, hRz₀⟩
      have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hUbdd ⟨hQdiff, hQcont⟩
        hQfrontier hz₀Cl
      simp only [Q, norm_div, norm_mul, Complex.norm_exp] at hle
      have hdenPos : 0 < ‖(1 : ℂ) + (δ : ℂ) * z₀‖ :=
        norm_pos_iff.mpr (one_add_mul_ne_zero hδ hz₀)
      exact (div_le_iff₀ hdenPos).mp hle
    -- Let `δ → 0⁺`.
    have htend : Tendsto (fun δ : ℝ => C * ‖(1 : ℂ) + (δ : ℂ) * z₀‖) (𝓝[>] 0) (𝓝 C) := by
      have h1 : Tendsto (fun δ : ℝ => (1 : ℂ) + (δ : ℂ) * z₀) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
        have hc : Continuous (fun δ : ℝ => (1 : ℂ) + (δ : ℂ) * z₀) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h2 := h1.norm.const_mul C
      simpa using h2
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ => hDelta δ hδ)
  -- Let `ε → 0⁺`.
  have htendEps :
      Tendsto (fun ε : ℝ => ‖F z₀‖ * Real.exp (((2 * (a : ℂ) * z₀) / ((1 : ℂ) + (ε : ℂ) * z₀)).re))
        (𝓝[>] 0) (𝓝 (‖F z₀‖ * Real.exp (2 * a * z₀.re))) := by
    have hdiv : Tendsto (fun ε : ℝ => (2 * (a : ℂ) * z₀) / ((1 : ℂ) + (ε : ℂ) * z₀))
        (𝓝[>] 0) (𝓝 (2 * (a : ℂ) * z₀)) := by
      have hden : Tendsto (fun ε : ℝ => (1 : ℂ) + (ε : ℂ) * z₀) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
        have hc : Continuous (fun ε : ℝ => (1 : ℂ) + (ε : ℂ) * z₀) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.div hden one_ne_zero
    have hre : Tendsto
        (fun ε : ℝ => ((2 * (a : ℂ) * z₀) / ((1 : ℂ) + (ε : ℂ) * z₀)).re)
        (𝓝[>] 0) (𝓝 (2 * a * z₀.re)) := by
      have hval : (2 * (a : ℂ) * z₀).re = 2 * a * z₀.re := by
        simp [mul_assoc]
      rw [← hval]
      exact (Complex.continuous_re.tendsto _).comp hdiv
    exact ((Real.continuous_exp.tendsto _).comp hre).const_mul ‖F z₀‖
  have hfinal : ‖F z₀‖ * Real.exp (2 * a * z₀.re) ≤ C :=
    le_of_tendsto htendEps (eventually_nhdsWithin_of_forall fun ε hε => hEps ε hε)
  calc ‖F z₀‖
      = (‖F z₀‖ * Real.exp (2 * a * z₀.re)) * Real.exp (-2 * a * z₀.re) := by
        rw [mul_assoc, ← Real.exp_add]
        have : 2 * a * z₀.re + -2 * a * z₀.re = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
    _ ≤ C * Real.exp (-2 * a * z₀.re) :=
        mul_le_mul_of_nonneg_right hfinal (Real.exp_pos _).le

/-- **Half-Plane Exponential-Decay Rigidity:**
If `F : ℂ → ℂ` is continuous on the closed right half-plane `{z | 0 ≤ z.re}`, differentiable on
the open right half-plane `{z | 0 < z.re}`, uniformly bounded on `{z | 0 ≤ z.re}`, and decays
exponentially along the imaginary axis (`‖F (I * y)‖ ≤ C * exp (-a * |y|)` with `a > 0`), then
`F` vanishes identically on `{z | 0 ≤ z.re}`. -/
theorem halfPlane_exp_decay_zero {F : ℂ → ℂ} {C a : ℝ} (ha : 0 < a)
    (hCont : ContinuousOn F {z : ℂ | 0 ≤ z.re})
    (hDiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hBound : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ C)
    (hDecay : ∀ y : ℝ, ‖F (Complex.I * y)‖ ≤ C * Real.exp (-a * |y|)) :
    ∀ z : ℂ, 0 ≤ z.re → F z = 0 := by
  -- Inductively boost the decay in `Re z` by `2 * a` at each step.
  have hIter : ∀ n : ℕ, ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ C * Real.exp (-2 * (n : ℝ) * a * z.re) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      simpa using hBound z hz
    | succ n ih =>
      let G : ℂ → ℂ := fun z => F z * Complex.exp (((2 * (n : ℝ) * a : ℝ) : ℂ) * z)
      have hGcont : ContinuousOn G {z : ℂ | 0 ≤ z.re} :=
        hCont.mul (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul continuousOn_id))
      have hGdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} :=
        hDiff.mul (Complex.differentiable_exp.comp_differentiableOn
          (differentiableOn_const _ |>.mul differentiableOn_id))
      have hGbound : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ C := by
        intro z hz
        simp only [G, norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        calc ‖F z‖ * Real.exp (2 * (n : ℝ) * a * z.re)
            ≤ (C * Real.exp (-2 * (n : ℝ) * a * z.re)) * Real.exp (2 * (n : ℝ) * a * z.re) :=
              mul_le_mul_of_nonneg_right (ih z hz) (Real.exp_pos _).le
          _ = C * (Real.exp (-2 * (n : ℝ) * a * z.re) * Real.exp (2 * (n : ℝ) * a * z.re)) := by
              ring
          _ = C := by
              rw [← Real.exp_add]
              have : -2 * (n : ℝ) * a * z.re + 2 * (n : ℝ) * a * z.re = 0 := by ring
              rw [this, Real.exp_zero, mul_one]
      have hGdecay : ∀ y : ℝ, ‖G (Complex.I * y)‖ ≤ C * Real.exp (-a * |y|) := by
        intro y
        have hnorm : ‖G (Complex.I * y)‖ = ‖F (Complex.I * y)‖ := by
          simp [G, Complex.norm_exp]
        rw [hnorm]
        exact hDecay y
      have hstep := halfPlane_one_step_boost ha hGcont hGdiff hGbound hGdecay
      intro z hz
      have hGz := hstep z hz
      simp only [G, norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul,
        sub_zero] at hGz
      calc ‖F z‖
          = (‖F z‖ * Real.exp (2 * (n : ℝ) * a * z.re)) * Real.exp (-2 * (n : ℝ) * a * z.re) := by
            rw [mul_assoc, ← Real.exp_add]
            have : 2 * (n : ℝ) * a * z.re + -2 * (n : ℝ) * a * z.re = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
        _ ≤ (C * Real.exp (-2 * a * z.re)) * Real.exp (-2 * (n : ℝ) * a * z.re) :=
            mul_le_mul_of_nonneg_right hGz (Real.exp_pos _).le
        _ = C * Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * a * z.re) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            push_cast
            ring
  -- First prove vanishing on `{0 < z.re}`.
  have hPos : ∀ z : ℂ, 0 < z.re → F z = 0 := by
    intro z hz
    have hcoeff : 0 < 2 * a * z.re := by positivity
    have htend : Tendsto (fun n : ℕ => C * Real.exp (-2 * (n : ℝ) * a * z.re)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun n : ℕ => -2 * (n : ℝ) * a * z.re) atTop atBot := by
        have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (2 * a * z.re)) atTop atTop :=
          Tendsto.atTop_mul_const hcoeff tendsto_natCast_atTop_atTop
        have h2 := tendsto_neg_atTop_atBot.comp h1
        refine h2.congr (fun n => ?_)
        simp only [Function.comp_apply]
        ring
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul C
    have hle0 : ‖F z‖ ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall fun n => hIter n z hz.le)
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  -- Extend to the boundary `{z.re = 0}` by continuity.
  intro z hz
  rcases hz.eq_or_lt with hre0 | hrePos
  · let seq : ℕ → ℂ := fun n => z + Complex.ofReal (((n : ℝ) + 1)⁻¹)
    have hseqMem : ∀ n : ℕ, seq n ∈ {w : ℂ | 0 ≤ w.re} := by
      intro n
      change 0 ≤ (z + Complex.ofReal (((n : ℝ) + 1)⁻¹)).re
      simp only [add_re, ofReal_re, ← hre0, zero_add]
      positivity
    have hseqZero : ∀ n : ℕ, F (seq n) = 0 := by
      intro n
      apply hPos
      simp only [seq, add_re, ofReal_re, ← hre0, zero_add]
      positivity
    have hseqTend : Tendsto seq atTop (𝓝[ {w : ℂ | 0 ≤ w.re} ] z) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hseqMem)
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hinvC : Tendsto (fun n : ℕ => Complex.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℂ)) := by
        have h0 : Tendsto (Complex.ofReal ∘ fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop
            (𝓝 (Complex.ofReal 0)) :=
          (Complex.continuous_ofReal.tendsto 0).comp hinv
        simpa only [Function.comp_def, Complex.ofReal_zero] using h0
      simpa [seq] using tendsto_const_nhds.add hinvC
    have hFlim : Tendsto (fun n : ℕ => F (seq n)) atTop (𝓝 (F z)) :=
      (hCont z hz).tendsto.comp hseqTend
    have h0lim : Tendsto (fun n : ℕ => F (seq n)) atTop (𝓝 0) := by
      simp [hseqZero]
    exact tendsto_nhds_unique hFlim h0lim
  · exact hPos z hrePos

/-- Convenience wrapper for `halfPlane_exp_decay_zero` taking `AnalyticOnNhd` on `{0 < z.re}`. -/
theorem halfPlane_exp_decay_zero_of_analyticOnNhd {F : ℂ → ℂ} {C a : ℝ} (ha : 0 < a)
    (hCont : ContinuousOn F {z : ℂ | 0 ≤ z.re})
    (hAna : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re})
    (hBound : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ C)
    (hDecay : ∀ y : ℝ, ‖F (Complex.I * y)‖ ≤ C * Real.exp (-a * |y|)) :
    ∀ z : ℂ, 0 ≤ z.re → F z = 0 :=
  halfPlane_exp_decay_zero ha hCont hAna.differentiableOn hBound hDecay

/-! ### Corollaries for polynomial growth, asymmetric types, wide strips, and rotated half-planes -/

/-- **Asymmetric Exponential Type + Polynomial Growth Rigidity on the Right Half-Plane:**
If `G : ℂ → ℂ` is continuous on `{0 ≤ z.re}`, differentiable on `{0 < z.re}`, and satisfies
- `‖G z‖ ≤ C * (1 + ‖z‖)^M * exp (-a₁ * z.im)` on `{0 ≤ z.re, 0 ≤ z.im}`,
- `‖G z‖ ≤ C * (1 + ‖z‖)^M * exp (a₂ * (-z.im))` on `{0 ≤ z.re, z.im ≤ 0}`,
with `a₂ < a₁`, then `G z = 0` for all `0 ≤ z.re`. -/
theorem halfPlane_poly_asymmetric_type_zero {G : ℂ → ℂ} {C a₁ a₂ : ℝ} {M : ℕ}
    (ha : a₂ < a₁)
    (hCont : ContinuousOn G {z : ℂ | 0 ≤ z.re})
    (hDiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hUpper : ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im →
      ‖G z‖ ≤ C * (1 + ‖z‖) ^ M * Real.exp (-a₁ * z.im))
    (hLower : ∀ z : ℂ, 0 ≤ z.re → z.im ≤ 0 →
      ‖G z‖ ≤ C * (1 + ‖z‖) ^ M * Real.exp (a₂ * (-z.im))) :
    ∀ z : ℂ, 0 ≤ z.re → G z = 0 := by
  have hC : 0 ≤ C := by
    have h0 := hUpper 0 (by simp) (by simp)
    simp only [norm_zero, add_zero, one_pow, mul_one, zero_im, mul_zero, Real.exp_zero] at h0
    exact (norm_nonneg (G 0)).trans h0
  let a : ℝ := (a₁ - a₂) / 2
  let b₀ : ℝ := (a₁ + a₂) / 2
  have haPos : 0 < a := by dsimp [a]; linarith
  let F : ℂ → ℂ := fun z =>
    G z / (z + 2) ^ M * Complex.exp (-Complex.I * (b₀ : ℂ) * z)
  have hAdd2Ne : ∀ z : ℂ, 0 ≤ z.re → z + 2 ≠ 0 := by
    intro z hz h
    have hre : (z + 2).re = 0 := by rw [h]; simp
    simp only [add_re, re_ofNat] at hre
    linarith
  have hNorm2 : ∀ z : ℂ, 0 ≤ z.re → 1 + ‖z‖ ≤ 2 * ‖z + 2‖ := by
    intro z hz
    have hge2 : 2 ≤ ‖z + 2‖ := by
      have hre : 2 ≤ (z + 2).re := by simp; linarith
      exact hre.trans (Complex.re_le_norm _)
    have hlez : ‖z‖ ≤ ‖z + 2‖ := by
      have hsq : ‖z‖ ^ 2 ≤ ‖z + 2‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [add_re, re_ofNat, add_im, im_ofNat, add_zero]
        nlinarith
      have h1 : 0 ≤ ‖z‖ := norm_nonneg z
      have h2 : 0 ≤ ‖z + 2‖ := norm_nonneg _
      nlinarith
    linarith
  have hFcont : ContinuousOn F {z : ℂ | 0 ≤ z.re} := by
    refine (hCont.div ((continuousOn_id.add continuousOn_const).pow M) ?_).mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
    intro z hz
    exact pow_ne_zero M (hAdd2Ne z hz)
  have hFdiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
    refine (hDiff.div ((differentiableOn_id.add (differentiableOn_const _)).pow M) ?_).mul
      (Complex.differentiable_exp.comp_differentiableOn
        ((differentiableOn_const _).mul differentiableOn_id))
    intro z hz
    exact pow_ne_zero M (hAdd2Ne z hz.le)
  have hFpoint : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ (C * 2 ^ M) * Real.exp (-a * |z.im|) := by
    intro z hz
    have hpos2 : 0 < ‖z + 2‖ := norm_pos_iff.mpr (hAdd2Ne z hz)
    have hratio : ((1 + ‖z‖) / ‖z + 2‖) ^ M ≤ 2 ^ M := by
      gcongr
      exact (div_le_iff₀ hpos2).mpr (hNorm2 z hz)
    have hexpRe : (-Complex.I * (b₀ : ℂ) * z).re = b₀ * z.im := by
      simp [mul_assoc]
    have hnormF : ‖F z‖ = (‖G z‖ / ‖z + 2‖ ^ M) * Real.exp (b₀ * z.im) := by
      simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_exp, hexpRe]
    rw [hnormF]
    rcases le_total 0 z.im with him | him
    · have hG := hUpper z hz him
      have hexpEq : Real.exp (-a₁ * z.im) * Real.exp (b₀ * z.im) = Real.exp (-a * |z.im|) := by
        rw [← Real.exp_add, abs_of_nonneg him]
        congr 1
        dsimp [a, b₀]
        ring
      calc (‖G z‖ / ‖z + 2‖ ^ M) * Real.exp (b₀ * z.im)
          ≤ ((C * (1 + ‖z‖) ^ M * Real.exp (-a₁ * z.im)) / ‖z + 2‖ ^ M) * Real.exp (b₀ * z.im) := by
            gcongr
        _ = C * ((1 + ‖z‖) / ‖z + 2‖) ^ M * (Real.exp (-a₁ * z.im) * Real.exp (b₀ * z.im)) := by
            rw [div_pow]; ring
        _ ≤ C * 2 ^ M * Real.exp (-a * |z.im|) := by
            rw [hexpEq]
            gcongr
    · have hG := hLower z hz him
      have hexpEq : Real.exp (a₂ * (-z.im)) * Real.exp (b₀ * z.im) = Real.exp (-a * |z.im|) := by
        rw [← Real.exp_add, abs_of_nonpos him]
        congr 1
        dsimp [a, b₀]
        ring
      calc (‖G z‖ / ‖z + 2‖ ^ M) * Real.exp (b₀ * z.im)
          ≤ ((C * (1 + ‖z‖) ^ M * Real.exp (a₂ * (-z.im))) / ‖z + 2‖ ^ M) * Real.exp (b₀ * z.im) := by
            gcongr
        _ = C * ((1 + ‖z‖) / ‖z + 2‖) ^ M * (Real.exp (a₂ * (-z.im)) * Real.exp (b₀ * z.im)) := by
            rw [div_pow]; ring
        _ ≤ C * 2 ^ M * Real.exp (-a * |z.im|) := by
            rw [hexpEq]
            gcongr
  have hFbound : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ C * 2 ^ M := by
    intro z hz
    have h1 : Real.exp (-a * |z.im|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg z.im])
    exact (hFpoint z hz).trans (mul_le_of_le_one_right (by positivity) h1)
  have hFdecay : ∀ y : ℝ, ‖F (Complex.I * y)‖ ≤ (C * 2 ^ M) * Real.exp (-a * |y|) := by
    intro y
    simpa using hFpoint (Complex.I * y) (by simp)
  have hFzero := halfPlane_exp_decay_zero haPos hFcont hFdiff hFbound hFdecay
  intro z hz
  have hFz : F z = 0 := hFzero z hz
  simp only [F, mul_eq_zero, div_eq_zero_iff, Complex.exp_ne_zero, or_false] at hFz
  exact hFz.resolve_right (pow_ne_zero M (hAdd2Ne z hz))

/-- **Symmetric Polynomial-Growth Exponential-Decay Rigidity on the Right Half-Plane:**
If `G : ℂ → ℂ` is continuous on `{0 ≤ z.re}`, differentiable on `{0 < z.re}`, and satisfies
`‖G z‖ ≤ C * (1 + ‖z‖)^M * exp (-a * |z.im|)` on `{0 ≤ z.re}` with `a > 0`, then `G z = 0`
for all `0 ≤ z.re`. -/
theorem halfPlane_poly_exp_decay_zero {G : ℂ → ℂ} {C a : ℝ} {M : ℕ} (ha : 0 < a)
    (hCont : ContinuousOn G {z : ℂ | 0 ≤ z.re})
    (hDiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hBound : ∀ z : ℂ, 0 ≤ z.re →
      ‖G z‖ ≤ C * (1 + ‖z‖) ^ M * Real.exp (-a * |z.im|)) :
    ∀ z : ℂ, 0 ≤ z.re → G z = 0 := by
  refine halfPlane_poly_asymmetric_type_zero (C := C) (M := M) (a₁ := a) (a₂ := -a)
    (by linarith) hCont hDiff ?_ ?_
  · intro z hz him
    simpa [abs_of_nonneg him] using hBound z hz
  · intro z hz him
    have h := hBound z hz
    rw [abs_of_nonpos him] at h
    simpa [neg_mul] using h

/-- **Wide-Strip Double-Exponential Decay Rigidity:**
If `E : ℂ → ℂ` is differentiable on an open horizontal strip
`{v | R₀ < v.re ∧ y₁ < v.im ∧ v.im < y₂}` of width `y₂ - y₁ > π` and satisfies
`‖E v‖ ≤ C * exp (-c * exp v.re)` (`c > 0`) on the closed strip, then `E` vanishes on the
entire open strip. -/
theorem wideStrip_doubleExp_decay_zero {E : ℂ → ℂ} {R₀ y₁ y₂ C c : ℝ}
    (hWidth : Real.pi < y₂ - y₁) (hc : 0 < c)
    (hDiff : DifferentiableOn ℂ E {v : ℂ | R₀ < v.re ∧ y₁ < v.im ∧ v.im < y₂})
    (hBound : ∀ v : ℂ, R₀ ≤ v.re → y₁ ≤ v.im → v.im ≤ y₂ →
      ‖E v‖ ≤ C * Real.exp (-c * Real.exp v.re)) :
    ∀ v : ℂ, R₀ < v.re → y₁ < v.im → v.im < y₂ → E v = 0 := by
  let S : Set ℂ := {v : ℂ | R₀ < v.re ∧ y₁ < v.im ∧ v.im < y₂}
  have hSopen : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have hSconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨hy1, hy2, hy3⟩ := hy
    have hcomb : ∀ {u v t : ℝ}, t < u → t < v → t < a * u + b * v := by
      intro u v t hu hv
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hv
      · have h1 : a * t < a * u := mul_lt_mul_of_pos_left hu ha'
        have h2 : b * t ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
        have ht : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
        linarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      exact hcomb hx1 hy1
    · simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      exact hcomb hx2 hy2
    · simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      have hneg := hcomb (t := -y₂) (u := -x.im) (v := -y.im) (by linarith) (by linarith)
      linarith
  let θ₀ : ℝ := (y₁ + y₂) / 2
  let r₁ : ℝ := 2 * Real.exp R₀
  have hr₁pos : 0 < r₁ := by positivity
  have hlogr₁ : R₀ < Real.log r₁ := by
    have hlt : Real.exp R₀ < r₁ := by dsimp [r₁]; linarith [Real.exp_pos R₀]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos R₀) hlt
  let φ : ℂ → ℂ := fun z => Complex.log (z + (r₁ : ℂ)) + Complex.I * (θ₀ : ℂ)
  have hSlit : ∀ z : ℂ, 0 ≤ z.re → z + (r₁ : ℂ) ∈ Complex.slitPlane := by
    intro z hz
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [add_re, ofReal_re]
    linarith
  have hφMem : ∀ z : ℂ, 0 ≤ z.re → φ z ∈ S := by
    intro z hz
    have hrePos : 0 < (z + (r₁ : ℂ)).re := by simp only [add_re, ofReal_re]; linarith
    have hnormGe : r₁ ≤ ‖z + (r₁ : ℂ)‖ := by
      have : r₁ ≤ (z + (r₁ : ℂ)).re := by simp only [add_re, ofReal_re]; linarith
      exact this.trans (Complex.re_le_norm _)
    have hre : R₀ < (φ z).re := by
      simp only [φ, add_re, Complex.log_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im,
        mul_zero, sub_self, add_zero]
      exact hlogr₁.trans_le (Real.log_le_log hr₁pos hnormGe)
    have harg : |(z + (r₁ : ℂ)).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hrePos)
    have him : (φ z).im = (z + (r₁ : ℂ)).arg + θ₀ := by
      simp [φ, Complex.log_im]
    refine ⟨hre, ?_, ?_⟩
    · rw [him]
      have := (abs_lt.mp harg).1
      dsimp [θ₀]
      linarith
    · rw [him]
      have := (abs_lt.mp harg).2
      dsimp [θ₀]
      linarith
  have hφDiff : DifferentiableOn ℂ φ {z : ℂ | 0 ≤ z.re} := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (w + (r₁ : ℂ))) z :=
      (Complex.differentiableAt_log (hSlit z hz)).comp z (differentiableAt_id.add_const _)
    exact (h1.add_const _).differentiableWithinAt
  let F : ℂ → ℂ := E ∘ φ
  have hFdiffHalf : DifferentiableOn ℂ F {z : ℂ | 0 ≤ z.re} :=
    hDiff.comp hφDiff (fun z hz => hφMem z hz)
  have hC : 0 ≤ C := by
    have h0 := hφMem 0 (by simp)
    have hb := hBound (φ 0) h0.1.le h0.2.1.le h0.2.2.le
    have h1 : 0 ≤ C * Real.exp (-c * Real.exp (φ 0).re) := (norm_nonneg _).trans hb
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  have hFpoint : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ C * Real.exp (-c * |z.im|) := by
    intro z hz
    have hmem := hφMem z hz
    have hb := hBound (φ z) hmem.1.le hmem.2.1.le hmem.2.2.le
    have hnormPos : 0 < ‖z + (r₁ : ℂ)‖ := by
      have : r₁ ≤ (z + (r₁ : ℂ)).re := by simp only [add_re, ofReal_re]; linarith
      exact hr₁pos.trans_le (this.trans (Complex.re_le_norm _))
    have hexpRe : Real.exp (φ z).re = ‖z + (r₁ : ℂ)‖ := by
      simp only [φ, add_re, Complex.log_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im,
        mul_zero, sub_self, add_zero]
      exact Real.exp_log hnormPos
    have himLe : |z.im| ≤ ‖z + (r₁ : ℂ)‖ := by
      have : (z + (r₁ : ℂ)).im = z.im := by simp
      rw [← this]
      exact Complex.abs_im_le_norm _
    rw [hexpRe] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [himLe])) hC)
  have hFbound : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ C := by
    intro z hz
    have h1 : Real.exp (-c * |z.im|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg z.im])
    exact (hFpoint z hz).trans (mul_le_of_le_one_right hC h1)
  have hFdecay : ∀ y : ℝ, ‖F (Complex.I * y)‖ ≤ C * Real.exp (-c * |y|) := by
    intro y
    simpa using hFpoint (Complex.I * y) (by simp)
  have hFzero : ∀ z : ℂ, 0 ≤ z.re → F z = 0 :=
    halfPlane_exp_decay_zero hc hFdiffHalf.continuousOn
      (hFdiffHalf.mono fun z (hz : 0 < z.re) => show 0 ≤ z.re from hz.le) hFbound hFdecay
  -- Show `E = 0` on a neighborhood of `v₀ = φ 1 ∈ S`, then conclude by the identity theorem.
  let v₀ : ℂ := φ 1
  have hv₀S : v₀ ∈ S := hφMem 1 (by simp)
  have hψCont : Continuous (fun v : ℂ => Complex.exp (v - Complex.I * (θ₀ : ℂ)) - (r₁ : ℂ)) := by
    fun_prop
  have hψv₀ : (Complex.exp (v₀ - Complex.I * (θ₀ : ℂ)) - (r₁ : ℂ)).re = 1 := by
    have hv₀sub : v₀ - Complex.I * (θ₀ : ℂ) = Complex.log ((1 : ℂ) + (r₁ : ℂ)) := by
      simp [v₀, φ]
    have hne : (1 : ℂ) + (r₁ : ℂ) ≠ 0 := by
      intro h
      have hre : ((1 : ℂ) + (r₁ : ℂ)).re = 0 := by rw [h]; simp
      simp only [add_re, one_re, ofReal_re] at hre
      linarith
    rw [hv₀sub, Complex.exp_log hne]
    simp
  have hEv1 : ∀ᶠ v in 𝓝 v₀, 0 < (Complex.exp (v - Complex.I * (θ₀ : ℂ)) - (r₁ : ℂ)).re :=
    (Complex.continuous_re.comp hψCont).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by dsimp only [Function.comp_apply, mem_Ioi]; rw [hψv₀]; norm_num))
  have hv₀im : (v₀ - Complex.I * (θ₀ : ℂ)).im = 0 := by
    have hv₀sub : v₀ - Complex.I * (θ₀ : ℂ) = Complex.log ((1 : ℂ) + (r₁ : ℂ)) := by
      simp [v₀, φ]
    rw [hv₀sub, Complex.log_im]
    have hpos : (0 : ℝ) ≤ ((1 : ℂ) + (r₁ : ℂ)).re := by simp; linarith
    have him0 : ((1 : ℂ) + (r₁ : ℂ)).im = 0 := by simp
    exact Complex.arg_eq_zero_iff.mpr ⟨hpos, him0⟩
  have hEv2 : ∀ᶠ v in 𝓝 v₀, -(Real.pi) < (v - Complex.I * (θ₀ : ℂ)).im ∧
      (v - Complex.I * (θ₀ : ℂ)).im ≤ Real.pi := by
    have hc : Continuous (fun v : ℂ => (v - Complex.I * (θ₀ : ℂ)).im) := by fun_prop
    exact (hc.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by
        dsimp only [mem_Ioo]
        rw [hv₀im]
        exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩))).mono
      fun v hv => ⟨hv.1, hv.2.le⟩
  have hEvZero : E =ᶠ[𝓝 v₀] 0 := by
    filter_upwards [hEv1, hEv2] with v hv1 hv2
    let w : ℂ := Complex.exp (v - Complex.I * (θ₀ : ℂ)) - (r₁ : ℂ)
    have hw : φ w = v := by
      simp only [φ, w, sub_add_cancel]
      rw [Complex.log_exp hv2.1 hv2.2, sub_add_cancel]
    calc E v = E (φ w) := by rw [hw]
      _ = F w := rfl
      _ = 0 := hFzero w hv1.le
  have hAna : AnalyticOnNhd ℂ E S := hDiff.analyticOnNhd hSopen
  have hEqZero : EqOn E 0 S :=
    hAna.eqOn_zero_of_preconnected_of_eventuallyEq_zero hSconv.isPreconnected hv₀S hEvZero
  intro v h1 h2 h3
  exact hEqZero ⟨h1, h2, h3⟩

/-- Entire-function specialization of `wideStrip_doubleExp_decay_zero`. -/
theorem entire_wideStrip_doubleExp_decay_zero {E : ℂ → ℂ} {R₀ y₁ y₂ C c : ℝ}
    (hWidth : Real.pi < y₂ - y₁) (hc : 0 < c)
    (hDiff : Differentiable ℂ E)
    (hBound : ∀ v : ℂ, R₀ ≤ v.re → y₁ ≤ v.im → v.im ≤ y₂ →
      ‖E v‖ ≤ C * Real.exp (-c * Real.exp v.re)) :
    ∀ v : ℂ, E v = 0 := by
  have hStrip := wideStrip_doubleExp_decay_zero hWidth hc hDiff.differentiableOn hBound
  let S : Set ℂ := {v : ℂ | R₀ < v.re ∧ y₁ < v.im ∧ v.im < y₂}
  have hSopen : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  let v₀ : ℂ := ((R₀ + 1 : ℝ) : ℂ) + Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ)
  have hv₀ : v₀ ∈ S := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [v₀] <;> linarith [Real.pi_pos]
  have hEvZero : E =ᶠ[𝓝 v₀] 0 :=
    Filter.eventually_of_mem (hSopen.mem_nhds hv₀) fun v hv => hStrip v hv.1 hv.2.1 hv.2.2
  have hAna : AnalyticOnNhd ℂ E Set.univ := hDiff.differentiableOn.analyticOnNhd isOpen_univ
  intro v
  exact hAna.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ v₀)
    hEvZero (mem_univ v)

/-- **Rotated / Translated Half-Plane Exponential-Decay Rigidity:**
Wrapper around `halfPlane_exp_decay_zero` for a half-plane parametrized by `z ↦ z₀ + e^{i θ} z`. -/
theorem rotatedHalfPlane_exp_decay_zero {F : ℂ → ℂ} {z₀ : ℂ} {θ C a : ℝ} (ha : 0 < a)
    (hCont : ContinuousOn F {w : ℂ | 0 ≤ ((w - z₀) * Complex.exp (-Complex.I * (θ : ℂ))).re})
    (hDiff : DifferentiableOn ℂ F {w : ℂ | 0 < ((w - z₀) * Complex.exp (-Complex.I * (θ : ℂ))).re})
    (hBound : ∀ w : ℂ, 0 ≤ ((w - z₀) * Complex.exp (-Complex.I * (θ : ℂ))).re → ‖F w‖ ≤ C)
    (hDecay : ∀ y : ℝ,
      ‖F (z₀ + Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * (y : ℂ)))‖ ≤
        C * Real.exp (-a * |y|)) :
    ∀ w : ℂ, 0 ≤ ((w - z₀) * Complex.exp (-Complex.I * (θ : ℂ))).re → F w = 0 := by
  let rot : ℂ → ℂ := fun z => z₀ + Complex.exp (Complex.I * (θ : ℂ)) * z
  have hrotInv : ∀ z : ℂ, (rot z - z₀) * Complex.exp (-Complex.I * (θ : ℂ)) = z := by
    intro z
    simp only [rot, add_sub_cancel_left]
    rw [mul_comm (Complex.exp (Complex.I * (θ : ℂ))) z, mul_assoc, ← Complex.exp_add]
    simp
  have hrotCont : Continuous rot := by fun_prop
  have hrotDiff : Differentiable ℂ rot := by fun_prop
  let G : ℂ → ℂ := F ∘ rot
  have hGcont : ContinuousOn G {z : ℂ | 0 ≤ z.re} :=
    hCont.comp hrotCont.continuousOn (fun z hz => by
      change 0 ≤ ((rot z - z₀) * Complex.exp (-Complex.I * (θ : ℂ))).re
      rw [hrotInv z]; exact hz)
  have hGdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} :=
    hDiff.comp hrotDiff.differentiableOn (fun z hz => by
      change 0 < ((rot z - z₀) * Complex.exp (-Complex.I * (θ : ℂ))).re
      rw [hrotInv z]; exact hz)
  have hGbound : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ C := by
    intro z hz
    exact hBound (rot z) (by rw [hrotInv z]; exact hz)
  have hGzero := halfPlane_exp_decay_zero ha hGcont hGdiff hGbound hDecay
  intro w hw
  let z : ℂ := (w - z₀) * Complex.exp (-Complex.I * (θ : ℂ))
  have hEq : rot z = w := by
    simp only [rot, z]
    rw [← mul_assoc, mul_comm (Complex.exp (Complex.I * (θ : ℂ))) (w - z₀), mul_assoc,
      ← Complex.exp_add]
    simp
  calc F w = F (rot z) := by rw [hEq]
    _ = G z := rfl
    _ = 0 := hGzero z hw

end

end FiniteJulia
