import FiniteJulia.OpenQuestions.ZoomLimit
import FiniteJulia.OpenQuestions.HalfPlanePoisson
import FiniteJulia.OpenQuestions.ExteriorVanishing
import FiniteJulia.OpenQuestions.AngularEndpoint
import Mathlib.Analysis.Complex.Hadamard

/-!
# Exact Growth Rate for All Radii & Unconditional Resolution of the AngularRate Endpoint (Theorem B2)

We prove that for every `WeldSystem` `s` and every radius `r > 0`:
1. `juliaRoot_tendsto_exteriorRadius`:
   `Tendsto (juliaRoot r) atTop (𝓝 (exteriorRadius s r))`,
   so the full sequence `M_n(r)^(1/n)` converges unconditionally to `exteriorRadius s r`
   (with `1 < exteriorRadius s R` at the critical radius `R`).
2. `juliaRoot_subseq_liminf_eq_limsup`:
   along every strictly increasing subsequence `v`,
   `liminf (juliaRoot r ∘ v) atTop = exteriorRadius s r` and
   `limsup (juliaRoot r ∘ v) atTop = exteriorRadius s r`.
3. `angular_endpoint_empty_of_crit_le` & `exact_growth_rate_and_angular_endpoint`:
   complete unconditional resolution of the `AngularRate` endpoint dichotomy —
   for every `r ≥ R` (and indeed every `r > 0` with `1 < exteriorRadius s r`) and every
   strictly increasing `v`, the endpoint peak-angle sets
   `peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k)` are eventually empty and have
   recurring angular measure `0`, contrasting with strictly positive angular measure on
   all sufficiently small circles `0 < r ≤ r₀ < R` (`angular_endpoint_pos_small_radius`).

## Proof Architecture (Theorem B2)
- If `exteriorRadius s r ≤ 1`: since `1 ≤ juliaRoot r n` and
  `limsup (juliaRoot r) ≤ exteriorRadius s r ≤ 1`, immediately `juliaRoot r → 1 = exteriorRadius s r`.
- If `1 < exteriorRadius s r`: assume for contradiction `liminf (juliaRoot r) < exteriorRadius s r`,
  extract `1 < θ < exteriorRadius s r` and `StrictMono n` with `circleMax (juliaPoly (n j)) r ≤ θ^(n j)`.
  1. Openness of `s.Y` (`(s.charts.regular s.strip).yout`) gives an exterior disk `closedBall w₁ δ₁`
     with `θ < θ₁ < ‖w‖` and `‖s.Y w‖ ≤ r`, hence exponential decay `e^{-c₀ n_j}` of
     `juliaEval (n j) (s.Y w) / w^(n j)`.
  2. Inversion `v = w⁻¹`, Möbius disk automorphism, and Hadamard's three-lines theorem propagate
     exponential decay globally to `{1 ≤ ‖w‖}`:
     `‖edgePoly s.δ w‖ * ‖juliaEval (n j) (s.Y w) / w^(n j)‖^2 ≤ B^2 * ‖w‖^2 * exp (-c₂ * (1 - ‖w‖⁻¹) * n_j)`.
  3. On the lower half-disk `D_- = {z | ‖z‖ < t₀ ∧ z.im < 0}`, apply the ordinary Maximum Modulus
     Principle to the explicit barrier
     `B_j(z) = zoomScale s (n j) * f_{n j}(s.Y (W z)) / (W z ^ (n j) * (1 + I * n_j * z)^M₀) * exp (I * κ₀ * n_j * z)`,
     using `exterior_defect_bound` on `z.im = 0` and Step 2 on `‖z‖ = t₀`, then pass `j → ∞` via
     `zoomDefectSeq_raw_tendsto` and `norm_weldingMobius_exp_pow_tendsto` to get
     `‖zoomLimit s d (log z)‖ ≤ C * (1 + ‖z‖)^M₀ * exp ((2 sin δ - κ₀) * (-z.im))` for `z.im < 0`.
  4. Apply `halfPlane_poly_asymmetric_type_zero` (`HalfPlanePoisson.lean`) to
     `G(z) = zoomResidual s d (log (z + 1))` on `{0 ≤ z.re}` (using `zoomResidual_interior_decay` on `Q₁`
     and Step 3 + `zoomLimit_periodic` + `zoomLimit_poly_upper` on `Q₄`), forcing `zoomResidual s d = 0`
     everywhere by the identity theorem — contradicting `zoomResidual_ne_zero`.
-/

open Complex Filter Finset HadamardThreeLines Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia
noncomputable section

/-! ## Section 1: Disk Hadamard Interpolation & Möbius Automorphism -/

/-- Hadamard three-circles exponential decay on the closed unit disk:
if `H` is holomorphic on `ball 0 1`, continuous on `closedBall 0 1`, bounded by `1` on
`closedBall 0 1`, and bounded by `ε ∈ (0, 1]` on `closedBall 0 ρ₁` (`0 < ρ₁ ≤ 1 / 3`), then
`‖H ζ‖ ≤ ε ^ ((1 - ‖ζ‖) / (-Real.log ρ₁))` for every `ζ ∈ closedBall 0 1`. -/
private theorem hadamard_disk_decay {H : ℂ → ℂ} {ρ₁ ε : ℝ}
    (hρ_pos : 0 < ρ₁) (hρ_le : ρ₁ ≤ Real.exp (-2)) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hH : DiffContOnCl ℂ H (ball 0 1))
    (houter : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖H ζ‖ ≤ 1)
    (hinner : ∀ ζ ∈ closedBall (0 : ℂ) ρ₁, ‖H ζ‖ ≤ ε)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    ‖H ζ‖ ≤ ε ^ ((1 - ‖ζ‖) / (-Real.log ρ₁)) := by
  have hneg_log_gt1 : 1 < -Real.log ρ₁ := by
    have hle : Real.log ρ₁ ≤ -2 := by
      simpa only [Real.log_exp] using Real.log_le_log hρ_pos hρ_le
    linarith only [hle]
  have hneg_log_pos : 0 < -Real.log ρ₁ := zero_lt_one.trans hneg_log_gt1
  have hζ_le1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
  -- Case 1: `‖ζ‖ ≤ ρ₁`
  rcases le_or_gt ‖ζ‖ ρ₁ with hle_ρ | hgt_ρ
  · have hexp_le1 : (1 - ‖ζ‖) / (-Real.log ρ₁) ≤ 1 := by
      rw [div_le_one hneg_log_pos]
      linarith only [norm_nonneg ζ, hneg_log_gt1]
    calc
      ‖H ζ‖ ≤ ε := hinner ζ (mem_closedBall_zero_iff.mpr hle_ρ)
      _ = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ ε ^ ((1 - ‖ζ‖) / (-Real.log ρ₁)) :=
        Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le hexp_le1
  -- Case 2: `‖ζ‖ = 1`
  rcases hζ_le1.eq_or_lt with hnorm1 | hlt1
  · rw [hnorm1, sub_self, zero_div, Real.rpow_zero]
    exact houter ζ hζ
  -- Case 3: `ρ₁ < ‖ζ‖ < 1`, apply Hadamard three-lines to `s ↦ H (exp s)` on `[log ρ₁, 0]`
  let l : ℝ := Real.log ρ₁
  have hl0 : l < 0 := by dsimp [l]; linarith only [hneg_log_pos]
  let g : ℂ → ℂ := fun s => H (Complex.exp s)
  have hmap : ∀ s ∈ verticalClosedStrip l 0, Complex.exp s ∈ closedBall (0 : ℂ) 1 := by
    intro s hs
    rw [mem_closedBall_zero_iff, Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hs.2
  have hmap_open : ∀ s ∈ verticalStrip l 0, Complex.exp s ∈ ball (0 : ℂ) 1 := by
    intro s hs
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr hs.2
  have hsub_cl : closure (verticalStrip l 0) ⊆ verticalClosedStrip l 0 :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage Complex.continuous_re)
  have hgd : DiffContOnCl ℂ g (verticalStrip l 0) := by
    refine ⟨?_, ?_⟩
    · exact hH.differentiableOn.comp Complex.differentiable_exp.differentiableOn hmap_open
    · exact (hH.continuousOn_ball.comp Complex.continuous_exp.continuousOn hmap).mono hsub_cl
  have hgB : BddAbove ((norm ∘ g) '' verticalClosedStrip l 0) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact houter _ (hmap s hs)
  have hga : ∀ s ∈ Complex.re ⁻¹' {l}, ‖g s‖ ≤ ε := by
    intro s hs
    have hsre : s.re = l := hs
    refine hinner (Complex.exp s) ?_
    rw [mem_closedBall_zero_iff, Complex.norm_exp, hsre, Real.exp_log hρ_pos]
  have hgb : ∀ s ∈ Complex.re ⁻¹' {0}, ‖g s‖ ≤ 1 := by
    intro s hs
    have hsre : s.re = 0 := hs
    exact houter (Complex.exp s) (by rw [mem_closedBall_zero_iff, Complex.norm_exp, hsre, Real.exp_zero])
  have hζ_pos : 0 < ‖ζ‖ := hρ_pos.trans hgt_ρ
  have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
  let s₀ : ℂ := Complex.log ζ
  have hs₀_re : s₀.re = Real.log ‖ζ‖ := Complex.log_re ζ
  have hs₀_mem : s₀ ∈ verticalClosedStrip l 0 := by
    change l ≤ s₀.re ∧ s₀.re ≤ 0
    rw [hs₀_re]
    exact ⟨Real.log_le_log hρ_pos hgt_ρ.le, Real.log_nonpos hζ_pos.le hlt1.le⟩
  have hinterp := norm_le_interp_of_mem_verticalClosedStrip' hl0 hs₀_mem hgd hgB hga hgb
  have hgs₀ : g s₀ = H ζ := by simp [g, s₀, Complex.exp_log hζ_ne]
  rw [hgs₀, hs₀_re, Real.one_rpow, mul_one] at hinterp
  have hexp_eq : 1 - (Real.log ‖ζ‖ - l) / (0 - l) = (-Real.log ‖ζ‖) / (-Real.log ρ₁) := by
    have hl_ne : Real.log ρ₁ ≠ 0 := hl0.ne
    dsimp [l]
    field_simp [hl_ne]
    ring
  rw [hexp_eq] at hinterp
  have hlog_ge : 1 - ‖ζ‖ ≤ -Real.log ‖ζ‖ := by
    have h1 := Real.log_le_sub_one_of_pos hζ_pos
    linarith only [h1]
  have hfrac_le : (1 - ‖ζ‖) / (-Real.log ρ₁) ≤ (-Real.log ‖ζ‖) / (-Real.log ρ₁) :=
    div_le_div_of_nonneg_right hlog_ge hneg_log_pos.le
  exact hinterp.trans (Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le hfrac_le)

/-- Möbius automorphism + Hadamard three-circles propagation from any interior disk
`closedBall z₁ r₁ ⊆ ball 0 1` to the entire closed unit disk `closedBall 0 1`. -/
private theorem mobius_disk_decay {z₁ : ℂ} (hz₁ : ‖z₁‖ < 1) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ c_mob : ℝ, 0 < c_mob ∧
      ∀ {G : ℂ → ℂ} {ε : ℝ}, 0 < ε → ε ≤ 1 →
        DiffContOnCl ℂ G (ball 0 1) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖G z‖ ≤ 1) →
        (∀ z ∈ closedBall z₁ r₁, ‖G z‖ ≤ ε) →
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖G z‖ ≤ ε ^ (c_mob * (1 - ‖z‖)) := by
  let φ : ℂ → ℂ := fun z => (z - z₁) / (1 - conj z₁ * z)
  let ψ : ℂ → ℂ := fun ζ => (ζ + z₁) / (1 + conj z₁ * ζ)
  have hden_φ : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - conj z₁ * z ≠ 0 := by
    intro z hz h0
    have h1 : ‖conj z₁ * z‖ < 1 := by
      rw [norm_mul, norm_conj]
      calc
        ‖z₁‖ * ‖z‖ ≤ ‖z₁‖ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (norm_nonneg z₁)
        _ = ‖z₁‖ := mul_one _
        _ < 1 := hz₁
    have heq : conj z₁ * z = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at h1
    exact lt_irrefl 1 h1
  have hden_ψ : ∀ ζ ∈ closedBall (0 : ℂ) 1, 1 + conj z₁ * ζ ≠ 0 := by
    intro ζ hζ h0
    have h1 : ‖conj z₁ * ζ‖ < 1 := by
      rw [norm_mul, norm_conj]
      calc
        ‖z₁‖ * ‖ζ‖ ≤ ‖z₁‖ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hζ) (norm_nonneg z₁)
        _ = ‖z₁‖ := mul_one _
        _ < 1 := hz₁
    have heq : conj z₁ * ζ = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one] at h1
    exact lt_irrefl 1 h1
  -- Fundamental Möbius identity: `‖1 - conj z₁ * z‖^2 - ‖z - z₁‖^2 = (1 - ‖z₁‖^2) * (1 - ‖z‖^2)`
  have hmob_sq_sub : ∀ z : ℂ,
      ‖1 - conj z₁ * z‖ ^ 2 - ‖z - z₁‖ ^ 2 = (1 - ‖z₁‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    intro z
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, one_re, mul_re, conj_re, conj_im, neg_mul, sub_neg_eq_add,
      sub_im, one_im, mul_im, zero_sub]
    ring
  have hmob_sq_add : ∀ ζ : ℂ,
      ‖1 + conj z₁ * ζ‖ ^ 2 - ‖ζ + z₁‖ ^ 2 = (1 - ‖z₁‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
    intro ζ
    have h := hmob_sq_sub (-ζ)
    have h1 : 1 - conj z₁ * (-ζ) = 1 + conj z₁ * ζ := by ring
    have h2 : ‖-ζ - z₁‖ = ‖ζ + z₁‖ := by
      rw [show -ζ - z₁ = -(ζ + z₁) by ring, norm_neg]
    rw [h1, h2, norm_neg] at h
    exact h
  have hψ_ball : ∀ ζ ∈ ball (0 : ℂ) 1, ψ ζ ∈ ball (0 : ℂ) 1 := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hden_pos : 0 < ‖1 + conj z₁ * ζ‖ := norm_pos_iff.mpr (hden_ψ ζ (ball_subset_closedBall hζ))
    rw [mem_ball_zero_iff, show ψ ζ = (ζ + z₁) / (1 + conj z₁ * ζ) from rfl, norm_div,
      div_lt_one hden_pos]
    have hpos : 0 < (1 - ‖z₁‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
      have h1 : 0 < 1 - ‖z₁‖ ^ 2 := by nlinarith only [hz₁, norm_nonneg z₁]
      have h2 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith only [hζ1, norm_nonneg ζ]
      exact mul_pos h1 h2
    have hsq : ‖ζ + z₁‖ ^ 2 < ‖1 + conj z₁ * ζ‖ ^ 2 := by linarith only [hmob_sq_add ζ, hpos]
    nlinarith only [hsq, norm_nonneg (ζ + z₁), hden_pos]
  have hψ_cl : ∀ ζ ∈ closedBall (0 : ℂ) 1, ψ ζ ∈ closedBall (0 : ℂ) 1 := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
    have hden_pos : 0 < ‖1 + conj z₁ * ζ‖ := norm_pos_iff.mpr (hden_ψ ζ hζ)
    rw [mem_closedBall_zero_iff, show ψ ζ = (ζ + z₁) / (1 + conj z₁ * ζ) from rfl, norm_div,
      div_le_one hden_pos]
    have hnn : 0 ≤ (1 - ‖z₁‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
      have h1 : 0 ≤ 1 - ‖z₁‖ ^ 2 := by nlinarith only [hz₁, norm_nonneg z₁]
      have h2 : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith only [hζ1, norm_nonneg ζ]
      exact mul_nonneg h1 h2
    have hsq : ‖ζ + z₁‖ ^ 2 ≤ ‖1 + conj z₁ * ζ‖ ^ 2 := by linarith only [hmob_sq_add ζ, hnn]
    nlinarith only [hsq, norm_nonneg (ζ + z₁), hden_pos]
  have hφ_cl : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ closedBall (0 : ℂ) 1 := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hden_pos : 0 < ‖1 - conj z₁ * z‖ := norm_pos_iff.mpr (hden_φ z hz)
    rw [mem_closedBall_zero_iff, show φ z = (z - z₁) / (1 - conj z₁ * z) from rfl, norm_div,
      div_le_one hden_pos]
    have hnn : 0 ≤ (1 - ‖z₁‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      have h1 : 0 ≤ 1 - ‖z₁‖ ^ 2 := by nlinarith only [hz₁, norm_nonneg z₁]
      have h2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith only [hz1, norm_nonneg z]
      exact mul_nonneg h1 h2
    have hsq : ‖z - z₁‖ ^ 2 ≤ ‖1 - conj z₁ * z‖ ^ 2 := by linarith only [hmob_sq_sub z, hnn]
    nlinarith only [hsq, norm_nonneg (z - z₁), hden_pos]
  have hψφ : ∀ z ∈ closedBall (0 : ℂ) 1, ψ (φ z) = z := by
    intro z hz
    have hd1 : 1 - conj z₁ * z ≠ 0 := hden_φ z hz
    dsimp [ψ, φ]
    have hd2 : 1 + conj z₁ * ((z - z₁) / (1 - conj z₁ * z)) ≠ 0 := hden_ψ (φ z) (hφ_cl z hz)
    rw [div_eq_iff hd2]
    have hnum : (z - z₁) / (1 - conj z₁ * z) + z₁ =
        (z - z₁ + z₁ * (1 - conj z₁ * z)) / (1 - conj z₁ * z) :=
      div_add' (z - z₁) z₁ (1 - conj z₁ * z) hd1
    have hden : 1 + conj z₁ * ((z - z₁) / (1 - conj z₁ * z)) =
        (1 * (1 - conj z₁ * z) + conj z₁ * (z - z₁)) / (1 - conj z₁ * z) := by
      rw [mul_div_assoc', add_div' (conj z₁ * (z - z₁)) 1 (1 - conj z₁ * z) hd1]
    rw [hnum, hden, mul_div_assoc', div_left_inj' hd1]
    ring
  -- Continuity of `ψ` at `0` gives `ρ₁ ∈ (0, exp (-2)]` with `ψ '' closedBall 0 ρ₁ ⊆ closedBall z₁ r₁`
  have hψ_cont : ContinuousOn ψ (closedBall (0 : ℂ) 1) :=
    (continuousOn_id.add continuousOn_const).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) hden_ψ
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    (differentiableOn_id.add (differentiableOn_const _)).div
      ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
      (fun ζ hζ => hden_ψ ζ (ball_subset_closedBall hζ))
  have hψ_at0 : ContinuousAt ψ 0 := hψ_cont.continuousAt (closedBall_mem_nhds (0 : ℂ) zero_lt_one)
  have hψ0 : ψ 0 = z₁ := by simp [ψ]
  have hpre := hψ_at0.eventually (by rw [hψ0]; exact Metric.closedBall_mem_nhds z₁ hr₁)
  obtain ⟨ρ₀, hρ₀, hρ₀_sub⟩ := Metric.eventually_nhds_iff.mp hpre
  let ρ₁ : ℝ := min (ρ₀ / 2) (Real.exp (-2))
  have hρ₁_pos : 0 < ρ₁ := lt_min (half_pos hρ₀) (Real.exp_pos _)
  have hρ₁_le : ρ₁ ≤ Real.exp (-2) := min_le_right _ _
  have hψ_inner : ∀ ζ ∈ closedBall (0 : ℂ) ρ₁, ψ ζ ∈ closedBall z₁ r₁ := by
    intro ζ hζ
    apply hρ₀_sub
    rw [dist_zero_right]
    exact (mem_closedBall_zero_iff.mp hζ).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ₀))
  have hneg_log_pos : 0 < -Real.log ρ₁ := by
    have hle : Real.log ρ₁ ≤ -2 := by
      simpa only [Real.log_exp] using Real.log_le_log hρ₁_pos hρ₁_le
    linarith only [hle]
  -- Lower bound on `1 - ‖φ z‖`
  let c_φ : ℝ := (1 - ‖z₁‖) / (2 * (1 + ‖z₁‖))
  have hc_φ : 0 < c_φ := div_pos (by linarith only [hz₁]) (by linarith only [norm_nonneg z₁])
  have hφ_gap : ∀ z ∈ closedBall (0 : ℂ) 1, c_φ * (1 - ‖z‖) ≤ 1 - ‖φ z‖ := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hφ1 : ‖φ z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hφ_cl z hz)
    have hden_pos : 0 < ‖1 - conj z₁ * z‖ := norm_pos_iff.mpr (hden_φ z hz)
    have hden_le : ‖1 - conj z₁ * z‖ ≤ 1 + ‖z₁‖ := by
      calc
        ‖1 - conj z₁ * z‖ ≤ ‖(1 : ℂ)‖ + ‖conj z₁ * z‖ := norm_sub_le _ _
        _ = 1 + ‖z₁‖ * ‖z‖ := by rw [norm_one, norm_mul, norm_conj]
        _ ≤ 1 + ‖z₁‖ * 1 := add_le_add_left (mul_le_mul_of_nonneg_left hz1 (norm_nonneg z₁)) 1
        _ = 1 + ‖z₁‖ := by rw [mul_one]
    have h1_sub_sq : 1 - ‖φ z‖ ^ 2 = (1 - ‖z₁‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj z₁ * z‖ ^ 2 := by
      dsimp [φ]; rw [norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden_pos.ne'), hmob_sq_sub]
    have h1_le_den : (1 - ‖z₁‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 + ‖z₁‖) ^ 2 ≤ 1 - ‖φ z‖ ^ 2 := by
      rw [h1_sub_sq]
      have hnum_nn : 0 ≤ (1 - ‖z₁‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
        mul_nonneg (by nlinarith only [hz₁, norm_nonneg z₁]) (by nlinarith only [hz1, norm_nonneg z])
      exact div_le_div_of_nonneg_left hnum_nn (pow_pos hden_pos 2)
        (pow_le_pow_left₀ hden_pos.le hden_le 2)
    have hsimp : (1 - ‖z₁‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 + ‖z₁‖) ^ 2 =
        ((1 - ‖z₁‖) / (1 + ‖z₁‖)) * ((1 + ‖z‖) * (1 - ‖z‖)) := by
      have hp : 1 + ‖z₁‖ ≠ 0 := by linarith only [norm_nonneg z₁]
      field_simp [hp]; ring
    rw [hsimp] at h1_le_den
    have h1z : 1 - ‖z‖ ≤ (1 + ‖z‖) * (1 - ‖z‖) := by nlinarith only [hz1, norm_nonneg z]
    have h2φ : 1 - ‖φ z‖ ^ 2 ≤ 2 * (1 - ‖φ z‖) := by nlinarith only [hφ1, norm_nonneg (φ z)]
    have hratio_nn : 0 ≤ (1 - ‖z₁‖) / (1 + ‖z₁‖) := div_nonneg (by linarith only [hz₁]) (by linarith only [norm_nonneg z₁])
    have hcomb : ((1 - ‖z₁‖) / (1 + ‖z₁‖)) * (1 - ‖z‖) ≤ 2 * (1 - ‖φ z‖) :=
      (mul_le_mul_of_nonneg_left h1z hratio_nn).trans (h1_le_den.trans h2φ)
    have hdiv_eq : c_φ * (1 - ‖z‖) = (((1 - ‖z₁‖) / (1 + ‖z₁‖)) * (1 - ‖z‖)) / 2 := by
      have hp : 1 + ‖z₁‖ ≠ 0 := by linarith only [norm_nonneg z₁]
      dsimp [c_φ]; field_simp [hp]
    linarith only [hcomb, hdiv_eq]
  refine ⟨c_φ / (-Real.log ρ₁), div_pos hc_φ hneg_log_pos, ?_⟩
  intro G ε hε_pos hε_le hG houter hinner z hz
  let H : ℂ → ℂ := G ∘ ψ
  have hH : DiffContOnCl ℂ H (ball 0 1) :=
    DiffContOnCl.mk_ball (hG.differentiableOn.comp hψ_diff hψ_ball)
      (hG.continuousOn_ball.comp hψ_cont hψ_cl)
  have hH_outer : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖H ζ‖ ≤ 1 := fun ζ hζ => houter (ψ ζ) (hψ_cl ζ hζ)
  have hH_inner : ∀ ζ ∈ closedBall (0 : ℂ) ρ₁, ‖H ζ‖ ≤ ε := fun ζ hζ => hinner (ψ ζ) (hψ_inner ζ hζ)
  have h1 := hadamard_disk_decay hρ₁_pos hρ₁_le hε_pos hε_le hH hH_outer hH_inner (hφ_cl z hz)
  have hEq : H (φ z) = G z := by dsimp [H]; rw [hψφ z hz]
  rw [hEq] at h1
  have hexp_le : c_φ / (-Real.log ρ₁) * (1 - ‖z‖) ≤ (1 - ‖φ z‖) / (-Real.log ρ₁) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hφ_gap z hz) hneg_log_pos.le
  exact h1.trans (Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le hexp_le)

/-! ## Section 2: Steps 1 & 2 — Exterior Disk Extraction and Global Exterior Decay -/

/-- Steps 1 & 2 of Theorem B2:
If a strictly increasing sequence `n` satisfies `circleMax (juliaPoly (n j)) r ≤ θ ^ (n j)`
with `1 < θ < exteriorRadius s r`, then `edgePoly s.δ w * (juliaEval (n j) (s.Y w) / w^(n j))^2`
decays exponentially across the entire exterior `{1 ≤ ‖w‖}`:
`‖edgePoly s.δ w‖ * ‖juliaEval (n j) (s.Y w) / w ^ (n j)‖ ^ 2 ≤ B ^ 2 * ‖w‖ ^ 2 * exp (-c₂ * (1 - ‖w‖⁻¹) * n j)`. -/
private theorem subseq_exterior_decay (s : WeldSystem) {r θ : ℝ}
    (hr : 0 < r) (hθ1 : 1 < θ) (hθG : θ < exteriorRadius s r)
    {n : ℕ → ℕ} (hn_mono : StrictMono n)
    (hM : ∀ j : ℕ, 1 ≤ n j ∧ circleMax (juliaPoly (n j)) r ≤ θ ^ n j) :
    ∃ (B c₂ : ℝ) (J₀ : ℕ), 0 < B ∧ 0 < c₂ ∧
      ∀ j : ℕ, J₀ ≤ j → ∀ w : ℂ, 1 ≤ ‖w‖ →
        ‖edgePoly s.δ w‖ * ‖juliaEval (n j) (s.Y w) / w ^ (n j)‖ ^ 2 ≤
          B ^ 2 * ‖w‖ ^ 2 * Real.exp (-c₂ * (1 - ‖w‖⁻¹) * (n j : ℝ)) := by
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ1
  -- Step 1: Extract `w₁` with `θ < ‖w₁‖` and `‖s.Y w₁‖ < r` via openness of `s.Y`.
  have hne : (insert (1 : ℝ) {x : ℝ | ∃ w : ℂ, 1 ≤ ‖w‖ ∧ ‖s.Y w‖ ≤ r ∧ x = ‖w‖}).Nonempty :=
    ⟨1, mem_insert 1 _⟩
  obtain ⟨x, hx_mem, hθx⟩ := exists_lt_of_lt_csSup hne hθG
  have hx_ne1 : x ≠ 1 := by linarith only [hθ1, hθx]
  rcases mem_insert_iff.mp hx_mem with rfl | ⟨w₀, _, hw₀Y, rfl⟩
  · exact (hx_ne1 rfl).elim
  have hw₀_gt1 : 1 < ‖w₀‖ := hθ1.trans hθx
  have hR := s.charts.regular s.strip
  have hw₁_ex : ∃ w₁ : ℂ, θ < ‖w₁‖ ∧ ‖s.Y w₁‖ < r := by
    rcases hw₀Y.lt_or_eq with hlt | heq
    · exact ⟨w₀, hθx, hlt⟩
    · have hY0 := hR.yout w₀ hw₀_gt1
      have hopen : IsOpen {u : ℂ | θ < ‖u‖} := isOpen_lt continuous_const continuous_norm
      have himg : s.Y '' {u : ℂ | θ < ‖u‖} ∈ 𝓝 (s.Y w₀) :=
        map_nhds_of_analytic_regular hY0.1 hY0.2 (Filter.image_mem_map (hopen.mem_nhds hθx))
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp himg
      let t : ℝ := min (1 / 2) (ε / (2 * r))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_eps : t ≤ ε / (2 * r) := min_le_right _ _
      let z' : ℂ := ((1 - t : ℝ) : ℂ) * s.Y w₀
      have hz'_in : z' ∈ ball (s.Y w₀) ε := by
        rw [mem_ball, dist_eq_norm, show z' - s.Y w₀ = ((-t : ℝ) : ℂ) * s.Y w₀ by dsimp [z']; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, heq]
        have h1 : t * r ≤ ε / 2 := (mul_le_mul_of_nonneg_right ht_le_eps hr.le).trans_eq (by field_simp [hr.ne'])
        linarith only [h1, hε]
      obtain ⟨w₁, hw₁_gt, hw₁_eq⟩ := hball hz'_in
      refine ⟨w₁, hw₁_gt, ?_⟩
      rw [hw₁_eq]
      dsimp [z']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [ht_le_half]), heq]
      nlinarith only [ht_pos, hr]
  obtain ⟨w₁, hw₁_gtθ, hw₁_Ylt⟩ := hw₁_ex
  let θ₁ : ℝ := (θ + ‖w₁‖) / 2
  have hθ_lt_θ₁ : θ < θ₁ := by dsimp [θ₁]; linarith only [hw₁_gtθ]
  have hθ₁_lt_w₁ : θ₁ < ‖w₁‖ := by dsimp [θ₁]; linarith only [hw₁_gtθ]
  have hθ₁_gt1 : 1 < θ₁ := hθ1.trans hθ_lt_θ₁
  have hw₁_gt1 : 1 < ‖w₁‖ := hθ₁_gt1.trans hθ₁_lt_w₁
  have hY₁_cont : ContinuousAt s.Y w₁ := (hR.yout w₁ hw₁_gt1).1.continuousAt
  have hnear_w₁ : ∀ᶠ w in 𝓝 w₁, θ₁ < ‖w‖ ∧ ‖s.Y w‖ < r :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hθ₁_lt_w₁)).and
      (hY₁_cont.norm.eventually (gt_mem_nhds hw₁_Ylt))
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := Metric.eventually_nhds_iff.mp hnear_w₁
  let δ₁ : ℝ := δ₀ / 2
  have hδ₁ : 0 < δ₁ := half_pos hδ₀
  have hdisk_w₁ : ∀ w ∈ closedBall w₁ δ₁, θ₁ < ‖w‖ ∧ ‖s.Y w‖ ≤ r := by
    intro w hw
    have hlt : dist w w₁ < δ₀ := (mem_closedBall.mp hw).trans_lt (half_lt_self hδ₀)
    exact ⟨(hδ₀_prop hlt).1, (hδ₀_prop hlt).2.le⟩
  let c₀ : ℝ := Real.log (θ₁ / θ)
  have hc₀ : 0 < c₀ := Real.log_pos ((one_lt_div hθ_pos).mpr hθ_lt_θ₁)
  have hdisk_decay : ∀ j : ℕ, ∀ w ∈ closedBall w₁ δ₁,
      ‖juliaEval (n j) (s.Y w) / w ^ (n j)‖ ≤ Real.exp (-c₀ * (n j : ℝ)) := by
    intro j w hw
    obtain ⟨hw_gt, hwY_le⟩ := hdisk_w₁ w hw
    have hw_pos : 0 < ‖w‖ := zero_lt_one.trans (hθ₁_gt1.trans hw_gt)
    have hθ₁_pos : 0 < θ₁ := zero_lt_one.trans hθ₁_gt1
    rw [norm_div, norm_pow]
    have hnum : ‖juliaEval (n j) (s.Y w)‖ ≤ θ ^ (n j) :=
      (norm_eval_le_circleMax (juliaPoly (n j)) hwY_le).trans (hM j).2
    have hden : θ₁ ^ (n j) ≤ ‖w‖ ^ (n j) := pow_le_pow_left₀ hθ₁_pos.le hw_gt.le (n j)
    calc
      ‖juliaEval (n j) (s.Y w)‖ / ‖w‖ ^ (n j)
        ≤ θ ^ (n j) / θ₁ ^ (n j) :=
          div_le_div₀ (pow_nonneg hθ_pos.le _) hnum (pow_pos hθ₁_pos _) hden
      _ = (θ / θ₁) ^ (n j) := (div_pow θ θ₁ (n j)).symm
      _ = Real.exp (-c₀ * (n j : ℝ)) := by
          rw [neg_mul, Real.exp_neg, Real.exp_mul, Real.exp_log (div_pos hθ₁_pos hθ_pos),
            Real.rpow_natCast, ← inv_pow, inv_div]
  -- Step 2: Inversion `v = w⁻¹`, weighted exterior function `G_n(v) = edgePoly s.δ v * F_n(v)^2`
  let z₁ : ℂ := w₁⁻¹
  have hz₁_pos : 0 < ‖z₁‖ := by
    dsimp [z₁]; rw [norm_inv]; exact inv_pos.mpr (zero_lt_one.trans hw₁_gt1)
  have hz₁_lt1 : ‖z₁‖ < 1 := by
    dsimp [z₁]; rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw₁_gt1
  have hz₁_ne : z₁ ≠ 0 := norm_pos_iff.mp hz₁_pos
  have hinv_cont : ContinuousAt (fun v : ℂ => v⁻¹) z₁ := continuousAt_inv₀ hz₁_ne
  have hinv_near : ∀ᶠ v in 𝓝 z₁, v ≠ 0 ∧ ‖v‖ < 1 ∧ v⁻¹ ∈ closedBall w₁ δ₁ := by
    have hmem_cb : closedBall w₁ δ₁ ∈ 𝓝 ((fun v : ℂ => v⁻¹) z₁) := by
      change closedBall w₁ δ₁ ∈ 𝓝 z₁⁻¹
      rw [show z₁⁻¹ = w₁ by dsimp [z₁]; rw [inv_inv]]
      exact Metric.closedBall_mem_nhds w₁ hδ₁
    filter_upwards [isOpen_ne.mem_nhds hz₁_ne,
      continuous_norm.continuousAt.eventually (gt_mem_nhds hz₁_lt1),
      hinv_cont.eventually hmem_cb]
      with v h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r₀, hr₀, hr₀_prop⟩ := Metric.eventually_nhds_iff.mp hinv_near
  let r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hdisk_z₁ : ∀ v ∈ closedBall z₁ r₁, v ≠ 0 ∧ ‖v‖ < 1 ∧ v⁻¹ ∈ closedBall w₁ δ₁ :=
    fun v hv => hr₀_prop ((mem_closedBall.mp hv).trans_lt (half_lt_self hr₀))
  obtain ⟨B, hB, hweight⟩ := s.charts.uniform_edge_bound s.strip
  obtain ⟨g, hg, he⟩ := s.charts.outside
  let F (m : ℕ) (v : ℂ) : ℂ :=
    (∑ k ∈ range (m + 1), (juliaPoly m).coeff k * v ^ (m - k) * g v ^ k) / (B : ℂ)
  let G (m : ℕ) (v : ℂ) : ℂ := edgePoly s.δ v * F m v ^ 2
  have hG_diff (m : ℕ) : DiffContOnCl ℂ (G m) (ball 0 1) := by
    have hF : DiffContOnCl ℂ (F m) (ball 0 1) := by
      apply DiffContOnCl.mk_ball
      · apply DifferentiableOn.div_const
        apply DifferentiableOn.fun_sum
        intro k _
        exact ((differentiableOn_const _).mul (differentiableOn_id.pow _)).mul (hg.differentiableOn.pow _)
      · apply ContinuousOn.div_const
        apply continuousOn_finset_sum
        intro k _
        exact (continuousOn_const.mul (continuous_id.continuousOn.pow _)).mul (hg.continuousOn_ball.pow _)
    have hE : Differentiable ℂ (edgePoly s.δ) := fun z => (analyticAt_edgePoly s.δ z).differentiableAt
    exact DiffContOnCl.mk_ball (hE.differentiableOn.mul (hF.differentiableOn.pow 2))
      (hE.continuous.continuousOn.mul (hF.continuousOn_ball.pow 2))
  have hFeq (m : ℕ) {v : ℂ} (hv : v ≠ 0) (hvinv : 1 ≤ ‖v⁻¹‖) :
      F m v = edgeExterior s.Y m B v⁻¹ := by
    dsimp only [F, edgeExterior, juliaEval]
    rw [he _ hvinv, inv_inv, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system m).1),
      inv_pow, div_mul_eq_div_div, div_inv_eq_mul, div_mul_eq_mul_div, mul_comm _ (v ^ m), mul_sum]
    congr 1
    apply sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hpow : v ^ m * v⁻¹ ^ k = v ^ (m - k) := by
      calc
        _ = (v ^ (m - k) * v ^ k) * v⁻¹ ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
        _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, mul_one]
    rw [mul_pow, ← hpow]; ring
  have hE_recip : ∀ {w : ℂ}, w ≠ 0 → edgePoly s.δ w = w ^ 2 * edgePoly s.δ w⁻¹ := by
    intro w hw
    let u := weldingUnit s.δ
    have hu : u * conj u = 1 := by
      rw [Complex.mul_conj', show ‖u‖ = 1 from weldingUnit_norm s.δ, Complex.ofReal_one, one_pow]
    have heq (v : ℂ) : edgePoly s.δ v = v ^ 2 - (u + conj u) * v + 1 := by
      change (v - u) * (v - conj u) = _; linear_combination hu
    have hw' := mul_inv_cancel₀ hw
    rw [heq, heq]
    calc
      _ = 1 - (u + conj u) * w + w ^ 2 := by ring
      _ = (w * w⁻¹) ^ 2 - (u + conj u) * w * (w * w⁻¹) + w ^ 2 := by rw [hw', one_pow, mul_one]
      _ = _ := by ring
  have hcontact := s.charts.strict_match_circle s.strip
  have hG_outer (m : ℕ) : ∀ v ∈ closedBall (0 : ℂ) 1, ‖G m v‖ ≤ 1 := by
    intro v hv
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hG_diff m)
    · intro z hz
      have hzn := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz)
      have hz0 := norm_ne_zero_iff.mp (hzn.trans_ne one_ne_zero)
      have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hzn, inv_one]
      have hEeq : ‖edgePoly s.δ z‖ = ‖edgePoly s.δ z⁻¹‖ := by
        rw [hE_recip hz0, norm_mul, norm_pow, hzn, one_pow, one_mul]
      rw [show G m z = edgePoly s.δ z * F m z ^ 2 from rfl, norm_mul, norm_pow, hEeq, hFeq m hz0 hzi.ge]
      by_cases hz₁' : z⁻¹ = weldingUnit s.δ
      · simp [hz₁', edgePoly]
      by_cases hz₂' : z⁻¹ = conj (weldingUnit s.δ)
      · simp [hz₂', edgePoly]
      have hnorm_eq : ∀ u : ℂ, ‖juliaEval m u / ((B : ℂ) * (z⁻¹) ^ m)‖ = ‖juliaEval m u / (B : ℂ)‖ := fun u => by
        rw [norm_div, norm_mul, norm_pow, hzi, one_pow, mul_one, norm_div]
      rw [edgeExterior, hnorm_eq]
      rcases (hcontact z⁻¹ hzi hz₁' hz₂').2 with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm.self_of_nhds hzi.ge]; exact (hweight m z⁻¹ hzi.le).1
      · rw [hm.self_of_nhds hzi.ge]; exact (hweight m z⁻¹ hzi.le).2
    · rwa [closure_ball _ one_ne_zero]
  -- On `closedBall z₁ r₁`, `‖G (n j) v‖ ≤ (4 / B^2) * exp (-2 * c₀ * n j) ≤ exp (-c₀ * n j)` for `j ≥ J₀`.
  have hlim_ev : Tendsto (fun j : ℕ => (4 / B ^ 2) * Real.exp (-c₀ * (n j : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => -c₀ * (n j : ℝ)) atTop atBot := by
      have hnat : Tendsto (fun j : ℕ => (n j : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hn_mono.tendsto_atTop
      simpa only [neg_mul] using tendsto_neg_atTop_atBot.comp (hnat.const_mul_atTop hc₀)
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul (4 / B ^ 2)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hlim_ev.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨c_mob, hc_mob, hmob⟩ := mobius_disk_decay hz₁_lt1 hr₁
  refine ⟨B, c₀ * c_mob, J₀, hB, mul_pos hc₀ hc_mob, fun j hj w hw => ?_⟩
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
  have hwi : w⁻¹ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_inv]; exact inv_le_one_of_one_le₀ hw
  let ε : ℝ := Real.exp (-c₀ * (n j : ℝ))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_le : ε ≤ 1 := Real.exp_le_one_iff.mpr (by have := Nat.cast_nonneg (α := ℝ) (n j); nlinarith only [hc₀, this])
  have hG_inner : ∀ v ∈ closedBall z₁ r₁, ‖G (n j) v‖ ≤ ε := by
    intro v hv
    obtain ⟨hv0, hv1, hvinv⟩ := hdisk_z₁ v hv
    have hvinv1 : 1 ≤ ‖v⁻¹‖ := by
      rw [norm_inv]; exact one_le_inv₀ (norm_pos_iff.mpr hv0) |>.mpr hv1.le
    have hE_le4 : ‖edgePoly s.δ v‖ ≤ 4 := by
      rw [edgePoly, norm_mul]
      have h1 : ‖v - weldingUnit s.δ‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [weldingUnit_norm]; linarith only [hv1])
      have h2 : ‖v - conj (weldingUnit s.δ)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_conj, weldingUnit_norm]; linarith only [hv1])
      nlinarith only [h1, h2, norm_nonneg (v - weldingUnit s.δ), norm_nonneg (v - conj (weldingUnit s.δ))]
    have hF_bd : ‖F (n j) v‖ ≤ B⁻¹ * ε := by
      rw [hFeq (n j) hv0 hvinv1, edgeExterior, show juliaEval (n j) (s.Y v⁻¹) / ((B : ℂ) * (v⁻¹) ^ n j) =
          (B : ℂ)⁻¹ * (juliaEval (n j) (s.Y v⁻¹) / (v⁻¹) ^ n j) by field_simp [ofReal_ne_zero.mpr hB.ne'],
        norm_mul, norm_inv, Complex.norm_of_nonneg hB.le]
      exact mul_le_mul_of_nonneg_left (hdisk_decay j v⁻¹ hvinv) (inv_nonneg.mpr hB.le)
    have hG_bd : ‖G (n j) v‖ ≤ (4 / B ^ 2) * ε ^ 2 := by
      rw [show G (n j) v = edgePoly s.δ v * F (n j) v ^ 2 from rfl, norm_mul, norm_pow]
      have hsq : ‖F (n j) v‖ ^ 2 ≤ (B⁻¹ * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF_bd 2
      have h1 := mul_le_mul hE_le4 hsq (sq_nonneg _) (by norm_num)
      calc
        ‖edgePoly s.δ v‖ * ‖F (n j) v‖ ^ 2 ≤ 4 * (B⁻¹ * ε) ^ 2 := h1
        _ = (4 / B ^ 2) * ε ^ 2 := by rw [mul_pow, inv_pow]; ring
    have hJ := hJ₀ j hj
    have h4Bε : (4 / B ^ 2) * ε ≤ 1 := hJ.le
    calc
      ‖G (n j) v‖ ≤ (4 / B ^ 2) * ε ^ 2 := hG_bd
      _ = ((4 / B ^ 2) * ε) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h4Bε hε_pos.le
      _ = ε := one_mul ε
  have hGw := hmob hε_pos hε_le (hG_diff (n j)) (hG_outer (n j)) hG_inner w⁻¹ hwi
  have hF' : F (n j) w⁻¹ = edgeExterior s.Y (n j) B w := by
    have := hFeq (n j) (inv_ne_zero hw0) (by rwa [inv_inv])
    rwa [inv_inv] at this
  have hGw_eq : ‖G (n j) w⁻¹‖ =
      ‖w‖ ^ (-2 : ℤ) * (‖edgePoly s.δ w‖ * ‖juliaEval (n j) (s.Y w) / w ^ n j‖ ^ 2 / B ^ 2) := by
    rw [show G (n j) w⁻¹ = edgePoly s.δ w⁻¹ * F (n j) w⁻¹ ^ 2 from rfl, norm_mul, norm_pow, hF',
      edgeExterior, show juliaEval (n j) (s.Y w) / ((B : ℂ) * w ^ n j) =
        (juliaEval (n j) (s.Y w) / w ^ n j) / (B : ℂ) by field_simp [ofReal_ne_zero.mpr hB.ne'],
      norm_div, Complex.norm_of_nonneg hB.le, div_pow]
    have hEr : ‖edgePoly s.δ w‖ = ‖w‖ ^ 2 * ‖edgePoly s.δ w⁻¹‖ := by
      rw [hE_recip hw0, norm_mul, norm_pow]
    rw [hEr, zpow_neg, zpow_ofNat]
    have hw_pos : 0 < ‖w‖ := zero_lt_one.trans_le hw
    field_simp [hw_pos.ne', hB.ne']
  have hrhs_eq : ε ^ (c_mob * (1 - ‖w⁻¹‖)) = Real.exp (-(c₀ * c_mob) * (1 - ‖w‖⁻¹) * (n j : ℝ)) := by
    dsimp [ε]
    rw [← Real.exp_mul, norm_inv]
    congr 1; ring
  rw [hGw_eq, hrhs_eq] at hGw
  have hw_pos : 0 < ‖w‖ := zero_lt_one.trans_le hw
  have hmul := mul_le_mul_of_nonneg_left hGw (show 0 ≤ B ^ 2 * ‖w‖ ^ 2 by positivity)
  calc
    ‖edgePoly s.δ w‖ * ‖juliaEval (n j) (s.Y w) / w ^ n j‖ ^ 2
      = B ^ 2 * ‖w‖ ^ 2 * (‖w‖ ^ (-2 : ℤ) *
          (‖edgePoly s.δ w‖ * ‖juliaEval (n j) (s.Y w) / w ^ n j‖ ^ 2 / B ^ 2)) := by
        rw [zpow_neg, zpow_ofNat]; field_simp [hw_pos.ne', hB.ne']
    _ ≤ B ^ 2 * ‖w‖ ^ 2 * Real.exp (-(c₀ * c_mob) * (1 - ‖w‖⁻¹) * (n j : ℝ)) := hmul

/-! ## Section 3: Step 3 — Lower Half-Disk Barrier and Improved Bound on `zoomLimit` -/

/-- Helper: `s.Y (weldingUnit s.δ) = upperFixedPoint`. -/
private theorem s_Y_weldingUnit (s : WeldSystem) :
    s.Y (weldingUnit s.δ) = upperFixedPoint := by
  have him : 0 ≤ (weldingUnit s.δ).im := by
    rw [weldingUnit_im]
    exact (Real.sin_pos_of_pos_of_lt_pi s.charts.lift.pos s.charts.lift.lt).le
  have hnorm : 1 ≤ ‖weldingUnit s.δ‖ := by rw [weldingUnit_norm]
  rw [s.charts.yu (weldingUnit s.δ) him hnorm, liftLower, if_pos rfl]

/-- Elementary denominator bound for the barrier `(1 + I * n * z) ^ M₀` on `z.im ≤ 0`. -/
private theorem barrier_denom_bounds {n : ℝ} (hn : 0 ≤ n) {z : ℂ} (hz : z.im ≤ 0) :
    (1 : ℂ) + I * (n : ℂ) * z ≠ 0 ∧
      1 ≤ ‖(1 : ℂ) + I * (n : ℂ) * z‖ ∧
      n * ‖z‖ ≤ ‖(1 : ℂ) + I * (n : ℂ) * z‖ := by
  have hre : ((1 : ℂ) + I * (n : ℂ) * z).re = 1 - n * z.im := by
    simp [mul_assoc]; ring
  have him : ((1 : ℂ) + I * (n : ℂ) * z).im = n * z.re := by
    simp [mul_assoc]
  have hre_ge1 : 1 ≤ ((1 : ℂ) + I * (n : ℂ) * z).re := by rw [hre]; nlinarith only [hn, hz]
  have hne : (1 : ℂ) + I * (n : ℂ) * z ≠ 0 := by
    intro h; rw [h, zero_re] at hre_ge1; linarith
  have hge1 : 1 ≤ ‖(1 : ℂ) + I * (n : ℂ) * z‖ := hre_ge1.trans (Complex.re_le_norm _)
  have hsq : (n * ‖z‖) ^ 2 ≤ ‖(1 : ℂ) + I * (n : ℂ) * z‖ ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hre, him]
    nlinarith only [hn, hz]
  have hge_nz : n * ‖z‖ ≤ ‖(1 : ℂ) + I * (n : ℂ) * z‖ := by
    nlinarith only [hsq, mul_nonneg hn (norm_nonneg z), norm_nonneg ((1 : ℂ) + I * (n : ℂ) * z)]
  exact ⟨hne, hge1, hge_nz⟩

/-- Step 3 of Theorem B2 (Ordinary Maximum Modulus Principle on the Lower Half-Disk):
Given the global exterior exponential decay of Step 2, the entire zoom limit `zoomLimit s d`
satisfies an improved exponential type `< 2 * Real.sin s.δ` in the lower half-plane `{z.im < 0}`:
`‖zoomLimit s d (log z)‖ ≤ C_max * (1 + ‖z‖) ^ M₀ * exp ((2 * sin s.δ - κ₀) * (-z.im))`. -/
private theorem zoomLimit_lower_half_plane_bound (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F))
    {B c₂ : ℝ} {J₀ : ℕ} (hB : 0 < B) (hc₂ : 0 < c₂)
    {n : ℕ → ℕ} (hn_mono : StrictMono n) (hn_pos : ∀ j, 1 ≤ n j)
    (hdec : ∀ j : ℕ, J₀ ≤ j → ∀ w : ℂ, 1 ≤ ‖w‖ →
      ‖edgePoly s.δ w‖ * ‖juliaEval (n j) (s.Y w) / w ^ (n j)‖ ^ 2 ≤
        B ^ 2 * ‖w‖ ^ 2 * Real.exp (-c₂ * (1 - ‖w‖⁻¹) * (n j : ℝ))) :
    ∃ (M₀ : ℕ) (C_max κ₀ : ℝ), defectExponent s ≤ (M₀ : ℝ) ∧ 0 < C_max ∧ 0 < κ₀ ∧
      ∀ z : ℂ, z.im < 0 →
        ‖zoomLimit s d (Complex.log z)‖ ≤
          C_max * (1 + ‖z‖) ^ M₀ * Real.exp ((2 * Real.sin s.δ - κ₀) * (-z.im)) := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hsinδ : 0 < Real.sin s.δ := Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hsep_pos : 0 < tipSep s.δ := tipSep_pos hδ hπ
  have hM_pos : 0 < defectExponent s := by linarith only [defectExponent_gt s]
  -- Koenigs field analyticity & boundedness on `closedBall upperFixedPoint (r_L / 2)`
  obtain ⟨hG_ana, _, _, _⟩ := koenigsField_spec d
  obtain ⟨r_L, hr_L, hr_L_ana⟩ := Metric.mem_nhds_iff.mp hG_ana.eventually_analyticAt
  have hG_diff_ball : DifferentiableOn ℂ (koenigsField (koenigsMap d)) (ball upperFixedPoint r_L) :=
    fun z hz => (hr_L_ana hz).differentiableAt.differentiableWithinAt
  have hG_cont_cb : ContinuousOn (koenigsField (koenigsMap d)) (closedBall upperFixedPoint (r_L / 2)) :=
    hG_diff_ball.continuousOn.mono (closedBall_subset_ball (half_lt_self hr_L))
  obtain ⟨C_G, hC_G⟩ := (isCompact_closedBall upperFixedPoint (r_L / 2)).exists_bound_of_continuousOn hG_cont_cb
  let C_K : ℝ := ‖koenigsCoeff s‖ * max C_G 1
  have hC_K : 0 < C_K := mul_pos (norm_pos_iff.mpr (koenigsCoeff_ne_zero s))
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  -- Exterior defect bound from `DefectBound.lean`
  obtain ⟨t_ext, C_ext, ht_ext, hC_ext, _, hext_bd⟩ := exterior_defect_bound s d
  -- Choose `t₀ > 0` small enough so `TipWindow`, `AnalyticAt W`, `≤ t_ext`, and `s.Y (W z) ∈ ball L (r_L / 2)`.
  obtain ⟨r_tw, hr_tw, hr_tw_sub⟩ := Metric.mem_nhds_iff.mp (tipWindow_nhds hδ hπ)
  obtain ⟨r_W, hr_W, hr_W_ana⟩ := Metric.mem_nhds_iff.mp
    (weldingMobius_analyticAt hδ hπ (w := 0) le_rfl).eventually_analyticAt
  have hW_cont0 : ContinuousAt (weldingMobius s.δ) 0 :=
    (weldingMobius_analyticAt hδ hπ (w := 0) le_rfl).continuousAt
  have hW_at0 : weldingMobius s.δ 0 = weldingUnit s.δ := weldingMobius_at_zero s.δ
  have hY_cont_u : ContinuousWithinAt s.Y {w : ℂ | 1 ≤ ‖w‖} (weldingMobius s.δ 0) := by
    rw [hW_at0]
    exact s.charts.outside.continuousOn (weldingUnit s.δ) (by simp [weldingUnit_norm])
  have hYW_cont0 : ContinuousWithinAt (fun z : ℂ => s.Y (weldingMobius s.δ z))
      {z : ℂ | ‖z‖ < r_tw ∧ z.im ≤ 0} 0 := by
    refine hY_cont_u.comp (f := weldingMobius s.δ) hW_cont0.continuousWithinAt ?_
    intro z hz
    exact (hr_tw_sub (mem_ball_zero_iff.mpr hz.1)).outer hz.2
  have hYW_ball : ∀ᶠ z in 𝓝[{z : ℂ | ‖z‖ < r_tw ∧ z.im ≤ 0}] (0 : ℂ),
      s.Y (weldingMobius s.δ z) ∈ ball upperFixedPoint (r_L / 2) := by
    have hmem : ball upperFixedPoint (r_L / 2) ∈ 𝓝 (s.Y (weldingMobius s.δ 0)) := by
      rw [hW_at0, s_Y_weldingUnit s]
      exact Metric.ball_mem_nhds upperFixedPoint (half_pos hr_L)
    exact hYW_cont0.tendsto.eventually hmem
  rw [eventually_nhdsWithin_iff] at hYW_ball
  obtain ⟨r_Y, hr_Y, hr_Y_sub⟩ := Metric.eventually_nhds_iff.mp hYW_ball
  let t₀ : ℝ := min (min (min t_ext (r_tw / 2)) (r_Y / 2)) (r_W / 2)
  have ht₀ : 0 < t₀ := lt_min (lt_min (lt_min ht_ext (half_pos hr_tw)) (half_pos hr_Y)) (half_pos hr_W)
  have ht₀_ext : t₀ ≤ t_ext := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have ht₀_tw : t₀ < r_tw :=
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans_lt (half_lt_self hr_tw)
  have ht₀_Y : t₀ < r_Y := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_Y)
  have ht₀_W : t₀ < r_W := (min_le_right _ _).trans_lt (half_lt_self hr_W)
  have htw_cl : ∀ z : ℂ, ‖z‖ ≤ t₀ → TipWindow s.δ z := fun z hz =>
    hr_tw_sub (mem_ball_zero_iff.mpr (hz.trans_lt ht₀_tw))
  have hW_ana_cl : ∀ z : ℂ, ‖z‖ ≤ t₀ → AnalyticAt ℂ (weldingMobius s.δ) z := fun z hz =>
    hr_W_ana (mem_ball_zero_iff.mpr (hz.trans_lt ht₀_W))
  have hY_in_ball : ∀ z : ℂ, ‖z‖ ≤ t₀ → z.im ≤ 0 →
      s.Y (weldingMobius s.δ z) ∈ ball upperFixedPoint (r_L / 2) := fun z hz hzim =>
    hr_Y_sub (by rw [dist_zero_right]; exact hz.trans_lt ht₀_Y) ⟨hz.trans_lt ht₀_tw, hzim⟩
  -- Lower half-disk `D_-`
  let D : Set ℂ := {z : ℂ | ‖z‖ < t₀ ∧ z.im < 0}
  have hD_open : IsOpen D :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt Complex.continuous_im continuous_const)
  have hD_bdd : Bornology.IsBounded D :=
    isBounded_ball.subset fun z hz => mem_ball_zero_iff.mpr hz.1
  have hD_cl_sub : closure D ⊆ {z : ℂ | ‖z‖ ≤ t₀ ∧ z.im ≤ 0} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le Complex.continuous_im continuous_const))
  -- Radial lower bound on `1 - ‖W z‖⁻¹` for `TipWindow s.δ z` and `z.im ≤ 0`
  let c_rad : ℝ := tipSep s.δ ^ 2 / (6 * Real.sin s.δ)
  have hc_rad : 0 < c_rad := by dsimp [c_rad]; positivity
  have hrad_gap : ∀ z : ℂ, ‖z‖ ≤ t₀ → z.im ≤ 0 →
      c_rad * (-z.im) ≤ 1 - ‖weldingMobius s.δ z‖⁻¹ := by
    intro z hz hzim
    have htw := htw_cl z hz
    have hw_ge1 : 1 ≤ ‖weldingMobius s.δ z‖ := htw.outer hzim
    have hw_pos : 0 < ‖weldingMobius s.δ z‖ := zero_lt_one.trans_le hw_ge1
    have hw_le2 : ‖weldingMobius s.δ z‖ ≤ 2 := htw.bound
    have hsq : (-z.im) * tipSep s.δ ^ 2 / Real.sin s.δ ≤ ‖weldingMobius s.δ z‖ ^ 2 - 1 := by
      rw [htw.radial]
      have hsep2 : tipSep s.δ ^ 2 ≤ ‖weldingMobius s.δ z - conj (weldingUnit s.δ)‖ ^ 2 :=
        pow_le_pow_left₀ hsep_pos.le htw.sep.le 2
      have h1 : (-z.im) * tipSep s.δ ^ 2 ≤ (-z.im) * ‖weldingMobius s.δ z - conj (weldingUnit s.δ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsep2 (by linarith only [hzim])
      have h2 := div_le_div_of_nonneg_right h1 hsinδ.le
      have hneg_eq : 1 - z.im * ‖weldingMobius s.δ z - conj (weldingUnit s.δ)‖ ^ 2 / Real.sin s.δ - 1 =
          (-z.im) * ‖weldingMobius s.δ z - conj (weldingUnit s.δ)‖ ^ 2 / Real.sin s.δ := by ring
      linarith only [h2, hneg_eq]
    have hden_le6 : ‖weldingMobius s.δ z‖ * (‖weldingMobius s.δ z‖ + 1) ≤ 6 := by
      nlinarith only [hw_ge1, hw_le2]
    have hden_pos : 0 < ‖weldingMobius s.δ z‖ * (‖weldingMobius s.δ z‖ + 1) := by positivity
    have hident : 1 - ‖weldingMobius s.δ z‖⁻¹ =
        (‖weldingMobius s.δ z‖ ^ 2 - 1) / (‖weldingMobius s.δ z‖ * (‖weldingMobius s.δ z‖ + 1)) := by
      field_simp [hw_pos.ne', (show ‖weldingMobius s.δ z‖ + 1 ≠ 0 by linarith only [hw_pos])]
      ring
    rw [hident]
    calc
      c_rad * (-z.im)
        = ((-z.im) * tipSep s.δ ^ 2 / Real.sin s.δ) / 6 := by dsimp [c_rad]; ring
      _ ≤ (‖weldingMobius s.δ z‖ ^ 2 - 1) / 6 := div_le_div_of_nonneg_right hsq (by norm_num)
      _ ≤ (‖weldingMobius s.δ z‖ ^ 2 - 1) / (‖weldingMobius s.δ z‖ * (‖weldingMobius s.δ z‖ + 1)) :=
        div_le_div_of_nonneg_left (by nlinarith only [hw_ge1]) hden_pos hden_le6
  -- Barrier exponent and parameters
  let M₀ : ℕ := Nat.ceil (defectExponent s)
  have hM_le_M₀ : defectExponent s ≤ (M₀ : ℝ) := Nat.le_ceil (defectExponent s)
  let κ₀ : ℝ := min (c₂ / 2) 1 * c_rad
  have hκ₀ : 0 < κ₀ := mul_pos (lt_min (half_pos hc₂) zero_lt_one) hc_rad
  -- Constants on the flat diameter and semicircular arc
  let C_arc : ℝ := (2 * B / Real.sqrt (t₀ * tipSep s.δ ^ 2) + C_K) / t₀ ^ M₀
  have hC_arc : 0 < C_arc := by dsimp [C_arc]; positivity
  let C_max : ℝ := max (2 * C_ext) C_arc
  have hC_max : 0 < C_max := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- Barrier function `Bj j z`
  let Bj (j : ℕ) (z : ℂ) : ℂ :=
    zoomScale s (n j) *
      (juliaEval (n j) (s.Y (weldingMobius s.δ z)) -
        koenigsCoeff s * koenigsField (koenigsMap d) (s.Y (weldingMobius s.δ z))) /
      (weldingMobius s.δ z ^ (n j) * ((1 : ℂ) + I * (n j : ℂ) * z) ^ M₀) *
      Complex.exp (I * (κ₀ : ℂ) * (n j : ℂ) * z)
  -- Check `Bj j` is `DiffContOnCl ℂ _ D` and bounded by `C_max` on `D` for all `j ≥ J₀`
  have hBj_bound : ∀ j : ℕ, J₀ ≤ j → ∀ z ∈ D, ‖Bj j z‖ ≤ C_max := by
    intro j hj
    have hnj1 : 1 ≤ n j := hn_pos j
    have hnj_pos : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hnj1
    have hnj_ge1 : (1 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hnj1
    have hW_diff_cl : DifferentiableOn ℂ (weldingMobius s.δ) (closedBall 0 t₀) := fun z hz =>
      (hW_ana_cl z (mem_closedBall_zero_iff.mp hz)).differentiableAt.differentiableWithinAt
    have hW_cont_cl : ContinuousOn (weldingMobius s.δ) (closedBall 0 t₀) := hW_diff_cl.continuousOn
    have hYW_cont_cl : ContinuousOn (fun z => s.Y (weldingMobius s.δ z)) (closure D) := by
      refine s.charts.outside.continuousOn.comp (hW_cont_cl.mono (fun z hz => mem_closedBall_zero_iff.mpr (hD_cl_sub hz).1)) ?_
      intro z hz
      exact (htw_cl z (hD_cl_sub hz).1).outer (hD_cl_sub hz).2
    have hYW_diff_D : DifferentiableOn ℂ (fun z => s.Y (weldingMobius s.δ z)) D := by
      intro z hz
      have htw := htw_cl z hz.1.le
      have hw_gt1 : 1 < ‖weldingMobius s.δ z‖ := by
        have hgap := hrad_gap z hz.1.le hz.2.le
        have hpos : 0 < c_rad * (-z.im) := mul_pos hc_rad (by linarith only [hz.2])
        have h1 : ‖weldingMobius s.δ z‖⁻¹ < 1 := by linarith only [hgap, hpos]
        exact (inv_lt_one₀ (norm_pos_iff.mpr htw.ne)).mp h1
      have hY_d := ((s.charts.regular s.strip).yout (weldingMobius s.δ z) hw_gt1).1.differentiableAt
      have hW_d := (hW_ana_cl z hz.1.le).differentiableAt
      exact (hY_d.comp z hW_d).differentiableWithinAt
    have hBj_diff : DifferentiableOn ℂ (Bj j) D := by
      have hnum : DifferentiableOn ℂ (fun z => zoomScale s (n j) *
          (juliaEval (n j) (s.Y (weldingMobius s.δ z)) -
            koenigsCoeff s * koenigsField (koenigsMap d) (s.Y (weldingMobius s.δ z)))) D := by
        refine (differentiableOn_const _).mul ?_
        refine ((juliaPoly (n j)).differentiable.differentiableOn.comp hYW_diff_D (mapsTo_univ _ _)).sub ?_
        refine (differentiableOn_const _).mul (hG_diff_ball.comp hYW_diff_D fun z hz => ?_)
        exact ball_subset_ball (half_le_self hr_L.le) (hY_in_ball z hz.1.le hz.2.le)
      have hden : DifferentiableOn ℂ (fun z =>
          weldingMobius s.δ z ^ (n j) * ((1 : ℂ) + I * (n j : ℂ) * z) ^ M₀) D :=
        ((hW_diff_cl.mono (fun z hz => mem_closedBall_zero_iff.mpr hz.1.le)).pow (n j)).mul
          (((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)).pow M₀)
      have hden_ne : ∀ z ∈ D, weldingMobius s.δ z ^ (n j) * ((1 : ℂ) + I * (n j : ℂ) * z) ^ M₀ ≠ 0 := by
        intro z hz
        exact mul_ne_zero (pow_ne_zero _ (htw_cl z hz.1.le).ne)
          (pow_ne_zero _ (barrier_denom_bounds hnj_pos.le hz.2.le).1)
      have hexp_d : DifferentiableOn ℂ (fun z => Complex.exp (I * (κ₀ : ℂ) * (n j : ℂ) * z)) D :=
        Complex.differentiable_exp.differentiableOn.comp
          ((differentiableOn_const _).mul differentiableOn_id) (mapsTo_univ _ _)
      exact (hnum.div hden hden_ne).mul hexp_d
    have hBj_cont : ContinuousOn (Bj j) (closure D) := by
      have hnum : ContinuousOn (fun z => zoomScale s (n j) *
          (juliaEval (n j) (s.Y (weldingMobius s.δ z)) -
            koenigsCoeff s * koenigsField (koenigsMap d) (s.Y (weldingMobius s.δ z)))) (closure D) := by
        refine continuousOn_const.mul ?_
        refine ((juliaPoly (n j)).continuous.continuousOn.comp hYW_cont_cl (mapsTo_univ _ _)).sub ?_
        refine continuousOn_const.mul (hG_cont_cb.comp hYW_cont_cl fun z hz => ?_)
        exact ball_subset_closedBall (hY_in_ball z (hD_cl_sub hz).1 (hD_cl_sub hz).2)
      have hden : ContinuousOn (fun z =>
          weldingMobius s.δ z ^ (n j) * ((1 : ℂ) + I * (n j : ℂ) * z) ^ M₀) (closure D) :=
        ((hW_cont_cl.mono (fun z hz => mem_closedBall_zero_iff.mpr (hD_cl_sub hz).1)).pow (n j)).mul
          ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow M₀)
      have hden_ne : ∀ z ∈ closure D, weldingMobius s.δ z ^ (n j) * ((1 : ℂ) + I * (n j : ℂ) * z) ^ M₀ ≠ 0 := by
        intro z hz
        exact mul_ne_zero (pow_ne_zero _ (htw_cl z (hD_cl_sub hz).1).ne)
          (pow_ne_zero _ (barrier_denom_bounds hnj_pos.le (hD_cl_sub hz).2).1)
      have hexp_c : ContinuousOn (fun z => Complex.exp (I * (κ₀ : ℂ) * (n j : ℂ) * z)) (closure D) :=
        Complex.continuous_exp.continuousOn.comp
          (continuousOn_const.mul continuousOn_id) (mapsTo_univ _ _)
      exact (hnum.div hden hden_ne).mul hexp_c
    -- Frontier bound on `frontier D`
    have hfront : ∀ z ∈ frontier D, ‖Bj j z‖ ≤ C_max := by
      intro z hz
      have hz_cl : ‖z‖ ≤ t₀ ∧ z.im ≤ 0 := hD_cl_sub hz.1
      have hz_notD : ¬ (‖z‖ < t₀ ∧ z.im < 0) := by
        have h2 : z ∉ interior D := hz.2
        rwa [hD_open.interior_eq] at h2
      rcases hz_cl.2.eq_or_lt with hzim0 | hzim_neg
      · -- Case A: Flat diameter `z.im = 0, ‖z‖ ≤ t₀` — approximate from `D` and use `exterior_defect_bound`!
        let seq : ℕ → ℂ := fun k =>
          ((1 - ((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) * z - I * ((t₀ / (2 * ((k : ℝ) + 2)) : ℝ) : ℂ)
        have hseq_D : ∀ k : ℕ, seq k ∈ D := by
          intro k
          have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          let εk : ℝ := ((k : ℝ) + 2)⁻¹
          have hεk_pos : 0 < εk := inv_pos.mpr (by linarith only [hk_ge2])
          have hεk_le : εk ≤ 1 / 2 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) hk_ge2
          have hre_k : (seq k).re = (1 - εk) * z.re := by
            simp only [seq, εk, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul,
              sub_zero, mul_zero, sub_self]
          have him_k : (seq k).im = -(t₀ * εk / 2) := by
            simp only [seq, εk, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, hzim0,
              mul_zero, zero_mul, add_zero, one_mul, zero_sub]
            have hk_ne : (k : ℝ) + 2 ≠ 0 := by linarith only [hk_ge2]
            field_simp [hk_ne]; ring
          have hnorm_lt : ‖seq k‖ < t₀ := by
            have hzre_sq : z.re ^ 2 ≤ t₀ ^ 2 := by
              have h1 : ‖z‖ ^ 2 ≤ t₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_cl.1 2
              rw [Complex.sq_norm, Complex.normSq_apply, hzim0, mul_zero, add_zero, ← sq] at h1
              exact h1
            have hcoeff_lt : (1 - εk) ^ 2 + (εk / 2) ^ 2 < 1 := by nlinarith only [hεk_pos, hεk_le]
            have hsq : ‖seq k‖ ^ 2 < t₀ ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, hre_k, him_k]
              calc
                (1 - εk) * z.re * ((1 - εk) * z.re) + -(t₀ * εk / 2) * -(t₀ * εk / 2)
                  = (1 - εk) ^ 2 * z.re ^ 2 + (εk / 2) ^ 2 * t₀ ^ 2 := by ring
                _ ≤ (1 - εk) ^ 2 * t₀ ^ 2 + (εk / 2) ^ 2 * t₀ ^ 2 := by
                    gcongr
                _ = ((1 - εk) ^ 2 + (εk / 2) ^ 2) * t₀ ^ 2 := by ring
                _ < 1 * t₀ ^ 2 := mul_lt_mul_of_pos_right hcoeff_lt (pow_pos ht₀ 2)
                _ = t₀ ^ 2 := one_mul _
            nlinarith only [hsq, norm_nonneg (seq k), ht₀]
          exact ⟨hnorm_lt, by rw [him_k]; nlinarith only [ht₀, hεk_pos]⟩
        have hseq_tend : Tendsto seq atTop (𝓝[closure D] z) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun k => subset_closure (hseq_D k))
          have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h1 : Tendsto (fun k : ℕ => ((1 - ((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) * z) atTop (𝓝 z) := by
            have hc := ((Complex.continuous_ofReal.tendsto 1).comp
              (by simpa only [sub_zero] using tendsto_const_nhds.sub hinv)).mul_const z
            simpa only [Complex.ofReal_one, one_mul, Function.comp_apply] using hc
          have h2 : Tendsto (fun k : ℕ => I * ((t₀ / (2 * ((k : ℝ) + 2)) : ℝ) : ℂ)) atTop (𝓝 0) := by
            have hr' : Tendsto (fun k : ℕ => t₀ / 2 * ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
              simpa only [mul_zero] using hinv.const_mul (t₀ / 2)
            have hc := ((Complex.continuous_ofReal.tendsto 0).comp hr').const_mul I
            simp only [Complex.ofReal_zero, mul_zero, Function.comp_apply] at hc
            refine hc.congr fun k => ?_
            congr 1; congr 1
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
          simpa only [sub_zero] using h1.sub h2
        have hBj_lim : Tendsto (fun k : ℕ => ‖Bj j (seq k)‖) atTop (𝓝 ‖Bj j z‖) :=
          ((hBj_cont z hz.1).tendsto.comp hseq_tend).norm
        have hbound_k : ∀ k : ℕ, ‖Bj j (seq k)‖ ≤
            2 * C_ext * Real.exp (κ₀ * (n j : ℝ) * (-(seq k).im)) := by
          intro k
          have hkD := hseq_D k
          have hk_pos : 0 < ‖seq k‖ := norm_pos_iff.mpr fun h0 => by
            have := hkD.2; rw [h0, zero_im] at this; exact lt_irrefl 0 this
          have hk_le_ext : ‖seq k‖ ≤ t_ext := hkD.1.le.trans ht₀_ext
          have hext := (hext_bd (n j) hnj1 (seq k) hk_pos hk_le_ext hkD.2).2
          have htw := htw_cl (seq k) hkD.1.le
          have hw_ge1 : 1 ≤ ‖weldingMobius s.δ (seq k)‖ := htw.outer hkD.2.le
          have hw_pow_ge1 : 1 ≤ ‖weldingMobius s.δ (seq k)‖ ^ (n j) := one_le_pow₀ hw_ge1
          have hden := barrier_denom_bounds hnj_pos.le hkD.2.le
          -- Show `1 + (n j * ‖seq k‖)^M ≤ 2 * ‖1 + I * n j * seq k‖ ^ M₀`
          have hpoly_le : 1 + ((n j : ℝ) * ‖seq k‖) ^ defectExponent s ≤
              2 * ‖(1 : ℂ) + I * (n j : ℂ) * seq k‖ ^ M₀ := by
            have hv1 : 1 ≤ ‖(1 : ℂ) + I * (n j : ℂ) * seq k‖ ^ M₀ := one_le_pow₀ hden.2.1
            have hterm : ((n j : ℝ) * ‖seq k‖) ^ defectExponent s ≤
                ‖(1 : ℂ) + I * (n j : ℂ) * seq k‖ ^ M₀ := by
              rcases le_or_gt ((n j : ℝ) * ‖seq k‖) 1 with hle1 | hgt1
              · exact (Real.rpow_le_one (by positivity) hle1 hM_pos.le).trans hv1
              · calc
                  ((n j : ℝ) * ‖seq k‖) ^ defectExponent s
                    ≤ ((n j : ℝ) * ‖seq k‖) ^ (M₀ : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hgt1.le hM_le_M₀
                  _ = ((n j : ℝ) * ‖seq k‖) ^ M₀ := Real.rpow_natCast _ M₀
                  _ ≤ ‖(1 : ℂ) + I * (n j : ℂ) * seq k‖ ^ M₀ :=
                      pow_le_pow_left₀ (by positivity) hden.2.2 M₀
            linarith only [hv1, hterm]
          have hexp_norm : ‖Complex.exp (I * (κ₀ : ℂ) * (n j : ℂ) * seq k)‖ =
              Real.exp (κ₀ * (n j : ℝ) * (-(seq k).im)) := by
            rw [Complex.norm_exp]
            congr 1
            simp [mul_assoc]
          have hBj_eq : ‖Bj j (seq k)‖ =
              (n j : ℝ) ^ defectExponent s *
                ‖(juliaEval (n j) (s.Y (weldingMobius s.δ (seq k))) -
                    koenigsCoeff s * koenigsField (koenigsMap d) (s.Y (weldingMobius s.δ (seq k)))) /
                  weldingMobius s.δ (seq k) ^ (n j)‖ /
                ‖(1 : ℂ) + I * (n j : ℂ) * seq k‖ ^ M₀ *
                Real.exp (κ₀ * (n j : ℝ) * (-(seq k).im)) := by
            dsimp only [Bj]
            rw [norm_mul, hexp_norm, norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
              norm_zoomScale s hnj1, norm_div, norm_pow]
            ring
          rw [hBj_eq]
          have hpow_c : (n j : ℝ) ^ defectExponent s * (n j : ℝ) ^ (-defectExponent s) = 1 := by
            rw [← Real.rpow_add hnj_pos, add_neg_cancel, Real.rpow_zero]
          have hnum_le : (n j : ℝ) ^ defectExponent s *
              ‖(juliaEval (n j) (s.Y (weldingMobius s.δ (seq k))) -
                  koenigsCoeff s * koenigsField (koenigsMap d) (s.Y (weldingMobius s.δ (seq k)))) /
                weldingMobius s.δ (seq k) ^ (n j)‖ ≤
              C_ext * (1 + ((n j : ℝ) * ‖seq k‖) ^ defectExponent s) := by
            calc
              _ ≤ (n j : ℝ) ^ defectExponent s *
                  (C_ext * ((n j : ℝ) ^ (-defectExponent s) +
                    ‖seq k‖ ^ defectExponent s / ‖weldingMobius s.δ (seq k)‖ ^ (n j))) :=
                mul_le_mul_of_nonneg_left hext (Real.rpow_nonneg hnj_pos.le _)
              _ = C_ext * ((n j : ℝ) ^ defectExponent s * (n j : ℝ) ^ (-defectExponent s) +
                    ((n j : ℝ) ^ defectExponent s * ‖seq k‖ ^ defectExponent s) /
                      ‖weldingMobius s.δ (seq k)‖ ^ (n j)) := by ring
              _ = C_ext * (1 + ((n j : ℝ) * ‖seq k‖) ^ defectExponent s /
                    ‖weldingMobius s.δ (seq k)‖ ^ (n j)) := by
                  rw [hpow_c, Real.mul_rpow hnj_pos.le (norm_nonneg _)]
              _ ≤ C_ext * (1 + ((n j : ℝ) * ‖seq k‖) ^ defectExponent s) := by
                  gcongr
                  exact div_le_self (Real.rpow_nonneg (by positivity) _) hw_pow_ge1
          have hden_pos : 0 < ‖(1 : ℂ) + I * (n j : ℂ) * seq k‖ ^ M₀ :=
            pow_pos (zero_lt_one.trans_le hden.2.1) M₀
          have hdiv_le : (n j : ℝ) ^ defectExponent s *
              ‖(juliaEval (n j) (s.Y (weldingMobius s.δ (seq k))) -
                  koenigsCoeff s * koenigsField (koenigsMap d) (s.Y (weldingMobius s.δ (seq k)))) /
                weldingMobius s.δ (seq k) ^ (n j)‖ /
              ‖(1 : ℂ) + I * (n j : ℂ) * seq k‖ ^ M₀ ≤ 2 * C_ext := by
            rw [div_le_iff₀ hden_pos]
            calc
              _ ≤ C_ext * (1 + ((n j : ℝ) * ‖seq k‖) ^ defectExponent s) := hnum_le
              _ ≤ C_ext * (2 * ‖(1 : ℂ) + I * (n j : ℂ) * seq k‖ ^ M₀) :=
                  mul_le_mul_of_nonneg_left hpoly_le hC_ext.le
              _ = 2 * C_ext * ‖(1 : ℂ) + I * (n j : ℂ) * seq k‖ ^ M₀ := by ring
          exact mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le
        have hrhs_lim : Tendsto (fun k : ℕ => 2 * C_ext * Real.exp (κ₀ * (n j : ℝ) * (-(seq k).im)))
            atTop (𝓝 (2 * C_ext)) := by
          have him_lim : Tendsto (fun k : ℕ => -(seq k).im) atTop (𝓝 0) := by
            have h1 := ((Complex.continuous_im.tendsto z).comp (hseq_tend.mono_right nhdsWithin_le_nhds)).neg
            simpa only [hzim0, neg_zero] using h1
          have h2 := (Real.continuous_exp.tendsto 0).comp (him_lim.const_mul (κ₀ * (n j : ℝ)) |>.trans_eq (by rw [mul_zero]))
          simpa only [Real.exp_zero, mul_one] using h2.const_mul (2 * C_ext)
        exact (le_of_tendsto_of_tendsto hBj_lim hrhs_lim (Eventually.of_forall hbound_k)).trans
          (le_max_left _ _)
      · -- Case B: Semicircular arc `‖z‖ = t₀, z.im < 0`
        have hznorm : ‖z‖ = t₀ := le_antisymm hz_cl.1 (not_lt.mp fun hlt => hz_notD ⟨hlt, hzim_neg⟩)
        have htw := htw_cl z hz_cl.1
        have hw_ge1 : 1 ≤ ‖weldingMobius s.δ z‖ := htw.outer hz_cl.2
        have hw_pos : 0 < ‖weldingMobius s.δ z‖ := zero_lt_one.trans_le hw_ge1
        have hw_le2 : ‖weldingMobius s.δ z‖ ≤ 2 := htw.bound
        have hgap : c_rad * (-z.im) ≤ 1 - ‖weldingMobius s.δ z‖⁻¹ := hrad_gap z hz_cl.1 hz_cl.2
        -- Bound 1: `‖juliaEval (n j) (s.Y (W z)) / (W z)^(n j)‖` from Step 2
        have hstep2 := hdec j hj (weldingMobius s.δ z) hw_ge1
        have hedge_lo : t₀ * tipSep s.δ ^ 2 ≤ ‖edgePoly s.δ (weldingMobius s.δ z)‖ := by
          have := htw.sep_weight; rwa [hznorm] at this
        have hsq_p : ‖juliaEval (n j) (s.Y (weldingMobius s.δ z)) / weldingMobius s.δ z ^ (n j)‖ ^ 2 ≤
            (2 * B / Real.sqrt (t₀ * tipSep s.δ ^ 2) *
              Real.exp (-(c₂ / 2) * (1 - ‖weldingMobius s.δ z‖⁻¹) * (n j : ℝ))) ^ 2 := by
          have htsep_pos : 0 < t₀ * tipSep s.δ ^ 2 := mul_pos ht₀ (pow_pos hsep_pos 2)
          have h1 : t₀ * tipSep s.δ ^ 2 *
              ‖juliaEval (n j) (s.Y (weldingMobius s.δ z)) / weldingMobius s.δ z ^ (n j)‖ ^ 2 ≤
              B ^ 2 * 4 * Real.exp (-c₂ * (1 - ‖weldingMobius s.δ z‖⁻¹) * (n j : ℝ)) := by
            calc
              _ ≤ ‖edgePoly s.δ (weldingMobius s.δ z)‖ *
                  ‖juliaEval (n j) (s.Y (weldingMobius s.δ z)) / weldingMobius s.δ z ^ (n j)‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hedge_lo (sq_nonneg _)
              _ ≤ B ^ 2 * ‖weldingMobius s.δ z‖ ^ 2 *
                  Real.exp (-c₂ * (1 - ‖weldingMobius s.δ z‖⁻¹) * (n j : ℝ)) := hstep2
              _ ≤ B ^ 2 * 4 * Real.exp (-c₂ * (1 - ‖weldingMobius s.δ z‖⁻¹) * (n j : ℝ)) := by
                  gcongr; nlinarith only [hw_le2, hw_pos]
          rw [mul_pow, div_pow, Real.sq_sqrt htsep_pos.le, ← Real.exp_nat_mul]
          rw [show (2 : ℕ) * (-(c₂ / 2) * (1 - ‖weldingMobius s.δ z‖⁻¹) * (n j : ℝ)) =
              -c₂ * (1 - ‖weldingMobius s.δ z‖⁻¹) * (n j : ℝ) by push_cast; ring]
          rw [mul_comm (t₀ * tipSep s.δ ^ 2)] at h1
          exact ((le_div_iff₀ htsep_pos).mpr h1).trans_eq (by ring)
        have hp_bd : ‖juliaEval (n j) (s.Y (weldingMobius s.δ z)) / weldingMobius s.δ z ^ (n j)‖ ≤
            (2 * B / Real.sqrt (t₀ * tipSep s.δ ^ 2)) *
              Real.exp (-κ₀ * (n j : ℝ) * (-z.im)) := by
          have hroot : ‖juliaEval (n j) (s.Y (weldingMobius s.δ z)) / weldingMobius s.δ z ^ (n j)‖ ≤
              (2 * B / Real.sqrt (t₀ * tipSep s.δ ^ 2)) *
                Real.exp (-(c₂ / 2) * (1 - ‖weldingMobius s.δ z‖⁻¹) * (n j : ℝ)) :=
            le_of_sq_le_sq hsq_p (by positivity)
          refine hroot.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
          have hmin_le : min (c₂ / 2) 1 ≤ c₂ / 2 := min_le_left _ _
          have h1 : κ₀ * (-z.im) ≤ (c₂ / 2) * (1 - ‖weldingMobius s.δ z‖⁻¹) := by
            dsimp [κ₀]
            calc
              min (c₂ / 2) 1 * c_rad * (-z.im) = min (c₂ / 2) 1 * (c_rad * (-z.im)) := by ring
              _ ≤ (c₂ / 2) * (1 - ‖weldingMobius s.δ z‖⁻¹) :=
                mul_le_mul hmin_le hgap (mul_nonneg hc_rad.le (by linarith only [hzim_neg])) (by positivity)
          nlinarith only [h1, hnj_pos]
        -- Bound 2: Koenigs term `‖koenigsCoeff s * koenigsField ... / (W z)^(n j)‖`
        have hG_bd : ‖koenigsCoeff s * koenigsField (koenigsMap d) (s.Y (weldingMobius s.δ z))‖ ≤ C_K := by
          rw [norm_mul]
          have hmem := ball_subset_closedBall (hY_in_ball z hz_cl.1 hz_cl.2)
          exact mul_le_mul_of_nonneg_left ((hC_G _ hmem).trans (le_max_left _ _)) (norm_nonneg _)
        have hW_pow_inv : 1 / ‖weldingMobius s.δ z‖ ^ (n j) ≤ Real.exp (-κ₀ * (n j : ℝ) * (-z.im)) := by
          have hlog : 1 - ‖weldingMobius s.δ z‖⁻¹ ≤ Real.log ‖weldingMobius s.δ z‖ :=
            Real.one_sub_inv_le_log_of_pos hw_pos
          have hlog_ge : κ₀ * (-z.im) ≤ Real.log ‖weldingMobius s.δ z‖ := by
            have hmin1 : min (c₂ / 2) 1 ≤ 1 := min_le_right _ _
            have hpos_rad : 0 ≤ c_rad * (-z.im) := mul_nonneg hc_rad.le (by linarith only [hzim_neg])
            have h1 : κ₀ * (-z.im) ≤ c_rad * (-z.im) := by
              dsimp [κ₀]
              calc
                min (c₂ / 2) 1 * c_rad * (-z.im) = min (c₂ / 2) 1 * (c_rad * (-z.im)) := by ring
                _ ≤ 1 * (c_rad * (-z.im)) := mul_le_mul_of_nonneg_right hmin1 hpos_rad
                _ = c_rad * (-z.im) := one_mul _
            exact h1.trans (hgap.trans hlog)
          have hpow_ge : Real.exp (κ₀ * (n j : ℝ) * (-z.im)) ≤ ‖weldingMobius s.δ z‖ ^ (n j) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hw_pos]
            exact Real.exp_le_exp.mpr (by nlinarith only [hlog_ge, hnj_pos])
          rw [show -κ₀ * (n j : ℝ) * (-z.im) = -(κ₀ * (n j : ℝ) * (-z.im)) by ring,
            Real.exp_neg, one_div, inv_le_inv₀ (pow_pos hw_pos (n j)) (Real.exp_pos _)]
          exact hpow_ge
        have hK_bd : ‖koenigsCoeff s * koenigsField (koenigsMap d) (s.Y (weldingMobius s.δ z)) /
            weldingMobius s.δ z ^ (n j)‖ ≤ C_K * Real.exp (-κ₀ * (n j : ℝ) * (-z.im)) := by
          rw [norm_div, norm_pow, div_eq_mul_one_div]
          exact mul_le_mul hG_bd hW_pow_inv (by positivity) hC_K.le
        -- Combine both terms and divide by `‖1 + I * n j * z‖^M₀ ≥ (n j * t₀)^M₀`
        have hcomb : ‖(juliaEval (n j) (s.Y (weldingMobius s.δ z)) -
              koenigsCoeff s * koenigsField (koenigsMap d) (s.Y (weldingMobius s.δ z))) /
            weldingMobius s.δ z ^ (n j)‖ ≤
            (2 * B / Real.sqrt (t₀ * tipSep s.δ ^ 2) + C_K) * Real.exp (-κ₀ * (n j : ℝ) * (-z.im)) := by
          rw [sub_div]
          exact (norm_sub_le _ _).trans ((add_le_add hp_bd hK_bd).trans_eq (by ring))
        have hden := barrier_denom_bounds hnj_pos.le hz_cl.2
        have hden_ge : ((n j : ℝ) * t₀) ^ M₀ ≤ ‖(1 : ℂ) + I * (n j : ℂ) * z‖ ^ M₀ := by
          have := hden.2.2; rw [hznorm] at this
          exact pow_le_pow_left₀ (by positivity) this M₀
        have hnM_le : (n j : ℝ) ^ defectExponent s ≤ (n j : ℝ) ^ M₀ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hnj_ge1 hM_le_M₀
        have hexp_norm : ‖Complex.exp (I * (κ₀ : ℂ) * (n j : ℂ) * z)‖ =
            Real.exp (κ₀ * (n j : ℝ) * (-z.im)) := by
          rw [Complex.norm_exp]; congr 1; simp [mul_assoc]
        have hBj_eq : ‖Bj j z‖ =
            (n j : ℝ) ^ defectExponent s *
              ‖(juliaEval (n j) (s.Y (weldingMobius s.δ z)) -
                  koenigsCoeff s * koenigsField (koenigsMap d) (s.Y (weldingMobius s.δ z))) /
                weldingMobius s.δ z ^ (n j)‖ /
              ‖(1 : ℂ) + I * (n j : ℂ) * z‖ ^ M₀ *
              Real.exp (κ₀ * (n j : ℝ) * (-z.im)) := by
          dsimp only [Bj]
          rw [norm_mul, hexp_norm, norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
            norm_zoomScale s hnj1, norm_div, norm_pow]
          ring
        rw [hBj_eq]
        have hcancel : Real.exp (-κ₀ * (n j : ℝ) * (-z.im)) * Real.exp (κ₀ * (n j : ℝ) * (-z.im)) = 1 := by
          rw [← Real.exp_add]; simp
        calc
          _ ≤ (n j : ℝ) ^ M₀ *
                ((2 * B / Real.sqrt (t₀ * tipSep s.δ ^ 2) + C_K) * Real.exp (-κ₀ * (n j : ℝ) * (-z.im))) /
                ((n j : ℝ) * t₀) ^ M₀ * Real.exp (κ₀ * (n j : ℝ) * (-z.im)) := by
              gcongr
          _ = ((2 * B / Real.sqrt (t₀ * tipSep s.δ ^ 2) + C_K) / t₀ ^ M₀) *
                (Real.exp (-κ₀ * (n j : ℝ) * (-z.im)) * Real.exp (κ₀ * (n j : ℝ) * (-z.im))) := by
              rw [mul_pow]; field_simp [pow_ne_zero M₀ hnj_pos.ne', pow_ne_zero M₀ ht₀.ne']
          _ = C_arc := by rw [hcancel, mul_one]
          _ ≤ C_max := le_max_right _ _
    intro z hz
    exact Complex.norm_le_of_forall_mem_frontier_norm_le hD_bdd ⟨hBj_diff, hBj_cont⟩ hfront
      (subset_closure hz)
  -- Now pass `j → ∞` at `z_j = s₀ / n j` for any `s₀` with `s₀.im < 0`!
  refine ⟨M₀, C_max, κ₀, hM_le_M₀, hC_max, hκ₀, fun s₀ hs₀_im => ?_⟩
  have hs₀_ne : s₀ ≠ 0 := fun h0 => by rw [h0, zero_im] at hs₀_im; exact lt_irrefl 0 hs₀_im
  let v : ℂ := Complex.log s₀
  have hv_exp : Complex.exp v = s₀ := Complex.exp_log hs₀_ne
  have hv_im_range : v.im ∈ Ioo (-Real.pi) 0 := by
    rw [show v.im = s₀.arg from Complex.log_im s₀]
    exact ⟨Complex.neg_pi_lt_arg s₀, Complex.arg_neg_iff.mpr hs₀_im⟩
  let q_j (j : ℕ) : ℂ := -(Real.log (n j : ℝ) : ℂ) + v
  let s_j (j : ℕ) : ℂ := Complex.exp (q_j j)
  have hs_j_eq : ∀ j : ℕ, s_j j = s₀ / (n j : ℂ) := fun j => by
    have hnj_pos : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hn_pos j
    dsimp [s_j, q_j]
    rw [Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hnj_pos,
      hv_exp, div_eq_inv_mul, Complex.ofReal_natCast]
  have hs_j_zero : Tendsto s_j atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h1 : Tendsto (fun j : ℕ => ‖s₀‖ / (n j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_mono.tendsto_atTop)
    refine h1.congr fun j => ?_
    rw [hs_j_eq j, norm_div, Complex.norm_natCast]
  have hq_j_left : Tendsto (fun j : ℕ => (q_j j).re) atTop atBot := by
    have hlog_top : Tendsto (fun j : ℕ => Real.log (n j : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn_mono.tendsto_atTop)
    have h1 := (tendsto_neg_atTop_atBot.comp hlog_top).atBot_add (tendsto_const_nhds (x := v.re))
    refine h1.congr fun j => ?_
    simp only [q_j, add_re, neg_re, ofReal_re, Function.comp_apply]
  -- LHS limit: `‖zoomScale s (n j) * f_{n j}(d.raw (q_j j))‖ → ‖zoomLimit s d v‖`
  have hLHS_lim : Tendsto (fun j : ℕ =>
      ‖zoomScale s (n j) *
        (juliaEval (n j) (d.raw (q_j j)) - koenigsCoeff s * koenigsField (koenigsMap d) (d.raw (q_j j)))‖)
      atTop (𝓝 ‖zoomLimit s d v‖) :=
    ((zoomDefectSeq_raw_tendsto s d v).comp hn_mono.tendsto_atTop).norm
  -- RHS limit: `C_max * ‖W (s_j j)‖^(n j) * ‖1 + I * s₀‖^M₀ * exp (-κ₀ * (-s₀.im))`
  have hW_lim : Tendsto (fun j : ℕ => ‖weldingMobius s.δ (s_j j)‖ ^ (n j)) atTop
      (𝓝 (Real.exp (2 * Real.sin s.δ * (-s₀.im)))) := by
    have h1 := (norm_weldingMobius_exp_pow_tendsto hδ hπ v).comp hn_mono.tendsto_atTop
    have heq : -2 * Real.sin s.δ * Real.exp v.re * Real.sin v.im = 2 * Real.sin s.δ * (-s₀.im) := by
      have him_exp : Real.exp v.re * Real.sin v.im = s₀.im := by
        rw [← Complex.exp_im v, hv_exp]
      linear_combination (-2 * Real.sin s.δ) * him_exp
    rwa [heq] at h1
  have hRHS_lim : Tendsto (fun j : ℕ =>
      C_max * ‖weldingMobius s.δ (s_j j)‖ ^ (n j) * (1 + ‖s₀‖) ^ M₀ * Real.exp (-κ₀ * (-s₀.im)))
      atTop (𝓝 (C_max * (1 + ‖s₀‖) ^ M₀ * Real.exp ((2 * Real.sin s.δ - κ₀) * (-s₀.im)))) := by
    have h1 := ((hW_lim.const_mul C_max).mul_const ((1 + ‖s₀‖) ^ M₀)).mul_const (Real.exp (-κ₀ * (-s₀.im)))
    have hlim_eq : C_max * Real.exp (2 * Real.sin s.δ * (-s₀.im)) * (1 + ‖s₀‖) ^ M₀ *
        Real.exp (-κ₀ * (-s₀.im)) =
        C_max * (1 + ‖s₀‖) ^ M₀ * Real.exp ((2 * Real.sin s.δ - κ₀) * (-s₀.im)) := by
      rw [show C_max * Real.exp (2 * Real.sin s.δ * (-s₀.im)) * (1 + ‖s₀‖) ^ M₀ * Real.exp (-κ₀ * (-s₀.im)) =
          C_max * (1 + ‖s₀‖) ^ M₀ * (Real.exp (2 * Real.sin s.δ * (-s₀.im)) * Real.exp (-κ₀ * (-s₀.im))) by ring,
        ← Real.exp_add]
      congr 2; ring
    rwa [hlim_eq] at h1
  refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim ?_
  filter_upwards [eventually_ge_atTop J₀,
    hs_j_zero.eventually (Metric.ball_mem_nhds (0 : ℂ) ht₀),
    hq_j_left.eventually (eventually_lt_atBot d.A),
    hq_j_left.eventually (eventually_le_atBot 0)] with j hj hs_lt hA hle0
  have hnj_pos : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hn_pos j
  have hnj_ne : (n j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn_pos j; omega)
  have hs_im : (s_j j).im < 0 := by
    rw [hs_j_eq j, ← Complex.ofReal_natCast, Complex.div_ofReal_im]
    exact div_neg_of_neg_of_pos hs₀_im hnj_pos
  have hs_D : s_j j ∈ D := ⟨mem_ball_zero_iff.mp hs_lt, hs_im⟩
  have htw := htw_cl (s_j j) hs_D.1.le
  have hq_im : (q_j j).im = v.im := by
    simp only [q_j, add_im, neg_im, ofReal_im, neg_zero, zero_add]
  have hY_eq : s.Y (weldingMobius s.δ (s_j j)) = d.raw (q_j j) :=
    (htw.y_chart s.charts ⟨hq_im.symm ▸ hv_im_range.1.le, hq_im.symm ▸ hv_im_range.2.le⟩).trans
      (d.chart (q_j j) ⟨hle0, ⟨hq_im.symm ▸ hv_im_range.1.le, by rw [hq_im]; linarith only [hv_im_range.2, Real.pi_pos]⟩⟩ hA)
  have hBj_le := hBj_bound j hj (s_j j) hs_D
  have hmul_s : (n j : ℂ) * s_j j = s₀ := by rw [hs_j_eq j]; field_simp [hnj_ne]
  have hexp_norm : ‖Complex.exp (I * (κ₀ : ℂ) * (n j : ℂ) * s_j j)‖ = Real.exp (κ₀ * (-s₀.im)) := by
    rw [mul_assoc (I * (κ₀ : ℂ)), hmul_s, Complex.norm_exp]; congr 1; simp [mul_assoc]
  have hden_eq : (1 : ℂ) + I * (n j : ℂ) * s_j j = 1 + I * s₀ := by
    rw [mul_assoc I, hmul_s]
  have hden_le : ‖(1 : ℂ) + I * s₀‖ ≤ 1 + ‖s₀‖ :=
    (norm_add_le _ _).trans (by rw [norm_one, norm_mul, norm_I, one_mul])
  have hden_pos : 0 < ‖weldingMobius s.δ (s_j j)‖ ^ (n j) * ‖(1 : ℂ) + I * s₀‖ ^ M₀ := by
    have h1 := barrier_denom_bounds hnj_pos.le hs_im.le
    rw [Complex.ofReal_natCast, hden_eq] at h1
    exact mul_pos (pow_pos (norm_pos_iff.mpr htw.ne) _) (pow_pos (zero_lt_one.trans_le h1.2.1) _)
  dsimp only [Bj] at hBj_le
  rw [hY_eq, hden_eq, norm_mul, hexp_norm, norm_div,
    norm_mul (weldingMobius s.δ (s_j j) ^ (n j)), norm_pow, norm_pow] at hBj_le
  have h1 : ‖zoomScale s (n j) *
      (juliaEval (n j) (d.raw (q_j j)) - koenigsCoeff s * koenigsField (koenigsMap d) (d.raw (q_j j)))‖ *
      Real.exp (κ₀ * (-s₀.im)) ≤
      C_max * (‖weldingMobius s.δ (s_j j)‖ ^ (n j) * ‖(1 : ℂ) + I * s₀‖ ^ M₀) := by
    rw [div_mul_eq_mul_div] at hBj_le
    exact (div_le_iff₀ hden_pos).mp hBj_le
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-κ₀ * (-s₀.im))).le
  rw [mul_assoc, ← Real.exp_add, show κ₀ * (-s₀.im) + -κ₀ * (-s₀.im) = 0 by ring,
    Real.exp_zero, mul_one] at h2
  calc
    ‖zoomScale s (n j) *
        (juliaEval (n j) (d.raw (q_j j)) - koenigsCoeff s * koenigsField (koenigsMap d) (d.raw (q_j j)))‖
      ≤ C_max * (‖weldingMobius s.δ (s_j j)‖ ^ (n j) * ‖(1 : ℂ) + I * s₀‖ ^ M₀) *
          Real.exp (-κ₀ * (-s₀.im)) := h2
    _ ≤ C_max * (‖weldingMobius s.δ (s_j j)‖ ^ (n j) * (1 + ‖s₀‖) ^ M₀) *
          Real.exp (-κ₀ * (-s₀.im)) := by gcongr
    _ = C_max * ‖weldingMobius s.δ (s_j j)‖ ^ (n j) * (1 + ‖s₀‖) ^ M₀ *
          Real.exp (-κ₀ * (-s₀.im)) := by ring

/-! ## Section 4: Step 4 — Contradiction via `halfPlane_poly_asymmetric_type_zero` & Growth Rate Limit -/

/-- Step 4 of Theorem B2:
An improved lower-half-plane exponential type `2 * Real.sin s.δ - κ₀ < 2 * Real.sin s.δ` for
`zoomLimit s d (log z)` contradicts `zoomResidual_ne_zero s d` via `halfPlane_poly_asymmetric_type_zero`. -/
private theorem zoomLimit_lower_half_plane_absurd (s : WeldSystem)
    (d : TipForm (stripLift upperFixedPoint s.F))
    {M₀ : ℕ} {C_max κ₀ : ℝ}
    (hM_le : defectExponent s ≤ (M₀ : ℝ)) (hC_max : 0 < C_max) (hκ₀ : 0 < κ₀)
    (hlow : ∀ z : ℂ, z.im < 0 →
      ‖zoomLimit s d (Complex.log z)‖ ≤
        C_max * (1 + ‖z‖) ^ M₀ * Real.exp ((2 * Real.sin s.δ - κ₀) * (-z.im))) :
    False := by
  have hδ := s.charts.lift.pos
  have hπ := s.charts.lift.lt
  have hsinδ : 0 < Real.sin s.δ := Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hM_pos : 0 < defectExponent s := by linarith only [defectExponent_gt s]
  obtain ⟨C_res, hC_res, hres_dec⟩ := zoomResidual_interior_decay s d
  obtain ⟨C_poly, hC_poly, hpoly_up⟩ := zoomLimit_poly_upper s d
  -- Cap `κ₁ := min κ₀ (Real.sin s.δ) > 0` so `0 < a₂ = 2 sin δ - κ₁ < 2 sin δ = a₁`.
  let κ₁ : ℝ := min κ₀ (Real.sin s.δ)
  have hκ₁_pos : 0 < κ₁ := lt_min hκ₀ hsinδ
  let a₁ : ℝ := 2 * Real.sin s.δ
  let a₂ : ℝ := 2 * Real.sin s.δ - κ₁
  have ha_lt : a₂ < a₁ := by dsimp [a₁, a₂]; linarith only [hκ₁_pos]
  have ha₂_pos : 0 < a₂ := by dsimp [a₂, κ₁]; linarith only [min_le_right κ₀ (Real.sin s.δ), hsinδ]
  -- Define `G(z) := zoomResidual s d (Complex.log (z + 1))` on `{0 ≤ z.re}`
  let G : ℂ → ℂ := fun z => zoomResidual s d (Complex.log (z + 1))
  have hSlit : ∀ z : ℂ, 0 ≤ z.re → z + 1 ∈ Complex.slitPlane := fun z hz => by
    rw [Complex.mem_slitPlane_iff]; left; simp only [add_re, one_re]; linarith only [hz]
  have hG_diff_half : DifferentiableOn ℂ G {z : ℂ | 0 ≤ z.re} := by
    intro z hz
    have hlog_d : DifferentiableAt ℂ (fun w : ℂ => Complex.log (w + 1)) z :=
      (Complex.differentiableAt_log (hSlit z hz)).comp z (differentiableAt_id.add_const 1)
    exact ((zoomResidual_differentiable s d (Complex.log (z + 1))).comp z hlog_d).differentiableWithinAt
  have hG_cont : ContinuousOn G {z : ℂ | 0 ≤ z.re} := hG_diff_half.continuousOn
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} :=
    hG_diff_half.mono fun z (hz : 0 < z.re) => hz.le
  -- Combined constant `C_all`
  let K_D : ℝ := 1 + Real.exp tipDifferencePeriod.re
  have hK_D_ge1 : 1 ≤ K_D := by dsimp [K_D]; linarith [Real.exp_pos tipDifferencePeriod.re]
  let C_low : ℝ := max C_max C_poly * 2 ^ M₀ + ‖upperFixedPoint⁻¹‖ * C_poly * K_D ^ M₀
  let C_all : ℝ := max C_res C_low
  -- Upper quadrant `Q₁`: `0 ≤ z.re, 0 ≤ z.im`
  have hUpper : ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im →
      ‖G z‖ ≤ C_all * (1 + ‖z‖) ^ M₀ * Real.exp (-a₁ * z.im) := by
    intro z hz hzim
    have hz1_re : 0 < (z + 1).re := by simp only [add_re, one_re]; linarith only [hz]
    have hz1_im : 0 ≤ (z + 1).im := by simp only [add_im, one_im, add_zero]; exact hzim
    have hz1_ne : z + 1 ≠ 0 := fun h => by rw [h, zero_re] at hz1_re; exact lt_irrefl 0 hz1_re
    let v : ℂ := Complex.log (z + 1)
    have hv_im1 : 0 ≤ v.im := by
      rw [show v.im = (z + 1).arg from Complex.log_im (z + 1)]
      exact Complex.arg_nonneg_iff.mpr hz1_im
    have hv_im2 : v.im ≤ Real.pi := by
      rw [show v.im = (z + 1).arg from Complex.log_im (z + 1)]
      exact Complex.arg_le_pi (z + 1)
    have hexp_im : Real.exp v.re * Real.sin v.im = z.im := by
      rw [← Complex.exp_im v, Complex.exp_log hz1_ne]; simp
    have h1 := hres_dec v hv_im1 hv_im2
    rw [show -2 * Real.sin s.δ * Real.exp v.re * Real.sin v.im =
        -a₁ * (Real.exp v.re * Real.sin v.im) by dsimp [a₁]; ring, hexp_im] at h1
    have hpow_ge1 : 1 ≤ (1 + ‖z‖) ^ M₀ := one_le_pow₀ (by linarith [norm_nonneg z])
    calc
      ‖G z‖ ≤ C_res * Real.exp (-a₁ * z.im) := h1
      _ ≤ C_all * Real.exp (-a₁ * z.im) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ C_all * (1 + ‖z‖) ^ M₀ * Real.exp (-a₁ * z.im) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (Real.exp_pos _).le hpow_ge1) (le_trans hC_res.le (le_max_left _ _))
  -- Lower quadrant `Q₄`: `0 ≤ z.re, z.im ≤ 0`
  have hLower : ∀ z : ℂ, 0 ≤ z.re → z.im ≤ 0 →
      ‖G z‖ ≤ C_all * (1 + ‖z‖) ^ M₀ * Real.exp (a₂ * (-z.im)) := by
    intro z hz hzim
    have hz1_re : 0 < (z + 1).re := by simp only [add_re, one_re]; linarith only [hz]
    have hz1_im : (z + 1).im = z.im := by simp
    have hz1_ne : z + 1 ≠ 0 := fun h => by rw [h, zero_re] at hz1_re; exact lt_irrefl 0 hz1_re
    let v : ℂ := Complex.log (z + 1)
    have hnorm_z1 : ‖z + 1‖ ≤ 1 + ‖z‖ := (norm_add_le z 1).trans (by rw [norm_one]; linarith)
    have h1_add_z1 : 1 + ‖z + 1‖ ≤ 2 * (1 + ‖z‖) := by linarith only [hnorm_z1, norm_nonneg z]
    have hexp_vre : Real.exp v.re = ‖z + 1‖ := by
      rw [show v.re = Real.log ‖z + 1‖ from Complex.log_re (z + 1), Real.exp_log (norm_pos_iff.mpr hz1_ne)]
    -- First term: `‖zoomLimit s d v‖`
    have hterm1 : ‖zoomLimit s d v‖ ≤ max C_max C_poly * 2 ^ M₀ * (1 + ‖z‖) ^ M₀ * Real.exp (a₂ * (-z.im)) := by
      rcases hzim.lt_or_eq with hneg | hzero
      · have h1 := hlow (z + 1) (hz1_im.symm ▸ hneg)
        rw [hz1_im] at h1
        have hpow : (1 + ‖z + 1‖) ^ M₀ ≤ 2 ^ M₀ * (1 + ‖z‖) ^ M₀ := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1_add_z1 M₀
        have hexp_le : Real.exp ((2 * Real.sin s.δ - κ₀) * (-z.im)) ≤ Real.exp (a₂ * (-z.im)) := by
          apply Real.exp_le_exp.mpr
          have hκ_le : κ₁ ≤ κ₀ := min_le_left _ _
          dsimp [a₂]; nlinarith only [hκ_le, hneg]
        calc
          ‖zoomLimit s d v‖
            ≤ C_max * (1 + ‖z + 1‖) ^ M₀ * Real.exp ((2 * Real.sin s.δ - κ₀) * (-z.im)) := h1
          _ ≤ max C_max C_poly * (2 ^ M₀ * (1 + ‖z‖) ^ M₀) * Real.exp (a₂ * (-z.im)) := by
              gcongr; exact le_max_left _ _
          _ = max C_max C_poly * 2 ^ M₀ * (1 + ‖z‖) ^ M₀ * Real.exp (a₂ * (-z.im)) := by ring
      · have hv_im0 : v.im = 0 := by
          rw [show v.im = (z + 1).arg from Complex.log_im (z + 1)]
          exact Complex.arg_eq_zero_iff.mpr ⟨hz1_re.le, hz1_im.trans hzero⟩
        have h1 := hpoly_up v ⟨hv_im0.ge, hv_im0.le.trans Real.pi_pos.le⟩
        rw [hexp_vre] at h1
        have hrp_le : (1 + ‖z + 1‖) ^ defectExponent s ≤ 2 ^ M₀ * (1 + ‖z‖) ^ M₀ := by
          calc
            (1 + ‖z + 1‖) ^ defectExponent s
              ≤ (1 + ‖z + 1‖) ^ (M₀ : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (z + 1)]) hM_le
            _ = (1 + ‖z + 1‖) ^ M₀ := Real.rpow_natCast _ M₀
            _ ≤ (2 * (1 + ‖z‖)) ^ M₀ := pow_le_pow_left₀ (by positivity) h1_add_z1 M₀
            _ = 2 ^ M₀ * (1 + ‖z‖) ^ M₀ := mul_pow _ _ _
        rw [hzero, neg_zero, mul_zero, Real.exp_zero, mul_one]
        calc
          ‖zoomLimit s d v‖ ≤ C_poly * (1 + ‖z + 1‖) ^ defectExponent s := h1
          _ ≤ max C_max C_poly * (2 ^ M₀ * (1 + ‖z‖) ^ M₀) :=
              mul_le_mul (le_max_right _ _) hrp_le (by positivity) (le_trans hC_max.le (le_max_left _ _))
          _ = max C_max C_poly * 2 ^ M₀ * (1 + ‖z‖) ^ M₀ := by ring
    -- Second term: `‖upperFixedPoint⁻¹ * zoomLimit s d (v - fullTurn)‖`
    have hper : zoomLimit s d (v - fullTurn) = zoomLimit s d (v + tipDifferencePeriod) := by
      rw [← zoomLimit_periodic s d (v - fullTurn)]
      congr 1; dsimp [tipDifferencePeriod]; ring
    have hvD_im : (v + tipDifferencePeriod).im ∈ Icc (0 : ℝ) Real.pi := by
      have harg : |(z + 1).arg| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz1_re)
      have harg_le0 : (z + 1).arg ≤ 0 := by
        rcases hzim.lt_or_eq with hneg | hzero
        · exact (Complex.arg_neg_iff.mpr (hz1_im.symm ▸ hneg)).le
        · exact (Complex.arg_eq_zero_iff.mpr ⟨hz1_re.le, hz1_im.trans hzero⟩).le
      have hv_im_eq : v.im = (z + 1).arg := Complex.log_im (z + 1)
      have hDim := tipDifferencePeriod_im_tight
      refine ⟨?_, ?_⟩
      · simp only [add_im, hv_im_eq]
        linarith only [(abs_lt.mp harg).1, hDim.1, Real.pi_lt_d2]
      · simp only [add_im, hv_im_eq]
        linarith only [harg_le0, hDim.2, Real.pi_gt_three]
    have hterm2_raw := hpoly_up (v + tipDifferencePeriod) hvD_im
    have hterm2_base : 1 + Real.exp (v + tipDifferencePeriod).re ≤ K_D * (1 + ‖z‖) := by
      rw [add_re, Real.exp_add, hexp_vre]
      dsimp [K_D]
      have h1 : ‖z + 1‖ * Real.exp tipDifferencePeriod.re ≤ (1 + ‖z‖) * Real.exp tipDifferencePeriod.re :=
        mul_le_mul_of_nonneg_right hnorm_z1 (Real.exp_pos _).le
      linarith only [h1, norm_nonneg z]
    have hterm2_pow : (1 + Real.exp (v + tipDifferencePeriod).re) ^ defectExponent s ≤
        K_D ^ M₀ * (1 + ‖z‖) ^ M₀ := by
      calc
        _ ≤ (1 + Real.exp (v + tipDifferencePeriod).re) ^ (M₀ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.exp_pos (v + tipDifferencePeriod).re]) hM_le
        _ = (1 + Real.exp (v + tipDifferencePeriod).re) ^ M₀ := Real.rpow_natCast _ M₀
        _ ≤ (K_D * (1 + ‖z‖)) ^ M₀ := pow_le_pow_left₀ (by positivity) hterm2_base M₀
        _ = K_D ^ M₀ * (1 + ‖z‖) ^ M₀ := mul_pow _ _ _
    have hexp_ge1 : 1 ≤ Real.exp (a₂ * (-z.im)) :=
      Real.one_le_exp (mul_nonneg ha₂_pos.le (by linarith only [hzim]))
    have hterm2 : ‖upperFixedPoint⁻¹ * zoomLimit s d (v - fullTurn)‖ ≤
        ‖upperFixedPoint⁻¹‖ * C_poly * K_D ^ M₀ * (1 + ‖z‖) ^ M₀ * Real.exp (a₂ * (-z.im)) := by
      rw [hper, norm_mul]
      have h1 : ‖upperFixedPoint⁻¹‖ * ‖zoomLimit s d (v + tipDifferencePeriod)‖ ≤
          ‖upperFixedPoint⁻¹‖ * C_poly * K_D ^ M₀ * (1 + ‖z‖) ^ M₀ := by
        calc
          _ ≤ ‖upperFixedPoint⁻¹‖ * (C_poly * (K_D ^ M₀ * (1 + ‖z‖) ^ M₀)) :=
              mul_le_mul_of_nonneg_left (hterm2_raw.trans (mul_le_mul_of_nonneg_left hterm2_pow hC_poly.le))
                (norm_nonneg _)
          _ = _ := by ring
      exact h1.trans (le_mul_of_one_le_right (by positivity) hexp_ge1)
    -- Combine both terms of `zoomResidual`
    have htri := norm_sub_le (zoomLimit s d v) (upperFixedPoint⁻¹ * zoomLimit s d (v - fullTurn))
    have hsum : ‖G z‖ ≤ C_low * (1 + ‖z‖) ^ M₀ * Real.exp (a₂ * (-z.im)) := by
      change ‖zoomLimit s d v - upperFixedPoint⁻¹ * zoomLimit s d (v - fullTurn)‖ ≤ _
      dsimp only [C_low]
      linarith only [htri, hterm1, hterm2]
    exact hsum.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_pos _).le)
  -- Apply `halfPlane_poly_asymmetric_type_zero`!
  have hG_zero : ∀ z : ℂ, 0 ≤ z.re → G z = 0 :=
    halfPlane_poly_asymmetric_type_zero ha_lt hG_cont hG_diff hUpper hLower
  -- Deduce `zoomResidual s d = 0` on all of `ℂ` by the identity theorem
  let v₀ : ℂ := ((Real.log 2 : ℝ) : ℂ)
  have hv₀_exp : Complex.exp v₀ = 2 := by
    dsimp [v₀]; rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  have hEv1 : ∀ᶠ v in 𝓝 v₀, 0 < (Complex.exp v - 1).re := by
    have hc : Continuous (fun v : ℂ => (Complex.exp v - 1).re) := by fun_prop
    exact hc.continuousAt.eventually (isOpen_Ioi.mem_nhds (by
      change 0 < (Complex.exp v₀ - 1).re; rw [hv₀_exp]; norm_num))
  have hv₀_im : v₀.im = 0 := Complex.ofReal_im (Real.log 2)
  have hEv2 : ∀ᶠ v in 𝓝 v₀, -Real.pi < v.im ∧ v.im ≤ Real.pi := by
    have h1 := Complex.continuous_im.continuousAt (x := v₀) |>.eventually
      (isOpen_Ioo.mem_nhds (show v₀.im ∈ Ioo (-Real.pi) Real.pi by
        rw [hv₀_im]; exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩))
    exact h1.mono fun v hv => ⟨hv.1, hv.2.le⟩
  have hEvZero : zoomResidual s d =ᶠ[𝓝 v₀] 0 := by
    filter_upwards [hEv1, hEv2] with v hv1 hv2
    have hlog : Complex.log ((Complex.exp v - 1) + 1) = v := by
      rw [sub_add_cancel, Complex.log_exp hv2.1 hv2.2]
    calc
      zoomResidual s d v = G (Complex.exp v - 1) := by dsimp [G]; rw [hlog]
      _ = 0 := hG_zero (Complex.exp v - 1) hv1.le
  have hAna : AnalyticOnNhd ℂ (zoomResidual s d) Set.univ :=
    (zoomResidual_differentiable s d).differentiableOn.analyticOnNhd isOpen_univ
  have hall : ∀ v : ℂ, zoomResidual s d v = 0 := fun v =>
    hAna.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ v₀) hEvZero (mem_univ v)
  obtain ⟨v, hv⟩ := zoomResidual_ne_zero s d
  exact hv (hall v)

/-- **Theorem B2 (Exact Growth Rate Limit for EVERY `r > 0`):**
For every `WeldSystem` `s` and every radius `r > 0`, the full sequence of `n`-th roots of the
circle maxima `juliaRoot r n = (circleMax (juliaPoly n) r)^(1/n)` converges unconditionally to
`exteriorRadius s r`. -/
theorem juliaRoot_tendsto_exteriorRadius (s : WeldSystem) {r : ℝ} (hr : 0 < r) :
    Tendsto (juliaRoot r) atTop (𝓝 (exteriorRadius s r)) := by
  obtain ⟨hup_bd, hlo_bd⟩ := juliaRoot_bounded hr.le id
  have hlimsup : limsup (juliaRoot r) atTop ≤ exteriorRadius s r :=
    juliaRoot_limsup_le_exteriorRadius s hr.le id strictMono_id
  have h1_le_liminf : 1 ≤ liminf (juliaRoot r) atTop :=
    le_liminf_of_le hup_bd.isCobounded_flip (Eventually.of_forall fun n => one_le_juliaRoot hr.le n)
  have hge_liminf : exteriorRadius s r ≤ liminf (juliaRoot r) atTop := by
    rcases (one_le_exteriorRadius s r).eq_or_lt with hG1 | hG_gt1
    · exact hG1.symm.trans_le h1_le_liminf
    · by_contra hlt
      push_neg at hlt
      let θ : ℝ := (liminf (juliaRoot r) atTop + exteriorRadius s r) / 2
      have hθ_gt_liminf : liminf (juliaRoot r) atTop < θ := by dsimp [θ]; linarith only [hlt]
      have hθ_lt_G : θ < exteriorRadius s r := by dsimp [θ]; linarith only [hlt]
      have hθ_gt1 : 1 < θ := h1_le_liminf.trans_lt hθ_gt_liminf
      have hfreq : ∃ᶠ m : ℕ in atTop, juliaRoot r m < θ :=
        frequently_lt_of_liminf_lt hup_bd.isCobounded_flip hθ_gt_liminf
      have hfreq' : ∃ᶠ m : ℕ in atTop, 1 ≤ m ∧ juliaRoot r m < θ :=
        hfreq.and_eventually (eventually_ge_atTop 1) |>.mono fun _ h => ⟨h.2, h.1⟩
      obtain ⟨n, hn_mono, hn_prop⟩ := Filter.extraction_of_frequently_atTop hfreq'
      have hM : ∀ j : ℕ, 1 ≤ n j ∧ circleMax (juliaPoly (n j)) r ≤ θ ^ (n j) := by
        intro j
        obtain ⟨hn1, hroot⟩ := hn_prop j
        refine ⟨hn1, ?_⟩
        have hnj_pos : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hn1
        have hM_nn : 0 ≤ circleMax (juliaPoly (n j)) r := circleMax_nonneg _ _
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hM_nn _) hroot.le hnj_pos.le
        rw [← Real.rpow_mul hM_nn, inv_mul_cancel₀ hnj_pos.ne', Real.rpow_one, Real.rpow_natCast] at hpow
        exact hpow
      obtain ⟨B, c₂, J₀, hB, hc₂, hdec⟩ := subseq_exterior_decay s hr hθ_gt1 hθ_lt_G hn_mono hM
      obtain ⟨d⟩ := s.strip.tipForm
      obtain ⟨M₀, C_max, κ₀, hM_le, hC_max, hκ₀, hlow⟩ :=
        zoomLimit_lower_half_plane_bound s d hB hc₂ hn_mono (fun j => (hM j).1) hdec
      exact zoomLimit_lower_half_plane_absurd s d hM_le hC_max hκ₀ hlow
  exact tendsto_of_le_liminf_of_limsup_le hge_liminf hlimsup hup_bd hlo_bd

/-- Along EVERY strictly increasing subsequence `v`, both `liminf` and `limsup` of
`juliaRoot r ∘ v` equal `exteriorRadius s r`. -/
theorem juliaRoot_subseq_liminf_eq_limsup (s : WeldSystem) {r : ℝ} (hr : 0 < r)
    {v : ℕ → ℕ} (hv : StrictMono v) :
    liminf (juliaRoot r ∘ v) atTop = exteriorRadius s r ∧
      limsup (juliaRoot r ∘ v) atTop = exteriorRadius s r := by
  have ht := (juliaRoot_tendsto_exteriorRadius s hr).comp hv.tendsto_atTop
  exact ⟨ht.liminf_eq, ht.limsup_eq⟩

/-- At the critical radius `R = ‖upperFixedPoint‖`, the exact growth rate limit exists and
is strictly greater than `1`. -/
theorem critical_juliaRoot_tendsto (s : WeldSystem) :
    1 < exteriorRadius s R ∧ Tendsto (juliaRoot R) atTop (𝓝 (exteriorRadius s R)) :=
  ⟨one_lt_exteriorRadius_of_crit_le s le_rfl,
    juliaRoot_tendsto_exteriorRadius s (zero_lt_one.trans upperFixedPoint_spec.one_lt)⟩

/-! ## Section 5: Complete Unconditional Resolution of the `AngularRate` Endpoint -/

/-- Whenever `1 < exteriorRadius s r` (with `r > 0`), the endpoint peak-angle sets along EVERY
strictly increasing subsequence `v` are eventually empty and have recurring angular measure `0`. -/
theorem angular_endpoint_empty_of_one_lt_exteriorRadius (s : WeldSystem) {r : ℝ}
    (hr : 0 < r) (hG : 1 < exteriorRadius s r) {v : ℕ → ℕ} (hv : StrictMono v) :
    (∀ᶠ k in atTop, peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k) = ∅) ∧
      angularMeasure {θ : ℝ | ∃ᶠ k in atTop,
        θ ∈ peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k)} = 0 := by
  have hG_pos : 0 < exteriorRadius s r := zero_lt_one.trans hG
  have ho : Tendsto (fun n => circleMax (juliaPoly n) r / (exteriorRadius s r) ^ n) atTop (𝓝 0) :=
    circleMax_div_pow_tendsto_zero_of_exterior_level s hG (fun _ hw => exteriorRadius_level s r hw)
  have hlim : limsup (juliaRoot r ∘ v) atTop = exteriorRadius s r :=
    (juliaRoot_subseq_liminf_eq_limsup s hr hv).2
  exact ⟨angular_endpoint_empty_of_littleO hv hG_pos ho hlim,
    angularMeasure_endpoint_zero_of_littleO hv hG_pos ho hlim⟩

/-- **Unconditional Resolution of the `AngularRate` Endpoint for ALL `r ≥ R`:**
For every radius `r ≥ R` (including the critical radius `r = R`) and every strictly increasing
degree sequence `v`, the endpoint peak-angle sets `peakAngles r (limsup (juliaRoot r ∘ v)) (v k)`
are eventually empty and their recurring angular measure is `0`. -/
theorem angular_endpoint_empty_of_crit_le {r : ℝ} (hr : R ≤ r)
    {v : ℕ → ℕ} (hv : StrictMono v) :
    (∀ᶠ k in atTop, peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k) = ∅) ∧
      angularMeasure {θ : ℝ | ∃ᶠ k in atTop,
        θ ∈ peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k)} = 0 := by
  obtain ⟨s, _⟩ := Preprint.geometry
  have hr_pos : 0 < r := (zero_lt_one.trans upperFixedPoint_spec.one_lt).trans_le hr
  exact angular_endpoint_empty_of_one_lt_exteriorRadius s hr_pos
    (one_lt_exteriorRadius_of_crit_le s hr) hv

/-- **Headline Unconditional Theorem (Exact Growth Rate & Complete Angular Endpoint Dichotomy):**
Instantiated via `Preprint.geometry` with zero hypotheses:
1. There exists a welding system `s : WeldSystem` such that for EVERY `r > 0`,
   `Tendsto (juliaRoot r) atTop (𝓝 (exteriorRadius s r))` (and `1 < exteriorRadius s R`).
2. Small-radius regime: there exists `0 < r₀ < R` such that for all `0 < r ≤ r₀` and every
   `StrictMono v`, `limsup (juliaRoot r ∘ v) atTop = 1` and the recurring endpoint peak-angle set
   has strictly positive `angularMeasure`.
3. Supercritical / critical regime: for every `r ≥ R` (and indeed every `r > 0` with
   `1 < exteriorRadius s r`) and every `StrictMono v`, the endpoint peak-angle sets are
   eventually empty and have recurring `angularMeasure` equal to `0`. -/
theorem exact_growth_rate_and_angular_endpoint :
    (∃ s : WeldSystem,
      1 < exteriorRadius s R ∧
      (∀ r : ℝ, 0 < r → Tendsto (juliaRoot r) atTop (𝓝 (exteriorRadius s r))) ∧
      (∀ r : ℝ, 0 < r → 1 < exteriorRadius s r → ∀ v : ℕ → ℕ, StrictMono v →
        (∀ᶠ k in atTop, peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k) = ∅) ∧
        angularMeasure {θ : ℝ | ∃ᶠ k in atTop,
          θ ∈ peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k)} = 0)) ∧
    (∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ v : ℕ → ℕ, StrictMono v →
        limsup (juliaRoot r ∘ v) atTop = 1 ∧
        0 < angularMeasure {θ : ℝ | ∃ᶠ k in atTop,
          θ ∈ peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k)}) ∧
    (∀ r : ℝ, R ≤ r → ∀ v : ℕ → ℕ, StrictMono v →
      (∀ᶠ k in atTop, peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k) = ∅) ∧
      angularMeasure {θ : ℝ | ∃ᶠ k in atTop,
        θ ∈ peakAngles r (limsup (juliaRoot r ∘ v) atTop) (v k)} = 0) := by
  obtain ⟨s, _⟩ := Preprint.geometry
  exact ⟨⟨s, (critical_juliaRoot_tendsto s).1,
      fun r hr => juliaRoot_tendsto_exteriorRadius s hr,
      fun r hr hG v hv => angular_endpoint_empty_of_one_lt_exteriorRadius s hr hG hv⟩,
    angular_endpoint_pos_small_radius,
    fun r hr v hv => angular_endpoint_empty_of_crit_le hr hv⟩

end
end FiniteJulia
