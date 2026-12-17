import FiniteJulia.Kneser.Koenigs
import FiniteJulia.Kneser.AbelChart

open Filter Set Asymptotics
open scoped Topology

namespace FiniteJulia

private theorem analytic_local_inverse_at_zero {χ : ℂ → ℂ} {L : ℂ}
    (hχ : AnalyticAt ℂ χ L) (hχ₀ : χ L = 0) (hχ' : deriv χ L = 1) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = L ∧ HasDerivAt ψ 1 0 ∧
      (∀ᶠ z in 𝓝 L, ψ (χ z) = z) ∧ (∀ᶠ w in 𝓝 (0 : ℂ), χ (ψ w) = w) := by
  let i := ContinuousLinearEquiv.refl ℂ ℂ
  have hi : fderiv ℂ χ L = (i : ℂ →L[ℂ] ℂ) := by
    ext
    simp [i, hχ', smul_eq_mul]
  have hStrict : HasStrictFDerivAt χ (i : ℂ →L[ℂ] ℂ) L := hi ▸ hχ.hasStrictFDerivAt
  let e := hStrict.toOpenPartialHomeomorph χ
  let ψ : ℂ → ℂ := e.symm
  have hsrc : L ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hψ : AnalyticAt ℂ ψ 0 := by
    have h := e.analyticAt_symm' hsrc hχ hi
    change AnalyticAt ℂ ψ (χ L) at h
    rwa [hχ₀] at h
  have hinv : ∀ᶠ z in 𝓝 L, ψ (χ z) = z := hStrict.eventually_left_inverse
  have hright : ∀ᶠ w in 𝓝 (0 : ℂ), χ (ψ w) = w := by
    have h := hStrict.eventually_right_inverse
    rwa [hχ₀] at h
  have h₀ : ψ 0 = L := by simpa only [hχ₀] using hinv.self_of_nhds
  have hd : HasDerivAt ψ 1 0 := by
    have h := hStrict.to_localInverse.hasFDerivAt.hasDerivAt
    have hid : (i.symm : ℂ →L[ℂ] ℂ) 1 = 1 := rfl
    simpa only [hid, hχ₀] using h
  exact ⟨ψ, hψ, h₀, hd, hinv, hright⟩

private theorem cos_le_neg_sin_of_inward {δ s : ℝ} (hδ : 0 < δ)
    (hlo : -Real.pi ≤ s) (hhi : s ≤ -(Real.pi / 2) - δ) : Real.cos s ≤ -Real.sin δ := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ δ + Real.pi / 2 by
    linarith [Real.pi_pos]) (show -s ≤ Real.pi by linarith) (show δ + Real.pi / 2 ≤ -s by linarith)
  rwa [Real.cos_neg, Real.cos_add_pi_div_two] at h

private theorem norm_lt_of_inward {L w e : ℂ} {k : ℝ}
    (hR : 0 < ‖L‖) (hk₁ : k ≤ 1) (hw₀ : 0 < ‖w‖)
    (hw : ‖w‖ < ‖L‖ * k / 4)
    (hdir : (starRingEnd ℂ L * w).re ≤ -(‖L‖ * k) * ‖w‖)
    (herr : ‖e‖ ≤ k / 2 * ‖w‖) :
    ‖L + w + e‖ < ‖L‖ := by
  have he : (starRingEnd ℂ L * e).re ≤ ‖L‖ * (k / 2 * ‖w‖) := by
    calc
      _ ≤ ‖starRingEnd ℂ L * e‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ = ‖L‖ * ‖e‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ _ := mul_le_mul_of_nonneg_left herr hR.le
  have hdot : (starRingEnd ℂ L * (w + e)).re ≤ -(‖L‖ * k / 2) * ‖w‖ := by
    rw [mul_add, Complex.add_re]
    linarith
  have hv : ‖w + e‖ ≤ 2 * ‖w‖ := by
    linarith [norm_add_le w e, mul_le_mul_of_nonneg_right (show k / 2 ≤ 1 by linarith) hw₀.le]
  have hs : ‖L + (w + e)‖ ^ 2 =
      ‖L‖ ^ 2 + ‖w + e‖ ^ 2 + 2 * (starRingEnd ℂ L * (w + e)).re := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg L)
  rw [add_assoc, hs]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hsmall := mul_lt_mul_of_pos_right (show 4 * ‖w‖ < ‖L‖ * k by linarith) hw₀
  nlinarith

private theorem re_exp_direction {L u : ℂ} (h : UpperFixed L) :
    (starRingEnd ℂ L * Complex.exp u).re =
      ‖L‖ * ‖Complex.exp u‖ * Real.cos (u.im - L.im) := by
  have hconj : Complex.exp (starRingEnd ℂ L) = starRingEnd ℂ L := by
    rw [Complex.exp_conj, h.fixed]
  calc
    _ = (Complex.exp (starRingEnd ℂ L + u)).re := by rw [Complex.exp_add, hconj]
    _ = Real.exp L.re * Real.exp u.re * Real.cos (u.im - L.im) := by
      rw [Complex.exp_re, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
        Real.exp_add]
      congr 2
      ring
    _ = _ := by rw [Complex.norm_exp u, ← Complex.norm_exp L, h.fixed]

/-- The local inverse of the linearizer parametrizes an inward logarithmic strip.
On its bottom band the exponential acts by translation by the fixed point. -/
theorem UpperFixed.exists_logSector {L : ℂ} (h : UpperFixed L) {χ : ℂ → ℂ}
    (hχ : AnalyticAt ℂ χ L) (hχ₀ : χ L = 0) (hχ' : deriv χ L = 1)
    (hχexp : ∀ᶠ z in 𝓝 L, χ (Complex.exp z) = L * χ z) :
    ∃ θ δ : ℝ, 0 < δ ∧ δ < L.im ∧ -Real.pi < θ ∧ θ + L.im + δ < 0 ∧
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ (∀ᶠ z in 𝓝 L, ψ (χ z) = z) ∧
        ∃ U : ℝ, ∀ u : ℂ, u.re < U → θ < u.im → u.im < θ + L.im + δ →
          ‖ψ (Complex.exp u)‖ < ‖L‖ ∧ 0 < (ψ (Complex.exp u)).im ∧
          AnalyticAt ℂ ψ (Complex.exp u) ∧ χ (ψ (Complex.exp u)) = Complex.exp u ∧
          (u.im < θ + δ → Complex.exp (ψ (Complex.exp u)) = ψ (Complex.exp (u + L)) ∧
            (ψ (Complex.exp u)).re < L.re) := by
  obtain ⟨ψ, hψ, hψ₀, hψ', hinv, hright⟩ := analytic_local_inverse_at_zero hχ hχ₀ hχ'
  -- The full angular interval points inward at L, and its bottom band points left.
  let δ := min (L.im / 2) ((Real.pi / 2 - L.im) / 4)
  let θ := -(Real.pi / 2) - 2 * δ
  have hδ : 0 < δ := lt_min (by linarith [h.pos]) (by linarith [h.lt])
  have hδb : δ < L.im := (min_le_left _ _).trans_lt (by linarith [h.pos])
  have hδpi : δ ≤ (Real.pi / 2 - L.im) / 4 := min_le_right _ _
  have hθ : -Real.pi < θ := by dsimp [θ]; linarith [h.pos, Real.pi_pos]
  have hθtop : θ + L.im + δ < 0 := by dsimp [θ]; linarith [h.lt]
  let k := Real.sin δ
  have hk : 0 < k := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [hδpi, h.pos, Real.pi_pos])
  have hk₁ : k ≤ 1 := Real.sin_le_one δ
  have hR : 0 < ‖L‖ := zero_lt_one.trans h.one_lt
  have hψt : Tendsto ψ (𝓝 0) (𝓝 L) := by
    simpa only [hψ₀] using hψ.continuousAt.tendsto
  have hExpψt : Tendsto (fun w : ℂ => Complex.exp (ψ w)) (𝓝 0) (𝓝 L) := by
    simpa only [h.fixed] using Complex.continuous_exp.continuousAt.tendsto.comp hψt
  have hshift : ∀ᶠ w in 𝓝 (0 : ℂ), Complex.exp (ψ w) = ψ (L * w) := by
    filter_upwards [hExpψt.eventually hinv, hψt.eventually hχexp, hright] with w hl hc hr
    change ψ (χ (Complex.exp (ψ w))) = Complex.exp (ψ w) at hl
    change χ (Complex.exp (ψ w)) = L * χ (ψ w) at hc
    rw [hc, hr] at hl
    exact hl.symm
  have herr : (fun w : ℂ => ψ w - L - w) =o[𝓝 0] (fun w => w) := by
    simpa only [hψ₀, zero_add, smul_eq_mul, mul_one] using
      (hasDerivAt_iff_isLittleO_nhds_zero.mp hψ')
  have himPos : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < (ψ w).im :=
    hψt.eventually (Complex.continuous_im.continuousAt.eventually_mem (Ioi_mem_nhds h.pos))
  have hlocal : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < (ψ w).im ∧ AnalyticAt ℂ ψ w ∧
      χ (ψ w) = w ∧ Complex.exp (ψ w) = ψ (L * w) ∧ ‖ψ w - L - w‖ ≤ k / 2 * ‖w‖ ∧
      ‖w‖ < ‖L‖ * k / 4 := by
    filter_upwards [himPos, hψ.eventually_analyticAt, hright, hshift, herr.bound (half_pos hk),
      Metric.ball_mem_nhds (0 : ℂ) (show 0 < ‖L‖ * k / 4 by positivity)] with w h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁, h₂, h₃, h₄, h₅, mem_ball_zero_iff.mp h₆⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  refine ⟨θ, δ, hδ, hδb, hθ, hθtop, ψ, hψ, hinv, Real.log r, ?_⟩
  intro u hu hlo hhi
  have hwu : Complex.exp u ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_log hr]
    exact Real.exp_lt_exp.mpr hu
  obtain ⟨hwim, hwan, hwinv, hwshift, hwerr, hws⟩ := hball hwu
  let w := Complex.exp u
  let e := ψ w - L - w
  have hwe : ψ w = L + w + e := by dsimp [e]; ring
  have hw₀ : 0 < ‖w‖ := by dsimp [w]; rw [Complex.norm_exp]; exact Real.exp_pos _
  have hc : Real.cos (u.im - L.im) ≤ -k := by
    apply cos_le_neg_sin_of_inward hδ
    · dsimp [θ] at hlo
      linarith [h.lt, hδpi, h.pos, Real.pi_pos]
    · dsimp [θ] at hhi
      linarith
  have hdir : (starRingEnd ℂ L * w).re ≤ -(‖L‖ * k) * ‖w‖ := by
    change (starRingEnd ℂ L * Complex.exp u).re ≤ _
    rw [re_exp_direction h]
    calc
      _ ≤ ‖L‖ * ‖w‖ * (-k) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  refine ⟨hwe ▸ norm_lt_of_inward hR hk₁ hw₀ hws hdir hwerr, hwim, hwan, hwinv, ?_⟩
  intro huhi
  refine ⟨?_, ?_⟩
  · rw [hwshift, Complex.exp_add, h.fixed, mul_comm]
  · have hleft : Real.cos u.im ≤ -k := by
      apply cos_le_neg_sin_of_inward hδ (hθ.le.trans hlo.le)
      dsimp [θ] at huhi
      linarith
    have hwre : w.re ≤ -k * ‖w‖ := by
      change (Complex.exp u).re ≤ -k * ‖Complex.exp u‖
      rw [Complex.exp_re, Complex.norm_exp, mul_comm (-k)]
      exact mul_le_mul_of_nonneg_left hleft (Real.exp_pos _).le
    have here : e.re ≤ k / 2 * ‖w‖ :=
      ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hwerr
    change (ψ w).re < L.re
    rw [hwe, Complex.add_re, Complex.add_re]
    linarith [mul_pos hk hw₀]

end FiniteJulia
