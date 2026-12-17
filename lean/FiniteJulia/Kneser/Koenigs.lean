import FiniteJulia.Constants.FixedPoint
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Filter Set Asymptotics
open scoped Topology

namespace FiniteJulia

private theorem analytic_quadratic_error {f : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 = 0) (hf' : HasDerivAt f a 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z - a * z‖ ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨p, hp⟩ := hf
  have hlinear (z : ℂ) : p.partialSum 2 z = a * z := by
    unfold FormalMultilinearSeries.partialSum
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hp.coeff_zero, hf₀, zero_add]
    have h := p 1 |>.map_smul_univ (fun _ : Fin 1 => z) (fun _ : Fin 1 => (1 : ℂ))
    simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_one, ← hp.deriv, hf'.deriv, mul_comm z a] using h
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hp.isBigO_sub_partialSum_pow 2)
  refine ⟨max 0 C, le_max_left .., ?_⟩
  filter_upwards [hC] with z hz
  simpa only [hlinear, zero_add, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z‖)] using
    hz.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (norm_nonneg _))

private theorem attracting_linearizer {f : ℂ → ℂ} {a : ℂ}
    (ha : 1 < ‖a‖) (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 = 0)
    (hf' : HasDerivAt f a⁻¹ 0) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 = 1 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ψ (f z) = a⁻¹ * ψ z := by
  have hR : 0 < ‖a‖ := zero_lt_one.trans ha
  have hane : a ≠ 0 := norm_pos_iff.mp hR
  have hSqrt : 0 < Real.sqrt ‖a‖ := Real.sqrt_pos.2 hR
  have hSqrtOne : 1 < Real.sqrt ‖a‖ := (Real.lt_sqrt (by norm_num)).mpr (by simpa using ha)
  have hSqrtR : Real.sqrt ‖a‖ < ‖a‖ := (Real.sqrt_lt' hR).mpr (by nlinarith)
  obtain ⟨q, hq₀, hq₁⟩ := exists_between ((inv_lt_inv₀ hR hSqrt).mpr hSqrtR)
  have hqPos : 0 < q := (inv_pos.mpr hR).trans hq₀
  have hqLtOne : q < 1 := hq₁.trans (inv_lt_one_of_one_lt₀ hSqrtOne)
  have hqR : ‖a‖ * q ^ 2 < 1 := by
    rw [← one_div] at hq₁
    have h := pow_lt_pow_left₀ ((lt_div_iff₀ hSqrt).mp hq₁)
      (mul_nonneg hqPos.le hSqrt.le) (by decide : 2 ≠ 0)
    simpa only [mul_pow, Real.sq_sqrt hR.le, one_pow, mul_comm] using h
  obtain ⟨C, hC, hrem⟩ := analytic_quadratic_error hf hf₀ hf'
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), C * ‖z‖ < q - ‖a‖⁻¹ := by
    have hc : Continuous (fun z : ℂ => C * ‖z‖) := continuous_const.mul continuous_norm
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using sub_pos.mpr hq₀)
  have hcont : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ f z ∧
      ‖f z - a⁻¹ * z‖ ≤ C * ‖z‖ ^ 2 ∧ ‖f z‖ ≤ q * ‖z‖ := by
    filter_upwards [hf.eventually_analyticAt, hrem, hsmall] with z hz hr hs
    refine ⟨hz.differentiableAt, hr, ?_⟩
    calc
      ‖f z‖ = ‖(f z - a⁻¹ * z) + a⁻¹ * z‖ := by rw [sub_add_cancel]
      _ ≤ ‖f z - a⁻¹ * z‖ + ‖a⁻¹ * z‖ := norm_add_le _ _
      _ ≤ C * ‖z‖ ^ 2 + ‖a‖⁻¹ * ‖z‖ := by rw [norm_mul, norm_inv]; gcongr
      _ ≤ q * ‖z‖ := by nlinarith [mul_le_mul_of_nonneg_right hs.le (norm_nonneg z)]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hcont
  let U := Metric.ball (0 : ℂ) r
  have h0U : (0 : ℂ) ∈ U := Metric.mem_ball_self hr
  have hfbound {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ q * ‖z‖ := (hball hz).2.2
  have hmaps : MapsTo f U U := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    calc
      ‖f z‖ ≤ q * ‖z‖ := hfbound hz
      _ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z) hqLtOne.le
      _ < r := mem_ball_zero_iff.mp hz
  have hiter (n : ℕ) {z : ℂ} (hz : z ∈ U) : ‖f^[n] z‖ ≤ q ^ n * ‖z‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact (hfbound (hmaps.iterate n hz)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih hqPos.le)
  -- Consecutive normalized iterates differ by the quadratic error of f.
  let g (n : ℕ) (z : ℂ) := a ^ n * f^[n] z
  let d (n : ℕ) (z : ℂ) := g (n + 1) z - g n z
  let u (n : ℕ) := (C * ‖a‖ * r ^ 2) * (‖a‖ * q ^ 2) ^ n
  have hbound (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖d n z‖ ≤ u n := by
    have hd : d n z = a ^ (n + 1) * (f (f^[n] z) - a⁻¹ * f^[n] z) := by
      change a ^ (n + 1) * f^[n + 1] z - a ^ n * f^[n] z = _
      rw [Function.iterate_succ_apply', mul_sub]
      congr 1
      rw [pow_succ, mul_assoc, ← mul_assoc a, mul_inv_cancel₀ hane, one_mul]
    have hz' : ‖z‖ < r := mem_ball_zero_iff.mp hz
    have hiter' : ‖f^[n] z‖ ≤ q ^ n * r := (hiter n hz).trans
      (mul_le_mul_of_nonneg_left hz'.le (by positivity))
    rw [hd, norm_mul, norm_pow, pow_succ]
    calc
      _ ≤ ‖a‖ ^ n * ‖a‖ * (C * ‖f^[n] z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hball (hmaps.iterate n hz)).2.1 (by positivity)
      _ ≤ ‖a‖ ^ n * ‖a‖ * (C * (q ^ n * r) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hiter' 2) hC)
          (by positivity)
      _ = u n := by
        dsimp [u]
        rw [mul_pow (‖a‖), mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
        ring
  have hsum : Summable u :=
    (summable_geometric_of_lt_one (by positivity : 0 ≤ ‖a‖ * q ^ 2) hqR).mul_left _
  let ψ (z : ℂ) := (∑' n : ℕ, d n z) + z
  have htel (n : ℕ) (z : ℂ) : ∑ k ∈ Finset.range n, d k z = g n z - z := by
    induction n with
    | zero => simp [g]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [d]
      ring
  have hUni : TendstoUniformlyOn g ψ atTop U := by
    have h := tendstoUniformlyOn_tsum_nat hsum hbound
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn z hz
    have hh := hn z hz
    rw [htel] at hh
    convert hh using 1
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [ψ]
    ring
  have hgDiff (n : ℕ) : DifferentiableOn ℂ (g n) U := by
    have hfDiff : DifferentiableOn ℂ f U := fun z hz => (hball hz).1.differentiableWithinAt
    exact (hfDiff.iterate hmaps n).const_mul _
  have hgDeriv (n : ℕ) : deriv (g n) 0 = 1 := by
    have h := ((HasDerivAt.iterate (0 : ℂ) hf' hf₀ n).const_mul (a ^ n)).deriv
    change deriv (g n) 0 = _ at h
    simpa only [← mul_pow, mul_inv_cancel₀ hane, one_pow] using h
  have hLoc := hUni.tendstoLocallyUniformlyOn
  have hψDiff := hLoc.differentiableOn (Eventually.of_forall hgDiff) Metric.isOpen_ball
  have hψAn := hψDiff.analyticAt (Metric.isOpen_ball.mem_nhds h0U)
  have hψDeriv : deriv ψ 0 = 1 := by
    have h := (hLoc.deriv (Eventually.of_forall hgDiff) Metric.isOpen_ball).tendsto_at h0U
    simp only [Function.comp_apply, hgDeriv] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hψ₀ : ψ 0 = 0 := by
    have h := hLoc.tendsto_at h0U
    have hg₀ (n : ℕ) : g n 0 = 0 := by simp [g, Function.iterate_fixed hf₀]
    simp only [hg₀] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  refine ⟨ψ, hψAn, hψ₀, hψDeriv, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
  have hshift := (hLoc.tendsto_at hz).comp (tendsto_add_atTop_nat 1)
  have hrel (n : ℕ) : g n (f z) = a⁻¹ * g (n + 1) z := by
    change a ^ n * f^[n] (f z) = a⁻¹ * (a ^ (n + 1) * f^[n + 1] z)
    rw [Function.iterate_succ_apply, pow_succ', ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ hane, one_mul]
  have h₁ := hLoc.tendsto_at (hmaps hz)
  simp only [hrel] at h₁
  exact tendsto_nhds_unique h₁ (hshift.const_mul a⁻¹)

/-- A repelling fixed point of the exponential admits a normalized local linearizer. -/
theorem exists_koenigs {L : ℂ} (hL : Complex.exp L = L) (hR : 1 < ‖L‖)
    (him : 0 < L.im) (hpi : L.im < Real.pi / 2) :
    ∃ χ : ℂ → ℂ, AnalyticAt ℂ χ L ∧ χ L = 0 ∧ deriv χ L = 1 ∧
      ∀ᶠ z in 𝓝 L, χ (Complex.exp z) = L * χ z := by
  have hne : L ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hR)
  have hslit : L ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr him.ne')
  have hIm : L.im ∈ Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlogL : Complex.log L = L := by
    have h := Complex.log_exp hIm.1 hIm.2.le
    rwa [hL] at h
  let f (z : ℂ) := Complex.log (L + z) - L
  have hf₀ : f 0 = 0 := by simp [f, hlogL]
  have hf : AnalyticAt ℂ f 0 :=
    ((analyticAt_clog hslit).comp_of_eq (analyticAt_const.add analyticAt_id)
      (add_zero L)).sub analyticAt_const
  have hf' : HasDerivAt f L⁻¹ 0 := by
    have h := ((Complex.hasDerivAt_log hslit).comp_of_eq 0
      ((hasDerivAt_const (0 : ℂ) L).add (hasDerivAt_id (0 : ℂ))) (by simp)).sub_const L
    simpa only [zero_add, mul_one] using h
  obtain ⟨ψ, hψ, hψ₀, hψ', hψf⟩ := attracting_linearizer hR hf hf₀ hf'
  let χ (z : ℂ) := ψ (z - L)
  have hχ : AnalyticAt ℂ χ L :=
    hψ.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self L)
  have hχ' : HasDerivAt χ 1 L := by
    have h := hψ.differentiableAt.hasDerivAt
    rw [hψ'] at h
    simpa only [sub_zero, mul_one] using
      h.comp_of_eq L ((hasDerivAt_id L).sub_const L) (by simp)
  refine ⟨χ, hχ, by simpa [χ] using hψ₀, hχ'.deriv, ?_⟩
  have hc : Continuous (fun z : ℂ => Complex.exp z - L) :=
    Complex.continuous_exp.sub continuous_const
  have hmap : Tendsto (fun z : ℂ => Complex.exp z - L) (𝓝 L) (𝓝 0) := by
    simpa only [hL, sub_self] using hc.continuousAt.tendsto (x := L)
  have hbranch : ∀ᶠ z in 𝓝 L, z.im ∈ Ioo (-Real.pi) Real.pi :=
    Complex.continuous_im.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hIm)
  filter_upwards [hmap.eventually hψf, hbranch] with z hz hzim
  change ψ (f (Complex.exp z - L)) = L⁻¹ * ψ (Complex.exp z - L) at hz
  have he : L + (Complex.exp z - L) = Complex.exp z := by ring
  simp only [f, he, Complex.log_exp hzim.1 hzim.2.le] at hz
  change ψ (Complex.exp z - L) = L * ψ (z - L)
  rw [hz, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end FiniteJulia
