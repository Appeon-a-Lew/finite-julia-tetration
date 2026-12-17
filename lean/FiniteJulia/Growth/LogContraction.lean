import FiniteJulia.Kneser.LogDynamics

open Filter Metric Set
open scoped Topology

namespace FiniteJulia

/-- The principal logarithm contracts near the fixed point with a rate below
the inverse square root of the disk's outer radius. -/
theorem UpperFixed.log_contraction {L : ℂ} (h : UpperFixed L) :
    ∃ q r : ℝ, 0 < q ∧ q < 1 ∧ 0 < r ∧ (‖L‖ + r) * q ^ 2 < 1 ∧
      ∀ z ∈ closedBall L r, z ∈ upperPlane ∧ ‖Complex.log z - L‖ ≤ q * ‖z - L‖ := by
  have hR : 0 < ‖L‖ := zero_lt_one.trans h.one_lt
  have hInv : 0 < ‖L‖⁻¹ := inv_pos.mpr hR
  have hInv₁ : ‖L‖⁻¹ < 1 := (inv_lt_one₀ hR).mpr h.one_lt
  have hsqrt : ‖L‖⁻¹ < Real.sqrt (‖L‖⁻¹) := by
    apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hInv.le, pow_two]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hInv₁ hInv
  obtain ⟨q, hqlo, hqhi⟩ := exists_between hsqrt
  have hq : 0 < q := hInv.trans hqlo
  have hsqrt₁ : Real.sqrt (‖L‖⁻¹) < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hInv.le hInv₁
  have hq₁ : q < 1 := hqhi.trans hsqrt₁
  have hqSq : q ^ 2 < ‖L‖⁻¹ := (pow_lt_pow_left₀ hqhi hq.le (by decide : 2 ≠ 0)).trans_eq
    (Real.sq_sqrt hInv.le)
  have hRq : ‖L‖ * q ^ 2 < 1 := (mul_lt_mul_of_pos_left hqSq hR).trans_eq
    (mul_inv_cancel₀ hR.ne')
  have hder := Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inr h.pos.ne'))
  have hslope : ‖dslope Complex.log L L‖ < q := by
    rwa [dslope_same, hder.deriv, norm_inv]
  have hUpper : ∀ᶠ z in 𝓝 L, z ∈ upperPlane := isOpen_upperPlane.mem_nhds h.pos
  have hnear : ∀ᶠ z in 𝓝 L, z ∈ upperPlane ∧ ‖dslope Complex.log L z‖ < q :=
    hUpper.and
      ((continuousAt_dslope_same.mpr hder.differentiableAt).norm.eventually_lt
        continuousAt_const hslope)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let ε := (1 - ‖L‖ * q ^ 2) / q ^ 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hRq) (pow_pos hq _)
  let r := min δ ε / 2
  have hr : 0 < r := div_pos (lt_min hδ hε) (by norm_num)
  have hrδ : r < δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)
  have hrε : r < ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)
  refine ⟨q, r, hq, hq₁, hr, ?_, ?_⟩
  · have he : ε * q ^ 2 = 1 - ‖L‖ * q ^ 2 := div_mul_cancel₀ _ (pow_pos hq _).ne'
    have hsmall := mul_lt_mul_of_pos_right hrε (pow_pos hq 2)
    rw [add_mul]
    linarith
  · intro z hz
    obtain ⟨hzUpper, hzSlope⟩ := hball ((mem_closedBall.mp hz).trans_lt hrδ)
    refine ⟨hzUpper, ?_⟩
    have he : (z - L) * dslope Complex.log L z = Complex.log z - L := by
      simpa only [smul_eq_mul, h.log_fixed] using sub_smul_dslope Complex.log L z
    rw [← he, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hzSlope.le (norm_nonneg _)

/-- A holomorphic function with a double zero at the center of a closed disk
obeys the quadratic Schwarz bound. -/
theorem quadratic_schwarz {f : ℂ → ℂ} {L : ℂ} {r B : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall L r))
    (hz : f L = 0) (hd : deriv f L = 0)
    (hb : ∀ z ∈ closedBall L r, ‖f z‖ ≤ B) (z : ℂ) (h : z ∈ closedBall L r) :
    ‖f z‖ ≤ B * (‖z - L‖ / r) ^ 2 := by
  let g := dslope f L
  let G := dslope g L
  have hg₀ : g L = 0 := by simpa only [g, dslope_same] using hd
  have hfg (w : ℂ) : (w - L) * g w = f w := by
    simpa only [g, smul_eq_mul, hz, sub_zero] using sub_smul_dslope f L w
  have hgG (w : ℂ) : (w - L) * G w = g w := by
    simpa only [G, smul_eq_mul, hg₀, sub_zero] using sub_smul_dslope g L w
  have hfactor (w : ℂ) : ‖f w‖ = ‖w - L‖ ^ 2 * ‖G w‖ := by
    rw [← hfg w, ← hgG w, norm_mul, norm_mul, pow_two, mul_assoc]
  have hcl : closure (ball L r) = closedBall L r := closure_ball L hr.ne'
  have hs (u : ℂ → ℂ) (hu : DifferentiableOn ℂ u (closedBall L r)) :
      DifferentiableOn ℂ (dslope u L) (closedBall L r) :=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds L hr)).mpr hu
  have hGdiff : DiffContOnCl ℂ G (ball L r) := by
    apply DifferentiableOn.diffContOnCl
    rw [hcl]
    exact hs _ (hs _ hf.differentiableOn)
  have hG : ‖G z‖ ≤ B / r ^ 2 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hGdiff ?_ (hcl ▸ h)
    intro w hw
    have hfw := hb w (hcl ▸ frontier_subset_closure hw)
    have hwr : ‖w - L‖ = r := by
      rw [frontier_ball L hr.ne'] at hw
      simpa only [dist_eq_norm] using mem_sphere.mp hw
    rw [hfactor w, hwr] at hfw
    exact (le_div_iff₀ (pow_pos hr _)).mpr (by rwa [mul_comm])
  calc
    ‖f z‖ = ‖z - L‖ ^ 2 * ‖G z‖ := hfactor z
    _ ≤ ‖z - L‖ ^ 2 * (B / r ^ 2) := mul_le_mul_of_nonneg_left hG (sq_nonneg _)
    _ = B * (‖z - L‖ / r) ^ 2 := by rw [div_pow]; ring

end FiniteJulia
