import FiniteJulia.Winding.Winding
import FiniteJulia.Constants.PreciseFixed

/-! Rational certificates for the asymptotic cost of winding. -/

namespace FiniteJulia
open Complex Filter Set MeasureTheory Topology

variable {L : ℂ}

theorem UpperFixed.windingFactor_eq (hL : UpperFixed L) :
    windingFactor L = Real.sqrt (1 + (L.re / (2 * Real.pi - L.im)) ^ 2) := by
  have hr := zero_lt_one.trans hL.stripGamma_re_gt_one
  have hd := hL.stripWidth_pos
  have hp : stripPeriod L ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp [stripPeriod] at hi
    exact hd.ne' hi
  have hmul : stripGamma L * stripPeriod L = 2 * (Real.pi : ℂ) * I := div_mul_cancel₀ _ hp
  have hre := congrArg Complex.re hmul
  simp [stripPeriod,Complex.mul_re] at hre
  have hq : (stripGamma L).im / (stripGamma L).re = -(L.re / stripWidth L) := by
    field_simp
    linarith
  have hsq : windingFactor L ^ 2 = 1 + (L.re / stripWidth L) ^ 2 := by
    rw [windingFactor, div_pow, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, add_div,
      div_self (pow_ne_zero 2 hr.ne'), ← div_pow, hq, neg_sq]
  rw [← Real.sqrt_sq (show 0 ≤ windingFactor L from div_nonneg (norm_nonneg _) hr.le), hsq]
  rfl

theorem UpperFixed.windingRatio_bounds (hL : UpperFixed L) :
    0.0643216228 < L.re / (2 * Real.pi - L.im) ∧
    L.re / (2 * Real.pi - L.im) < 0.0643216231 := by
  obtain ⟨ha,ha',hb,hb'⟩ := hL.precise_bounds
  have hd : 0 < 2 * Real.pi - L.im := hL.stripWidth_pos
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

theorem UpperFixed.windingFactor_bounds (hL : UpperFixed L) :
    1.00206650036 < windingFactor L ∧ windingFactor L < 1.00206650039 := by
  obtain ⟨hlo,hhi⟩ := hL.windingRatio_bounds
  have hlo' := pow_lt_pow_left₀ hlo (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have hhi' := pow_lt_pow_left₀ hhi (le_trans (by norm_num) hlo.le) (by decide : (2:ℕ) ≠ 0)
  rw [hL.windingFactor_eq,Real.lt_sqrt (by norm_num),Real.sqrt_lt (by positivity) (by norm_num)]
  constructor <;> linarith

/-- The numerical bounds control the actual improper integral eventually,
uniformly in the height. No unknown multiplicative constant occurs. -/
theorem StripMap.ray_length_certificate {F : ℂ → ℂ} (h : StripMap L F) (hL : UpperFixed L) :
    ∀ᶠ T in atBot, ∀ y ∈ Icc 0 (stripWidth L),
      IntegrableOn (deriv (stripRay F y)) (Iic T) ∧
      1.00206650036 * ‖stripRay F y T‖ ≤ (∫ t in Iic T, ‖deriv (stripRay F y) t‖) ∧
      (∫ t in Iic T, ‖deriv (stripRay F y) t‖) ≤ 1.00206650039 * ‖stripRay F y T‖ :=
  h.ray_length_bounds hL hL.windingFactor_bounds.1 hL.windingFactor_bounds.2

/-- A single cutoff suffices for the strict ratio bounds on all rays. -/
theorem StripMap.ray_length_cutoff {F : ℂ → ℂ} (h : StripMap L F) (hL : UpperFixed L) :
    ∃ T₀ : ℝ, ∀ T < T₀, ∀ y ∈ Icc 0 (stripWidth L),
      IntegrableOn (deriv (stripRay F y)) (Iic T) ∧
      (∫ t in Iic T, ‖deriv (stripRay F y) t‖) / ‖stripRay F y T‖ ∈
        Ioo 1.00206650036 1.00206650039 := by
  obtain ⟨c,hc⟩ := eventually_stripEnd.mp
    ((h.ray_length_tendsto hL).eventually
      (Ioo_mem_nhds hL.windingFactor_bounds.1 hL.windingFactor_bounds.2))
  obtain ⟨d,hd⟩ := eventually_atBot.mp (h.ray_length_certificate hL)
  refine ⟨min c d, fun T hT y hy =>
    ⟨(hd _ (hT.le.trans (min_le_right _ _)) y hy).1,?_⟩⟩
  simpa only [atHeight_re,atHeight_im] using hc (atHeight T y)
    (by simpa using hT.trans_le (min_le_left _ _))
    (by simpa using hy.1) (by simpa using hy.2)

end FiniteJulia
