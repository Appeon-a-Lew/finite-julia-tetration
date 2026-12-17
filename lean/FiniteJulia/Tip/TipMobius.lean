import FiniteJulia.Tip.LiveCore

/-! The inverse chart at a tip. Reflection across the real line in the exponential
coordinate exactly cancels the two polynomial powers, including on the seam. -/

open Complex Filter Set Metric Topology
open scoped ComplexConjugate

namespace FiniteJulia
noncomputable section

variable {δ : ℝ} {s : ℂ}

theorem weldingMobius_invol {w : ℂ} (hw : w ≠ conj (weldingUnit δ))
    (hw' : weldingMobius δ w ≠ conj (weldingUnit δ)) :
    weldingMobius δ (weldingMobius δ w) = w := by
  rw [weldingMobius, div_eq_iff (sub_ne_zero.mpr hw'), weldingMobius]
  have hd := sub_ne_zero.mpr hw
  field_simp
  ring

theorem weldingMobius_reflect (δ : ℝ) (hs : ‖s‖ < 1) :
    weldingMobius δ s * conj (weldingMobius δ (conj s)) = 1 := by
  have h₁ : s - conj (weldingUnit δ) ≠ 0 :=
    sub_ne_zero.mpr (fun he => hs.ne (by rw [he, norm_conj, weldingUnit_norm]))
  have h₂ : s - weldingUnit δ ≠ 0 :=
    sub_ne_zero.mpr (fun he => hs.ne (by rw [he, weldingUnit_norm]))
  have hc : weldingUnit δ * conj (weldingUnit δ) = 1 := by
    rw [mul_conj', weldingUnit_norm, ofReal_one, one_pow]
  rw [weldingMobius, weldingMobius, map_div₀, map_sub, map_mul, map_one, map_sub,
    starRingEnd_self_apply, starRingEnd_self_apply, div_mul_div_comm,
    div_eq_iff (mul_ne_zero h₁ h₂)]
  linear_combination (s^2 - 1) * hc

theorem weldingMobius_pair (δ : ℝ) (hs : ‖s‖ < 1) (n : ℕ) (R E : ℂ) :
    (weldingMobius δ s ^ n * R) * conj (weldingMobius δ (conj s) ^ n * E) =
      R * conj E := by
  rw [map_mul, map_pow, mul_mul_mul_comm, ← mul_pow, weldingMobius_reflect δ hs,
    one_pow, one_mul]

def tipSep (δ : ℝ) : ℝ := ‖weldingUnit δ - conj (weldingUnit δ)‖ / 2

theorem tipSep_pos (hδ : 0 < δ) (hπ : δ < Real.pi) : 0 < tipSep δ := by
  apply half_pos
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  intro he
  have hh := congrArg im he
  rw [conj_im, weldingUnit_im] at hh
  linarith [Real.sin_pos_of_pos_of_lt_pi hδ hπ]

structure TipWindow (δ : ℝ) (s : ℂ) : Prop where
  pos : 0 < δ
  lt : δ < Real.pi
  small : ‖s‖ < 1
  upper : 0 < (weldingMobius δ s).im
  bound : ‖weldingMobius δ s‖ ≤ 2
  sep : tipSep δ < ‖weldingMobius δ s - conj (weldingUnit δ)‖

theorem tipWindow_nhds (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∀ᶠ s : ℂ in 𝓝 0, TipWindow δ s := by
  have ht : Tendsto (weldingMobius δ) (𝓝 0) (𝓝 (weldingUnit δ)) := by
    simpa only [weldingMobius_at_zero] using
      (weldingMobius_analyticAt hδ hπ (w := 0) le_rfl).continuousAt.tendsto
  have hp : 0 < (weldingUnit δ).im := by
    rw [weldingUnit_im]
    exact Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hsep : tipSep δ < ‖weldingUnit δ - conj (weldingUnit δ)‖ := by
    have := tipSep_pos hδ hπ
    unfold tipSep at *
    linarith
  filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one, (continuous_im.continuousAt.tendsto.comp ht).eventually (lt_mem_nhds hp),
    ht.norm.eventually (gt_mem_nhds (show ‖weldingUnit δ‖ < 2 by rw [weldingUnit_norm]; norm_num)),
    (ht.sub_const (conj (weldingUnit δ))).norm.eventually (lt_mem_nhds hsep)]
    with s hs h₁ h₂ h₃
  exact ⟨hδ,hπ,mem_ball_zero_iff.mp hs,h₁,le_of_lt h₂,h₃⟩

namespace TipWindow
variable (h : TipWindow δ s)
include h

theorem den : 0 < ‖weldingMobius δ s - conj (weldingUnit δ)‖ :=
  (tipSep_pos h.pos h.lt).trans h.sep

theorem ne : weldingMobius δ s ≠ 0 :=
  fun he => h.upper.ne (by rw [he, zero_im])

theorem invol : weldingMobius δ (weldingMobius δ s) = s :=
  weldingMobius_invol (fun he => h.small.ne (by rw [he, norm_conj, weldingUnit_norm]))
    (sub_ne_zero.mp (norm_pos_iff.mp h.den))

theorem weight :
    ‖edgePoly δ (weldingMobius δ s)‖ =
      ‖s‖ * ‖weldingMobius δ s - conj (weldingUnit δ)‖ ^ 2 := by
  have he := weldingMobius_norm δ (weldingMobius δ s)
  rw [h.invol, eq_div_iff h.den.ne'] at he
  rw [edgePoly, norm_mul, ← he, mul_assoc, sq]

theorem sep_weight :
    ‖s‖ * tipSep δ ^ 2 ≤ ‖edgePoly δ (weldingMobius δ s)‖ := by
  rw [h.weight]
  gcongr
  · exact (tipSep_pos h.pos h.lt).le
  · exact h.sep.le

theorem radial :
    ‖weldingMobius δ s‖ ^ 2 =
      1 - s.im * ‖weldingMobius δ s - conj (weldingUnit δ)‖ ^ 2 / Real.sin δ := by
  have he := weldingMobius_im δ (weldingMobius δ s)
  rw [h.invol, normSq_eq_norm_sq, eq_div_iff (pow_pos h.den 2).ne'] at he
  have hp := Real.sin_pos_of_pos_of_lt_pi h.pos h.lt
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, div_eq_iff hp.ne']
  linear_combination he


theorem inner (hs : 0 ≤ s.im) : ‖weldingMobius δ s‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [h.radial, one_pow]
  exact sub_le_self _ (div_nonneg (mul_nonneg hs (sq_nonneg _))
    (Real.sin_pos_of_pos_of_lt_pi h.pos h.lt).le)

theorem outer (hs : s.im ≤ 0) : 1 ≤ ‖weldingMobius δ s‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [h.radial, one_pow]
  rw [sub_eq_add_neg]
  exact le_add_of_nonneg_right (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hs (sq_nonneg _)) (Real.sin_pos_of_pos_of_lt_pi h.pos h.lt).le))

theorem axis (hs : s.im = 0) : ‖weldingMobius δ s‖ = 1 :=
  le_antisymm (h.inner hs.ge) (h.outer hs.le)

private theorem exp_majorant {x : ℝ}
    (hx : 1 - s.im * ‖weldingMobius δ s - conj (weldingUnit δ)‖ ^ 2 / Real.sin δ ≤
      1 + 2 * x) : ‖weldingMobius δ s‖ ≤ Real.exp x := by
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [h.radial, sq (Real.exp x), ← Real.exp_add, ← two_mul]
  exact hx.trans (by simpa [add_comm] using Real.add_one_le_exp (2 * x))

theorem small_factor (hs : 0 ≤ s.im) :
    ‖weldingMobius δ s‖ ≤ Real.exp (-(tipSep δ ^ 2 / (2 * Real.sin δ)) * s.im) := by
  apply h.exp_majorant
  have hπ := Real.sin_pos_of_pos_of_lt_pi h.pos h.lt
  have hc : tipSep δ ^ 2 ≤ ‖weldingMobius δ s - conj (weldingUnit δ)‖ ^ 2 :=
    pow_le_pow_left₀ (tipSep_pos h.pos h.lt).le h.sep.le 2
  field_simp
  linarith [mul_le_mul_of_nonneg_left hc hs]

theorem large_factor :
    ‖weldingMobius δ s‖ ≤ Real.exp (9 / (2 * Real.sin δ) * ‖s‖) := by
  apply h.exp_majorant
  have hπ := Real.sin_pos_of_pos_of_lt_pi h.pos h.lt
  have hc : ‖weldingMobius δ s - conj (weldingUnit δ)‖ ^ 2 ≤ 3 ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by rw [norm_conj, weldingUnit_norm]; linarith [h.bound])
  have h₁ := mul_le_mul_of_nonneg_left hc (norm_nonneg s)
  have h₂ := mul_le_mul_of_nonneg_right (le_trans (neg_le_abs s.im) (abs_im_le_norm s))
    (sq_nonneg ‖weldingMobius δ s - conj (weldingUnit δ)‖)
  field_simp
  linarith


end TipWindow

namespace TipWindow
variable {q : ℂ} {Z X Y : ℂ → ℂ} (h : TipWindow δ (exp q))
include h

theorem off : weldingMobius δ (exp q) ≠ weldingUnit δ :=
  (weldingMobius_eq_zero_iff h.pos h.lt h.upper.le).not.mp
    (by rw [h.invol]; exact exp_ne_zero q)

theorem inside (hy : q.im ∈ Icc 0 Real.pi) : ‖weldingMobius δ (exp q)‖ ≤ 1 := by
  apply h.inner
  rw [exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)

theorem outside (hy : q.im ∈ Icc (-Real.pi) 0) : 1 ≤ ‖weldingMobius δ (exp q)‖ := by
  apply h.outer
  rw [exp_im]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le hy.2 hy.1)

theorem x_chart (hc : LiftedCharts δ Z X Y) (hy : q.im ∈ Icc 0 Real.pi) :
    X (weldingMobius δ (exp q)) = Z q := by
  have hv := (weldingMobius_logs h.pos h.lt h.upper.le h.off).2.2.self_of_nhds
  have hb := hv.2.2.1 (h.inside hy)
  have he := hv.1.trans h.invol
  rw [hc.xu _ h.upper.le (h.inside hy), liftUpper, if_neg h.off]
  congr 1
  rw [← log_exp (by linarith [hb.1, Real.pi_pos] : -Real.pi <
    (weldingLogUpper δ _ _).im) hb.2, he, log_exp (by linarith [hy.1, Real.pi_pos]) hy.2]

theorem y_chart (hc : LiftedCharts δ Z X Y) (hy : q.im ∈ Icc (-Real.pi) 0) :
    Y (weldingMobius δ (exp q)) = Z q := by
  have hv := (weldingMobius_logs h.pos h.lt h.upper.le h.off).2.2.self_of_nhds
  have hb := hv.2.2.2 (h.outside hy)
  have he := hv.2.1.trans h.invol
  rw [hc.yu _ h.upper.le (h.outside hy), liftLower, if_neg h.off]
  congr 1
  apply neg_injective
  have he' := congrArg (fun v : ℂ => v⁻¹) he
  change (exp _)⁻¹ = (exp q)⁻¹ at he'
  rw [← exp_neg, ← exp_neg] at he'
  have hlog := congrArg log he'
  rw [log_exp (by rw [neg_im]; linarith [hb.2, Real.pi_pos])
      (by rw [neg_im]; linarith [hb.1]),
    log_exp (by rw [neg_im]; linarith [hy.2, Real.pi_pos])
      (by rw [neg_im]; linarith [hy.1])] at hlog
  exact hlog

end TipWindow
end
end FiniteJulia
