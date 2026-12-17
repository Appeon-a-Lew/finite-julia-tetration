import FiniteJulia.Tip.TipLayer
import FiniteJulia.Tip.TipTwist

/-! On scales coarser than the inverse degree, the chart powers tend to
zero strictly inside the upper band. The two overlapping translates then
give a twisted holomorphic function on a strip wider than its period. -/

namespace FiniteJulia
open Complex Filter Set Topology
open scoped ComplexConjugate
noncomputable section

theorem tipPeriod_gap : 2 * Real.pi + 1 < tipPeriod.im :=
  by linarith [tipPeriod_bounds.2.1, Real.pi_lt_d20]

namespace TipZoom
variable (t : TipZoom)

theorem power_zero (ht : Tendsto t.size t.filt atTop)
    {v : ℂ} (hv : v.im ∈ Ioo 0 Real.pi) :
    Tendsto (fun i => t.power i v) t.filt (𝓝 0) := by
  let a := tipSep t.δ ^ 2 / (2 * Real.sin t.δ)
  have hδ := Real.sin_pos_of_pos_of_lt_pi t.edge.charts.lift.pos t.edge.charts.lift.lt
  have hs := tipSep_pos t.edge.charts.lift.pos t.edge.charts.lift.lt
  have hsi := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
  have hp : 0 < a * Real.exp v.re * Real.sin v.im := by unfold a; positivity
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (ht.const_mul_atTop hp))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun i => norm_nonneg _)) _ he
  filter_upwards [prod_at_point (t.near_chart v)] with i hi
  have hw : TipWindow t.δ (t.s i v) := hi.1
  have hm : (t.s i v).im = Real.exp (t.a i) * Real.exp v.re * Real.sin v.im := by
    rw [s,exp_im,t.q_re,t.q_im,Real.exp_add]
  rw [power, norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) (hw.small_factor (by rw [hm]; positivity)) _).trans
  rw [← Real.exp_nat_mul,hm]
  dsimp only [Function.comp_def,size,a]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem inv_power_zero (ht : Tendsto t.size t.filt atTop)
    {v : ℂ} (hv : v.im ∈ Ioo (-Real.pi) 0) :
    Tendsto (fun i => (t.power i v)⁻¹) t.filt (𝓝 0) := by
  have hh : (conj v).im ∈ Ioo 0 Real.pi := by
    rw [conj_im]
    constructor <;> linarith [hv.1,hv.2]
  have hu := continuous_conj.continuousAt.tendsto.comp (t.power_zero ht hh)
  rw [map_zero] at hu
  apply hu.congr'
  filter_upwards [prod_at_point (t.near_chart v)] with i hi
  change conj (t.power i (conj v)) = (t.power i v)⁻¹
  apply eq_inv_of_mul_eq_one_right
  rw [power,power,W,W,t.s_conj,map_pow,← mul_pow,weldingMobius_reflect _ hi.1.small,one_pow]

theorem H_germ {v : ℂ} (hv : v.im ∈ Ioo (-Real.pi) 0) : GermBound t.l t.H v := by
  obtain ⟨c,h⟩ := t.control
  apply GermBound.of_majorant (t.near_H_diff v) (continuous_tipEnv c).continuousAt
  filter_upwards [t.near_band hv,h.outer v] with p hp hh
  exact hh (Ioo_subset_Icc_self hp)

theorem C_germ {v : ℂ} (hv : v.im ∈ Ioo 0 Real.pi) : GermBound t.l t.C v := by
  obtain ⟨c,h⟩ := t.control
  apply GermBound.of_majorant (t.near_C_diff v) (continuous_tipEnv c).continuousAt
  filter_upwards [t.near_band hv,h.inner v] with p hp hh
  exact (hh (Ioo_subset_Icc_self hp)).2.2

theorem Q_upper {v : ℂ} (hv : v.im ∈ Ioo 0 Real.pi) : GermBound t.l t.Q v := by
  obtain ⟨c,h⟩ := t.control
  apply t.hold_Q
  apply GermBound.of_majorant (t.near_P_diff v) (continuous_tipEnv c).continuousAt
  filter_upwards [t.near_band hv,h.inner v] with p hp hh
  exact (hh (Ioo_subset_Icc_self hp)).1

theorem Q_lower {v : ℂ} (hv : v.im ∈ Ioo (-2*Real.pi) (-Real.pi)) :
    GermBound t.l t.Q v := by
  obtain ⟨c,h⟩ := t.control
  have h' : (v+fullTurn).im ∈ Ioo 0 Real.pi := by
    rw [add_im, fullTurn_im]
    constructor <;> linarith [hv.1,hv.2]
  apply t.hold_Q
  apply GermBound.of_majorant (t.near_P_diff v) (continuous_tipEnv c).continuousAt
  filter_upwards [(t.near_up v).eventually (t.near_band h'),
    (t.near_up v).eventually (h.inner _)] with p hp hh
  have hb : ‖t.P p.1 (p.2+fullTurn-fullTurn)‖ ≤ tipEnv c (p.2+fullTurn) :=
    (hh (Ioo_subset_Icc_self hp)).2.1
  rwa [add_sub_cancel_right,tipEnv_add] at hb

theorem Q_cover {v : ℂ} (hv : v ∈ horizontalStrip 0 (tipPeriod.im-Real.pi)) :
    GermBound t.l t.Q v := by
  rcases lt_or_ge v.im Real.pi with h|h
  · exact t.Q_upper ⟨hv.1,h⟩
  have h' : (v-tipPeriod).im ∈ Ioo (-2*Real.pi) (-Real.pi) := by
    rw [sub_im]
    constructor <;> linarith [hv.2,tipPeriod_width.2]
  simpa only [sub_add_cancel] using t.hold_period (t.Q_lower h') t.Q_periodic

theorem profile_cover_bound {c : ℝ} (hc : t.Control c)
    {v : ℂ} (hv : v ∈ horizontalStrip 0 (tipPeriod.im-Real.pi)) :
    ‖t.profile v‖ ≤ (c * Real.exp (tipPeriod.re / 2)) * Real.exp (-v.re/2) := by
  rcases lt_or_ge v.im Real.pi with h|h
  · have hh : ‖t.profile v‖ ≤ tipEnv c v := by
      apply le_of_tendsto (t.lim_P (t.Q_cover hv)).norm
      exact (prod_at_point (hc.inner v)).mono fun _ hi => (hi ⟨hv.1.le,h.le⟩).1
    apply hh.trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.pos.le
      (Real.one_le_exp_iff.mpr (by linarith [tipPeriod_bounds.1.1]))) (Real.exp_pos _).le
  have h' : (v-tipPeriod).im ∈ Ioo (-2*Real.pi) (-Real.pi) := by
    rw [sub_im]
    constructor <;> linarith [hv.2,tipPeriod_width.2]
  have h'' : (v-tipPeriod+fullTurn).im ∈ Icc 0 Real.pi := by
    rw [add_im,fullTurn_im]
    constructor <;> linarith [h'.1,h'.2]
  have he : t.profile (v-tipPeriod) = t.profile v := by
    simpa only [sub_add_cancel] using (t.profile_periodic (v-tipPeriod)).symm
  rw [← he]
  apply le_of_tendsto (t.lim_P (t.Q_lower h')).norm
  filter_upwards [prod_at_point (hc.inner (v-tipPeriod+fullTurn))] with i hi
  have hh : ‖t.P i (v-tipPeriod+fullTurn-fullTurn)‖ ≤ tipEnv c (v-tipPeriod+fullTurn) :=
    (hi h'').2.1
  rw [add_sub_cancel_right, tipEnv_add, tipEnv,sub_re] at hh
  rw [mul_assoc, ← Real.exp_add,show tipPeriod.re/2 + -v.re/2 = -(v.re-tipPeriod.re)/2 by ring]
  exact hh

theorem profile_step (ht : Tendsto t.size t.filt atTop)
    {v : ℂ} (hv : v.im ∈ Ioo 0 Real.pi) :
    t.profile (v + (tipPeriod-fullTurn)) = upperFixedPoint * t.profile v := by
  have h₁ := (t.C_germ hv).tendsto_const.mul (t.power_zero ht hv)
  rw [mul_zero] at h₁
  have hv' : (v-fullTurn).im ∈ Ioo (-2*Real.pi) (-Real.pi) := by
    rw [sub_im, fullTurn_im]
    constructor <;> linarith [hv.1,hv.2]
  have h₂ := (t.lim_P (t.Q_upper hv)).sub ((t.lim_A v).mul (t.lim_P (t.Q_lower hv')))
  have he := tendsto_nhds_unique h₂ (h₁.congr' ((prod_at_point (t.near_power v)).mono
    (fun _ h => t.C_mul h.2)))
  rw [show v + (tipPeriod-fullTurn) = v-fullTurn+tipPeriod by ring, t.profile_periodic,
    sub_eq_zero.mp he, mul_inv_cancel_left₀ upperFixedPoint_spec.ne_zero']

theorem profile_zero (ht : Tendsto t.size t.filt atTop) :
    EqOn t.profile 0 (horizontalStrip 0 (tipPeriod.im-Real.pi)) := by
  obtain ⟨c,h⟩ := t.control
  have htwist := upperFixedPoint_spec.difference_period_twist
  apply twisted_strip_vanish (D := tipPeriod-fullTurn) (m := upperFixedPoint)
    (C := c * Real.exp (tipPeriod.re / 2)) htwist.1 _ upperFixedPoint_spec.ne_zero'
    (fun _ hv => (t.Q_cover hv).analyticAt) _ (fun _ hv => t.profile_cover_bound h hv) htwist.2
  · rw [sub_im,fullTurn_im]
    linarith [Real.pi_pos]
  · intro v hv hw
    have hhi := hw.2
    rw [add_im,sub_im,fullTurn_im] at hhi
    exact t.profile_step ht ⟨hv.1,by linarith⟩

theorem upper_zero (ht : Tendsto t.size t.filt atTop)
    {v : ℂ} (hv : v ∈ horizontalStrip 0 (tipPeriod.im-Real.pi)) :
    Tendsto (fun i => t.P i v) t.filt (𝓝 0) := by
  have he : t.profile v = 0 := t.profile_zero ht hv
  rw [← he]
  exact t.lim_P (t.Q_cover hv)

theorem companion_germ {v : ℂ} (hv : v.im ∈ Ioo (-1) 1) :
    GermBound t.l t.P (v-fullTurn) ∧ t.profile (v-fullTurn) = t.profile (v-fullTurn+tipPeriod) := by
  have hh : v-fullTurn+tipPeriod ∈ horizontalStrip 0 (tipPeriod.im-Real.pi) := by
    simp only [horizontalStrip,mem_setOf_eq,add_im,sub_im,fullTurn_im]
    constructor <;> linarith [hv.1,hv.2,tipPeriod_gap,Real.pi_gt_three]
  have hb := t.hold_period (t.Q_cover hh) (fun i => (t.Q_periodic i).neg)
  rw [← sub_eq_add_neg,add_sub_cancel_right] at hb
  exact ⟨t.hold_P hb,(t.profile_periodic _).symm⟩

theorem companion_zero (ht : Tendsto t.size t.filt atTop)
    {v : ℂ} (hv : v.im ∈ Ioo (-1) 1) :
    Tendsto (fun i => t.P i (v-fullTurn)) t.filt (𝓝 0) := by
  have hh : v-fullTurn+tipPeriod ∈ horizontalStrip 0 (tipPeriod.im-Real.pi) := by
    simp only [horizontalStrip,mem_setOf_eq,add_im,sub_im,fullTurn_im]
    constructor <;> linarith [hv.1,hv.2,tipPeriod_gap,Real.pi_gt_three]
  have hg := t.companion_germ hv
  have h := t.lim_P (t.hold_Q hg.1)
  rw [hg.2, t.profile_zero ht hh] at h
  exact h

end TipZoom
end
end FiniteJulia
