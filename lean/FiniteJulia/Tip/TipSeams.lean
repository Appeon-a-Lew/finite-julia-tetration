import FiniteJulia.Tip.TipWide

/-! Crossing both horizontal seams in the coarse-scale limit. On each
outer collar one component is already controlled in an open interior
chart. The residual quotient is therefore normal across the seam itself. -/

namespace FiniteJulia
open Complex Filter Set Topology
noncomputable section
namespace TipZoom

variable (t : TipZoom)
private theorem A_bound (v : ℂ) :
    ∀ᶠ p in t.near v, ‖t.A p.1 p.2‖ ≤ 1 := by
  apply (t.near_A v).norm.eventually_le_const
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ upperFixedPoint_spec.one_lt

theorem H_shift (i : ℕ) (v : ℂ) :
    t.C i v = t.H i v - t.A i v * t.H i (v-fullTurn) := by
  rw [C,H,H,t.power_sub,sub_div,mul_div_assoc]

private theorem first_seam {v : ℂ} (hy : v.im ∈ Ioo (-1) 1) :
    GermBound t.l t.C v := by
  obtain ⟨c,h⟩ := t.control
  obtain ⟨B,hB⟩ := (t.companion_germ hy).1.prod_bound
  apply GermBound.of_majorant (t.near_C_diff v)
    (b := fun z => tipEnv c z + |B|) ((continuous_tipEnv c).add continuous_const).continuousAt
  have hb : v.im ∈ Ioo (-Real.pi) Real.pi := by
    constructor <;> linarith [hy.1,hy.2,Real.pi_gt_three]
  filter_upwards [t.near_band hb, t.A_bound v, (t.near_down v).eventually hB,
    h.inner v,h.outer v,t.near_chart v] with p hp ha hq hi ho hw
  rcases le_total 0 p.2.im with he | he
  · exact (hi ⟨he,hp.2.le⟩).2.2.trans (le_add_of_nonneg_right (abs_nonneg _))
  have hx : (t.q p.1 p.2).im ∈ Icc (-Real.pi) 0 := by rw [t.q_im]; exact ⟨hp.1.le,he⟩
  have hn : 1 ≤ ‖t.power p.1 p.2‖ := by
    rw [power,norm_pow]
    exact one_le_pow₀ (hw.1.outside hx)
  rw [t.H_shift]
  apply (norm_sub_le _ _).trans
  apply add_le_add (ho ⟨hp.1.le,he⟩)
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) ha).trans
  rw [H,t.power_sub,norm_div]
  exact (div_le_self (norm_nonneg _) hn).trans (hq.trans (le_abs_self _))

private theorem second_seam {v : ℂ} (hy : v.im ∈ Ioo 0 (Real.pi+1)) :
    GermBound t.l t.C v := by
  obtain ⟨c,h⟩ := t.control
  have hc : v ∈ horizontalStrip 0 (tipPeriod.im-Real.pi) :=
    ⟨hy.1, by linarith [hy.2,tipPeriod_gap]⟩
  obtain ⟨B,hB⟩ := (t.hold_P (t.Q_cover hc)).prod_bound
  apply GermBound.of_majorant (t.near_C_diff v)
    (b := fun z => |B| + tipEnv c z) (continuous_const.add (continuous_tipEnv c)).continuousAt
  filter_upwards [t.near_band hy,t.A_bound v,hB,h.inner v,(t.near_down v).eventually
    (h.outer _),(t.near_down v).eventually (t.near_chart _)] with p hp ha hq hi ho hw
  rcases le_total p.2.im Real.pi with he|he
  · exact (hi ⟨hp.1.le,he⟩).2.2.trans (le_add_of_nonneg_left (abs_nonneg _))
  have hx : (p.2-fullTurn).im ∈ Icc (-Real.pi) 0 := by
    rw [sub_im,fullTurn_im]
    constructor <;> linarith [hp.2,Real.pi_gt_three]
  have hn : 1 ≤ ‖t.power p.1 p.2‖ := by
    rw [← t.power_sub, power,norm_pow]
    exact one_le_pow₀ (hw.1.outside (by rw [t.q_im]; exact hx))
  rw [t.H_shift]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [H,norm_div]
    exact (div_le_self (norm_nonneg _) hn).trans (hq.trans (le_abs_self _))
  · rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) ha).trans
    rw [← tipEnv_sub c p.2]
    exact ho hx

theorem C_wide {v : ℂ} (hy : v.im ∈ Ioo (-1) (Real.pi+1)) :
    GermBound t.l t.C v := by
  rcases lt_or_ge 0 v.im with hp|hp
  · exact t.second_seam ⟨hp,hy.2⟩
  · exact t.first_seam ⟨hy.1,by linarith⟩

theorem first_eq (ht : Tendsto t.size t.filt atTop)
    {v : ℂ} (hy : v.im ∈ Ioo (-1) 0) :
    germLim t.l t.C v = germLim t.l t.H v := by
  have hv : v.im ∈ Ioo (-Real.pi) 0 := ⟨by linarith [hy.1, Real.pi_gt_three],hy.2⟩
  have hz : v.im ∈ Ioo (-1) 1 := ⟨hy.1,by linarith [hy.2]⟩
  have h₁ := (t.companion_zero ht hz).mul (t.inv_power_zero ht hv)
  have h₂ := (t.H_germ hv).tendsto_const.sub ((t.lim_A v).mul h₁)
  rw [mul_zero,mul_zero,sub_zero] at h₂
  apply tendsto_nhds_unique (t.first_seam hz).tendsto_const
  apply h₂.congr'
  exact Eventually.of_forall fun i => by simp only [t.H_shift,H,t.power_sub,div_eq_mul_inv]

theorem second_eq (ht : Tendsto t.size t.filt atTop)
    {v : ℂ} (hy : v.im ∈ Ioo Real.pi (Real.pi+1)) :
    germLim t.l t.C v = -upperFixedPoint⁻¹ * germLim t.l t.H (v-fullTurn) := by
  have hv : (v-fullTurn).im ∈ Ioo (-Real.pi) 0 := by
    rw [sub_im,fullTurn_im]
    constructor <;> linarith [hy.1,hy.2,Real.pi_gt_three]
  have hz : v ∈ horizontalStrip 0 (tipPeriod.im-Real.pi) :=
    ⟨Real.pi_pos.trans hy.1,by linarith [hy.2,tipPeriod_gap]⟩
  have h₁ := (t.upper_zero ht hz).mul (t.inv_power_zero ht hv)
  have h₂ := h₁.sub ((t.lim_A v).mul (t.H_germ hv).tendsto_const)
  rw [mul_zero,zero_sub,← neg_mul] at h₂
  apply tendsto_nhds_unique (t.second_seam ⟨hz.1,hy.2⟩).tendsto_const
  apply h₂.congr'
  exact Eventually.of_forall fun i => by simp only [t.H_shift,H,t.power_sub,div_eq_mul_inv]

def sewn (v : ℂ) := if v.im < 0 then germLim t.l t.H v else germLim t.l t.C v

theorem sewn_top (ht : Tendsto t.size t.filt atTop)
    {v : ℂ} (hy : -1 < v.im) : t.sewn v = germLim t.l t.C v := by
  rw [sewn]
  split
  · next h => exact (t.first_eq ht ⟨hy,h⟩).symm
  · rfl

theorem sewn_analytic (ht : Tendsto t.size t.filt atTop) :
    AnalyticOnNhd ℂ t.sewn (horizontalStrip (-Real.pi) (Real.pi+1)) := by
  intro z hz
  rcases lt_or_ge z.im 0 with h|h
  · apply (t.H_germ ⟨hz.1,h⟩).analyticAt.congr
    filter_upwards [continuous_im.continuousAt.tendsto.eventually (gt_mem_nhds h)] with v hv
    exact (if_pos hv).symm
  have h' : -1 < z.im := by linarith
  apply (t.C_wide ⟨h',hz.2⟩).analyticAt.congr
  filter_upwards [continuous_im.continuousAt.tendsto.eventually (lt_mem_nhds h')] with v hv
  exact (t.sewn_top ht hv).symm


theorem norm_H_lim {c : ℝ} (h : t.Control c) {v : ℂ} (hv : v.im ∈ Ioo (-Real.pi) 0) :
    ‖germLim t.l t.H v‖ ≤ tipEnv c v := by
  apply le_of_tendsto (t.H_germ hv).tendsto_const.norm
  exact (prod_at_point (h.outer v)).mono fun _ hi => hi (Ioo_subset_Icc_self hv)

theorem sewn_bound (ht : Tendsto t.size t.filt atTop) {c : ℝ} (h : t.Control c)
    (v : ℂ) (hv : v ∈ horizontalStrip (-Real.pi) (Real.pi+1)) :
    ‖t.sewn v‖ ≤ tipEnv c v := by
  rcases lt_or_ge v.im 0 with hl|hl
  · rw [sewn, if_pos hl]
    exact t.norm_H_lim h ⟨hv.1,hl⟩
  rw [sewn,if_neg hl.not_gt]
  rcases le_or_gt v.im Real.pi with hu|hu
  · have hg := t.C_wide (v := v) ⟨by linarith,hv.2⟩
    apply le_of_tendsto hg.tendsto_const.norm
    exact (prod_at_point (h.inner v)).mono fun _ hi => (hi ⟨hl,hu⟩).2.2
  rw [t.second_eq ht ⟨hu,hv.2⟩,norm_mul,norm_neg,norm_inv]
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_lt_one_of_one_lt₀ upperFixedPoint_spec.one_lt).le).trans
  rw [← tipEnv_sub c v]
  apply t.norm_H_lim h
  rw [sub_im,fullTurn_im]
  constructor <;> linarith [hv.2,Real.pi_gt_three]

theorem sewn_shift (ht : Tendsto t.size t.filt atTop) (v : ℂ)
    (hv : v ∈ horizontalStrip (-Real.pi) (Real.pi+1))
    (hv' : v+fullTurn ∈ horizontalStrip (-Real.pi) (Real.pi+1)) :
    t.sewn (v+fullTurn) = -upperFixedPoint⁻¹ * t.sewn v := by
  have hp := hv'.2
  rw [add_im, fullTurn_im] at hp
  have hl : v.im < 0 := by linarith [Real.pi_gt_three]
  have hu : Real.pi < (v+fullTurn).im := by rw [add_im,fullTurn_im]; linarith [hv.1]
  rw [t.sewn_top ht (by linarith [Real.pi_pos] : -1 < (v+fullTurn).im),
    t.second_eq ht ⟨hu,hv'.2⟩,add_sub_cancel_right,sewn,if_pos hl]

theorem sewn_zero (ht : Tendsto t.size t.filt atTop) :
    EqOn t.sewn 0 (horizontalStrip (-Real.pi) (Real.pi+1)) := by
  obtain ⟨c,hc⟩ := t.control
  have h := upperFixedPoint_spec.full_turn_twist
  exact twisted_strip_vanish (C := c) h.1 (by rw [fullTurn_im]; linarith)
    (neg_ne_zero.mpr (inv_ne_zero upperFixedPoint_spec.ne_zero')) (t.sewn_analytic ht)
    (t.sewn_shift ht) (t.sewn_bound ht hc) h.2

theorem C_zero (ht : Tendsto t.size t.filt atTop)
    {v : ℂ} (hv : v.im ∈ Icc 0 Real.pi) : Tendsto (fun i => t.C i v) t.filt (𝓝 0) := by
  have hl : -1 < v.im := by linarith [hv.1]
  have hu : v.im < Real.pi+1 := by linarith [hv.2]
  have hh := (t.C_wide ⟨hl,hu⟩).tendsto_const
  rw [← t.sewn_top ht hl, t.sewn_zero ht (show v ∈ horizontalStrip (-Real.pi) (Real.pi+1)
    from ⟨by linarith [hv.1,Real.pi_pos],hu⟩)] at hh
  exact hh

theorem jump_zero (ht : Tendsto t.size t.filt atTop)
    {v : ℂ} (hv : v.im ∈ Icc 0 Real.pi) :
    Tendsto (fun i => t.P i v - t.A i v * t.P i (v-fullTurn)) t.filt (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hu := (t.C_zero ht hv).norm
  rw [norm_zero] at hu
  apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) _ hu
  filter_upwards [prod_at_point (t.near_chart v),prod_at_point (t.near_power v)] with i hi hw
  change ‖t.P i v - t.A i v * t.P i (v-fullTurn)‖ ≤ ‖t.C i v‖
  rw [← t.C_mul (i := i) (v := v) hw.2,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [power,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hi.1.inside (by rw [t.q_im]; exact hv))

theorem wide_vanish (ht : Tendsto t.size t.filt atTop)
    {v : ℂ} (hv : v.im ∈ Icc 0 Real.pi) :
    Tendsto (fun i => t.P i v) t.filt (𝓝 0) ∧
    Tendsto (fun i => t.P i (v-fullTurn)) t.filt (𝓝 0) := by
  have hj := t.jump_zero ht hv
  rcases hv.1.eq_or_lt with he|hp
  · have hq := t.companion_zero ht (v := v) ⟨by linarith,by linarith⟩
    have hh := hj.add ((t.lim_A v).mul hq)
    simp only [sub_add_cancel,mul_zero,add_zero] at hh
    exact ⟨hh,hq⟩
  · have hq := t.upper_zero ht (v := v) ⟨hp,by linarith [hv.2,tipPeriod_gap]⟩
    have hh := (hq.sub hj).div (t.lim_A v) (inv_ne_zero upperFixedPoint_spec.ne_zero')
    rw [sub_zero,zero_div] at hh
    refine ⟨hq,hh.congr' (Eventually.of_forall fun i => ?_)⟩
    dsimp only [Pi.div_apply]
    rw [sub_sub_cancel,mul_div_cancel_left₀ _ (show t.A i v ≠ 0 from exp_ne_zero _)]

/-- Both normalized polynomial values vanish on the closed upper band,
with no hypothesis on the rate at which the tip is approached. -/
theorem vanish {v : ℂ} (hv : v.im ∈ Icc 0 Real.pi) :
    Tendsto (fun i => t.P i v) t.filt (𝓝 0) ∧
    Tendsto (fun i => t.P i (v-fullTurn)) t.filt (𝓝 0) := by
  by_cases h : ∃ M : ℝ, ∀ᶠ i in t.filt, t.size i ≤ M
  · obtain ⟨M,hM⟩ := h
    exact ⟨t.layer_vanish hM _,t.layer_vanish hM _⟩
  · apply t.wide_vanish _ hv
    apply tendsto_atTop.mpr
    intro M
    exact (Ultrafilter.eventually_or.mp (Eventually.of_forall fun i =>
      le_total (t.size i) M)).resolve_left fun he => h ⟨M,he⟩

end TipZoom
end
end FiniteJulia
