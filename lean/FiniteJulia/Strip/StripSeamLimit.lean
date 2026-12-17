import FiniteJulia.Strip.SeamReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! The real seam displacement approaches the real part of the fixed point. -/

open Filter Set Topology

namespace FiniteJulia

/-- The reparametrization of the seam is asymptotically a translation. -/
theorem UpperFixed.seamT_sub_tendsto {L : ℂ} (h : UpperFixed L) :
    Tendsto (fun x : ℝ => seamT L.im x - x) atBot (𝓝 L.re) := by
  let b := L.im
  have hb : 0 < b := h.pos
  have hbπ : b < Real.pi := by linarith [h.lt, Real.pi_pos]
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb hbπ
  have hbExp : Real.exp L.re * Real.sin b = b :=
    (Complex.exp_im (x := L)).symm.trans (congrArg Complex.im h.fixed)
  have hsb' : 0 < Real.sinc b := by
    rw [Real.sinc_of_ne_zero hb.ne']
    positivity
  have hsp : Tendsto (seamP b) atBot (𝓝 0) := by
    simpa [seamP] using (Real.tendsto_exp_atBot.const_mul b).div
      (Real.tendsto_exp_atBot.const_add 1) (by norm_num)
  have hsq : Tendsto (seamQ b) atBot (𝓝 b) := by
    simpa [seamQ] using tendsto_const_nhds.div (Real.tendsto_exp_atBot.const_add 1) (by norm_num)
  let f (x : ℝ) := Real.sinc (seamP b x) / Real.sinc (seamQ b x)
  have hlim : Tendsto f atBot (𝓝 (1 / Real.sinc b)) := by
    have hp := Real.continuous_sinc.continuousAt.tendsto.comp hsp
    have hq := Real.continuous_sinc.continuousAt.tendsto.comp hsq
    simpa only [f, Real.sinc_zero, Function.comp_apply] using hp.div hq hsb'.ne'
  have hlog : Real.log (1 / Real.sinc b) = L.re := by
    have heq : 1 / Real.sinc b = Real.exp L.re := by
      rw [Real.sinc_of_ne_zero hb.ne', one_div_div]
      exact (div_eq_iff hsb.ne').mpr hbExp.symm
    rw [heq, Real.log_exp]
  have heq (x : ℝ) : seamT b x - x = Real.log (f x) := by
    have hp := seamP_pos hb x
    have hq := seamQ_pos hb x
    have hsP := Real.sin_pos_of_pos_of_lt_pi hp ((seamP_lt hb x).trans hbπ)
    have hsQ := Real.sin_pos_of_pos_of_lt_pi hq ((seamQ_lt hb x).trans hbπ)
    have hf : 0 < f x := by
      dsimp [f]
      rw [Real.sinc_of_ne_zero hp.ne', Real.sinc_of_ne_zero hq.ne']
      positivity
    have hratio : Real.sin (seamP b x) / Real.sin (seamQ b x) = Real.exp x * f x := by
      rw [← seamP_div_seamQ hb x]
      dsimp [f]
      rw [Real.sinc_of_ne_zero hp.ne', Real.sinc_of_ne_zero hq.ne']
      field_simp
    change Real.log (Real.sin (seamP b x) / Real.sin (seamQ b x)) - x = _
    rw [hratio, Real.log_mul (Real.exp_pos x).ne' hf.ne', Real.log_exp, add_sub_cancel_left]
  have H := (Real.continuousAt_log (by positivity : 1 / Real.sinc b ≠ 0)).tendsto.comp hlim
  rw [hlog] at H
  exact H.congr (fun x => (heq x).symm)

end FiniteJulia
