import FiniteJulia.Kneser.KoenigsField
import FiniteJulia.Growth.LogContraction
import FiniteJulia.Systems.JuliaJets

/-! Stability of the local Julia equation at the repelling fixed point.
Subtracting its value and the multiple of the Koenigs field with the
same derivative makes the error quadratic. The logarithm then contracts
the error by a factor strictly smaller than one. -/

namespace FiniteJulia
open Complex Metric Set
noncomputable section

private theorem upper_nonzero {z : ℂ} (hz : z ∈ upperPlane) : z ≠ 0 :=
  slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hz)))

private theorem defect_log (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ upperPlane) :
    f z - z * f (log z) = z * residual f (log z) := by
  rw [residual, exp_neg,exp_log (upper_nonzero hz), mul_sub, ← mul_assoc,
    mul_inv_cancel₀ (upper_nonzero hz), one_mul]

private theorem field_stability_bound {L : ℂ} (h : UpperFixed L)
    {G : ℂ → ℂ} (hg : AnalyticOnNhd ℂ G upperPlane)
    (hg0 : G L = 0) (hg1 : deriv G L = 1)
    (hlog : ∀ z ∈ upperPlane, G z = z * G (log z))
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (hq1 : q < 1)
    (hc : (‖L‖ + r) * q^2 < 1)
    (ht : ∀ z ∈ closedBall L r, z ∈ upperPlane ∧ ‖log z - L‖ ≤ q * ‖z-L‖)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall L r))
    {ε : ℝ}  (hb : ∀ z ∈ closedBall L r, ‖residual f z‖ ≤ ε)
    {z : ℂ} (hz : z ∈ closedBall L r) :
    ‖f z - deriv f L * G z‖ ≤
      (((‖L‖+r)+ (‖L‖+r+1)*(‖L‖/‖1-L‖)) / (1-(‖L‖+r)*q^2) +
        ‖L‖/‖1-L‖)*ε := by
  have hL : L ∈ upperPlane := h.pos
  have hLr : L ∈ closedBall L r := mem_closedBall_self hr.le
  have h1 : 0 < ‖1-L‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro he
    have hh := h.one_lt
    rw [← he,norm_one] at hh
    exact lt_irrefl _ hh))
  have h0 : ‖f L‖ ≤ ‖L‖/‖1-L‖ * ε := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h1,mul_comm,← norm_mul,sub_mul,one_mul]
    have hd := defect_log f hL
    rw [h.log_fixed] at hd
    rw [hd,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb L hLr) (norm_nonneg _)
  let D (z : ℂ) := f z - deriv f L * G z - f L
  have hD : AnalyticOnNhd ℂ D (closedBall L r) := by
    intro w hw
    exact ((hf w hw).sub (analyticAt_const.fun_mul (hg w (ht w hw).1))).sub analyticAt_const
  have hD0 : D L = 0 := by simp [D,hg0]
  have hDd : deriv D L = 0 := by
    have hd := (((hf L hLr).differentiableAt.hasDerivAt.sub
      ((hg L hL).differentiableAt.hasDerivAt.const_mul (deriv f L))).sub_const (f L))
    exact hd.deriv.trans (by simp [hg1])
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall L r).exists_isMaxOn ⟨L,hLr⟩
    hD.continuousOn.norm
  have hm (x : ℂ) (hx : x ∈ closedBall L r) : ‖D x‖ ≤ ‖D w‖ := hmax hx
  have hw' := (ht w hw).1
  have hwl : ‖log w - L‖ ≤ q * r := (ht w hw).2.trans (mul_le_mul_of_nonneg_left
    (by simpa only [mem_closedBall,dist_eq_norm] using hw) hq.le)
  have hwr : log w ∈ closedBall L r := by
    rw [mem_closedBall,dist_eq_norm]
    exact hwl.trans (mul_le_of_le_one_left hr.le hq1.le)
  have hws : ‖D (log w)‖ ≤ ‖D w‖ * q^2 :=
    (quadratic_schwarz hr hD hD0 hDd hm _ hwr).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        ((div_le_iff₀ hr).mpr hwl) _) (norm_nonneg _))
  have hw0 : ‖w‖ ≤ ‖L‖ + r := by
    rw [add_comm]
    exact (norm_le_norm_sub_add w L).trans (add_le_add_right
      (by simpa only [mem_closedBall,dist_eq_norm] using hw) _)
  have hidentity : D w = w * D (log w) + w * residual f (log w) + (w-1) * f L := by
    unfold D
    rw [← defect_log f hw',hlog w hw']
    ring
  have hDb : ‖D w‖ ≤ ((‖L‖+r)+(‖L‖+r+1)*(‖L‖/‖1-L‖))/(1-(‖L‖+r)*q^2)*ε := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hc)]
    have hineq : ‖D w‖ ≤ (‖L‖+r)*(‖D w‖*q^2) + (‖L‖+r)*ε +
        (‖L‖+r+1)*(‖L‖/‖1-L‖ * ε) := by
      nth_rw 1 [hidentity]
      apply (norm_add_le _ _).trans
      apply add_le_add ((norm_add_le _ _).trans ?_)
      · rw [norm_mul]
        exact mul_le_mul ((norm_sub_le _ _).trans (by rw [norm_one]; gcongr)) h0
          (norm_nonneg _) (by positivity)
      · rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul hw0 hws (norm_nonneg _) (by positivity))
          (mul_le_mul hw0 (hb _ hwr) (norm_nonneg _) (by positivity))
    linarith
  rw [add_mul]
  exact (norm_le_norm_sub_add _ (f L)).trans (add_le_add ((hm z hz).trans hDb) h0)

/-- On a sufficiently small fixed disk, the sup error from the normalized
Koenigs field is bounded linearly by the sup residual on the same disk. -/
theorem UpperFixed.field_stability {L : ℂ} (h : UpperFixed L)
    {G : ℂ → ℂ} (hg : AnalyticOnNhd ℂ G upperPlane)
    (hg0 : G L = 0) (hg1 : deriv G L = 1)
    (hlog : ∀ z ∈ upperPlane, G z = z * G (log z))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ δ ∧ 0 < C ∧ closedBall L r ⊆ upperPlane ∧
      ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f (closedBall L r) →
      ∀ {ε : ℝ}, 0 ≤ ε → (∀ z ∈ closedBall L r, ‖residual f z‖ ≤ ε) →
      ∀ z ∈ closedBall L r, ‖f z - deriv f L * G z‖ ≤ C * ε := by
  obtain ⟨q,s,hq,hq1,hs,hc,ht⟩ := h.log_contraction
  let r := min s δ
  have hr : 0 < r := lt_min hs hδ
  have hrs : r ≤ s := min_le_left _ _
  have hcr : (‖L‖+r)*q^2 < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)) hc
  have htr := fun z (hz : z ∈ closedBall L r) => ht z (closedBall_subset_closedBall hrs hz)
  have hp := sub_pos.mpr hcr
  refine ⟨r,(((‖L‖+r)+(‖L‖+r+1)*(‖L‖/‖1-L‖))/(1-(‖L‖+r)*q^2)+ ‖L‖/‖1-L‖),
    hr,min_le_right _ _,by positivity,fun z hz => (htr z hz).1,?_⟩
  intro f hf ε _ hb z hz
  exact field_stability_bound h hg hg0 hg1 hlog hr hq hq1 hcr htr hf hb hz

end
end FiniteJulia
