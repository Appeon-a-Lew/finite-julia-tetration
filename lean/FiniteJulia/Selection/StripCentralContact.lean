import FiniteJulia.Selection.StripExpCancellation
import FiniteJulia.Welding.StripOscillation

/-! Strict interior returns for the lower arc and the upper arc with
a base representative above height `π`. -/

namespace FiniteJulia

open Complex Set

private theorem coord_exp_close {L u v : ℂ} (hv : ‖v - (u + L)‖ < 0.25) :
    u.re + L.re - 0.25 < v.re ∧ v.re < u.re + L.re + 0.25 ∧
    u.im + L.im - 0.25 < v.im ∧ v.im < u.im + L.im + 0.25 := by
  have hr := abs_lt.mp ((abs_re_le_norm _).trans_lt hv)
  have hi := abs_lt.mp ((abs_im_le_norm _).trans_lt hv)
  simp only [sub_re, sub_im, add_re, add_im] at hr hi
  exact ⟨by linarith only [hr.1], by linarith only [hr.2],
    by linarith only [hi.1], by linarith only [hi.2]⟩

theorem StripMap.central_exp_returns_with_angle {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {u : ℂ} (hu : u ∈ halfStrip L) (hx : u.re < 0)
    (hm : stripHeight F u = stripMid L F) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧
      stripMid L F < stripHeight F v ∧ stripHeight F v < stripMid L F + Real.pi ∧
      stripBase L v = exp (stripBase L u) ∧ u.im ≤ v.im ∧ v.im - u.im ≤ Real.pi := by
  have hmid := h.height_mid_geometry hL (halfStrip_subset L hu) hm
  by_cases hfar : u.re ≤ -(2.2 : ℝ)
  · obtain ⟨v, he, hv⟩ := hL.strip_exp_step_moderate hfar
    obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := coord_exp_close hv
    have hvx : v.re < 0 := by linarith only [hfar, hx₂, hL.precise_bounds.2.1]
    have hv : v ∈ halfStrip L := by
      refine ⟨hvx.le, ?_, ?_⟩
      · linarith only [hu.2.1, hy₁, hL.precise_bounds.2.2.1]
      · unfold stripWidth
        linarith only [hy₂, hmid.1, Real.pi_gt_d6, hL.precise_bounds.2.2.2]
    have hz := h.height_rise_moderate hL (halfStrip_subset L hu) (halfStrip_subset L hv)
      (by linarith only [hfar]) (by linarith only [hx₁, hL.precise_bounds.1])
      (by linarith only [hx₂, hL.precise_bounds.2.1])
      (by linarith only [hy₁, hL.precise_bounds.2.2.1])
      (by linarith only [hy₂, hL.precise_bounds.2.2.2])
    exact ⟨v, hv, hvx, by linarith only [hz.1, hm], by linarith only [hz.2, hm], he,
      by linarith only [hy₁, hL.precise_bounds.2.2.1],
      by linarith only [hy₂, hL.precise_bounds.2.2.2, Real.pi_gt_three]⟩
  · have hiy := hmid.2.resolve_right (fun he => hfar (by linarith only [he]))
    obtain ⟨v, hv, hvx, h₀, h₁, he, hvπ⟩ :=
      h.central_exp_returns_near_with_angle hL hu (le_of_not_ge hfar) hx hm hiy
    exact ⟨v, hv, hvx, h₀, h₁, he, hmid.1.trans hvπ.le, by
      have ht := hv.2.2
      unfold stripWidth at ht
      linarith only [ht, hiy]⟩

theorem StripMap.central_exp_returns {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {u : ℂ} (hu : u ∈ halfStrip L) (hx : u.re < 0)
    (hm : stripHeight F u = stripMid L F) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧
      stripMid L F < stripHeight F v ∧ stripHeight F v < stripMid L F + Real.pi ∧
      stripBase L v = exp (stripBase L u) := by
  obtain ⟨v, hv, hvx, h₀, h₁, he, _⟩ := h.central_exp_returns_with_angle hL hu hx hm
  exact ⟨v, hv, hvx, h₀, h₁, he⟩

private theorem stripBase_inj_of_branch {L u s : ℂ} (hL : UpperFixed L)
    (hu : u.re < 0) (hs : s.re < 0)
    (hy₁ : Real.pi - L.im ≤ u.im) (hy₂ : u.im < 3 * Real.pi - L.im)
    (hs₁ : Real.pi - L.im ≤ s.im) (hs₂ : s.im < 3 * Real.pi - L.im)
    (he : stripBase L s = stripBase L u) : s = u := by
  have ht := congrArg (stripCayley L) he
  rw [hL.stripCayley_stripBase (stripBaseExp_ne_one_of_re_neg hs),
    hL.stripCayley_stripBase (stripBaseExp_ne_one_of_re_neg hu)] at ht
  unfold stripBaseExp at ht
  have hcoord (z : ℂ) (h₁ : Real.pi - L.im ≤ z.im) (h₂ : z.im < 3 * Real.pi - L.im) :
      (z + ((L.im : ℂ) - Real.pi) * I).im ∈ Ico 0 (0 + 2 * Real.pi) := by
    simp only [add_im, mul_I_im, sub_re, ofReal_re, zero_add, mem_Ico]
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  exact add_right_cancel ((exp_injOn_im_Ico 0) (hcoord s hs₁ hs₂) (hcoord u hy₁ hy₂) ht)

theorem StripMap.central_log_returns_high_with_angle {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {u : ℂ} (hu : u ∈ halfStrip L)
    (hm : stripHeight F u = stripMid L F + Real.pi) (hy : Real.pi < u.im) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧ stripMid L F < stripHeight F v ∧
      stripHeight F v < stripMid L F + Real.pi ∧ exp (stripBase L v) = stripBase L u ∧
      v.im ≤ u.im ∧ u.im - v.im ≤ Real.pi ∧ v.re ≤ -(2.2 : ℝ) := by
  have hx : u.re < -(2.2 : ℝ) := by
    linarith only [h.height_top_bound_sharp hL hu, h.mid_top_gap hL, hm]
  have hux : u.re < 0 := by linarith only [hx]
  let z := stripBase L u
  have hzI : 0 < z.im := stripBase_is_upper hL hux
  have hz₀ : z ≠ 0 := fun he => by simp [he] at hzI
  have hzN : ‖z‖ < ‖L‖ := (hL.stripBase_norm_lt_iff hu.2.1 hu.2.2.le
    (stripBaseExp_ne_one_of_re_neg hux)).mpr hy
  have hzLog : (log z).re < L.re := by
    have hh := Real.log_lt_log (norm_pos_iff.mpr hz₀) hzN
    rw [← congrArg norm hL.fixed, norm_exp, Real.log_exp] at hh
    simpa only [log_re] using hh
  obtain ⟨v, hv, hvx, hvy, hvz⟩ := hL.exists_left_upper_representative hzLog
    (log_mapsTo_upperPlane hzI)
  have hr : v.re ≤ u.re := by
    have hh := hL.cayley_log_norm_le hzI
    change ‖stripCayley L (log z)‖ ≤ ‖stripCayley L z‖ at hh
    rw [← hvz, show z = stripBase L u from rfl,
      hL.stripCayley_stripBase (stripBaseExp_ne_one_of_re_neg hvx),
      hL.stripCayley_stripBase (stripBaseExp_ne_one_of_re_neg hux),
      stripBaseExp_norm, stripBaseExp_norm] at hh
    exact Real.exp_le_exp.mp hh
  obtain ⟨s, hse, hs⟩ := hL.strip_exp_step_moderate (hr.trans hx.le)
  obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := coord_exp_close hs
  have hsx : s.re < 0 := by linarith only [hr, hx, hx₂, hL.precise_bounds.2.1]
  have hsEq : stripBase L s = stripBase L u := by rw [hse, hvz, exp_log hz₀]
  have hcap : u.im < 2 * Real.pi - L.im := hu.2.2
  have hvCap : v.im < 2 * Real.pi - L.im := hv.2.2
  have hsu : s = u := stripBase_inj_of_branch hL hux hsx
    (by linarith only [hy, hL.pos]) (by linarith only [hcap, Real.pi_pos])
    (by linarith only [hvy, hy₁, hL.precise_bounds.2.2.1])
    (by linarith only [hvCap, hy₂, hL.precise_bounds.2.2.2, Real.pi_gt_d6]) hsEq
  rw [hsu] at hx₁ hx₂ hy₁ hy₂
  have hg := h.height_rise_moderate hL (halfStrip_subset L hv) (halfStrip_subset L hu)
    (by linarith only [hr, hx]) hr (by linarith only [hx₂, hL.precise_bounds.2.1])
    (by linarith only [hy₁, hL.precise_bounds.2.2.1])
    (by linarith only [hy₂, hL.precise_bounds.2.2.2])
  exact ⟨v, hv, hvx, by linarith only [hg.2, hm], by linarith only [hg.1, hm],
    by rw [hvz, exp_log hz₀], by linarith only [hy₁, hL.precise_bounds.2.2.1],
    by linarith only [hy₂, hL.precise_bounds.2.2.2, Real.pi_gt_three], hr.trans hx.le⟩


theorem StripMap.central_log_returns_high {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {u : ℂ} (hu : u ∈ halfStrip L)
    (hm : stripHeight F u = stripMid L F + Real.pi) (hy : Real.pi < u.im) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧ stripMid L F < stripHeight F v ∧
      stripHeight F v < stripMid L F + Real.pi ∧ exp (stripBase L v) = stripBase L u := by
  obtain ⟨v, hv, hvx, h₀, h₁, he, _⟩ := h.central_log_returns_high_with_angle hL hu hm hy
  exact ⟨v, hv, hvx, h₀, h₁, he⟩

end FiniteJulia
