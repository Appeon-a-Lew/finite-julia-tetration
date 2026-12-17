import FiniteJulia.Welding.StripOscillation
import FiniteJulia.Welding.StripLogStep
import FiniteJulia.Welding.StripExpStep
import FiniteJulia.Welding.StripRepresentatives

/-! One- and two-step returns to the chosen representative of the strip. -/

open Complex Set
open scoped ComplexConjugate

namespace FiniteJulia

private theorem close_coordinates {z w : ℂ} {ε : ℝ} (h : ‖z - w‖ < ε) :
    w.re - ε < z.re ∧ z.re < w.re + ε ∧ w.im - ε < z.im ∧ z.im < w.im + ε := by
  have hr := abs_lt.mp ((abs_re_le_norm (z - w)).trans_lt h)
  have hi := abs_lt.mp ((abs_im_le_norm (z - w)).trans_lt h)
  rw [sub_re] at hr
  rw [sub_im] at hi
  exact ⟨by linarith [hr.1], by linarith [hr.2], by linarith [hi.1], by linarith [hi.2]⟩

private theorem stripBase_period_add (L w : ℂ) :
    stripBase L (w + fullTurn) = stripBase L w := by
  have hphase : stripBaseExp L (w + fullTurn) = stripBaseExp L w := by
    rw [stripBaseExp, stripBaseExp, add_right_comm w fullTurn, exp_add, fullTurn,
      exp_two_pi_mul_I, mul_one]
  simp only [stripBase_formula, hphase]

private theorem stripBase_period_sub (L w : ℂ) :
    stripBase L (w - fullTurn) = stripBase L w := by
  simpa only [sub_add_cancel] using (stripBase_period_add L (w - fullTurn)).symm

private theorem sin_nonpos_of_pi_le_of_le_two_pi {y : ℝ} (hy : Real.pi ≤ y) (hy' : y ≤ 2 * Real.pi) :
    Real.sin y ≤ 0 := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hy)
    (by linarith : y - Real.pi ≤ Real.pi)
  rw [Real.sin_sub_pi] at hs
  exact neg_nonneg.mp hs

private theorem stripBase_norm_lt_of_sin_neg {L w : ℂ} (h : UpperFixed L) (hw : w.re < 0)
    (hs : Real.sin w.im < 0) : ‖stripBase L w‖ < ‖L‖ := by
  have hξ : stripBaseExp L w ≠ 1 := stripBaseExp_ne_one_of_re_neg hw
  have hd := normSq_pos.mpr (sub_ne_zero.mpr hξ.symm)
  have hR : 0 < ‖L‖ := zero_lt_one.trans h.one_lt
  have hh := h.stripBase_norm_square_gap hξ
  have ht : (‖stripBase L w‖^2 - ‖L‖^2) * normSq (1 - stripBaseExp L w) < 0 := by
    rw [hh]
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) h.pos)
      (mul_neg_of_pos_of_neg (mul_pos hR (Real.exp_pos _)) hs)
  have hgap : ‖stripBase L w‖^2 - ‖L‖^2 < 0 := by
    by_contra! hh
    exact ht.not_ge (mul_nonneg hh hd.le)
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_neg.mp hgap)

private theorem stripBase_re_lt_iff_sin_pos {L w : ℂ} (h : UpperFixed L) (hw : w.re < 0) :
    (stripBase L w).re < L.re ↔ 0 < Real.sin (w.im + L.im - Real.pi) := by
  have hξ : stripBaseExp L w ≠ 1 := stripBaseExp_ne_one_of_re_neg hw
  have hd := normSq_pos.mpr (sub_ne_zero.mpr hξ.symm)
  have hform : (stripBase L w).re =
      L.re - 2 * L.im * (stripBaseExp L w).im / normSq (1 - stripBaseExp L w) := by
    rw [stripBase_formula, Complex.div_re, ← add_div]
    field_simp [hd.ne']
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have him : (w + ((L.im : ℂ) - Real.pi) * I).im = w.im + L.im - Real.pi := by
    simp [Complex.mul_im]
    ring
  rw [hform, sub_lt_self_iff, div_pos_iff_of_pos_right hd,
    mul_pos_iff_of_pos_left (mul_pos zero_lt_two h.pos), stripBaseExp, Complex.exp_im, him,
    mul_pos_iff_of_pos_left (Real.exp_pos _)]

private theorem stripBase_ne_zero_of_re_neg {L w : ℂ} (h : UpperFixed L) (hw : w.re < 0) :
    stripBase L w ≠ 0 := by
  have hp : 0 < (stripBase L w).im := h.stripBase_mem_upperPlane hw
  intro hn
  rw [hn, zero_im] at hp
  exact lt_irrefl _ hp

private theorem far_log_step {L u : ℂ} (h : UpperFixed L) (hu : u.re < -(6.5 : ℝ)) :
    ∃ v : ℂ, stripBase L v = log (stripBase L u) ∧ ‖v - (u - L)‖ < 0.03 := by
  have hsmall : Real.exp (-(6.5 : ℝ)) ≤ 0.0016 := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hs := Real.sum_le_exp_of_nonneg (x := (6.5 : ℝ)) (by norm_num) 12
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs ⊢
    linarith
  obtain ⟨v, hv, _, herr⟩ := h.stripBase_log_step_bounds (u := u) (by linarith)
  refine ⟨v, hv, ?_⟩
  have he := (Real.exp_le_exp.mpr hu.le).trans hsmall
  linarith

private theorem strip_return_constants {L : ℂ} (h : UpperFixed L) :
    (0.318 : ℝ) < L.re ∧ L.re < 0.319 ∧
      (1.337 : ℝ) < L.im ∧ L.im < 1.338 ∧ (4.94 : ℝ) < stripWidth L := by
  obtain ⟨ha₁, ha₂, hb₁, hb₂⟩ := h.precise_bounds
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  unfold stripWidth
  linarith [Real.pi_gt_d6]

namespace StripMap

variable {L : ℂ} {F : ℂ → ℂ}

/-- A logarithm step far to the left returns to the chosen half-strip after
one or two steps, with the corresponding image-height separation. -/
theorem log_return_with_angles (h : StripMap L F) (hL : UpperFixed L) {u : ℂ}
    (hu : u ∈ halfStrip L) (hux : u.re < -(6.5 : ℝ)) :
    ((L.im - 0.03 < u.im) ∧ ∃ v ∈ halfStrip L, v.re < 0 ∧
      exp (stripBase L v) = stripBase L u ∧
      0 < stripHeight F u - stripHeight F v ∧ stripHeight F u - stripHeight F v < Real.pi ∧
      v.im ≤ u.im ∧ u.im - v.im ≤ Real.pi ∧ v.re < -(6.5 : ℝ)) ∨
    (∃ v ∈ halfStrip L, v.re < 0 ∧
      exp (stripBase L v) = log (stripBase L u) ∧ exp (exp (stripBase L v)) = stripBase L u ∧
      Real.pi < stripHeight F v - stripHeight F u ∧ stripHeight F v - stripHeight F u < 2 * Real.pi ∧
      3.45 ≤ v.im - u.im ∧ v.im - u.im ≤ 3.8 ∧ v.re < -(6.5 : ℝ)) := by
  obtain ⟨ha₁, ha₂, hb₁, hb₂, hd⟩ := strip_return_constants hL
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  have hzu := stripBase_ne_zero_of_re_neg hL (show u.re < 0 by linarith)
  obtain ⟨s, hsZ, hsClose⟩ := far_log_step hL hux
  obtain ⟨hsx₁, hsx₂, hsy₁, hsy₂⟩ := close_coordinates hsClose
  simp only [sub_re, sub_im] at hsx₁ hsx₂ hsy₁ hsy₂
  have hsx : s.re < -(6.5 : ℝ) := by linarith
  have hsexp : exp (stripBase L s) = stripBase L u := by rw [hsZ, exp_log hzu]
  by_cases hsy : 0 ≤ s.im
  · have hs : s ∈ halfStrip L := ⟨by linarith, hsy, by linarith [hu.2.2]⟩
    refine Or.inl ⟨by linarith, s, hs, by linarith, hsexp, ?_⟩
    obtain ⟨h₀, h₁⟩ := h.height_rise_short hL (halfStrip_subset L hs) (halfStrip_subset L hu)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨h₀, h₁, by linarith only [hsy₂, hb₁], by linarith only [hsy₁, hb₂, hpi], hsx⟩
  have hsy₀ : s.im < 0 := lt_of_not_ge hsy
  have hsn : ‖stripBase L s‖ < ‖L‖ := stripBase_norm_lt_of_sin_neg hL (by linarith)
    (Real.sin_neg_of_neg_of_neg_pi_lt hsy₀ (by linarith [hu.2.1]))
  have hzs : stripBase L s ≠ 0 := stripBase_ne_zero_of_re_neg hL (by linarith)
  obtain ⟨t, htZ, htClose⟩ := far_log_step hL hsx
  obtain ⟨htx₁, htx₂, hty₁, hty₂⟩ := close_coordinates htClose
  simp only [sub_re, sub_im] at htx₁ htx₂ hty₁ hty₂
  let v := t + fullTurn
  have hvx : v.re = t.re := by simp [v]
  have hvy : v.im = t.im + 2 * Real.pi := by simp [v]
  have hvZ : stripBase L v = stripBase L t := stripBase_period_add L t
  have hvx₀ : v.re < 0 := by linarith
  have hvy₀ : 0 ≤ v.im := by linarith [hu.2.1]
  -- The second logarithm lies left of the fixed point, which puts the lifted representative below the top edge.
  have htRe : (stripBase L v).re < L.re := by
    rw [hvZ, htZ, log_re]
    calc
      _ < Real.log ‖L‖ := Real.log_lt_log (norm_pos_iff.mpr hzs) hsn
      _ = _ := by rw [← hL.fixed, Complex.norm_exp, Real.log_exp, hL.fixed]
  have hsin := (stripBase_re_lt_iff_sin_pos hL hvx₀).mp htRe
  have hycap : v.im < stripWidth L := by
    by_contra! hh
    have hl : Real.pi ≤ v.im + L.im - Real.pi := by dsimp only [stripWidth] at hh; linarith
    have hhi : v.im + L.im - Real.pi ≤ 2 * Real.pi := by linarith
    exact hsin.not_ge (sin_nonpos_of_pi_le_of_le_two_pi hl hhi)
  have hv : v ∈ halfStrip L := ⟨hvx₀.le, hvy₀, hycap⟩
  refine Or.inr ⟨v, hv, hvx₀, ?_, ?_, ?_⟩
  · rw [hvZ, htZ, exp_log hzs, hsZ]
  · rw [hvZ, htZ, exp_log hzs, hsexp]
  · have hxlo : 0.45 ≤ u.re - v.re := by linarith only [hvx, hsx₂, htx₂, ha₁]
    have hxhi : u.re - v.re ≤ 0.85 := by linarith only [hvx, hsx₁, htx₁, ha₂]
    have hylo : 3.45 ≤ v.im - u.im := by linarith only [hvy, hsy₁, hty₁, hb₂, hpi]
    have hyhi : v.im - u.im ≤ 3.8 := by linarith only [hvy, hsy₂, hty₂, hb₁, hpi']
    obtain ⟨h₀, h₁⟩ := h.height_drop_long hL (halfStrip_subset L hv) (halfStrip_subset L hu)
      (by linarith only [hux, hxlo]) (by linarith only [hxlo]) (by linarith only [hxhi])
      hylo hyhi hxlo hxhi
    exact ⟨h₀, h₁, hylo, hyhi, by linarith only [hux, hxlo]⟩

theorem log_return_with_height (h : StripMap L F) (hL : UpperFixed L) {u : ℂ}
    (hu : u ∈ halfStrip L) (hux : u.re < -(6.5 : ℝ)) :
    ((L.im - 0.03 < u.im) ∧ ∃ v ∈ halfStrip L, v.re < 0 ∧
      exp (stripBase L v) = stripBase L u ∧
      0 < stripHeight F u - stripHeight F v ∧ stripHeight F u - stripHeight F v < Real.pi) ∨
    (∃ v ∈ halfStrip L, v.re < 0 ∧
      exp (stripBase L v) = log (stripBase L u) ∧ exp (exp (stripBase L v)) = stripBase L u ∧
      Real.pi < stripHeight F v - stripHeight F u ∧ stripHeight F v - stripHeight F u < 2 * Real.pi) :=
  (h.log_return_with_angles hL hu hux).imp
    (fun ⟨hh, v, hv, hx, he, h₀, h₁, _⟩ => ⟨hh, v, hv, hx, he, h₀, h₁⟩)
    (fun ⟨v, hv, hx, hlog, he, h₀, h₁, _⟩ => ⟨v, hv, hx, hlog, he, h₀, h₁⟩)

/-- A logarithm returns to the chosen half-strip after one or two steps. -/
theorem log_return (h : StripMap L F) (hL : UpperFixed L) {u : ℂ}
    (hu : u ∈ halfStrip L) (hux : u.re < -(6.5 : ℝ)) :
    (∃ v ∈ halfStrip L, v.re < 0 ∧ exp (stripBase L v) = stripBase L u ∧
      0 < stripHeight F u - stripHeight F v ∧ stripHeight F u - stripHeight F v < Real.pi) ∨
    (∃ v ∈ halfStrip L, v.re < 0 ∧ exp (exp (stripBase L v)) = stripBase L u ∧
      Real.pi < stripHeight F v - stripHeight F u ∧ stripHeight F v - stripHeight F u < 2 * Real.pi) :=
  (h.log_return_with_height hL hu hux).imp And.right
    (fun ⟨v, hv, hvx, _, he, hheight⟩ => ⟨v, hv, hvx, he, hheight⟩)

/-- An exponential step far to the left returns to the chosen half-strip after
one or two steps, with the corresponding image-height separation. -/
theorem exp_return_with_angles (h : StripMap L F) (hL : UpperFixed L) {u : ℂ}
    (hu : u ∈ halfStrip L) (hux : u.re < -(7 : ℝ)) :
    (∃ v ∈ halfStrip L, v.re < 0 ∧ stripBase L v = exp (stripBase L u) ∧
      0 < stripHeight F v - stripHeight F u ∧ stripHeight F v - stripHeight F u < Real.pi ∧
      u.im ≤ v.im ∧ v.im - u.im ≤ Real.pi) ∨
    (∃ v ∈ halfStrip L, v.re < 0 ∧ stripBase L v = exp (exp (stripBase L u)) ∧
      Real.pi < stripHeight F u - stripHeight F v ∧ stripHeight F u - stripHeight F v < 2 * Real.pi ∧
      3.45 ≤ u.im - v.im ∧ u.im - v.im ≤ 3.8 ∧ v.re < -(4.3 : ℝ)) := by
  obtain ⟨ha₁, ha₂, hb₁, hb₂, hd⟩ := strip_return_constants hL
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  obtain ⟨s, hsZ, hsClose⟩ := hL.strip_exp_step_far (u := u) (by linarith)
  obtain ⟨hsx₁, hsx₂, hsy₁, hsy₂⟩ := close_coordinates hsClose
  simp only [add_re, add_im] at hsx₁ hsx₂ hsy₁ hsy₂
  have hsx : s.re < -(6.5 : ℝ) := by linarith
  by_cases hsy : s.im < stripWidth L
  · have hs : s ∈ halfStrip L := ⟨by linarith, by linarith [hu.2.1], hsy⟩
    refine Or.inl ⟨s, hs, by linarith, hsZ, ?_⟩
    obtain ⟨h₀, h₁⟩ := h.height_rise_short hL (halfStrip_subset L hu) (halfStrip_subset L hs)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨h₀, h₁, by linarith only [hsy₁, hb₁], by linarith only [hsy₂, hb₂, hpi]⟩
  have hsy' : stripWidth L ≤ s.im := le_of_not_gt hsy
  have hsim : s.im < 2 * Real.pi + 0.03 := by
    have hu' : u.im < 2 * Real.pi - L.im := hu.2.2
    linarith
  have hsRe : L.re ≤ (stripBase L s).re := by
    apply le_of_not_gt
    intro hsre
    have hsin := (stripBase_re_lt_iff_sin_pos hL (show s.re < 0 by linarith)).mp hsre
    dsimp only [stripWidth] at hsy'
    exact hsin.not_ge (sin_nonpos_of_pi_le_of_le_two_pi (by linarith) (by linarith))
  obtain ⟨t, htZ, htClose⟩ := hL.strip_exp_step_far hsx
  obtain ⟨htx₁, htx₂, hty₁, hty₂⟩ := close_coordinates htClose
  simp only [add_re, add_im] at htx₁ htx₂ hty₁ hty₂
  let v := t - fullTurn
  have hvx : v.re = t.re := by simp [v]
  have hvy : v.im = t.im - 2 * Real.pi := by simp [v]
  have hvZ : stripBase L v = stripBase L t := stripBase_period_sub L t
  have hvx₀ : v.re < 0 := by linarith
  -- A second exponential outside the critical disk forces the lifted height to reach a full turn.
  have htR : ‖L‖ ≤ ‖stripBase L t‖ := by
    rw [htZ, norm_exp, ← hL.fixed, norm_exp, hL.fixed]
    exact Real.exp_le_exp.mpr hsRe
  have hvy₀ : 0 ≤ v.im := by
    by_contra! hh
    have hthi : t.im < 2 * Real.pi := by linarith
    have htlo : Real.pi < t.im := by linarith
    have hsin : Real.sin t.im < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr htlo)
        (by linarith : t.im - Real.pi < Real.pi)
      rw [Real.sin_sub_pi] at h
      exact neg_pos.mp h
    exact htR.not_gt (stripBase_norm_lt_of_sin_neg hL (by linarith) hsin)
  have hvy₁ : v.im < stripWidth L := by linarith
  have hv : v ∈ halfStrip L := ⟨hvx₀.le, hvy₀, hvy₁⟩
  refine Or.inr ⟨v, hv, hvx₀, ?_, ?_⟩
  · rw [hvZ, htZ, hsZ]
  · have hlo : 3.45 ≤ u.im - v.im := by linarith only [hvy, hsy₂, hty₂, hb₂, hpi]
    have hhi : u.im - v.im ≤ 3.8 := by linarith only [hvy, hsy₁, hty₁, hb₁, hpi']
    have hxlo : 0.45 ≤ v.re - u.re := by linarith only [hvx, hsx₁, htx₁, ha₁]
    have hxhi : v.re - u.re ≤ 0.85 := by linarith only [hvx, hsx₂, htx₂, ha₂]
    obtain ⟨h₀, h₁⟩ := h.height_drop_long hL (halfStrip_subset L hu) (halfStrip_subset L hv)
      (by linarith only [hux]) (by linarith only [hxlo]) (by linarith only [hxhi]) hlo hhi hxlo hxhi
    exact ⟨h₀, h₁, hlo, hhi, by linarith only [hux, hxhi]⟩

theorem exp_return (h : StripMap L F) (hL : UpperFixed L) {u : ℂ}
    (hu : u ∈ halfStrip L) (hux : u.re < -(7 : ℝ)) :
    (∃ v ∈ halfStrip L, v.re < 0 ∧ stripBase L v = exp (stripBase L u) ∧
      0 < stripHeight F v - stripHeight F u ∧ stripHeight F v - stripHeight F u < Real.pi) ∨
    (∃ v ∈ halfStrip L, v.re < 0 ∧ stripBase L v = exp (exp (stripBase L u)) ∧
      Real.pi < stripHeight F u - stripHeight F v ∧ stripHeight F u - stripHeight F v < 2 * Real.pi) :=
  (h.exp_return_with_angles hL hu hux).imp
    (fun ⟨v, hv, hx, he, h₀, h₁, _⟩ => ⟨v, hv, hx, he, h₀, h₁⟩)
    (fun ⟨v, hv, hx, he, h₀, h₁, _⟩ => ⟨v, hv, hx, he, h₀, h₁⟩)

/-- Points of height at most `π` stay in the half-strip under one
exponential step even at the nearer left cutoff. -/
theorem exp_return_below_pi (h : StripMap L F) (hL : UpperFixed L) {u : ℂ}
    (hu : u ∈ halfStrip L) (hux : u.re < -(4.3 : ℝ)) (huy : u.im ≤ Real.pi) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧ stripBase L v = exp (stripBase L u) ∧
      0 < stripHeight F v - stripHeight F u ∧ stripHeight F v - stripHeight F u < Real.pi := by
  obtain ⟨ha₁, ha₂, hb₁, hb₂, hd⟩ := strip_return_constants hL
  have hpi' := Real.pi_lt_d6
  obtain ⟨v, hvZ, hvClose⟩ := hL.strip_exp_step (u := u) (by linarith)
  obtain ⟨hvx₁, hvx₂, hvy₁, hvy₂⟩ := close_coordinates hvClose
  simp only [add_re, add_im] at hvx₁ hvx₂ hvy₁ hvy₂
  have hv : v ∈ halfStrip L := ⟨by linarith, by linarith [hu.2.1], by linarith⟩
  refine ⟨v, hv, by linarith, hvZ, ?_⟩
  exact h.height_rise_short hL (halfStrip_subset L hu) (halfStrip_subset L hv)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem exp_return_low (h : StripMap L F) (hL : UpperFixed L) {u : ℂ}
    (hu : u ∈ halfStrip L) (hux : u.re < -(4.3 : ℝ)) (huy : u.im ≤ Real.pi - L.im) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧ stripBase L v = exp (stripBase L u) ∧
      0 < stripHeight F v - stripHeight F u ∧ stripHeight F v - stripHeight F u < Real.pi :=
  h.exp_return_below_pi hL hu hux (by linarith only [huy, hL.pos])

end StripMap

end FiniteJulia
