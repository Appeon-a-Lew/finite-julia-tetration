import FiniteJulia.Selection.StripBranchReal
import FiniteJulia.Selection.StripLowContact

/-! Changes in the displacement logarithm under returns to the chosen
strip representative. -/

namespace FiniteJulia

open Complex Set
open scoped ComplexConjugate

private theorem UpperFixed.base_near_tip_far {L u : ℂ} (hL : UpperFixed L)
    (hu : u.re < -(4.3 : ℝ)) : ‖stripBase L u - L‖ < 0.04 := by
  have hξ := stripBaseExp_ne_one_of_re_neg (L := L) (show u.re < 0 by linarith only [hu])
  have ht : ‖stripBaseExp L u‖ < 0.014 := by
    rw [stripBaseExp_norm]
    exact ((Real.exp_lt_exp.mpr hu).trans (by linarith only [exp_neg_430_lt]))
  have hden : 0.986 < ‖1 - stripBaseExp L u‖ := by
    have hh := norm_le_norm_sub_add (1 : ℂ) (stripBaseExp L u)
    rw [norm_one] at hh
    linarith only [hh, ht]
  rw [stripBase_sub_fixed hξ, norm_div, norm_mul, sub_conj_fixed_norm, abs_of_pos hL.pos]
  rw [div_lt_iff₀ (by linarith only [hden] : 0 < ‖1 - stripBaseExp L u‖)]
  have hp := mul_le_mul (by linarith only [hL.im_bounds.2] : 2 * L.im ≤ 2.68)
    ht.le (norm_nonneg _) (by norm_num)
  linarith only [hp, hden]

private theorem UpperFixed.base_far_geometry {L u : ℂ} (hL : UpperFixed L)
    (hu : u.re < -(4.3 : ℝ)) :
    ((stripBase L u).im ∈ Ioo 0 Real.pi) ∧ 0 < (stripBase L u).re := by
  have h := hL.base_near_tip_far hu
  have hi := abs_lt.mp ((abs_im_le_norm _).trans_lt h)
  have hr := abs_lt.mp ((abs_re_le_norm _).trans_lt h)
  simp only [sub_im] at hi
  simp only [sub_re] at hr
  exact ⟨⟨by linarith only [hi.1, hL.im_bounds.1], by linarith only [hi.2, hL.im_bounds.2, Real.pi_gt_three]⟩,
    by linarith only [hr.1, hL.precise_bounds.1]⟩

theorem UpperFixed.baseDisplacementLog_double_wrapped {L u v : ℂ} (hL : UpperFixed L)
    (hu : u.re < -(6.5 : ℝ)) (hv : v.re < -(4.3 : ℝ))
    (hy₀ : 3.45 ≤ u.im - v.im) (hy₁ : u.im - v.im ≤ 3.8)
    (he : stripBase L v = exp (exp (stripBase L u))) :
    baseDisplacementLog L u = baseDisplacementLog L v + logSlope L (stripBase L v) +
      logSlope L (exp (stripBase L u)) + fullTurn := by
  let z := stripBase L u
  let w := exp z
  obtain ⟨s, hs, hsd⟩ := hL.strip_exp_step (u := u) (by linarith only [hu])
  have hsr := (re_le_norm _).trans_lt hsd
  simp only [sub_re, add_re] at hsr
  have hsx : s.re < -(4.3 : ℝ) := by linarith only [hsr, hu, hL.precise_bounds.2.1]
  have hu' : u.re < -(4.3 : ℝ) := by linarith only [hu]
  have hu₀ : u.re < 0 := by linarith only [hu]
  have hv₀ : v.re < 0 := by linarith only [hv]
  have hnu := stripBaseExp_ne_one_of_re_neg (L := L) hu₀
  have hnv := stripBaseExp_ne_one_of_re_neg (L := L) hv₀
  obtain ⟨hzi, _⟩ := hL.base_far_geometry hu'
  obtain ⟨hwi, hwr⟩ := hL.base_far_geometry hsx
  change stripBase L s = w at hs
  rw [hs] at hwi hwr
  obtain ⟨hvi, hvr⟩ := hL.base_far_geometry hv
  have hws := mem_slitPlane_iff.mpr (Or.inl hwr)
  have hvs := mem_slitPlane_iff.mpr (Or.inl hvr)
  have hS₁ := hL.exp_logSlope_mul_sub hwi.1.le hws
  have hS₂ := hL.exp_logSlope_mul_sub hvi.1.le hvs
  change exp (logSlope L w) * (w - L) = log (exp z) - L at hS₁
  rw [log_exp (by linarith only [hzi.1, Real.pi_pos]) hzi.2.le] at hS₁
  have hL₂ : log (stripBase L v) = w := by
    rw [he, log_exp (by linarith only [hwi.1, Real.pi_pos]) hwi.2.le]
  rw [hL₂] at hS₂
  have hExp : exp (baseDisplacementLog L u) =
      exp (baseDisplacementLog L v + logSlope L (stripBase L v) + logSlope L w) := by
    rw [exp_add, exp_add, hL.exp_baseDisplacementLog hnu, hL.exp_baseDisplacementLog hnv,
      mul_comm (stripBase L v - L), hS₂, mul_comm, hS₁]
  have hD := baseDisplacementLog_im_difference hu₀.le hv₀.le hnu hnv
  simp only [sub_im] at hD
  have h₁ := hL.logSlope_im hwi.1.le hws
  have h₂ := hL.logSlope_im hvi.1.le hvs
  have h₁' := hL.logSlope_im_gt_neg_half hwr
  have h₂' := hL.logSlope_im_gt_neg_half hvr
  apply eq_add_turn_of_exp_eq_of_im_sub_bounds hExp
  · simp only [add_im]
    linarith only [hD.2, hy₀, h₁.2, h₂.2, Real.pi_lt_d6]
  · simp only [add_im]
    linarith only [hD.1, hy₁, h₁', h₂', Real.pi_gt_three]

theorem turnLog_double_wrapped {L u v : ℂ} {n : ℕ}
    (he : stripBase L v = exp (exp (stripBase L u)))
    (hl : baseDisplacementLog L u = baseDisplacementLog L v + logSlope L (stripBase L v) +
      logSlope L (exp (stripBase L u)) + fullTurn) :
    turnLog L (n + 2) u = turnLog L (n + 1) v + logSlope L (exp^[n] (stripBase L v)) := by
  have hh := advanceLog_succ_end L n (exp (stripBase L u))
  rw [advanceLog, Function.iterate_succ_apply, ← he] at hh
  simp only [turnLog, advanceLog, Nat.cast_add, Nat.cast_one, hl]
  linear_combination hh

theorem UpperFixed.turnLog_low_double {L u v : ℂ} (hL : UpperFixed L)
    (hu : u ∈ halfStrip L) (hu₀ : u.re < 0) (huy : u.im ≤ 0.71)
    (hv : v ∈ halfStrip L) (hv₀ : v.re < 0) (hvy : Real.pi < v.im)
    (he : exp (stripBase L v) = log (stripBase L u)) :
    turnLog L 1 v = turnLog L 0 u + logSlope L (log (stripBase L u)) := by
  let z := stripBase L u
  let w := log z
  have hnu := stripBaseExp_ne_one_of_re_neg (L := L) hu₀
  have hnv := stripBaseExp_ne_one_of_re_neg (L := L) hv₀
  have hzi := stripBase_is_upper hL hu₀
  have hwi := log_mapsTo_upperPlane hzi
  have hzN : ‖L‖ ≤ ‖z‖ := by
    by_contra! hh
    have hn := (hL.stripBase_norm_lt_iff hu.2.1 hu.2.2.le hnu).mp hh
    linarith only [hn, huy, Real.pi_gt_three]
  have hzr : L.re ≤ z.re := by
    by_contra! hh
    have hn := ((hL.stripBase_re_lt_iff hu.2.1 hu.2.2.le hnu).mp hh).1
    linarith only [hn, huy, hL.lt, Real.pi_gt_three]
  have hwr : L.re ≤ w.re := by
    have hh := Real.log_le_log (zero_lt_one.trans hL.one_lt) hzN
    rw [← congrArg norm hL.fixed, norm_exp, Real.log_exp] at hh
    simpa only [w, log_re] using hh
  have hzs := mem_slitPlane_iff.mpr (Or.inl (hL.re_pos.trans_le hzr))
  have hws := mem_slitPlane_iff.mpr (Or.inl (hL.re_pos.trans_le hwr))
  have hvs := stripBase_is_upper hL hv₀
  have hvl := (im_le_norm _).trans_lt ((hL.stripBase_norm_lt_iff hv.2.1 hv.2.2.le
    hnv).mpr hvy)
  have hVlog : log w = stripBase L v := by
    change log (log (stripBase L u)) = _
    rw [← he, log_exp (by linarith only [hvs, Real.pi_pos])
      (by linarith only [hvl, hL.radius_lt_eleven_eighths, Real.pi_gt_three])]
  have hEx₁ := hL.exp_logSlope_mul_sub hzi.le hzs
  have hEx₂ := hL.exp_logSlope_mul_sub hwi.le hws
  rw [hVlog] at hEx₂
  have hExp : exp (baseDisplacementLog L v) =
      exp (baseDisplacementLog L u + logSlope L z + logSlope L w) := by
    rw [exp_add, exp_add, hL.exp_baseDisplacementLog hnv, hL.exp_baseDisplacementLog hnu,
      mul_comm (z - L), hEx₁, mul_comm, hEx₂]
  have hg := baseDisplacementLog_im_difference hu₀.le hv₀.le hnu hnv
  have hvy₂ : v.im < 2 * Real.pi - L.im := hv.2.2
  have hphase₁ := hL.logSlope_im hzi.le hzs
  have hphase₂ := hL.logSlope_im hwi.le hws
  have hphase₁' := hL.logSlope_im_gt_neg_half (hL.re_pos.trans_le hzr)
  have hphase₂' := hL.logSlope_im_gt_neg_half (hL.re_pos.trans_le hwr)
  have harg (p : ℂ) :
      (stripBaseExp L p).im = Real.exp p.re * Real.sin (p.im + L.im - Real.pi) := by
    unfold stripBaseExp
    rw [exp_im]
    simp only [add_re, mul_I_re, sub_im, ofReal_im, sub_self, neg_zero, add_zero,
      add_im, mul_I_im, sub_re, ofReal_re]
    rw [← add_sub_assoc]
  have huT : (1 - stripBaseExp L u).im ≥ 0 := by
    rw [sub_im, one_im, zero_sub, harg]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith only [huy, hL.lt, Real.pi_gt_three])
        (by linarith only [hu.2.1, hL.pos])))
  have hvT : (1 - stripBaseExp L v).im < 0 := by
    rw [sub_im, one_im, zero_sub, harg, neg_lt_zero]
    exact mul_pos (Real.exp_pos _)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hvy, hL.pos])
        (by linarith only [hvy₂]))
  have huA := arg_nonneg_iff.mpr huT
  have hvA := lt_of_not_ge (fun hh => hvT.not_ge (arg_nonneg_iff.mp hh))
  have hgt : (baseDisplacementLog L u).im < (baseDisplacementLog L v).im := by
    simp only [baseDisplacementLog, sub_im, add_im, mul_I_im, sub_re, ofReal_re, log_im]
    linarith only [huy, hvy, huA, hvA, Real.pi_gt_three]
  have hB : baseDisplacementLog L v =
      (baseDisplacementLog L u + logSlope L z + logSlope L w) + fullTurn := by
    apply eq_add_turn_of_exp_eq_of_im_sub_bounds hExp
    · simp only [add_im]
      linarith only [hgt, hphase₁.2, hphase₂.2]
    · simp only [add_im, sub_im] at hg ⊢
      linarith only [hg.2, hphase₁', hphase₂', hvy₂, hL.pos, hu.2.1]
  norm_num [turnLog, advanceLog]
  change baseDisplacementLog L v - fullTurn = baseDisplacementLog L u + logSlope L z + logSlope L w
  rw [hB, add_sub_cancel_right]

end FiniteJulia
