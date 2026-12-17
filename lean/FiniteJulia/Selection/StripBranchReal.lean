import FiniteJulia.Selection.StripBranchGerm

/-! The branch on the real diameter uses the principal logarithm. -/

namespace FiniteJulia

open Complex Set
open scoped ComplexConjugate

private theorem log_eq_of_negative_im {r z : ℂ} (he : exp r = z)
    (hr : r.im ∈ Ioo (-2 * Real.pi) 0) (hz : z.im < 0) :
    r = log z := by
  have hs : Real.sin r.im < 0 := by
    rw [← he, exp_im] at hz
    exact (mul_neg_iff.mp hz).resolve_right (fun hh => (Real.exp_pos _).not_gt hh.1) |>.2
  have hp : -Real.pi < r.im := by
    by_contra! h
    have hg := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ r.im + 2 * Real.pi by
      linarith only [hr.1]) (show r.im + 2 * Real.pi ≤ Real.pi by linarith only [h])
    rw [Real.sin_add_two_pi] at hg
    exact hs.not_ge hg
  rw [← he, log_exp hp (by linarith only [hr.2, Real.pi_pos])]

private theorem base_log_angle_bounds {L u : ℂ} (hL : UpperFixed L)
    (hu : u.re ≤ 0) (hne : stripBaseExp L u ≠ 1) :
    u.im + L.im - Real.pi < (baseDisplacementLog L u).im ∧
      (baseDisplacementLog L u).im < u.im + L.im := by
  have ha := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_baseExp_re_pos hu hne)))
  simp only [baseDisplacementLog, sub_im, add_im, log_fixed_difference_im hL, mul_I_im,
    sub_re, ofReal_re, log_im]
  exact ⟨by linarith only [ha.2], by linarith only [ha.1]⟩

theorem StripMap.lift_log_real {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F) (hL : UpperFixed L)
    {q : ℂ} (hq : q ∈ leftBand) (hy : 0 ≤ q.im) (hr : q.re = 0) :
    stripLiftLog L F q = log (stripLift L F q - L) := by
  obtain ⟨n, u, hu, he⟩ := h.exists_turn hL (shift_into_band hq L F)
  have hFu : (F u).re = 0 := by simpa [hr] using congrArg Complex.re he
  have hu₀ : u.re = 0 := hu.1.eq_or_lt.resolve_right fun hn =>
    (h.negative ⟨hn, hu.2.1, hu.2.2.le⟩).ne hFu
  have hne := h.turn_no_pole_of_upper hL hu ⟨hy, hq.2.2⟩ he
  have hiU := hL.stripBase_im_eq_zero hu₀ hne
  have hreal := h.lift_real hL hq hr
  have hIm : (stripLift L F q - L).im < 0 := by
    rw [sub_im, hreal, zero_sub]
    exact neg_neg_of_pos hL.pos
  have hE := h.lift_log_exp hL hq hy
  have hAngle := base_log_angle_bounds hL hu.1 hne
  apply log_eq_of_negative_im hE ?_ hIm
  rw [h.lift_turn_log hL hu he]
  cases n with
  | zero =>
    have hi := congrArg Complex.im he
    rw [turnPoint_zero, add_im, fullTurn_im, add_im, stripShift_im] at hi
    have hyu := h.height_le_mid_sub_pi_im_lt hL (halfStrip_subset L hu)
      (by unfold stripHeight; linarith only [hi, hq.2.2] : stripHeight F u ≤ stripMid L F - Real.pi)
    have hzPos := h.low_turn_positive hL hu (he.symm ▸ shift_into_band hq L F)
    have hLog := hL.logSlope_im hiU.ge (mem_slitPlane_iff.mpr (Or.inl hzPos))
    have hBase : (baseDisplacementLog L u).im < 0 := by
      by_contra! hn
      have huB : (baseDisplacementLog L u).im ≤ Real.pi := by
        linarith only [hyu, hAngle.2, hL.lt, Real.pi_gt_three]
      have hh := congrArg Complex.im (hL.exp_baseDisplacementLog hne)
      rw [exp_im, sub_im, hiU, zero_sub] at hh
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hn huB
      have hp := mul_nonneg (Real.exp_pos (baseDisplacementLog L u).re).le hs
      linarith only [hp, hh, hL.pos]
    rw [turnLog, add_im]
    exact ⟨by linarith only [hAngle.1, hu.2.1, hL.pos, hLog.1],
      add_neg hBase hLog.2⟩
  | succ n =>
    cases n with
    | zero =>
      have hH : stripMid L F ≤ stripHeight F u := by
        have hi := congrArg Complex.im he
        rw [turnPoint_succ_im, add_im, stripShift_im] at hi
        norm_num at hi
        exact (le_add_of_nonneg_left hy).trans_eq hi.symm
      obtain ⟨y, ⟨hy', hyE⟩, _⟩ := h.stripMid_right hL
      have hyj : y ∈ Icc 0 (stripWidth L) := by
        unfold stripWidth
        exact ⟨by linarith only [hy'.1, hL.lt, Real.pi_pos],
          by linarith only [hy'.2, hL.lt, Real.pi_pos]⟩
      have hyu : y ≤ u.im := by
        by_contra! hlt
        have hh := h.edge_height_strictMono (halfStrip_subset L hu).2 hyj hlt
        change (F (atHeight 0 u.im)).im < (F (atHeight 0 y)).im at hh
        rw [show atHeight 0 u.im = u by rw [← hu₀, atHeight_re_im], hyE] at hh
        exact hH.not_gt hh
      rw [turnLog, advanceLog, sub_zero]
      norm_num [sub_im, fullTurn_im]
      refine ⟨?_, ?_⟩
      · linarith only [hAngle.1, hyu, hy'.1]
      · have hh := hu.2.2
        unfold stripWidth at hh
        linarith only [hAngle.2, hh]
    | succ n =>
      have hh := h.turn_succ_budget_of_upper hL (Nat.succ_pos n) hu hy he
      rw [hu₀, zero_add] at hh
      linarith only [hh, show 0 ≤ ((n + 1 : ℕ) : ℝ) by positivity]

end FiniteJulia
