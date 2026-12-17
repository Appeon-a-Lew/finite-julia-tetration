import FiniteJulia.Selection.WeldingBranchBase
import FiniteJulia.Welding.StripLiftGerm
import FiniteJulia.Selection.StripExpCancellation

/-! The displacement logarithm associated to each exponential turn of the
straightened strip. -/

namespace FiniteJulia

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

noncomputable section

def advanceLog (L : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n + 1, z => logSlope L (exp z) + advanceLog L n (exp z)

theorem advanceLog_succ_end (L : ℂ) (n : ℕ) (z : ℂ) :
    advanceLog L (n + 1) z =
      advanceLog L n z + logSlope L (exp^[n + 1] z) := by
  induction n generalizing z with
  | zero => simp [advanceLog]
  | succ n ih =>
    change logSlope L (exp z) + advanceLog L (n + 1) (exp z) =
      (logSlope L (exp z) + advanceLog L n (exp z)) +
        logSlope L (exp^[(n + 1) + 1] z)
    rw [ih (exp z), add_assoc]
    simp only [Function.iterate_succ_apply]

def turnLog (L : ℂ) : ℕ → ℂ → ℂ
  | 0, u => baseDisplacementLog L u + logSlope L (stripBase L u)
  | n + 1, u => baseDisplacementLog L u - advanceLog L n (stripBase L u) - ((n + 1 : ℕ) : ℂ) * fullTurn

def stripLiftLog (L : ℂ) (F : ℂ → ℂ) (q : ℂ) : ℂ :=
  let p := Classical.epsilon (hasTurn L F (q + stripShift L F))
  turnLog L p.1 p.2

theorem StripMap.lift_turn_log {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {n : ℕ} {u q : ℂ} (hu : u ∈ halfStrip L)
    (he : turnPoint F n u = q + stripShift L F) :
    stripLiftLog L F q = turnLog L n u := by
  let p := Classical.epsilon (hasTurn L F (q + stripShift L F))
  have hp : hasTurn L F (q + stripShift L F) p :=
    Classical.epsilon_spec (show ∃ p, hasTurn L F (q + stripShift L F) p from ⟨(n, u), hu, he⟩)
  have heq := hp.2.trans he.symm
  have hx : exp (F p.2) = exp (F u) := by
    simpa only [exp_turnPoint] using congrArg exp heq
  have hue := (h.closed_bijOn hL).injOn hp.1 hu hx
  have him := congrArg Complex.im heq
  rw [turnPoint_im, turnPoint_im, hue] at him
  have hn : (p.1 : ℝ) = n := mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have hn' : p.1 = n := by exact_mod_cast hn
  change turnLog L p.1 p.2 = turnLog L n u
  rw [hn', hue]

theorem turnLog_succ_step {L u v : ℂ} {n : ℕ}
    (he : stripBase L v = exp (stripBase L u))
    (hl : baseDisplacementLog L u = baseDisplacementLog L v + logSlope L (stripBase L v)) :
    turnLog L (n + 1) u =
      turnLog L (n + 1) v + logSlope L (exp^[n + 1] (stripBase L u)) := by
  have hh := advanceLog_succ_end L n (stripBase L u)
  rw [advanceLog, Function.iterate_succ_apply, ← he] at hh
  simp only [turnLog, hl, Function.iterate_succ_apply, ← he]
  linear_combination hh

theorem turnLog_zero_to_one {L u v : ℂ}
    (hl : baseDisplacementLog L u = baseDisplacementLog L v + logSlope L (stripBase L v)) :
    turnLog L 0 v = turnLog L 1 u + fullTurn := by
  rw [turnLog, turnLog, hl]
  simp [advanceLog]

private theorem UpperFixed.exp_iterate_base_bounds {L : ℂ} (hL : UpperFixed L)
    (u : ℂ) (n : ℕ) (hx : u.re + (n : ℝ) ≤ -(2.2 : ℝ)) :
    ∃ v : ℂ, stripBase L v = exp^[n] (stripBase L u) ∧ v.re ≤ u.re + (n : ℝ) := by
  induction n with
  | zero => exact ⟨u, rfl, by simp⟩
  | succ n ih =>
    push_cast at hx
    obtain ⟨v, hv, hvr⟩ := ih (by linarith only [hx])
    obtain ⟨s, hs, hsd⟩ := hL.strip_exp_step_moderate (show v.re ≤ -(2.2 : ℝ) by
      linarith only [hx, hvr])
    have hr := (re_le_norm _).trans_lt hsd
    simp only [sub_re, add_re] at hr
    refine ⟨s, by rw [hs, hv, Function.iterate_succ_apply'], ?_⟩
    push_cast
    linarith only [hr, hvr, hL.precise_bounds.2.1]

theorem UpperFixed.exp_iterate_middle_mem {L u : ℂ} (hL : UpperFixed L) {n : ℕ}
    (hx : u.re + (n : ℝ) ≤ -(2.2 : ℝ)) :
    (exp^[n] (stripBase L u)).im ∈ Ioo 0 Real.pi := by
  obtain ⟨v, hv, hvr⟩ := hL.exp_iterate_base_bounds u n hx
  have hvs := hvr.trans hx
  have hi := (abs_im_le_norm _).trans (hL.norm_stripBase_sub_fixed_le hvs)
  rw [sub_im] at hi
  rw [← hv]
  exact ⟨stripBase_is_upper hL (by linarith only [hvs]),
    by linarith only [(abs_le.mp hi).2, hL.im_bounds.2, Real.pi_gt_three]⟩

theorem StripMap.turn_succ_budget_of_upper {L : ℂ} {F : ℂ → ℂ}
    (h : StripMap L F) (hL : UpperFixed L) {n : ℕ} (hn : 0 < n) {u q : ℂ}
    (hu : u ∈ halfStrip L) (hq : 0 ≤ q.im)
    (he : turnPoint F (n + 1) u = q + stripShift L F) : u.re + (n : ℝ) ≤ -(2.2 : ℝ) := by
  have hi := congrArg Complex.im he
  rw [turnPoint_succ_im, add_im, stripShift_im] at hi
  change stripHeight F u - (n : ℝ) * (2 * Real.pi) = _ at hi
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp := mul_le_mul_of_nonneg_left (show (6 : ℝ) ≤ 2 * Real.pi by linarith only [Real.pi_gt_three])
    (show 0 ≤ (n : ℝ) by positivity)
  linarith only [h.height_top_bound_sharp hL hu, h.mid_top_gap hL, hi, hq, hn', hp, Real.pi_lt_d6]

theorem StripMap.turn_no_pole_of_upper {L : ℂ} {F : ℂ → ℂ}
    (h : StripMap L F) (hL : UpperFixed L) {n : ℕ} {u q : ℂ}
    (hu : u ∈ halfStrip L) (hq : q.im ∈ Icc 0 Real.pi)
    (he : turnPoint F n u = q + stripShift L F) : stripBaseExp L u ≠ 1 := by
  intro hξ
  have hue := (hL.stripBaseExp_eq_one_iff (halfStrip_subset _ hu)).mp hξ
  have hAngle := h.angle_bounds hL
  have hx := congrArg Complex.im (h.shift_pole hL)
  rw [add_im, stripShift_im, liftPole, mul_I_im, neg_re, ofReal_re] at hx
  have hi := congrArg Complex.im he
  rw [turnPoint_im, hue, ← hx, add_im, stripShift_im] at hi
  cases n with
  | zero =>
    norm_num at hi
    linarith only [hi, hAngle.2, hq.2]
  | succ n =>
    push_cast at hi
    have hn := mul_nonneg (show 0 ≤ (n : ℝ) by positivity) Real.pi_pos.le
    linarith only [hi, hAngle.1, hq.1, hn]

private theorem analyticAt_advanceLog {L z : ℂ} (hL : UpperFixed L) (n : ℕ)
    (hgood : ∀ k : ℕ, 0 < k → k ≤ n → 0 < (exp^[k] z).im) :
    AnalyticAt ℂ (advanceLog L n) z := by
  induction n generalizing z with
  | zero => exact analyticAt_const
  | succ n ih =>
    have hi : 0 < (exp z).im := by
      simpa only [Function.iterate_one] using hgood 1 zero_lt_one (Nat.succ_le_succ (Nat.zero_le n))
    have hopen : exp z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hi.ne')
    have ha : AnalyticAt ℂ (advanceLog L n) (exp z) := by
      apply ih
      intro k hk hkn
      rw [← Function.iterate_succ_apply]
      exact hgood (k + 1) (Nat.succ_pos k) (Nat.succ_le_succ hkn)
    exact ((hL.logSlope_analyticAt hi.le hopen).comp analyticAt_cexp).fun_add (ha.comp analyticAt_cexp)

private theorem exp_sub_advanceLog {L a z : ℂ} (hL : UpperFixed L) (n : ℕ)
    (ha : exp a = z - L) (hgood : ∀ k : ℕ, k ≤ n → (exp^[k] z).im ∈ Ioo 0 Real.pi) :
    exp (a - advanceLog L n z) = exp^[n] z - L := by
  induction n generalizing a z with
  | zero => simpa [advanceLog] using ha
  | succ n ih =>
    have hi := hgood 0 (Nat.zero_le _)
    simp only [Function.iterate_zero_apply] at hi
    have hI : 0 < (exp z).im := by simpa only [Function.iterate_one] using
      (hgood 1 (Nat.succ_le_succ (Nat.zero_le n))).1
    have hopen : exp z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hI.ne')
    have hs := hL.exp_logSlope_mul_sub hI.le hopen
    rw [log_exp (by linarith only [hi.1, Real.pi_pos]) hi.2.le, ← ha] at hs
    have hnew : exp (a - logSlope L (exp z)) = exp z - L := by
      rw [exp_sub, ← hs, mul_div_cancel_left₀ _ (exp_ne_zero _)]
    rw [advanceLog, ← sub_sub, Function.iterate_succ_apply]
    apply ih hnew
    intro k hk
    rw [← Function.iterate_succ_apply]
    exact hgood (k + 1) (Nat.succ_le_succ hk)

private theorem stripBase_im_nonneg {L u : ℂ} (hL : UpperFixed L)
    (hx : u.re ≤ 0) (hne : stripBaseExp L u ≠ 1) : 0 ≤ (stripBase L u).im := by
  rcases hx.lt_or_eq with hx | hx
  · exact (stripBase_is_upper hL hx).le
  · exact (hL.stripBase_im_eq_zero hx hne).ge

theorem StripMap.turnLog_regular {L : ℂ} {F : ℂ → ℂ}
    (h : StripMap L F) (hL : UpperFixed L) {n : ℕ} {u q : ℂ}
    (hu : u ∈ halfStrip L) (hq : q ∈ leftBand) (hy : 0 ≤ q.im)
    (he : turnPoint F n u = q + stripShift L F) :
    AnalyticAt ℂ (turnLog L n) u ∧ exp (turnLog L n u) = turnValue L n u - L := by
  have hne := h.turn_no_pole_of_upper hL hu ⟨hy, hq.2.2⟩ he
  have hbase := baseDisplacementLog_analyticAt hu.1 hne
  have hZ := stripBase_analyticAt hne
  have hE := hL.exp_baseDisplacementLog hne
  cases n with
  | zero =>
    have hr := h.low_turn_positive hL hu (he.symm ▸ shift_into_band hq L F)
    have hsl := mem_slitPlane_iff.mpr (Or.inl hr)
    have hi := stripBase_im_nonneg hL hu.1 hne
    refine ⟨hbase.fun_add ((hL.logSlope_analyticAt hi hsl).comp hZ), ?_⟩
    rw [turnLog, turnValue, exp_add, hE, mul_comm, hL.exp_logSlope_mul_sub hi hsl]
  | succ n =>
    have hperiod : exp (((n + 1 : ℕ) : ℂ) * fullTurn) = 1 := by
      rw [exp_nat_mul, fullTurn, exp_two_pi_mul_I, one_pow]
    cases n with
    | zero =>
      refine ⟨(hbase.fun_sub analyticAt_const).fun_sub analyticAt_const, ?_⟩
      rw [turnLog, turnValue, advanceLog, sub_zero, exp_sub, hperiod, div_one, hE,
        Function.iterate_zero_apply]
    | succ k =>
      have hx := h.turn_succ_budget_of_upper hL (Nat.succ_pos k) hu hy he
      have hg (m : ℕ) (hm : m ≤ k + 1) : (exp^[m] (stripBase L u)).im ∈ Ioo 0 Real.pi := by
        exact hL.exp_iterate_middle_mem (le_trans (add_le_add_left (by exact_mod_cast hm) _) hx)
      refine ⟨(hbase.fun_sub ((analyticAt_advanceLog hL (k + 1) (fun _ _ hm => (hg _ hm).1)).comp hZ)).fun_sub
        analyticAt_const, ?_⟩
      rw [turnLog, turnValue, exp_sub, hperiod, div_one]
      exact exp_sub_advanceLog hL (k + 1) hE hg

end
end FiniteJulia
