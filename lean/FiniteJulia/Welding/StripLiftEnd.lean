import FiniteJulia.Welding.StripLiftGerm
import FiniteJulia.Welding.StripRealGrowth
import FiniteJulia.Welding.StripExpStep

/-! Control of the lift on the infinite end. The number of exponential
iterations can be arbitrarily large, but is bounded in terms of the
horizontal coordinate. -/

namespace FiniteJulia
open Complex Set Filter Topology
open scoped ComplexConjugate
noncomputable section
variable {L : ℂ} {F : ℂ → ℂ}

private theorem stripBase_near_fixed (hL : UpperFixed L) {u : ℂ} (hu : u.re < -(4.30:ℝ)) :
    ‖stripBase L u - L‖ ≤ 3 * Real.exp u.re := by
  have hξ : stripBaseExp L u ≠ 1 := stripBaseExp_ne_one_of_re_neg (hu.trans (by norm_num))
  have ht := (Real.exp_lt_exp.mpr hu).trans exp_neg_430_lt
  have hd := norm_le_norm_sub_add (1:ℂ) (stripBaseExp L u)
  rw [norm_one,stripBaseExp_norm] at hd
  have hd' : 0 < ‖1 - stripBaseExp L u‖ := by linarith
  rw [stripBase_sub_fixed hξ,norm_div,norm_mul,stripBaseExp_norm,
    sub_conj_fixed_norm,abs_of_pos hL.pos,div_le_iff₀ hd']
  have hh : 2 * L.im ≤ 3 * ‖1 - stripBaseExp L u‖ := by linarith [hL.im_bounds.2]
  linarith only [mul_le_mul_of_nonneg_right hh (Real.exp_pos u.re).le]

private theorem exp_iterate_stripBase (hL : UpperFixed L) (u : ℂ) (n : ℕ)
    (hx : u.re + n < -(4.30 : ℝ)) :
    ∃ v : ℂ, stripBase L v = exp^[n] (stripBase L u) ∧ v.re ≤ u.re + n := by
  induction n with
  | zero => exact ⟨u,rfl,by simp⟩
  | succ n ih =>
    push_cast at hx
    obtain ⟨v,hv,hv'⟩ := ih (by linarith)
    obtain ⟨w,hw,hw'⟩ := hL.strip_exp_step (u := v) (by linarith)
    have hb := (re_le_norm _).trans_lt hw'
    rw [sub_re,add_re] at hb
    refine ⟨w,by rw [hw,hv,Function.iterate_succ_apply'],?_⟩
    push_cast
    linarith [hL.precise_bounds.2.1]

private theorem turnValue_near_fixed (hL : UpperFixed L) (u : ℂ) (n : ℕ)
    (hx : u.re + n < -(4.30 : ℝ)) :
    ‖turnValue L n u - L‖ ≤ 3 * Real.exp (u.re + n) := by
  have hex : ∃ v : ℂ, stripBase L v = turnValue L n u ∧ v.re ≤ u.re + n := by
    cases n with
    | zero =>
      simp only [Nat.cast_zero,add_zero] at hx ⊢
      obtain ⟨v,hv,hv'⟩ := hL.stripBase_log_step hx
      have hb := (re_le_norm _).trans_lt hv'
      rw [sub_re,sub_re] at hb
      exact ⟨v,hv,by linarith [hL.precise_bounds.1]⟩
    | succ n =>
      push_cast at hx ⊢
      obtain ⟨v,hv,hv'⟩ := exp_iterate_stripBase hL u n (by linarith)
      exact ⟨v,hv,by linarith⟩
  obtain ⟨v,hv,hv'⟩ := hex
  rw [← hv]
  exact (stripBase_near_fixed hL (hv'.trans_lt hx)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv') (by norm_num))

namespace StripMap

variable (h : StripMap L F) (hL : UpperFixed L)
include h hL

theorem turn_budget {u q : ℂ} {n : ℕ} (hu : u ∈ halfStrip L) (hq : q ∈ leftBand)
    (he : turnPoint F n u = q + stripShift L F) :
    u.re + n ≤ q.re / 2 + 3 := by
  have h₀ := (halfStrip_subset _ hu).2
  have h₁ : stripWidth L ∈ Icc 0 (stripWidth L) := ⟨hL.stripWidth_pos.le,le_rfl⟩
  have hstep := h.real_increment hL hu.1 le_rfl h₀ h₀
  have hedge := h.edge _ (show atHeight 0 u.im ∈ closedStrip L by
    simpa [closedStrip] using And.intro (le_refl (0:ℝ)) h₀) (atHeight_re _ _)
  have htilt := h.height_increment_ge hu.1 le_rfl h₀
  have hh := h.height_mono_y (x := 0) le_rfl h₀ h₁ hu.2.2.le
  have hr : (F u).re = q.re := by simpa using congrArg Complex.re he
  have hi := congrArg Complex.im he
  rw [turnPoint_im,add_im,stripShift_im] at hi
  rw [atHeight_re_im,hedge,hr] at hstep
  rw [atHeight_re_im,hedge,hr] at htilt
  unfold stripHeight at htilt hh
  have hn : (6:ℝ) * ((n:ℝ) - 2) ≤ -0.26 * q.re := by
    by_cases hn : (n:ℝ) ≤ 2
    · linarith [hq.1]
    have hπ := mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (sub_nonneg.mpr (le_of_not_ge hn))
    linarith only [hi,htilt,hh,h.edge_height_diff hL,(h.stripMid_bounds hL).1,hq.2.1,hπ]
  linarith only [hn,hstep,hq.1]

theorem lift_end_bound {q : ℂ} (hq : q ∈ leftBand) (ht : q.re < -15) :
    ‖stripLift L F q - L‖ ≤ 3 * Real.exp (q.re / 2 + 3) := by
  obtain ⟨n,u,hu,he⟩ := h.exists_turn hL (shift_into_band hq L F)
  have hb := h.turn_budget hL hu hq he
  rw [stripLift,← he,h.lift_turn hL n hu]
  exact (turnValue_near_fixed hL u n (by linarith)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (by norm_num))

theorem lift_tip (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, ∀ q ∈ leftBand, q.re < A → ‖stripLift L F q - L‖ < ε := by
  refine ⟨min (-15) (2*(Real.log (ε/3)-3)),fun q hq hx => ?_⟩
  apply (h.lift_end_bound hL hq (hx.trans_le (min_le_left _ _))).trans_lt
  have he : Real.exp (q.re / 2 + 3) < ε / 3 :=
    (Real.lt_log_iff_exp_lt (by positivity : 0 < ε / 3)).mp
      (by linarith [hx.trans_le (min_le_right _ _)])
  linarith

/-- A normalized strip map supplies all the analytic data on the
logarithmic band, with no growth hypothesis on the finite systems. -/
theorem welding_lift : WeldingLift L (stripLiftAngle L F) (stripLift L F) :=
  ⟨(h.angle_bounds hL).1,(h.angle_bounds hL).2,h.lift_hol hL,
    fun _ hq h0 => h.lift_real hL hq h0,h.lift_zero hL,h.lift_pole hL,h.lift_seam hL,h.lift_tip hL⟩

end StripMap
end
end FiniteJulia
