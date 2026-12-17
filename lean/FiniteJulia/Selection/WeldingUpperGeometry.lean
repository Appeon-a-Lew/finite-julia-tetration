import FiniteJulia.Selection.WeldingLiveContact
import FiniteJulia.Selection.StripExpCancellation

/-! Upper-half-disk values and strict upper representatives at the
regular welding boundary. -/

namespace FiniteJulia

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

private theorem stripBase_ne_fixed {L u : ℂ} (hL : UpperFixed L) (hx : u.re < 0) :
    stripBase L u ≠ L := by
  have hD : L - conj L ≠ 0 := by
    apply norm_pos_iff.mp
    rw [sub_conj_fixed_norm, abs_of_pos hL.pos]
    exact mul_pos zero_lt_two hL.pos
  apply sub_ne_zero.mp
  rw [stripBase_sub_fixed (stripBaseExp_ne_one_of_re_neg hx)]
  exact div_ne_zero (mul_ne_zero hD (exp_ne_zero _))
    (sub_ne_zero.mpr (stripBaseExp_ne_one_of_re_neg hx).symm)

private theorem UpperFixed.exp_iterate_base_moderate {L : ℂ} (hL : UpperFixed L)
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

theorem StripMap.lift_upper_geometry {L : ℂ} {F : ℂ → ℂ}
    (h : StripMap L F) (hL : UpperFixed L) {q : ℂ}
    (hq : q ∈ leftBand) (hx : q.re < 0) (hy : 0 ≤ q.im) :
    0 < (stripLift L F q).im ∧ (stripLift L F q).im < Real.pi ∧ stripLift L F q ≠ L := by
  obtain ⟨n, u, hu, he⟩ := h.exists_turn hL (shift_into_band hq L F)
  have hr : (F u).re = q.re := by
    simpa only [turnPoint_re, add_re, stripShift_re, add_zero] using congrArg Complex.re he
  have hux : u.re < 0 := hu.1.lt_of_ne fun e =>
    hx.ne ((hr.symm.trans (h.edge _ (halfStrip_subset L hu) e)))
  have hi := congrArg Complex.im he
  rw [add_im, stripShift_im] at hi
  rw [stripLift, ← he, h.lift_turn hL _ hu]
  cases n with
  | zero =>
    rw [turnValue]
    have huI := stripBase_is_upper hL hux
    have hune : stripBase L u ≠ 0 := by
      intro h; rw [h, zero_im] at huI; exact lt_irrefl _ huI
    exact ⟨log_mapsTo_upperPlane huI, log_im_lt_pi_of_mem_upperPlane huI, fun hEq =>
      stripBase_ne_fixed hL hux (by simpa only [exp_log hune, hL.fixed] using congrArg exp hEq)⟩
  | succ n =>
    rw [turnPoint_succ_im] at hi
    rw [turnValue]
    change stripHeight F u - (n : ℝ) * (2 * Real.pi) = _ at hi
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hi
      rw [Function.iterate_zero_apply]
      exact ⟨stripBase_is_upper hL hux, h.base_im_lt_pi_of_height hL hu hux (by linarith only [hi, hy]),
        stripBase_ne_fixed hL hux⟩
    | succ n =>
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hp := mul_le_mul_of_nonneg_left (show (6 : ℝ) ≤ 2 * Real.pi by linarith only [Real.pi_gt_three])
        (show 0 ≤ ((n + 1 : ℕ) : ℝ) by positivity)
      have hv : u.re + ((n + 1 : ℕ) : ℝ) ≤ -(2.2 : ℝ) :=
        by linarith only [h.height_top_bound_sharp hL hu, h.mid_top_gap hL, hi, hy, hn, hp,
          Real.pi_lt_d6]
      obtain ⟨v, hev, hvr⟩ := hL.exp_iterate_base_moderate u (n + 1) hv
      have hvx := hvr.trans hv
      have hvi := (abs_im_le_norm _).trans (hL.norm_stripBase_sub_fixed_le hvx)
      rw [sub_im] at hvi
      rw [← hev]
      exact ⟨stripBase_is_upper hL (by linarith only [hvx]),
        by linarith only [(abs_le.mp hvi).2, hL.im_bounds.2, Real.pi_gt_three],
        stripBase_ne_fixed hL (by linarith only [hvx])⟩

namespace LiftedCharts

private theorem upper_coordinate {δ : ℝ} {Z X Y : ℂ → ℂ} (hc : LiftedCharts δ Z X Y)
    {w : ℂ} (hi : 0 < w.im) (hn : ‖w‖ ≤ 1) (hne : w ≠ weldingUnit δ) :
    ∃ q ∈ leftBand, q.re < 0 ∧ 0 ≤ q.im ∧ exp q = weldingMobius δ w ∧ X w = Z q := by
  let q := weldingLogUpper δ w w
  have he := (weldingMobius_logs hc.lift.pos hc.lift.lt hi.le hne).2.2.self_of_nhds
  obtain ⟨hq₀, hq₁⟩ := he.2.2.1 hn
  have hre : q.re < 0 := by
    have hg := weldingMobius_norm_lt_one hc.lift.pos hc.lift.lt hi
    rw [← he.1, norm_exp] at hg
    exact Real.exp_lt_one_iff.mp hg
  refine ⟨q, ⟨hre.le, by linarith only [hq₀, Real.pi_pos], hq₁⟩, hre, hq₀, he.1, ?_⟩
  rw [hc.xu _ hi.le hn, liftUpper, if_neg hne]

theorem upper_geometry {F X Y : ℂ → ℂ} (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    {w : ℂ} (hi : 0 < w.im) (hn : ‖w‖ ≤ 1)
    (hne : w ≠ weldingUnit (stripLiftAngle upperFixedPoint F)) :
    0 < (X w).im ∧ (X w).im < Real.pi ∧ X w ≠ upperFixedPoint ∧ 0 < (exp (X w)).im := by
  obtain ⟨q, hq, hx, hy, _, he⟩ := hc.upper_coordinate hi hn hne
  rw [he]
  obtain ⟨h₀, h₁, hL⟩ := h.lift_upper_geometry upperFixedPoint_spec hq hx hy
  refine ⟨h₀, h₁, hL, ?_⟩
  rw [exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h₀ h₁)

private theorem upper_image_preimage {δ : ℝ} {Z X Y : ℂ → ℂ} (hc : LiftedCharts δ Z X Y)
    {z : ℂ} (hz : z ∈ Z '' openUpperBand) :
    ∃ v : ℂ, 0 < v.im ∧ ‖v‖ < 1 ∧ X v = z := by
  rw [← hc.lift.upper_image] at hz
  obtain ⟨v, ⟨hvi, hvn⟩, he⟩ := hz
  exact ⟨v, hvi, hvn, (hc.xu v hvi.le hvn.le).trans he⟩

theorem upper_arc_companion_inside {F X Y : ℂ → ℂ} (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    {w : ℂ} (hi : 0 < w.im) (hn : ‖w‖ = 1)
    (hne : w ≠ weldingUnit (stripLiftAngle upperFixedPoint F)) :
    (∃ v : ℂ, 0 < v.im ∧ ‖v‖ < 1 ∧ X v = exp (X w)) ∨
      (∃ v : ℂ, 0 < v.im ∧ ‖v‖ < 1 ∧ exp (X v) = X w) := by
  obtain ⟨q, hq, hx, hy, hex, he⟩ := hc.upper_coordinate hi hn.le hne
  have hsin : Real.sin q.im = 0 := by
    have hi := congrArg Complex.im hex
    rw [exp_im, weldingMobius_im, hn, one_pow, sub_self, mul_zero, zero_div] at hi
    exact (mul_eq_zero.mp hi).resolve_left (Real.exp_pos _).ne'
  have hqedge : q.im = 0 ∨ q.im = Real.pi := by
    by_contra! h
    exact (Real.sin_pos_of_pos_of_lt_pi (hy.lt_of_ne h.1.symm) (hq.2.2.lt_of_ne h.2)).ne' hsin
  rcases hqedge with h₀ | hπ
  · have hqe : q = (q.re : ℂ) := Complex.ext rfl (by simpa only [ofReal_im] using h₀)
    rw [he, hqe]
    exact Or.inl (hc.upper_image_preimage (h.exp_stripLift_lower_edge_strict upperFixedPoint_spec _ hx))
  · have hqe : q = (q.re : ℂ) + Real.pi * I := Complex.ext (by simp) (by simpa using hπ)
    rw [he, hqe]
    right
    have hb := h.stripLift_upper_edge_strict upperFixedPoint_spec _ hx
    rw [image_comp] at hb
    obtain ⟨z, hz, hv⟩ := hb
    obtain ⟨v, hvi, hvn, hX⟩ := hc.upper_image_preimage hz
    exact ⟨v, hvi, hvn, by rw [hX, hv]⟩

end LiftedCharts
end FiniteJulia
