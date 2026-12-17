import FiniteJulia.Selection.StripBranchSteps

/-! Both contact maps preserve the logarithm of the displacement after
accounting for the appropriate exponential turn. -/

namespace FiniteJulia

open Complex Metric Set

namespace StripMap

variable {L : ℂ} {F : ℂ → ℂ}

private theorem branch_edge_turn (h : StripMap L F) (hL : UpperFixed L)
    (x y : ℝ) (hx : x < 0) (hy : y ≤ Real.pi) :
    ∃ n : ℕ, ∃ u ∈ halfStrip L, u.re < 0 ∧
      stripLift L F (atHeight x y) = turnValue L n u ∧
      stripLiftLog L F (atHeight x y) = turnLog L n u ∧
      stripHeight F u + 2 * Real.pi - (n : ℝ) * (2 * Real.pi) = stripMid L F + y := by
  have hb : atHeight x y + stripShift L F ∈ liftedBand L F := by
    rw [liftedBand, mem_setOf_eq, add_re, add_im, atHeight_re, atHeight_im, stripShift_re,
      stripShift_im, add_zero]
    exact ⟨hx.le, by linarith only [hy]⟩
  obtain ⟨n, u, hu, he⟩ := h.exists_turn hL hb
  have hr : (F u).re = x := by
    simpa only [turnPoint_re, add_re, stripShift_re, atHeight_re, add_zero] using congrArg re he
  have hux : u.re < 0 := hu.1.lt_of_ne (fun hu₀ =>
    hx.ne (hr.symm.trans (h.edge _ (halfStrip_subset L hu) hu₀)))
  refine ⟨n, u, hu, hux, ?_, h.lift_turn_log hL hu he, ?_⟩
  · rw [stripLift, ← he, h.lift_turn hL n hu]
  · have hi := congrArg im he
    rw [turnPoint_im, add_im, atHeight_im, stripShift_im] at hi
    linarith only [hi, show stripHeight F u = (F u).im from rfl]

private theorem branch_interior_of_turn (h : StripMap L F) (hL : UpperFixed L)
    {v : ℂ} (hv : v ∈ halfStrip L) (hx : v.re < 0) (k : ℕ)
    (hh : 0 < stripHeight F v - stripMid L F - (k : ℝ) * (2 * Real.pi))
    (hh' : stripHeight F v - stripMid L F - (k : ℝ) * (2 * Real.pi) < Real.pi) :
    ∃ q ∈ openUpperBand, stripLift L F q = exp^[k] (stripBase L v) ∧
      stripLiftLog L F q = turnLog L (k + 1) v := by
  let q := turnPoint F (k + 1) v - stripShift L F
  have hq : q ∈ openUpperBand := by
    rw [show q = turnPoint F (k + 1) v - stripShift L F from rfl,
      openUpperBand, mem_setOf_eq, sub_re, sub_im, stripShift_re, stripShift_im,
      turnPoint_re, turnPoint_succ_im, sub_zero]
    exact ⟨h.negative ⟨hx, hv.2.1, hv.2.2.le⟩,
      by linarith only [hh, show stripHeight F v = (F v).im from rfl],
      by linarith only [hh', show stripHeight F v = (F v).im from rfl]⟩
  refine ⟨q, hq, ?_, h.lift_turn_log hL hv (by rw [show q = _ from rfl, sub_add_cancel])⟩
  rw [stripLift, show q = _ from rfl, sub_add_cancel, h.lift_turn hL _ hv, turnValue]

private theorem branch_far_of_height (h : StripMap L F) (hL : UpperFixed L)
    {u : ℂ} (hu : u ∈ halfStrip L) (hh : stripMid L F + 2 * Real.pi ≤ stripHeight F u) :
    u.re < -(7 : ℝ) := by
  linarith only [h.height_top_bound_sharp hL hu, h.mid_top_gap hL, hh, Real.pi_gt_three]

private theorem branch_far_of_upper_level (h : StripMap L F) (hL : UpperFixed L)
    {u : ℂ} (hu : u ∈ halfStrip L) (hy : u.im ≤ Real.pi)
    (hh : stripMid L F + Real.pi ≤ stripHeight F u) : u.re < -(6.5 : ℝ) := by
  by_contra! hx
  have hcap : u.im - 0.26 * u.re ∈ Icc 0 (stripWidth L) := by
    refine ⟨by linarith only [hu.1, hu.2.1], ?_⟩
    unfold stripWidth
    linarith only [hy, hx, hL.precise_bounds.2.2.2, Real.pi_gt_d6]
  have htop := h.height_mono_y le_rfl hcap ⟨hL.stripWidth_pos.le, le_rfl⟩ hcap.2
  have hle := (h.height_le_tilt_edge (halfStrip_subset L hu) hcap.2).trans htop
  linarith only [hh, hle, h.mid_top_gap hL]

private theorem lower_lift_single (h : StripMap L F) (hL : UpperFixed L)
    {u v : ℂ} (hux : u.re < 0)
    (hv : v ∈ halfStrip L) (hvx : v.re < 0) (k : ℕ)
    (hm : stripHeight F u = stripMid L F + (k : ℝ) * (2 * Real.pi))
    (hH₀ : 0 < stripHeight F v - stripHeight F u)
    (hH₁ : stripHeight F v - stripHeight F u < Real.pi)
    (hI : (stripBase L u).im < Real.pi)
    (hy₀ : u.im ≤ v.im) (hy₁ : v.im - u.im ≤ Real.pi)
    (he : stripBase L v = exp (stripBase L u)) :
    ∃ q ∈ openUpperBand, stripLift L F q = exp (exp^[k] (stripBase L u)) ∧
      turnLog L (k + 1) u = stripLiftLog L F q + logSlope L (stripLift L F q) := by
  obtain ⟨q, hq, hV, hA⟩ := h.branch_interior_of_turn hL hv hvx k
    (by linarith only [hH₀, hm]) (by linarith only [hH₁, hm])
  have hstep := hL.baseDisplacementLog_step hux hvx hy₀ hy₁ (stripBase_is_upper hL hux) hI he
  refine ⟨q, hq, ?_, ?_⟩
  · rw [hV, he, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
  · rw [hA, hV, he, ← Function.iterate_succ_apply]
    exact turnLog_succ_step he hstep

theorem exp_stripLift_lower_branch (h : StripMap L F) (hL : UpperFixed L)
    (x : ℝ) (hx : x < 0) :
    ∃ q ∈ openUpperBand, stripLift L F q = exp (stripLift L F (x : ℂ)) ∧
      stripLiftLog L F (x : ℂ) = stripLiftLog L F q + logSlope L (stripLift L F q) := by
  obtain ⟨n, u, hu, hux, he, hA, hh⟩ := h.branch_edge_turn hL x 0 hx Real.pi_pos.le
  simp only [atHeight, ofReal_zero, zero_mul, add_zero] at he hA
  rw [he, hA]
  cases n with
  | zero =>
    have hge := h.height_ge_origin hL (halfStrip_subset L hu)
    have hmid := (h.stripMid_bounds hL).2
    rw [show atHeight 0 0 = (0 : ℂ) by simp [atHeight]] at hmid
    simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, stripHeight] at hh hge
    exfalso
    linarith only [hh, hge, hmid]
  | succ j =>
    rw [turnValue]
    have hn : stripHeight F u = stripMid L F + (j : ℝ) * (2 * Real.pi) := by
      push_cast at hh
      linarith only [hh]
    cases j with
    | zero =>
      have hm : stripHeight F u = stripMid L F := by simpa using hn
      obtain ⟨v, hv, hvx, h₀, h₁, hE, hy₀, hy₁⟩ := h.central_exp_returns_with_angle hL hu hux hm
      exact h.lower_lift_single hL hux hv hvx 0 hn (by linarith only [h₀, hm])
        (by linarith only [h₁, hm]) (h.base_im_lt_pi_of_height hL hu hux hm.ge) hy₀ hy₁ hE
    | succ k =>
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hp := mul_le_mul_of_nonneg_right hk Real.two_pi_pos.le
      have hf := h.branch_far_of_height hL hu (by linarith only [hn, hp])
      rcases h.exp_return_with_angles hL hu hf with ⟨v, hv, hvx, hE, h₀, h₁, hy₀, hy₁⟩ |
        ⟨v, hv, hvx, hE, h₀, h₁, hy₀, hy₁, hvfar⟩
      · have hI := hL.exp_iterate_middle_mem (n := 0) (u := u) (by
          simp only [Nat.cast_zero, add_zero]; linarith only [hf])
        exact h.lower_lift_single hL hux hv hvx (k + 1) hn h₀ h₁
          (by simpa only [Function.iterate_zero_apply] using hI.2) hy₀ hy₁ hE
      · have hn' := hn
        push_cast at hn'
        obtain ⟨q, hq, hV, hφ⟩ := h.branch_interior_of_turn hL hv hvx k
          (by linarith only [hn', h₁]) (by linarith only [hn', h₀])
        have hstep := hL.baseDisplacementLog_double_wrapped (by linarith only [hf]) hvfar hy₀ hy₁ hE
        refine ⟨q, hq, ?_, ?_⟩
        · rw [hV, hE, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
            Function.iterate_succ_apply']
        · rw [hφ, hV]
          exact turnLog_double_wrapped hE hstep

private theorem upper_lift_single (h : StripMap L F) (hL : UpperFixed L)
    {u v : ℂ} (hux : u.re < 0)
    (hv : v ∈ halfStrip L) (hvx : v.re < 0) (j : ℕ)
    (hm : stripHeight F u = stripMid L F + Real.pi + (j : ℝ) * (2 * Real.pi))
    (hH₀ : 0 < stripHeight F u - stripHeight F v)
    (hH₁ : stripHeight F u - stripHeight F v < Real.pi)
    (hI : (stripBase L v).im < Real.pi)
    (hy₀ : v.im ≤ u.im) (hy₁ : u.im - v.im ≤ Real.pi)
    (he : exp (stripBase L v) = stripBase L u) :
    ∃ q ∈ openUpperBand, exp (stripLift L F q) = exp^[j] (stripBase L u) ∧
      stripLiftLog L F q = turnLog L (j + 1) u + logSlope L (exp^[j] (stripBase L u)) := by
  obtain ⟨q, hq, hV, hA⟩ := h.branch_interior_of_turn hL hv hvx j
    (by linarith only [hH₁, hm]) (by linarith only [hH₀, hm])
  have hstep := hL.baseDisplacementLog_step hvx hux hy₀ hy₁ (stripBase_is_upper hL hvx) hI he.symm
  refine ⟨q, hq, ?_, ?_⟩
  · rw [hV, ← Function.iterate_succ_apply' exp j (stripBase L v), Function.iterate_succ_apply, he]
  · rw [hA, ← he, ← Function.iterate_succ_apply]
    exact turnLog_succ_step he.symm hstep

theorem stripLift_upper_branch (h : StripMap L F) (hL : UpperFixed L)
    (x : ℝ) (hx : x < 0) :
    ∃ q ∈ openUpperBand, exp (stripLift L F q) = stripLift L F ((x : ℂ) + Real.pi * I) ∧
      stripLiftLog L F q = stripLiftLog L F ((x : ℂ) + Real.pi * I) +
        logSlope L (stripLift L F ((x : ℂ) + Real.pi * I)) := by
  obtain ⟨n, u, hu, hux, he, hA, hh⟩ := h.branch_edge_turn hL x Real.pi hx le_rfl
  change ∃ q ∈ openUpperBand, exp (stripLift L F q) = stripLift L F (atHeight x Real.pi) ∧
    stripLiftLog L F q = stripLiftLog L F (atHeight x Real.pi) + logSlope L (stripLift L F (atHeight x Real.pi))
  rw [he, hA]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hh
    have hn : stripHeight F u = stripMid L F - Real.pi := by linarith only [hh]
    have hy := h.height_mid_sub_pi_im_lt hL (halfStrip_subset L hu) hn
    obtain ⟨v, hv, hvx, h₀, h₁, hE, hvy⟩ := h.central_log_returns_low_with_angle hL hu hux hn hy
    obtain ⟨q, hq, hV, hφ⟩ := h.branch_interior_of_turn hL hv hvx 0
      (by simp only [Nat.cast_zero, zero_mul, sub_zero]; linarith only [h₀])
      (by simp only [Nat.cast_zero, zero_mul, sub_zero]; linarith only [h₁])
    rw [Function.iterate_zero_apply] at hV
    refine ⟨q, hq, by rw [hV, hE, turnValue], ?_⟩
    rw [hφ, turnValue]
    exact hL.turnLog_low_double hu hux hy.le hv hvx hvy hE
  | succ j =>
    rw [turnValue]
    have hn : stripHeight F u = stripMid L F + Real.pi + (j : ℝ) * (2 * Real.pi) := by
      push_cast at hh
      linarith only [hh]
    by_cases hgood : j = 0 ∧ Real.pi < u.im
    · obtain ⟨rfl, hy⟩ := hgood
      have hm : stripHeight F u = stripMid L F + Real.pi := by simpa using hn
      obtain ⟨v, hv, hvx, h₀, h₁, hE, hy₀, hy₁, hfar⟩ :=
        h.central_log_returns_high_with_angle hL hu hm hy
      have hI := hL.exp_iterate_middle_mem (n := 0) (u := v) (by simpa using hfar)
      exact h.upper_lift_single hL hux hv hvx 0 hn
        (by linarith only [h₁, hm]) (by linarith only [h₀, hm])
        (by simpa only [Function.iterate_zero_apply] using hI.2) hy₀ hy₁ hE
    have hfar : u.re < -(6.5 : ℝ) := by
      by_cases hj : j = 0
      · have hy : u.im ≤ Real.pi := le_of_not_gt fun hy => hgood ⟨hj, hy⟩
        subst j
        simp at hn
        exact h.branch_far_of_upper_level hL hu hy hn.ge
      · have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
        have hp := mul_le_mul_of_nonneg_right hj' Real.two_pi_pos.le
        have hf := h.branch_far_of_height hL hu (by linarith only [hn, hp, Real.pi_pos])
        linarith only [hf]
    rcases h.log_return_with_angles hL hu hfar with
      ⟨_, v, hv, hvx, hE, h₀, h₁, hy₀, hy₁, hvfar⟩ |
      ⟨v, hv, hvx, _, hE, h₀, h₁, hy₀, hy₁, hvfar⟩
    · have hI := hL.exp_iterate_middle_mem (n := 0) (u := v) (by
        simp only [Nat.cast_zero, add_zero]; linarith only [hvfar])
      exact h.upper_lift_single hL hux hv hvx j hn h₀ h₁
        (by simpa only [Function.iterate_zero_apply] using hI.2) hy₀ hy₁ hE
    · obtain ⟨q, hq, hV, hφ⟩ := h.branch_interior_of_turn hL hv hvx (j + 1)
        (by push_cast; linarith only [hn, h₀])
        (by push_cast; linarith only [hn, h₁])
      have hstep := hL.baseDisplacementLog_double_wrapped hvfar (by linarith only [hfar]) hy₀ hy₁ hE.symm
      refine ⟨q, hq, ?_, ?_⟩
      · rw [hV, ← Function.iterate_succ_apply' exp (j + 1) (stripBase L v),
          Function.iterate_succ_apply, Function.iterate_succ_apply, hE]
      · rw [hφ]
        exact turnLog_double_wrapped hE.symm hstep

end StripMap
end FiniteJulia
