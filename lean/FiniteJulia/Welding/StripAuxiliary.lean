import FiniteJulia.Welding.StripLift
import FiniteJulia.Welding.StripReturns
import FiniteJulia.Winding.StripBaseLog

/-! The exponential of the lower edge and the upper edge belong to the
fixed-point disk or to a complementary part of the lifted strip. -/

namespace FiniteJulia
open Complex Metric Set
noncomputable section

variable {L : ℂ} {F : ℂ → ℂ}

namespace StripMap

private theorem edge_turn (h : StripMap L F) (hL : UpperFixed L) (x y : ℝ)
    (hx : x ≤ 0) (hy : y ≤ Real.pi) :
    ∃ n : ℕ, ∃ u ∈ halfStrip L,
      stripLift L F (atHeight x y) = turnValue L n u ∧
      stripHeight F u + 2 * Real.pi - (n : ℝ) * (2 * Real.pi) = stripMid L F + y ∧
      (F u).re = x := by
  have hb : atHeight x y + stripShift L F ∈ liftedBand L F := by
    rw [liftedBand, mem_setOf_eq, add_re, add_im, stripShift_re, stripShift_im,
      atHeight_re, atHeight_im, add_zero]
    exact ⟨hx, by linarith⟩
  obtain ⟨n, u, hu, he⟩ := h.exists_turn hL hb
  refine ⟨n, u, hu, ?_, ?_, ?_⟩
  · rw [stripLift, ← he, h.lift_turn hL n hu]
  · have hi := congrArg Complex.im he
    rw [turnPoint_im, add_im, atHeight_im, stripShift_im] at hi
    change (F u).im + 2 * Real.pi - (n : ℝ) * (2 * Real.pi) = _
    linarith only [hi]
  · simpa only [turnPoint_re, add_re, atHeight_re, stripShift_re, add_zero] using
      congrArg Complex.re he

private theorem height_edge_top_lt (h : StripMap L F) (hL : UpperFixed L) :
    stripHeight F (atHeight 0 (stripWidth L)) < stripMid L F + Real.pi := by
  unfold stripHeight
  linarith only [h.edge_height_diff hL, (h.stripMid_bounds hL).1]

private theorem height_le_edge_top_add (h : StripMap L F) (hL : UpperFixed L)
    {u : ℂ} (hu : u ∈ closedStrip L) :
    stripHeight F u ≤ stripHeight F (atHeight 0 (stripWidth L)) +
      0.26 * 1.28 * (0.64 - u.re) := by
  have hheight := h.height_increment_ge hu.1 le_rfl hu.2
  have hre := h.real_increment hL hu.1 le_rfl hu.2 hu.2
  have htop := h.height_mono_y le_rfl hu.2 ⟨hL.stripWidth_pos.le, le_rfl⟩ hu.2.2
  rw [atHeight_re_im] at hheight hre
  linarith only [hheight, hre, htop]

private theorem re_lt_neg_seven_of_height (h : StripMap L F) (hL : UpperFixed L)
    {u : ℂ} (hu : u ∈ closedStrip L) (hh : stripMid L F + 2 * Real.pi ≤ stripHeight F u) :
    u.re < -(7 : ℝ) := by
  linarith only [h.height_le_edge_top_add hL hu, h.height_edge_top_lt hL, hh, Real.pi_gt_three]

private theorem re_lt_neg_six_half_of_upper_height (h : StripMap L F) (hL : UpperFixed L)
    {u : ℂ} (hu : u ∈ closedStrip L) (hy : u.im ≤ Real.pi)
    (hh : stripMid L F + Real.pi ≤ stripHeight F u) : u.re < -(6.5 : ℝ) := by
  by_contra! hx
  have hcap : u.im - 0.26 * u.re ∈ Icc 0 (stripWidth L) := by
    refine ⟨by linarith only [hu.1, hu.2.1], ?_⟩
    unfold stripWidth
    linarith only [hy, hx, hL.precise_bounds.2.2.2, Real.pi_gt_d6]
  have htop := h.height_mono_y le_rfl hcap ⟨hL.stripWidth_pos.le, le_rfl⟩ hcap.2
  exact (hh.trans ((h.height_le_tilt_edge hu hcap.2).trans htop)).not_gt (h.height_edge_top_lt hL)

private theorem stripBaseExp_ne_one_above (hL : UpperFixed L) {u : ℂ}
    (hu : u ∈ closedStrip L) (hy : Real.pi - L.im < u.im) : stripBaseExp L u ≠ 1 := by
  rw [ne_eq, hL.stripBaseExp_eq_one_iff hu]
  intro he
  rw [he, atHeight_im] at hy
  exact (lt_irrefl _) hy

private theorem iterate_mem_lift_image (h : StripMap L F) (hL : UpperFixed L)
    {v : ℂ} (hv : v ∈ halfStrip L) (hx : v.re < 0) (n : ℕ)
    (hh : 0 < stripHeight F v - stripMid L F - (n : ℝ) * (2 * Real.pi))
    (hh' : stripHeight F v - stripMid L F - (n : ℝ) * (2 * Real.pi) < Real.pi) :
    exp^[n] (stripBase L v) ∈ stripLift L F '' openUpperBand := by
  unfold stripHeight at hh hh'
  exact h.lift_image hL hv hx (by linarith only [hh]) (by linarith only [hh'])

private theorem exp_mem_lift_image {z : ℂ} (hz : z ∈ stripLift L F '' openUpperBand) :
    exp z ∈ (exp ∘ stripLift L F) '' openUpperBand := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, rfl⟩

/-- Reduces lower-edge interior contact to base coordinates in a bounded
rectangle on the midpoint level. -/
theorem exp_stripLift_lower_edge_of_central (h : StripMap L F) (hL : UpperFixed L)
    (x : ℝ) (hx : x ≤ 0) {S : Set ℂ}
    (hcentral : ∀ u ∈ halfStrip L, (F u).re = x → stripHeight F u = stripMid L F →
      -(4.3 : ℝ) ≤ u.re → Real.pi - L.im < u.im → u.im ≤ Real.pi →
      exp (stripBase L u) ∈ S) :
    exp (stripLift L F (x : ℂ)) ∈ S ∪ stripLift L F '' openUpperBand := by
  obtain ⟨n, u, hu, he, hh, hre⟩ := h.edge_turn hL x 0 hx Real.pi_pos.le
  rw [show atHeight x 0 = (x : ℂ) by simp [atHeight]] at he
  rw [he]
  have huc := halfStrip_subset L hu
  cases n with
  | zero =>
    exfalso
    have hge := h.height_ge_origin hL huc
    have hmid := (h.stripMid_bounds hL).2
    simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero] at hh
    rw [show atHeight 0 0 = (0 : ℂ) by simp [atHeight]] at hmid
    unfold stripHeight at hge hh
    linarith only [hge, hh, hmid]
  | succ j =>
    rw [turnValue]
    have hn : stripHeight F u = stripMid L F + (j : ℝ) * (2 * Real.pi) := by
      push_cast at hh
      linarith only [hh]
    cases j with
    | zero =>
      simp only [Function.iterate_zero_apply]
      simp only [Nat.cast_zero, zero_mul, add_zero] at hn
      have hmid := h.height_mid_geometry hL huc hn
      by_cases hfar : u.re < -(4.3 : ℝ)
      · right
        obtain ⟨v, hv, hvx, hvE, hvlo, hvhi⟩ := h.exp_return_below_pi hL hu hfar hmid.1
        rw [← hvE, ← Function.iterate_zero_apply exp (stripBase L v)]
        exact h.iterate_mem_lift_image hL hv hvx 0
          (by simp only [Nat.cast_zero, zero_mul, sub_zero]; linarith only [hvlo, hn])
          (by simp only [Nat.cast_zero, zero_mul, sub_zero]; linarith only [hvhi, hn])
      · left
        have hy : Real.pi - L.im < u.im := hmid.2.resolve_right (by
          intro hlt
          exact hfar (by linarith only [hlt]))
        exact hcentral u hu hre hn (le_of_not_gt hfar) hy hmid.1
    | succ k =>
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hmul := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2 * Real.pi)
      have hfar := h.re_lt_neg_seven_of_height hL huc (by linarith only [hn, hmul])
      right
      rcases h.exp_return hL hu hfar with
        ⟨v, hv, hvx, hvE, hvlo, hvhi⟩ | ⟨v, hv, hvx, hvE, hvlo, hvhi⟩
      · rw [← Function.iterate_succ_apply' exp (k + 1) (stripBase L u), Function.iterate_succ_apply, ← hvE]
        exact h.iterate_mem_lift_image hL hv hvx (k + 1)
          (by linarith only [hvlo, hn]) (by linarith only [hvhi, hn])
      · rw [← Function.iterate_succ_apply' exp (k + 1) (stripBase L u), Function.iterate_succ_apply,
          Function.iterate_succ_apply, ← hvE]
        push_cast at hn
        exact h.iterate_mem_lift_image hL hv hvx k
          (by linarith only [hvhi, hn]) (by linarith only [hvlo, hn])

/-- Reduces upper-edge interior contact to base coordinates in two bounded
rectangles on the levels a half-turn from the midpoint. -/
theorem stripLift_upper_edge_of_central (h : StripMap L F) (hL : UpperFixed L)
    (x : ℝ) (hx : x ≤ 0) {S : Set ℂ}
    (hlow : ∀ u ∈ halfStrip L, (F u).re = x → stripHeight F u = stripMid L F - Real.pi →
      -(6.5 : ℝ) ≤ u.re → u.im < 0.71 → log (stripBase L u) ∈ S)
    (hhigh : ∀ u ∈ halfStrip L, (F u).re = x → stripHeight F u = stripMid L F + Real.pi →
      -(6.5 : ℝ) ≤ u.re → Real.pi < u.im → stripBase L u ∈ S) :
    stripLift L F ((x : ℂ) + Real.pi * I) ∈ S ∪ (exp ∘ stripLift L F) '' openUpperBand := by
  obtain ⟨n, u, hu, he, hh, hre⟩ := h.edge_turn hL x Real.pi hx le_rfl
  change stripLift L F (atHeight x Real.pi) ∈ _
  rw [he]
  have huc := halfStrip_subset L hu
  cases n with
  | zero =>
    rw [turnValue]
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hh
    have hn : stripHeight F u = stripMid L F - Real.pi := by linarith only [hh]
    have hy := h.height_mid_sub_pi_im_lt hL huc hn
    by_cases hfar : u.re < -(6.5 : ℝ)
    · right
      have hbelow : ¬ L.im - 0.03 < u.im := by
        linarith only [hy, hL.precise_bounds.2.2.1]
      obtain ⟨v, hv, hvx, hvE, _, hvlo, hvhi⟩ :=
        (h.log_return_with_height hL hu hfar).resolve_left (fun hh' => hbelow hh'.1)
      rw [← hvE, ← Function.iterate_zero_apply exp (stripBase L v)]
      exact exp_mem_lift_image (h.iterate_mem_lift_image hL hv hvx 0
        (by simp only [Nat.cast_zero, zero_mul, sub_zero]; linarith only [hvlo, hn])
        (by simp only [Nat.cast_zero, zero_mul, sub_zero]; linarith only [hvhi, hn]))
    · exact Or.inl (hlow u hu hre hn (le_of_not_gt hfar) hy)
  | succ j =>
    rw [turnValue]
    have hn : stripHeight F u = stripMid L F + Real.pi + (j : ℝ) * (2 * Real.pi) := by
      push_cast at hh
      linarith only [hh]
    by_cases hgood : j = 0 ∧ -(6.5 : ℝ) ≤ u.re ∧ Real.pi < u.im
    · obtain ⟨rfl, hux, hy⟩ := hgood
      left
      rw [Function.iterate_zero_apply]
      simp only [Nat.cast_zero, zero_mul, add_zero] at hn
      exact hhigh u hu hre hn hux hy
    have hfar : u.re < -(6.5 : ℝ) := by
      by_cases hj : j = 0
      · by_contra! hnotfar
        have hy : u.im ≤ Real.pi := le_of_not_gt fun hy => hgood ⟨hj, hnotfar, hy⟩
        subst j
        simp only [Nat.cast_zero, zero_mul, add_zero] at hn
        exact hnotfar.not_gt (h.re_lt_neg_six_half_of_upper_height hL huc hy hn.ge)
      · have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hj)
        have hmul := mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ 2 * Real.pi)
        have hf := h.re_lt_neg_seven_of_height hL huc (by linarith only [hn, hmul, Real.pi_pos])
        linarith only [hf]
    right
    rcases h.log_return hL hu hfar with
      ⟨v, hv, hvx, hvE, hvlo, hvhi⟩ | ⟨v, hv, hvx, hvE, hvlo, hvhi⟩
    · rw [← hvE, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact exp_mem_lift_image (h.iterate_mem_lift_image hL hv hvx j
        (by linarith only [hvhi, hn]) (by linarith only [hvlo, hn]))
    · rw [← hvE, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
        Function.iterate_succ_apply']
      exact exp_mem_lift_image (h.iterate_mem_lift_image hL hv hvx (j + 1)
        (by push_cast; linarith only [hvlo, hn]) (by push_cast; linarith only [hvhi, hn]))

/-- Along the lower edge, the exponential lands in the fixed-point disk
or admits another representative strictly inside the upper band. -/
theorem exp_stripLift_lower_edge (h : StripMap L F) (hL : UpperFixed L)
    (x : ℝ) (hx : x ≤ 0) :
    exp (stripLift L F (x : ℂ)) ∈ ball 0 ‖L‖ ∪ stripLift L F '' openUpperBand := by
  apply h.exp_stripLift_lower_edge_of_central hL x hx
  intro u hu _ _ _ hy _
  rw [mem_ball, dist_zero_right, norm_exp]
  calc
    Real.exp (stripBase L u).re < Real.exp L.re :=
      Real.exp_lt_exp.mpr ((hL.stripBase_re_lt_iff hu.2.1 hu.2.2.le
        (stripBaseExp_ne_one_above hL (halfStrip_subset L hu) hy)).mpr ⟨hy, hu.2.2⟩)
    _ = ‖L‖ := by rw [← norm_exp, hL.fixed]

/-- Along the upper edge, the lift lands in the fixed-point disk or is
the exponential of a representative strictly inside the upper band. -/
theorem stripLift_upper_edge (h : StripMap L F) (hL : UpperFixed L)
    (x : ℝ) (hx : x ≤ 0) :
    stripLift L F ((x : ℂ) + Real.pi * I) ∈ ball 0 ‖L‖ ∪ (exp ∘ stripLift L F) '' openUpperBand := by
  apply h.stripLift_upper_edge_of_central hL x hx
  · intro u hu _ _ _ hy
    rw [mem_ball, dist_zero_right]
    exact hL.stripBase_log_norm_lt hu.1 hu.2.1 hy.le
  · intro u hu _ _ _ hy
    rw [mem_ball, dist_zero_right]
    exact (hL.stripBase_norm_lt_iff hu.2.1 hu.2.2.le
      (stripBaseExp_ne_one_above hL (halfStrip_subset L hu) (by linarith only [hy, hL.pos]))).mpr hy

private theorem edge_re_le (h : StripMap L F) (hL : UpperFixed L)
    {u : ℂ} (hu : u ∈ halfStrip L) : -(F u).re ≤ 1.28 * (-u.re + 0.64) := by
  have huc := halfStrip_subset L hu
  have he : atHeight 0 u.im ∈ closedStrip L := by
    simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im, le_refl, true_and] using huc.2
  have hr := h.real_increment hL hu.1 le_rfl huc.2 huc.2
  rw [atHeight_re_im, h.edge _ he (atHeight_re _ _), zero_sub, zero_sub] at hr
  exact hr

theorem strict_companion_contact_far (h : StripMap L F) (hL : UpperFixed L)
    {x : ℝ} (hx : x < -10) :
    exp (stripLift L F (x : ℂ)) ∈ stripLift L F '' openUpperBand ∧
      stripLift L F ((x : ℂ) + Real.pi * I) ∈ (exp ∘ stripLift L F) '' openUpperBand := by
  have hx₀ : x ≤ 0 := by linarith only [hx]
  have hfar (u : ℂ) (hu : u ∈ halfStrip L) (he : (F u).re = x) : u.re < -(6.5 : ℝ) := by
    have hr := h.edge_re_le hL hu
    linarith only [hx, hr, he]
  constructor
  · simpa only [empty_union] using h.exp_stripLift_lower_edge_of_central hL x hx₀
      (S := ∅) (fun u hu he _ hr _ _ => False.elim (by linarith only [hr, hfar u hu he]))
  · simpa only [empty_union] using h.stripLift_upper_edge_of_central hL x hx₀
      (S := ∅) (fun u hu he _ hr _ => (hr.not_gt (hfar u hu he)).elim)
        (fun u hu he _ hr _ => (hr.not_gt (hfar u hu he)).elim)

end StripMap
end
end FiniteJulia
