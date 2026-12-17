import FiniteJulia.Winding.StripEdgeShape
import Mathlib.Analysis.Calculus.Taylor

/-! Location of the midpoint levels on the vertical strip edge. -/

open Complex Set

namespace FiniteJulia

private theorem sin_upper_fifth {x : ℝ} (hx : 0 < x) (hxπ : x ≤ Real.pi) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hwithin (k : ℕ) : iteratedDerivWithin k Real.sin (Icc 0 x) 0 = iteratedDeriv k Real.sin 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx) Real.contDiff_sin.contDiffAt
      ⟨le_rfl, hx.le⟩
  have hpoly : taylorWithinEval Real.sin 5 (Icc 0 x) 0 x = x - x ^ 3 / 6 + x ^ 5 / 120 := by
    rw [taylor_within_apply]
    simp_rw [hwithin]
    norm_num [Finset.sum_range_succ, Nat.factorial, show iteratedDeriv 1 Real.sin = Real.cos by simp,
      show iteratedDeriv 2 Real.sin = -Real.sin by ext t; simp,
      show iteratedDeriv 3 Real.sin = -Real.cos by ext t; simp,
      show iteratedDeriv 4 Real.sin = Real.sin by ext t; simp,
      show iteratedDeriv 5 Real.sin = Real.cos by ext t; simp]
    ring
  obtain ⟨t, ht, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 5) hx Real.contDiff_sin.contDiffOn
  have hd : iteratedDeriv 6 Real.sin = -Real.sin := by ext t; simp
  norm_num only [hpoly, Nat.reduceAdd, hd, sub_zero, Pi.neg_apply] at hrem
  apply sub_nonpos.mp
  rw [hrem]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le hxπ)).le) (by positivity))
    (by positivity)

private theorem cos_lower_sixth {x : ℝ} (hx : 0 < x) (hxπ : x ≤ Real.pi) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hwithin (k : ℕ) : iteratedDerivWithin k Real.cos (Icc 0 x) 0 = iteratedDeriv k Real.cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx) Real.contDiff_cos.contDiffAt
      ⟨le_rfl, hx.le⟩
  have hpoly : taylorWithinEval Real.cos 6 (Icc 0 x) 0 x =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 := by
    rw [taylor_within_apply]
    simp_rw [hwithin]
    norm_num [Finset.sum_range_succ, Nat.factorial,
      show iteratedDeriv 1 Real.cos = -Real.sin by ext t; simp,
      show iteratedDeriv 2 Real.cos = -Real.cos by ext t; simp,
      show iteratedDeriv 3 Real.cos = Real.sin by ext t; simp,
      show iteratedDeriv 4 Real.cos = Real.cos by ext t; simp,
      show iteratedDeriv 5 Real.cos = -Real.sin by ext t; simp,
      show iteratedDeriv 6 Real.cos = -Real.cos by ext t; simp]
    ring
  obtain ⟨t, ht, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 6) hx Real.contDiff_cos.contDiffOn
  have hd : iteratedDeriv 7 Real.cos = Real.sin := by ext t; simp
  norm_num only [hpoly, Nat.reduceAdd, hd, sub_zero] at hrem
  apply sub_nonneg.mp
  rw [hrem]
  exact div_nonneg (mul_nonneg (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le hxπ)).le
    (by positivity)) (by positivity)

private theorem cot_mul_ge {x : ℝ} (hx : 0 < x) (hx' : x ≤ 0.67) :
    (0.84 : ℝ) ≤ x * Real.cos x / Real.sin x := by
  have hxπ : x < Real.pi := by linarith [Real.pi_gt_three]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx hxπ
  have hy : x ^ 2 ≤ (0.45 : ℝ) := by nlinarith only [hx', mul_nonneg hx.le (sub_nonneg.mpr hx')]
  let y := x ^ 2
  have hpoly : 0 ≤ 0.16 - 0.36 * y + (1 / 24 - 0.84 / 120) * y ^ 2 - y ^ 3 / 720 := by
    have hquad : 0 ≤ 0.16 - 0.36 * y + 0.03 * y ^ 2 := by
      nlinarith only [sq_nonneg (0.45 - y), (show y ≤ 0.45 from hy)]
    have hcube : 0 ≤ ((1 / 24 - 0.84 / 120) - 0.03) * y ^ 2 - y ^ 3 / 720 := by
      nlinarith only [sq_nonneg y, mul_nonneg (sq_nonneg y) (sub_nonneg.mpr (show y ≤ 0.45 from hy))]
    linarith only [hquad, hcube]
  have hmul := mul_nonneg hx.le hpoly
  dsimp [y] at hmul
  apply (le_div_iff₀ hsin).mpr
  calc
    _ ≤ 0.84 * (x - x ^ 3 / 6 + x ^ 5 / 120) :=
      mul_le_mul_of_nonneg_left (sin_upper_fifth hx hxπ.le) (by norm_num)
    _ ≤ x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by nlinarith only [hmul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (cos_lower_sixth hx hxπ.le) hx.le

/-- The derivative of the seam transition at the right endpoint is at least `0.84`. -/
theorem seamT_deriv_zero_ge {L : ℂ} (h : UpperFixed L) : (0.84 : ℝ) ≤ deriv (seamT L.im) 0 := by
  have hπ : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  calc
    _ ≤ (L.im / 2) * Real.cos (L.im / 2) / Real.sin (L.im / 2) :=
      cot_mul_ge (half_pos h.pos) (by linarith [h.im_bounds.2])
    _ = _ := by
      rw [seamT_deriv_eq h.pos hπ.le]
      norm_num [seamP, seamQ, seamSpeed]
      ring

private noncomputable def H (F : ℂ → ℂ) (y : ℝ) : ℝ := (F (atHeight 0 y)).im

private noncomputable def D (F : ℂ → ℂ) (y : ℝ) : ℝ := (deriv F (atHeight 0 y)).re

/-- The mean image height of the two points symmetric about height `π`. -/
noncomputable def stripMid (L : ℂ) (F : ℂ → ℂ) : ℝ :=
  ((F (atHeight 0 (Real.pi - L.im))).im + (F (atHeight 0 (Real.pi + L.im))).im) / 2

namespace StripMap

variable {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F) (hL : UpperFixed L)

include h in
private theorem height_mvt {a b : ℝ} (ha : a ∈ Icc 0 (stripWidth L))
    (hb : b ∈ Icc 0 (stripWidth L)) (hab : a < b) :
    ∃ q ∈ Ioo a b, H F b - H F a = D F q * (b - a) := by
  have hsub : Icc a b ⊆ Icc 0 (stripWidth L) := Icc_subset_Icc ha.1 hb.2
  obtain ⟨q, hq, he⟩ := exists_hasDerivAt_eq_slope (H F) (D F) hab
    (fun v hv => (h.edge_height_derivative (hsub hv)).continuousAt.continuousWithinAt)
    (fun v hv => h.edge_height_derivative (hsub (Ioo_subset_Icc_self hv)))
  exact ⟨q, hq, (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp he.symm⟩

include h hL

private theorem height_increment {a b : ℝ} (ha : a ∈ Icc 0 (stripWidth L))
    (hb : b ∈ Icc 0 (stripWidth L)) (hab : a < b) :
    D F b * (b - a) ≤ H F b - H F a ∧ H F b - H F a ≤ D F a * (b - a) := by
  obtain ⟨q, hq, he⟩ := h.height_mvt ha hb hab
  have hq' : q ∈ Icc 0 (stripWidth L) := ⟨ha.1.trans hq.1.le, hq.2.le.trans hb.2⟩
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right (h.edge_deriv_antitone hL hq' hb hq.2.le) (sub_nonneg.mpr hab.le),
    mul_le_mul_of_nonneg_right (h.edge_deriv_antitone hL ha hq' hq.1.le) (sub_nonneg.mpr hab.le)⟩

omit hL in
private theorem D_pos {y : ℝ} (hy : y ∈ Icc 0 (stripWidth L)) : 0 < D F y := by
  apply h.pos _
  simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im] using
    And.intro (le_rfl : (0 : ℝ) ≤ 0) hy

/-- Any two edge derivatives are within the endpoint ratio. -/
theorem edge_deriv_comparable {y z : ℝ} (hy : y ∈ Icc 0 (stripWidth L))
    (hz : z ∈ Icc 0 (stripWidth L)) :
    0.84 * (deriv F (atHeight 0 y)).re ≤ (deriv F (atHeight 0 z)).re := by
  have hW := hL.stripWidth_pos
  have h0 : (0 : ℝ) ∈ Icc 0 (stripWidth L) := ⟨le_rfl, hW.le⟩
  have ht : stripWidth L ∈ Icc 0 (stripWidth L) := ⟨hW.le, le_rfl⟩
  calc
    _ ≤ 0.84 * D F 0 := mul_le_mul_of_nonneg_left (h.edge_deriv_antitone hL h0 hy hy.1) (by norm_num)
    _ ≤ deriv (seamT L.im) 0 * D F 0 := mul_le_mul_of_nonneg_right (seamT_deriv_zero_ge hL) (h.D_pos h0).le
    _ = D F (stripWidth L) := (h.edge_deriv_ratio hL).symm
    _ ≤ _ := h.edge_deriv_antitone hL hz ht hz.2

omit h in
private theorem mid_heights : 0 < Real.pi - L.im ∧ Real.pi - L.im < Real.pi ∧
    Real.pi < Real.pi + L.im ∧ Real.pi + L.im < stripWidth L := by
  unfold stripWidth
  exact ⟨by linarith [hL.lt, Real.pi_pos], sub_lt_self _ hL.pos,
    lt_add_of_pos_right _ hL.pos, by linarith [hL.lt]⟩

/-- The midpoint lies strictly inside the upper half of the full image height. -/
theorem stripMid_bounds : (F (atHeight 0 0)).im + Real.pi < stripMid L F ∧
    stripMid L F < (F (atHeight 0 0)).im + 2 * Real.pi := by
  let a := Real.pi - L.im
  let b := Real.pi + L.im
  let W := stripWidth L
  obtain ⟨ha₀, hap, hpb, hbW⟩ := mid_heights hL
  have hab : a < b := hap.trans hpb
  have hW : 0 < W := hL.stripWidth_pos
  have ha : a ∈ Icc 0 W := ⟨ha₀.le, hab.le.trans hbW.le⟩
  have hb : b ∈ Icc 0 W := ⟨ha₀.le.trans hab.le, hbW.le⟩
  have h0 : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl, hW.le⟩
  have ht : W ∈ Icc 0 W := ⟨hW.le, le_rfl⟩
  have hfspan : H F W - H F 0 = 2 * Real.pi := h.edge_height_diff hL
  have hHead := (h.height_increment hL h0 ha ha₀).1
  have hTail := (h.height_increment hL hb ht hbW).2
  have hDab : D F b ≤ D F a := h.edge_deriv_antitone hL ha hb hab.le
  have hTail' := hTail.trans (mul_le_mul_of_nonneg_right hDab (sub_nonneg.mpr hbW.le))
  have hΔ : D F a * (W - b) < D F a * (a - 0) := by
    apply mul_lt_mul_of_pos_left _ (h.D_pos ha)
    dsimp [W, stripWidth, a, b]
    linarith [hL.pos]
  have hHa : H F a < H F W := h.edge_height_strictMono ha ht (hab.trans hbW)
  have hHb : H F b < H F W := h.edge_height_strictMono hb ht hbW
  change H F 0 + Real.pi < (H F a + H F b) / 2 ∧ (H F a + H F b) / 2 < H F 0 + 2 * Real.pi
  exact ⟨by linarith only [hHead, hTail', hΔ, hfspan], by linarith only [hHa, hHb, hfspan]⟩

private theorem mid_le_pi : stripMid L F ≤ H F Real.pi := by
  let a := Real.pi - L.im
  let b := Real.pi + L.im
  obtain ⟨ha₀, hap, hpb, hbW⟩ := mid_heights hL
  have hab : a < b := hap.trans hpb
  have ha : a ∈ Icc 0 (stripWidth L) := ⟨ha₀.le, hab.le.trans hbW.le⟩
  have hb : b ∈ Icc 0 (stripWidth L) := ⟨ha₀.le.trans hab.le, hbW.le⟩
  have hc := (h.edge_concave hL).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have he : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = Real.pi := by dsimp [a, b]; ring
  simp only [smul_eq_mul, he] at hc
  change (1 / 2 : ℝ) * H F a + (1 / 2 : ℝ) * H F b ≤ H F Real.pi at hc
  change (H F a + H F b) / 2 ≤ H F Real.pi
  linarith only [hc]

omit hL in
private theorem edge_level_exists {a b v : ℝ} (ha : a ∈ Icc 0 (stripWidth L))
    (hb : b ∈ Icc 0 (stripWidth L)) (hab : a < b) (hlo : H F a < v) (hhi : v ≤ H F b) :
    ∃ y ∈ Ioc a b, H F y = v := by
  have hsub : Icc a b ⊆ Icc 0 (stripWidth L) := Icc_subset_Icc ha.1 hb.2
  have hcont : ContinuousOn (H F) (Icc a b) := fun t ht =>
    (h.edge_height_derivative (hsub ht)).continuousAt.continuousWithinAt
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hab.le hcont ⟨hlo.le, hhi⟩
  exact ⟨y, ⟨hy.1.lt_of_ne (fun hya => hlo.ne (hya ▸ he)), hy.2⟩, he⟩

private theorem exists_mid_right : ∃ y ∈ Ioc (Real.pi - L.im + 1.12) Real.pi,
    H F y = stripMid L F := by
  let a := Real.pi - L.im
  let b := Real.pi + L.im
  let r := a + 1.12
  obtain ⟨ha₀, hap, hpb, hbW⟩ := mid_heights hL
  have hab : a < b := hap.trans hpb
  have hrp : r < Real.pi := by dsimp [r, a]; linarith [hL.im_bounds.1]
  have har : a < r := by dsimp [r]; linarith
  have ha : a ∈ Icc 0 (stripWidth L) := ⟨ha₀.le, hab.le.trans hbW.le⟩
  have hb : b ∈ Icc 0 (stripWidth L) := ⟨ha₀.le.trans hab.le, hbW.le⟩
  have hr : r ∈ Icc 0 (stripWidth L) := ⟨ha₀.le.trans har.le, hrp.le.trans (hpb.le.trans hbW.le)⟩
  have hp : Real.pi ∈ Icc 0 (stripWidth L) := ⟨Real.pi_pos.le, hpb.le.trans hbW.le⟩
  have hleft := (h.height_increment hL ha hr har).2
  have hspan := (h.height_increment hL ha hb hab).1
  have hmor : (0.84 * D F a) * (b - a) ≤ D F b * (b - a) :=
    mul_le_mul_of_nonneg_right (h.edge_deriv_comparable hL ha hb) (sub_nonneg.mpr hab.le)
  have hδ : D F a * (2 * (r - a)) < D F a * (0.84 * (b - a)) := by
    apply mul_lt_mul_of_pos_left _ (h.D_pos ha)
    dsimp [r, a, b]
    linarith [hL.im_bounds.1]
  have hlow : H F r < stripMid L F := by
    change H F r < (H F a + H F b) / 2
    nlinarith only [hleft, hspan, hmor, hδ]
  exact h.edge_level_exists hr hp hrp hlow (h.mid_le_pi hL)

/-- The preimage of the midpoint lies above the lower symmetric point by more
than `1.12`, and at or below height `π`. -/
theorem stripMid_right_sharp : ∃! y : ℝ, y ∈ Ioc (Real.pi - L.im + 1.12) Real.pi ∧
    (F (atHeight 0 y)).im = stripMid L F := by
  obtain ⟨y, hy, he⟩ := h.exists_mid_right hL
  have hi {v : ℝ} (hv : v ∈ Ioc (Real.pi - L.im + 1.12) Real.pi) : v ∈ Icc 0 (stripWidth L) := by
    obtain ⟨ha₀, _, hpb, hbW⟩ := mid_heights hL
    exact ⟨by linarith [hv.1], hv.2.trans (hpb.le.trans hbW.le)⟩
  exact ⟨y, ⟨hy, he⟩, fun z hz => h.edge_height_strictMono.injOn (hi hz.1) (hi hy) (hz.2.trans he.symm)⟩

theorem stripMid_right : ∃! y : ℝ, y ∈ Ioc (Real.pi - L.im + 1) Real.pi ∧
    (F (atHeight 0 y)).im = stripMid L F := by
  obtain ⟨y, hy, he⟩ := h.exists_mid_right hL
  have hi {v : ℝ} (hv : v ∈ Ioc (Real.pi - L.im + 1) Real.pi) : v ∈ Icc 0 (stripWidth L) := by
    obtain ⟨ha₀, _, hpb, hbW⟩ := mid_heights hL
    exact ⟨by linarith [hv.1], hv.2.trans (hpb.le.trans hbW.le)⟩
  have hy' : y ∈ Ioc (Real.pi - L.im + 1) Real.pi := ⟨by linarith [hy.1], hy.2⟩
  exact ⟨y, ⟨hy', he⟩, fun z hz => h.edge_height_strictMono.injOn (hi hz.1) (hi hy') (hz.2.trans he.symm)⟩

private theorem mid_sub_pi_lt_at_071 : stripMid L F - Real.pi < H F 0.71 := by
  let a := Real.pi - L.im
  let b := Real.pi + L.im
  let W := stripWidth L
  let r : ℝ := 0.71
  obtain ⟨ha₀, hap, hpb, hbW⟩ := mid_heights hL
  have hab : a < b := hap.trans hpb
  have hra : r < a := by dsimp [r, a]; linarith [Real.pi_gt_three, hL.im_bounds.2]
  have hr₀ : 0 < r := by norm_num [r]
  have hW := hL.stripWidth_pos
  have h0 : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl, hW.le⟩
  have hr : r ∈ Icc 0 W := ⟨hr₀.le, hra.le.trans (hab.le.trans hbW.le)⟩
  have ha : a ∈ Icc 0 W := ⟨ha₀.le, hab.le.trans hbW.le⟩
  have hb : b ∈ Icc 0 W := ⟨ha₀.le.trans hab.le, hbW.le⟩
  have ht : W ∈ Icc 0 W := ⟨hW.le, le_rfl⟩
  obtain ⟨q, hq, hqEq⟩ := h.height_mvt hr ha hra
  have hqJ : q ∈ Icc 0 W := ⟨hr₀.le.trans hq.1.le, hq.2.le.trans ha.2⟩
  have hLinc := (h.height_increment hL h0 hr hr₀).1
  have hRinc := (h.height_increment hL hb ht hbW).1
  have hl : D F q * (r - 0) ≤ D F r * (r - 0) :=
    mul_le_mul_of_nonneg_right (h.edge_deriv_antitone hL hr hqJ hq.1.le) (sub_nonneg.mpr hr₀.le)
  have hh : (0.84 * D F q) * (W - b) ≤ D F W * (W - b) :=
    mul_le_mul_of_nonneg_right (h.edge_deriv_comparable hL hqJ ht) (sub_nonneg.mpr hbW.le)
  have hf : H F W - H F 0 = 2 * Real.pi := h.edge_height_diff hL
  have hstrict : D F q * (a - r) < D F q * ((r - 0) + 0.84 * (W - b)) := by
    apply mul_lt_mul_of_pos_left _ (h.D_pos hqJ)
    dsimp [W, stripWidth, a, b, r]
    linarith [Real.pi_lt_d4, hL.im_bounds.2]
  rw [mul_add, ← mul_assoc (D F q) 0.84, mul_comm (D F q) 0.84, ← hqEq] at hstrict
  have hfinal := hstrict.trans_le (add_le_add (hl.trans hLinc) (hh.trans hRinc))
  have hneg : 2 * ((H F a + H F b) / 2 - Real.pi - H F r) < 0 := by
    calc
      _ = H F a + H F b - 2 * Real.pi - 2 * H F r := by ring
      _ = H F a - H F r - ((H F r - H F 0) + (H F W - H F b)) := by rw [← hf]; ring
      _ < 0 := sub_neg.mpr hfinal
  change (H F a + H F b) / 2 - Real.pi < H F r
  exact sub_neg.mp (neg_of_mul_neg_right hneg (by norm_num))

/-- The lower midpoint preimage lies strictly between zero and `0.71`. -/
theorem stripMid_left : ∃! y : ℝ, y ∈ Ioo 0 0.71 ∧
    (F (atHeight 0 y)).im = stripMid L F - Real.pi := by
  have hw : 0.71 < stripWidth L := by unfold stripWidth; linarith [hL.lt, Real.pi_gt_three]
  have h0 : (0 : ℝ) ∈ Icc 0 (stripWidth L) := ⟨le_rfl, hL.stripWidth_pos.le⟩
  have hu : (0.71 : ℝ) ∈ Icc 0 (stripWidth L) := ⟨by norm_num, hw.le⟩
  have hlo : H F 0 < stripMid L F - Real.pi := by
    have hh := (h.stripMid_bounds hL).1
    change H F 0 + Real.pi < _ at hh
    linarith
  have hhi := h.mid_sub_pi_lt_at_071 hL
  obtain ⟨y, hy, he⟩ := h.edge_level_exists h0 hu (by norm_num) hlo hhi.le
  have hy' : y ∈ Ioo 0 0.71 := ⟨hy.1, hy.2.lt_of_ne (fun he' => hhi.ne (he' ▸ he).symm)⟩
  have hI {v : ℝ} (hv : v ∈ Ioo 0 (0.71 : ℝ)) : v ∈ Icc 0 (stripWidth L) :=
    ⟨hv.1.le, hv.2.le.trans hw.le⟩
  exact ⟨y, ⟨hy', he⟩, fun z hz => h.edge_height_strictMono.injOn (hI hz.1) (hI hy') (hz.2.trans he.symm)⟩

end StripMap

end FiniteJulia
