import FiniteJulia.Welding.StripRealGrowth
import FiniteJulia.Strip.StripExtension

open Complex Set

namespace FiniteJulia

private theorem osc_point_mem {L : ℂ} {x y : ℝ} (hx : x ≤ 0)
    (hy : y ∈ Icc 0 (stripWidth L)) : atHeight x y ∈ closedStrip L := by
  simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im] using And.intro hx hy

private theorem real_increment_nonneg_of_deriv {P D : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD : ∀ t ∈ Icc a b, HasDerivAt P (D t) t)
    (hpos : ∀ t ∈ Ioo a b, 0 ≤ D t) : 0 ≤ P b - P a := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope P D hab
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => hD t (Ioo_subset_Icc_self ht))
  have hbound : 0 * (b - a) ≤ P b - P a := (le_div_iff₀ (sub_pos.mpr hab)).mp (he ▸ hpos t ht)
  rwa [zero_mul] at hbound

/-- A derivative that can drop by at most a linear function of distance from
the center is bounded by the secant across a radius-two interval. -/
private theorem derivative_center_le {P D : ℝ → ℝ} {x k c : ℝ}
    (hP : ∀ t ∈ Icc (x - 2) (x + 2), HasDerivAt P (D t) t)
    (hD : ∀ t ∈ Icc (x - 2) (x + 2), D x - k * (|t - x| + c) ≤ D t) :
    D x ≤ (P (x + 2) - P (x - 2)) / 4 + k * (1 + c) := by
  let A := D x - k * c
  let L (t : ℝ) := P t - A * (t - x) - k / 2 * (t - x)^2
  let R (t : ℝ) := P t - A * (t - x) + k / 2 * (t - x)^2
  have hL (t : ℝ) (ht : t ∈ Icc (x - 2) x) :
      HasDerivAt L (D t - A - k * (t - x)) t := by
    have hb := (hasDerivAt_id t).sub_const x
    have he := ((hP t ⟨ht.1, by linarith [ht.2]⟩).sub (hb.const_mul A)).sub
      ((hb.pow 2).const_mul (k / 2))
    convert he using 1
    simp only [Nat.cast_ofNat, id_eq, mul_one]
    ring
  have hR (t : ℝ) (ht : t ∈ Icc x (x + 2)) :
      HasDerivAt R (D t - A + k * (t - x)) t := by
    have hb := (hasDerivAt_id t).sub_const x
    have he := ((hP t ⟨by linarith [ht.1], ht.2⟩).sub (hb.const_mul A)).add
      ((hb.pow 2).const_mul (k / 2))
    convert he using 1
    simp only [Nat.cast_ofNat, id_eq, mul_one]
    ring
  have hl := real_increment_nonneg_of_deriv (by linarith : x - 2 < x) hL (by
    intro t ht
    have hb := hD t ⟨ht.1.le, by linarith [ht.2]⟩
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le)] at hb
    dsimp only [A]
    linarith)
  have hr := real_increment_nonneg_of_deriv (by linarith : x < x + 2) hR (by
    intro t ht
    have hb := hD t ⟨by linarith [ht.1], ht.2.le⟩
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hb
    dsimp only [A]
    linarith)
  dsimp only [L, R, A] at hl hr
  linarith [hl, hr]

namespace StripMap

variable {L : ℂ} {F : ℂ → ℂ}

/-- A segment steeper than the maximum derivative tilt has strictly rising
image height. -/
theorem height_lt_of_tilt (h : StripMap L F) {u v : ℂ} (hu : u ∈ closedStrip L)
    (hv : v ∈ closedStrip L) (hx : u.re ≤ v.re)
    (hy : (0.26 : ℝ) * (v.re - u.re) < v.im - u.im) :
    stripHeight F u < stripHeight F v := by
  let g (t : ℂ) := u + t * (v - u)
  let H (t : ℝ) := stripHeight F (g t)
  let D (t : ℝ) := (deriv F (g t)).im * (v.re - u.re) + (deriv F (g t)).re * (v.im - u.im)
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g t ∈ closedStrip L := by
    have hc := closedStrip_convex L hu hv (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have he : (1 - t) • u + t • v = g t := by simp only [g, Complex.real_smul, ofReal_sub, ofReal_one]; ring
    exact he ▸ hc
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt H (D t) t := by
    have hg : HasDerivAt g (v - u) (t : ℂ) := by
      simpa only [g, id_eq, one_mul] using
        ((hasDerivAt_id (t : ℂ)).mul_const (v - u)).const_add u
    have he := imCLM.hasFDerivAt.comp_hasDerivAt t
      (((h.hol _ (hmem t ht)).differentiableAt.hasDerivAt.comp (t : ℂ) hg).comp_ofReal)
    simpa only [H, D, stripHeight, Function.comp_apply, imCLM_apply, mul_im, sub_re, sub_im,
      mul_comm, add_comm] using he
  obtain ⟨q, hq, he⟩ := exists_hasDerivAt_eq_slope H D zero_lt_one
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => hD t (Ioo_subset_Icc_self ht))
  have hqp := h.pos _ (hmem q (Ioo_subset_Icc_self hq))
  have hqt := h.tilt _ (hmem q (Ioo_subset_Icc_self hq))
  have hpos : 0 < D q := by
    dsimp only [D]
    have hlo := mul_le_mul_of_nonneg_right hqt (sub_nonneg.mpr hx)
    have hhi := mul_lt_mul_of_pos_left hy hqp
    linarith
  rw [he] at hpos
  simpa [H, g, sub_pos] using hpos

private theorem horizontal_height_loss (h : StripMap L F) (hL : UpperFixed L) {x x' y : ℝ}
    (hx : x ≤ x') (hx' : x' ≤ 0) (hy : y ∈ Icc 0 (stripWidth L)) :
    0 ≤ stripHeight F (atHeight x y) - stripHeight F (atHeight x' y) ∧
      stripHeight F (atHeight x y) - stripHeight F (atHeight x' y) ≤
        (0.26 * 1.28 : ℝ) * (x' - x + 0.64) := by
  refine ⟨sub_nonneg.mpr (h.height_anti_x hx hx' hy), ?_⟩
  have htilt := h.height_increment_ge hx hx' hy
  have hreal := h.real_increment hL hx hx' hy hy
  linarith

private theorem vertical_gap_variation (h : StripMap L F) (hL : UpperFixed L)
    {x t y₁ y₂ : ℝ} (hx : x ≤ 0) (ht : t ≤ 0)
    (hy₁ : y₁ ∈ Icc 0 (stripWidth L)) (hy₂ : y₂ ∈ Icc 0 (stripWidth L)) :
    |(stripHeight F (atHeight t y₂) - stripHeight F (atHeight t y₁)) -
       (stripHeight F (atHeight x y₂) - stripHeight F (atHeight x y₁))| ≤
      (0.26 * 1.28 : ℝ) * (|t - x| + 0.64) := by
  apply abs_le.mpr
  rcases le_total x t with hxt | htx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxt)]
    obtain ⟨hl₁, hh₁⟩ := h.horizontal_height_loss hL hxt ht hy₁
    obtain ⟨hl₂, hh₂⟩ := h.horizontal_height_loss hL hxt ht hy₂
    constructor <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr htx)]
    obtain ⟨hl₁, hh₁⟩ := h.horizontal_height_loss hL htx hx hy₁
    obtain ⟨hl₂, hh₂⟩ := h.horizontal_height_loss hL htx hx hy₂
    constructor <;> linarith

private theorem primitive_increment_upper (h : StripMap L F) (hL : UpperFixed L)
    {J : ℂ → ℂ} (hJa : AnalyticOnNhd ℂ J (closedStrip L))
    (hJ' : ∀ z ∈ closedStrip L, deriv J z = F z)
    {a b y₁ y₂ : ℝ} (hab : a ≤ b) (hb : b ≤ 0)
    (hy₁ : y₁ ∈ Icc 0 (stripWidth L)) (hy₂ : y₂ ∈ Icc 0 (stripWidth L)) (hy : y₁ ≤ y₂) :
    (J (atHeight b y₂) - J (atHeight b y₁)).im - (J (atHeight a y₂) - J (atHeight a y₁)).im ≤
      (y₂ - y₁) * (1.28 * (b - a + 0.64)) := by
  have hlo := (h.vertical_primitive_bounds hJa hJ' (hab.trans hb) hy₁ hy₂ hy).1
  have hhi := (h.vertical_primitive_bounds hJa hJ' hb hy₁ hy₂ hy).2
  have hD := h.real_increment hL hab hb
    (show (0 : ℝ) ∈ Icc 0 (stripWidth L) from ⟨le_rfl, hL.stripWidth_pos.le⟩)
    (show stripWidth L ∈ Icc 0 (stripWidth L) from ⟨hL.stripWidth_pos.le, le_rfl⟩)
  calc
    _ ≤ (y₂ - y₁) * ((F (atHeight b (stripWidth L))).re - (F (atHeight a 0)).re) := by
      rw [mul_sub]
      exact sub_le_sub hhi hlo
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hy)

private theorem seam_height (h : StripMap L F) (hL : UpperFixed L) {x : ℝ} (hx : x ≤ 0) :
    stripHeight F (atHeight x (stripWidth L)) =
      stripHeight F (atHeight (seamT L.im x) 0) + 2 * Real.pi := by
  simpa [atHeight, hL.seamC_ofReal, stripHeight, add_im, mul_im, mul_re] using
    congrArg Complex.im (h.seam x hx).self_of_nhds

private theorem seam_displacement (hL : UpperFixed L) {x : ℝ} (hx : x ≤ 0) :
    x ≤ seamT L.im x ∧ seamT L.im x ≤ x + 0.32 ∧ seamT L.im x ≤ 0 := by
  have hπ : L.im < Real.pi := by linarith [hL.lt, Real.pi_pos]
  have hn : seamT L.im x ≤ 0 := by
    simpa only [seamT_zero] using (seamT_strictMono hL.pos hπ).monotone hx
  rcases hx.lt_or_eq with hx | rfl
  · obtain ⟨hlo, hhi⟩ := seamT_position_bounds hL hx
    exact ⟨hlo, hhi.trans (by linarith [hL.precise_bounds.2.1]), hn⟩
  · rw [seamT_zero]
    norm_num

private theorem seam_height_defect_le (h : StripMap L F) (hL : UpperFixed L) {x : ℝ} (hx : x ≤ 0) :
    2 * Real.pi - (stripHeight F (atHeight x (stripWidth L)) - stripHeight F (atHeight x 0)) ≤
      (0.26 * 1.28 : ℝ) * 0.96 := by
  obtain ⟨hlo, hhi, hn⟩ := seam_displacement hL hx
  have hloss := (h.horizontal_height_loss hL hlo hn
    (show (0 : ℝ) ∈ Icc 0 (stripWidth L) from ⟨le_rfl, hL.stripWidth_pos.le⟩)).2
  rw [h.seam_height hL hx]
  linarith [mul_le_mul_of_nonneg_left (show seamT L.im x - x + 0.64 ≤ 0.96 by linarith)
    (by norm_num : 0 ≤ (0.26 * 1.28 : ℝ))]

private theorem vertical_gap_le (h : StripMap L F) (hL : UpperFixed L)
    {x y₁ y₂ : ℝ} (hx : x ≤ -2) (hy₁ : y₁ ∈ Icc 0 (stripWidth L))
    (hy₂ : y₂ ∈ Icc 0 (stripWidth L)) (hy : y₁ ≤ y₂) :
    stripHeight F (atHeight x y₂) - stripHeight F (atHeight x y₁) ≤
      (y₂ - y₁) * (1.28 * 1.16) + (0.26 * 1.28 : ℝ) * 1.64 := by
  obtain ⟨J, hJa, hJ'⟩ := hL.closed_strip_primitive h.hol
  let P (t : ℝ) := (J (atHeight t y₂) - J (atHeight t y₁)).im
  let D (t : ℝ) := stripHeight F (atHeight t y₂) - stripHeight F (atHeight t y₁)
  have hx₀ : x ≤ 0 := by linarith
  have hP (t : ℝ) (ht : t ∈ Icc (x - 2) (x + 2)) :
      HasDerivAt P (D t) t :=
    horizontal_primitive_hasDerivAt hJa hJ' (by linarith [ht.2]) hy₁ hy₂
  have hmean := derivative_center_le (k := 0.26 * 1.28) (c := 0.64) hP (by
    intro t ht
    have h := (abs_le.mp (h.vertical_gap_variation (t := t) hL hx₀ (by linarith [ht.2]) hy₁ hy₂)).1
    change -((0.26 * 1.28 : ℝ) * (|t - x| + 0.64)) ≤ D t - D x at h
    linarith)
  have hbound := h.primitive_increment_upper hL hJa hJ'
    (show x - 2 ≤ x + 2 by linarith) (show x + 2 ≤ 0 by linarith) hy₁ hy₂ hy
  change P (x + 2) - P (x - 2) ≤ (y₂ - y₁) * (1.28 * ((x + 2) - (x - 2) + 0.64)) at hbound
  change D x ≤ _
  linarith

private theorem vertical_gap_complement_le (h : StripMap L F) (hL : UpperFixed L)
    {x y₁ y₂ : ℝ} (hx : x ≤ -3) (hy₁ : y₁ ∈ Icc 0 (stripWidth L))
    (hy₂ : y₂ ∈ Icc 0 (stripWidth L)) :
    2 * Real.pi - (stripHeight F (atHeight x y₂) - stripHeight F (atHeight x y₁)) ≤
      (stripWidth L - (y₂ - y₁)) * (1.28 * 1.16) + (0.26 * 1.28 : ℝ) * (1.64 + 0.96) := by
  obtain ⟨J, hJa, hJ'⟩ := hL.closed_strip_primitive h.hol
  let d := stripWidth L
  let P (t : ℝ) := (J (atHeight t y₂) - J (atHeight t y₁)).im
  let D (t : ℝ) := stripHeight F (atHeight t y₂) - stripHeight F (atHeight t y₁)
  let Q (t : ℝ) := 2 * Real.pi * t - P t
  let S (t : ℝ) := 2 * Real.pi * t - (J (atHeight t d) - J (atHeight t 0)).im
  let S' (t : ℝ) := 2 * Real.pi - (stripHeight F (atHeight t d) - stripHeight F (atHeight t 0))
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hL.stripWidth_pos.le⟩
  have h1 : d ∈ Icc 0 d := ⟨hL.stripWidth_pos.le, le_rfl⟩
  have hlr : x - 2 < x + 2 := by linarith
  have hr₀ : x + 2 ≤ 0 := by linarith
  have hx₀ : x ≤ 0 := by linarith
  have hlin (t : ℝ) : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa only [mul_one] using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hQ (t : ℝ) (ht : t ∈ Icc (x - 2) (x + 2)) :
      HasDerivAt Q (2 * Real.pi - D t) t :=
    (hlin t).sub (horizontal_primitive_hasDerivAt hJa hJ' (ht.2.trans hr₀) hy₁ hy₂)
  have hmean := derivative_center_le (k := 0.26 * 1.28) (c := 0.64) hQ (by
    intro t ht
    have h := (abs_le.mp (h.vertical_gap_variation hL hx₀ (ht.2.trans hr₀) hy₁ hy₂)).2
    change D t - D x ≤ (0.26 * 1.28 : ℝ) * (|t - x| + 0.64) at h
    linarith)
  have hS (t : ℝ) (ht : t ∈ Icc (x - 2) (x + 2)) : HasDerivAt S (S' t) t :=
    (hlin t).sub (horizontal_primitive_hasDerivAt hJa hJ' (ht.2.trans hr₀) h0 h1)
  obtain ⟨q, hq, hqS⟩ := exists_hasDerivAt_eq_slope S S' hlr
    (fun t ht => (hS t ht).continuousAt.continuousWithinAt)
    (fun t ht => hS t (Ioo_subset_Icc_self ht))
  have hSbound : S (x + 2) - S (x - 2) ≤ 4 * ((0.26 * 1.28 : ℝ) * 0.96) := by
    have he : S (x + 2) - S (x - 2) = S' q * 4 := by
      have he := (eq_div_iff (sub_ne_zero.mpr hlr.ne')).mp hqS
      linarith
    rw [he]
    exact (mul_le_mul_of_nonneg_right (h.seam_height_defect_le hL (hq.2.le.trans hr₀))
      (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (mul_comm _ _)
  have hbelow := h.primitive_increment_upper hL hJa hJ' hlr.le hr₀ h0 hy₁ hy₁.1
  have habove := h.primitive_increment_upper hL hJa hJ' hlr.le hr₀ hy₂ h1 hy₂.2
  have hQeq :
      Q (x + 2) - Q (x - 2) = S (x + 2) - S (x - 2) +
        ((J (atHeight (x + 2) y₁) - J (atHeight (x + 2) 0)).im -
          (J (atHeight (x - 2) y₁) - J (atHeight (x - 2) 0)).im) +
        ((J (atHeight (x + 2) d) - J (atHeight (x + 2) y₂)).im -
          (J (atHeight (x - 2) d) - J (atHeight (x - 2) y₂)).im) := by
    simp only [Q, S, P, sub_im]
    ring
  rw [hQeq] at hmean
  change 2 * Real.pi - D x ≤ _
  change _ ≤ (y₁ - 0) * (1.28 * ((x + 2) - (x - 2) + 0.64)) at hbelow
  change _ ≤ (d - y₂) * (1.28 * ((x + 2) - (x - 2) + 0.64)) at habove
  have hbound := add_le_add (add_le_add hSbound hbelow) habove
  change _ ≤ (d - (y₂ - y₁)) * _ + _
  linarith

/-- A rise between 1.2 and 1.48 over a horizontal displacement at most one
has image height increment strictly between zero and half a turn. -/
theorem height_rise_short (h : StripMap L F) (hL : UpperFixed L) {u v : ℂ}
    (hu : u ∈ closedStrip L) (hv : v ∈ closedStrip L)
    (hux : u.re ≤ -3) (huv : u.re ≤ v.re) (hxgap : v.re ≤ u.re + 1)
    (hlo : 1.2 ≤ v.im - u.im) (hhi : v.im - u.im ≤ 1.48) :
    0 < stripHeight F v - stripHeight F u ∧ stripHeight F v - stripHeight F u < Real.pi := by
  refine ⟨sub_pos.mpr (h.height_lt_of_tilt hu hv huv (by linarith)), ?_⟩
  have ha := h.height_anti_x huv hv.1 hv.2
  rw [atHeight_re_im] at ha
  have hbound := h.vertical_gap_le hL (show u.re ≤ -2 by linarith only [hux]) hu.2 hv.2 (by linarith : u.im ≤ v.im)
  rw [atHeight_re_im] at hbound
  linarith [Real.pi_gt_three]

/-- Short rises are separated from both zero and a half turn throughout
the strip to the left of the radius-two averaging interval. -/
theorem height_rise_moderate (h : StripMap L F) (hL : UpperFixed L) {u v : ℂ}
    (hu : u ∈ closedStrip L) (hv : v ∈ closedStrip L)
    (hux : u.re ≤ -2) (huv : u.re ≤ v.re) (hxgap : v.re ≤ u.re + 1)
    (hlo : 1 ≤ v.im - u.im) (hhi : v.im - u.im ≤ 1.6) :
    0 < stripHeight F v - stripHeight F u ∧ stripHeight F v - stripHeight F u < Real.pi := by
  refine ⟨sub_pos.mpr (h.height_lt_of_tilt hu hv huv (by linarith)), ?_⟩
  have ha := h.height_anti_x huv hv.1 hv.2
  rw [atHeight_re_im] at ha
  have hbound := h.vertical_gap_le hL hux hu.2 hv.2 (by linarith : u.im ≤ v.im)
  rw [atHeight_re_im] at hbound
  linarith only [ha, hbound, hhi, Real.pi_gt_three]

/-- A drop between 3.45 and 3.8 over horizontal displacement between 0.45 and
0.85 has image height decrement strictly between half and a full turn. -/
theorem height_drop_long (h : StripMap L F) (hL : UpperFixed L) {u v : ℂ}
    (hu : u ∈ closedStrip L) (hv : v ∈ closedStrip L)
    (hux : u.re ≤ -3) (huv : u.re ≤ v.re) (hxgap : v.re ≤ u.re + 1)
    (hlo : 3.45 ≤ u.im - v.im) (hhi : u.im - v.im ≤ 3.8)
    (hxlo : 0.45 ≤ v.re - u.re) (hxhi : v.re - u.re ≤ 0.85) :
    Real.pi < stripHeight F u - stripHeight F v ∧
      stripHeight F u - stripHeight F v < 2 * Real.pi := by
  let d := stripWidth L
  have hdlo : 4.94 < d := by unfold d stripWidth; linarith [Real.pi_gt_d6, hL.precise_bounds.2.2.2]
  have hdhi : d < 4.95 := by unfold d stripWidth; linarith [Real.pi_lt_d6, hL.precise_bounds.2.2.1]
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hL.stripWidth_pos.le⟩
  have h1 : d ∈ Icc 0 d := ⟨hL.stripWidth_pos.le, le_rfl⟩
  constructor
  · have ha := h.height_anti_x huv hv.1 hv.2
    rw [atHeight_re_im] at ha
    have hbound := h.vertical_gap_complement_le hL hux hv.2 hu.2
    rw [atHeight_re_im] at hbound
    change _ ≤ (d - (u.im - v.im)) * _ + _ at hbound
    linarith [Real.pi_gt_d6]
  by_cases hvlo : (1 / 2 : ℝ) ≤ v.im
  · obtain ⟨hs₁, hs₂, hs₃⟩ := seam_displacement hL hu.1
    have hmem : atHeight (seamT L.im u.re) 0 ∈ closedStrip L := osc_point_mem hs₃ h0
    have hcmp := h.height_lt_of_tilt hmem hv (by rw [atHeight_re]; linarith) (by
      rw [atHeight_re, atHeight_im]
      linarith)
    have htop := h.height_mono_y hu.1 hu.2 h1 hu.2.2
    rw [atHeight_re_im, h.seam_height hL hu.1] at htop
    linarith
  · have hvneg : v.re < 0 := by linarith
    obtain ⟨t, ht, hT⟩ := seamT_onto_negative hL hvneg
    obtain ⟨hs₁, hs₂, hs₃⟩ := seam_displacement hL ht.le
    rw [hT] at hs₁ hs₂
    have hmem : atHeight t d ∈ closedStrip L := osc_point_mem ht.le h1
    have hcmp := h.height_lt_of_tilt hu hmem (by rw [atHeight_re]; linarith) (by
      rw [atHeight_re, atHeight_im]
      linarith)
    rw [h.seam_height hL ht.le, hT] at hcmp
    have hbot := h.height_mono_y hv.1 h0 hv.2 hv.2.1
    rw [atHeight_re_im] at hbot
    linarith

end StripMap

end FiniteJulia
