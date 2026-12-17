import FiniteJulia.Winding.StripHeight
import FiniteJulia.Strip.ClosedPrimitive
import FiniteJulia.Constants.PreciseFixed
import FiniteJulia.Strip.SeamRealBounds

open Complex Set

namespace FiniteJulia

private theorem atHeight_mem_closedStrip {L : ℂ} {x y : ℝ}
    (hx : x ≤ 0) (hy : y ∈ Icc 0 (stripWidth L)) :
    atHeight x y ∈ closedStrip L := by
  simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im] using And.intro hx hy

private theorem horizontal_hasDerivAt {f : ℂ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℂ f (atHeight x y)) :
    HasDerivAt (fun t : ℝ => f (atHeight t y)) (deriv f (atHeight x y)) x := by
  have hshift := (hasDerivAt_id (x : ℂ)).add_const ((y : ℂ) * I)
  have h := (hf.hasDerivAt.comp (x : ℂ) hshift).comp_ofReal
  simpa only [atHeight, Function.comp_apply, id_eq, mul_one] using h

private theorem vertical_hasDerivAt {f : ℂ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℂ f (atHeight x y)) :
    HasDerivAt (fun t : ℝ => f (atHeight x t)) (deriv f (atHeight x y) * I) y := by
  let g (w : ℂ) := (x : ℂ) + w * I
  have hg : HasDerivAt g I (y : ℂ) := by
    simpa only [g, id_eq, one_mul] using
      ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)
  have hD : HasDerivAt f (deriv f (atHeight x y)) (g (y : ℂ)) := hf.hasDerivAt
  have h := (hD.comp (y : ℂ) hg).comp_ofReal
  exact h

private theorem exists_increment_eq_deriv_mul {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) :
    ∃ q ∈ Icc a b, g b - g a = g' q * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by simp⟩
  obtain ⟨q, hq, he⟩ := exists_hasDerivAt_eq_slope g g' hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  exact ⟨q, Ioo_subset_Icc_self hq, ((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩

namespace StripMap

variable {L : ℂ} {F : ℂ → ℂ}

theorem real_mono_x (h : StripMap L F) {x x' y : ℝ} (hx : x ≤ x') (hx' : x' ≤ 0)
    (hy : y ∈ Icc 0 (stripWidth L)) :
    (F (atHeight x y)).re ≤ (F (atHeight x' y)).re := by
  obtain ⟨q, hq, hEq⟩ := exists_increment_eq_deriv_mul
    (g := fun t => (F (atHeight t y)).re) (g' := fun t => (deriv F (atHeight t y)).re) hx
    (fun t ht => reCLM.hasFDerivAt.comp_hasDerivAt t
      (horizontal_hasDerivAt (h.hol _ (atHeight_mem_closedStrip (ht.2.trans hx') hy)).differentiableAt))
  exact sub_nonneg.mp (hEq.symm ▸ mul_nonneg
    (h.pos _ (atHeight_mem_closedStrip (hq.2.trans hx') hy)).le (sub_nonneg.mpr hx))

theorem real_mono_y (h : StripMap L F) {x y y' : ℝ} (hx : x ≤ 0)
    (hy : y ∈ Icc 0 (stripWidth L)) (hy' : y' ∈ Icc 0 (stripWidth L)) (hyy : y ≤ y') :
    (F (atHeight x y)).re ≤ (F (atHeight x y')).re := by
  have hmem (t : ℝ) (ht : t ∈ Icc y y') : atHeight x t ∈ closedStrip L :=
    atHeight_mem_closedStrip hx ⟨hy.1.trans ht.1, ht.2.trans hy'.2⟩
  obtain ⟨q, hq, hEq⟩ := exists_increment_eq_deriv_mul
    (g := fun t => (F (atHeight x t)).re) (g' := fun t => -(deriv F (atHeight x t)).im) hyy (by
      intro t ht
      simpa only [Function.comp_apply, reCLM_apply, mul_I_re] using
        reCLM.hasFDerivAt.comp_hasDerivAt t (vertical_hasDerivAt (h.hol _ (hmem t ht)).differentiableAt))
  exact sub_nonneg.mp
    (hEq.symm ▸ mul_nonneg (neg_nonneg.mpr (h.neg _ (hmem q hq))) (sub_nonneg.mpr hyy))

theorem height_anti_x (h : StripMap L F) {x x' y : ℝ} (hx : x ≤ x') (hx' : x' ≤ 0)
    (hy : y ∈ Icc 0 (stripWidth L)) :
    stripHeight F (atHeight x' y) ≤ stripHeight F (atHeight x y) := by
  obtain ⟨q, hq, hEq⟩ := exists_increment_eq_deriv_mul
    (g := fun t => stripHeight F (atHeight t y)) (g' := fun t => (deriv F (atHeight t y)).im) hx
    (fun t ht => imCLM.hasFDerivAt.comp_hasDerivAt t
      (horizontal_hasDerivAt (h.hol _ (atHeight_mem_closedStrip (ht.2.trans hx') hy)).differentiableAt))
  exact sub_nonpos.mp (hEq.symm ▸ mul_nonpos_of_nonpos_of_nonneg
    (h.neg _ (atHeight_mem_closedStrip (hq.2.trans hx') hy)) (sub_nonneg.mpr hx))

theorem height_mono_y (h : StripMap L F) {x y y' : ℝ} (hx : x ≤ 0)
    (hy : y ∈ Icc 0 (stripWidth L)) (hy' : y' ∈ Icc 0 (stripWidth L)) (hyy : y ≤ y') :
    stripHeight F (atHeight x y) ≤ stripHeight F (atHeight x y') := by
  have hmem (t : ℝ) (ht : t ∈ Icc y y') : atHeight x t ∈ closedStrip L :=
    atHeight_mem_closedStrip hx ⟨hy.1.trans ht.1, ht.2.trans hy'.2⟩
  obtain ⟨q, hq, hEq⟩ := exists_increment_eq_deriv_mul
    (g := fun t => stripHeight F (atHeight x t)) (g' := fun t => (deriv F (atHeight x t)).re) hyy (by
      intro t ht
      simpa only [stripHeight, Function.comp_apply, imCLM_apply, mul_I_im] using
        imCLM.hasFDerivAt.comp_hasDerivAt t (vertical_hasDerivAt (h.hol _ (hmem t ht)).differentiableAt))
  exact sub_nonneg.mp (hEq.symm ▸ mul_nonneg (h.pos _ (hmem q hq)).le (sub_nonneg.mpr hyy))

/-- Horizontal displacement obeys the lower tilt bound on the derivative. -/
theorem height_increment_ge (h : StripMap L F) {x x' y : ℝ} (hx : x ≤ x') (hx' : x' ≤ 0)
    (hy : y ∈ Icc 0 (stripWidth L)) :
    -(0.26 : ℝ) * ((F (atHeight x' y)).re - (F (atHeight x y)).re) ≤
      stripHeight F (atHeight x' y) - stripHeight F (atHeight x y) := by
  let g (t : ℝ) := stripHeight F (atHeight t y) + 0.26 * (F (atHeight t y)).re
  let g' (t : ℝ) := (deriv F (atHeight t y)).im + 0.26 * (deriv F (atHeight t y)).re
  obtain ⟨q, hq, hEq⟩ := exists_increment_eq_deriv_mul (g := g) (g' := g') hx (by
    intro t ht
    have hd := horizontal_hasDerivAt
      (h.hol _ (atHeight_mem_closedStrip (ht.2.trans hx') hy)).differentiableAt
    exact (imCLM.hasFDerivAt.comp_hasDerivAt t hd).add
      ((reCLM.hasFDerivAt.comp_hasDerivAt t hd).const_mul 0.26))
  have hg : 0 ≤ g' q := by
    have hh := h.tilt _ (atHeight_mem_closedStrip (hq.2.trans hx') hy)
    dsimp only [g']
    linarith
  have hdiff : 0 ≤ g x' - g x := hEq.symm ▸ mul_nonneg hg (sub_nonneg.mpr hx)
  dsimp only [g] at hdiff
  linarith

/-- The imaginary increment of a primitive along any vertical subinterval is
bounded by the interval length times the real part on the two strip edges. -/
theorem vertical_primitive_bounds (h : StripMap L F) {J : ℂ → ℂ}
    (hJa : AnalyticOnNhd ℂ J (closedStrip L)) (hJ' : ∀ z ∈ closedStrip L, deriv J z = F z)
    {x y₁ y₂ : ℝ} (hx : x ≤ 0) (hy₁ : y₁ ∈ Icc 0 (stripWidth L))
    (hy₂ : y₂ ∈ Icc 0 (stripWidth L)) (hy₁₂ : y₁ ≤ y₂) :
    (y₂ - y₁) * (F (atHeight x 0)).re ≤ (J (atHeight x y₂) - J (atHeight x y₁)).im ∧
      (J (atHeight x y₂) - J (atHeight x y₁)).im ≤ (y₂ - y₁) * (F (atHeight x (stripWidth L))).re := by
  obtain ⟨q, hq, he⟩ := exists_increment_eq_deriv_mul
    (g := fun t => (J (atHeight x t)).im) (g' := fun t => (F (atHeight x t)).re) hy₁₂ (by
      intro t ht
      have hmem : atHeight x t ∈ closedStrip L :=
        atHeight_mem_closedStrip hx ⟨hy₁.1.trans ht.1, ht.2.trans hy₂.2⟩
      simpa only [Function.comp_apply, imCLM_apply, mul_I_im, hJ' _ hmem] using
        imCLM.hasFDerivAt.comp_hasDerivAt t (vertical_hasDerivAt (hJa _ hmem).differentiableAt))
  have hqD : q ∈ Icc 0 (stripWidth L) := ⟨hy₁.1.trans hq.1, hq.2.trans hy₂.2⟩
  have hd : 0 ≤ stripWidth L := hqD.1.trans hqD.2
  have hlow := h.real_mono_y hx ⟨le_rfl, hd⟩ hqD hqD.1
  have hhigh := h.real_mono_y hx hqD ⟨hd, le_rfl⟩ hqD.2
  rw [sub_im, he, mul_comm (F (atHeight x q)).re]
  exact ⟨mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hy₁₂),
    mul_le_mul_of_nonneg_left hhigh (sub_nonneg.mpr hy₁₂)⟩

end StripMap

/-- The derivative of the vertical imaginary primitive increment under a
horizontal translation is the difference of the two image heights. -/
theorem horizontal_primitive_hasDerivAt {L : ℂ} {F J : ℂ → ℂ}
    (hJa : AnalyticOnNhd ℂ J (closedStrip L)) (hJ' : ∀ z ∈ closedStrip L, deriv J z = F z)
    {x y₁ y₂ : ℝ} (hx : x ≤ 0) (hy₁ : y₁ ∈ Icc 0 (stripWidth L)) (hy₂ : y₂ ∈ Icc 0 (stripWidth L)) :
    HasDerivAt (fun t => (J (atHeight t y₂) - J (atHeight t y₁)).im)
      (stripHeight F (atHeight x y₂) - stripHeight F (atHeight x y₁)) x := by
  have h₁ := atHeight_mem_closedStrip hx hy₁
  have h₂ := atHeight_mem_closedStrip hx hy₂
  have hd₁ := horizontal_hasDerivAt (hJa _ h₁).differentiableAt
  have hd₂ := horizontal_hasDerivAt (hJa _ h₂).differentiableAt
  simpa only [Function.comp_apply, imCLM_apply, Pi.sub_apply, sub_im, hJ' _ h₁, hJ' _ h₂,
    stripHeight] using imCLM.hasFDerivAt.comp_hasDerivAt x (hd₂.sub hd₁)

/-- Mean-value identity for the change of a vertical primitive increment
under horizontal translation. -/
theorem horizontal_primitive_mvt {L : ℂ} {F J : ℂ → ℂ}
    (hJa : AnalyticOnNhd ℂ J (closedStrip L)) (hJ' : ∀ z ∈ closedStrip L, deriv J z = F z)
    {x x' y₁ y₂ : ℝ} (hx : x ≤ x') (hx' : x' ≤ 0)
    (hy₁ : y₁ ∈ Icc 0 (stripWidth L)) (hy₂ : y₂ ∈ Icc 0 (stripWidth L)) :
    ∃ q ∈ Icc x x',
      (J (atHeight x' y₂) - J (atHeight x' y₁)).im -
        (J (atHeight x y₂) - J (atHeight x y₁)).im =
        (stripHeight F (atHeight q y₂) - stripHeight F (atHeight q y₁)) * (x' - x) :=
  exists_increment_eq_deriv_mul hx
    (fun _ ht => horizontal_primitive_hasDerivAt hJa hJ' (ht.2.trans hx') hy₁ hy₂)

private theorem seamT_shift_bounds {L : ℂ} (h : UpperFixed L) {x : ℝ} (hx : x ≤ 0) :
    x ≤ seamT L.im x ∧ seamT L.im x ≤ x + 0.32 ∧ seamT L.im x ≤ 0 := by
  have hb : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  have hn : seamT L.im x ≤ 0 := by
    simpa only [seamT_zero] using (seamT_strictMono h.pos hb).monotone hx
  rcases hx.lt_or_eq with hx | rfl
  · obtain ⟨hlo, hhi⟩ := seamT_position_bounds h hx
    exact ⟨hlo, hhi.trans (by linarith [h.precise_bounds.2.1]), hn⟩
  · rw [seamT_zero]
    norm_num

/-- The edges of the strip are identified by the real seam transition,
with an additive full turn in image height. -/
private theorem strip_seam_atHeight {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) (x : ℝ) (hx : x ≤ 0) :
    F (atHeight x (stripWidth L)) = F (atHeight (seamT L.im x) 0) + 2 * (Real.pi : ℂ) * I := by
  simpa only [atHeight, ofReal_zero, zero_mul, add_zero, hL.seamC_ofReal] using
    (h.seam x hx).self_of_nhds

/-- The mean strip width in the image controls the real increment between
any two heights, including the two horizontal edges. -/
theorem StripMap.real_increment_bounded {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F) (hL : UpperFixed L)
    {x x' y y' : ℝ} (hx : x ≤ x') (hx' : x' ≤ 0)
    (hy : y ∈ Icc 0 (stripWidth L)) (hy' : y' ∈ Icc 0 (stripWidth L)) :
    (F (atHeight x' y')).re - (F (atHeight x y)).re ≤ 1.28 * (min 0 (x' + 0.32) - x + 0.32) := by
  let d := stripWidth L
  let a := x - 0.32
  let b := min 0 (x' + 0.32)
  have ha : a ≤ 0 := by dsimp [a]; linarith [hx.trans hx']
  have hb : b ≤ 0 := min_le_left _ _
  have hab : a ≤ b := le_min ha (by dsimp [a]; linarith)
  have hd : 0 < d := hL.stripWidth_pos
  have h₀ : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have h₁ : d ∈ Icc 0 d := ⟨hd.le, le_rfl⟩
  obtain ⟨J, hJa, hJ'⟩ := hL.closed_strip_primitive h.hol
  let P (t : ℝ) := (J (atHeight t d) - J (atHeight t 0)).im
  have hP (t : ℝ) (ht : t ≤ 0) :
      d * (F (atHeight t 0)).re ≤ P t ∧ P t ≤ d * (F (atHeight t d)).re := by
    simpa only [P, sub_zero] using h.vertical_primitive_bounds hJa hJ' ht h₀ h₁ hd.le
  have hre (t : ℝ) (ht : t ≤ 0) :
      (F (atHeight t d)).re = (F (atHeight (seamT L.im t) 0)).re := by
    have he := congrArg Complex.re (strip_seam_atHeight h hL t ht)
    simpa [d, Complex.add_re, Complex.mul_re, Complex.mul_im] using he
  have him (t : ℝ) (ht : t ≤ 0) :
      stripHeight F (atHeight t d) = stripHeight F (atHeight (seamT L.im t) 0) + 2 * Real.pi := by
    have he := congrArg Complex.im (strip_seam_atHeight h hL t ht)
    simpa [d, stripHeight, Complex.add_im, Complex.mul_re, Complex.mul_im] using he
  have haT := seamT_shift_bounds hL ha
  have hx'T := seamT_shift_bounds hL hx'
  have haTx : seamT L.im a ≤ x := haT.2.1.trans (by dsimp [a]; linarith)
  have hx'Tb : seamT L.im x' ≤ b := le_min hx'T.2.2 hx'T.2.1
  have hPlo : P a ≤ d * (F (atHeight x y)).re := by
    calc
      _ ≤ d * (F (atHeight a d)).re := (hP a ha).2
      _ = d * (F (atHeight (seamT L.im a) 0)).re := by rw [hre a ha]
      _ ≤ d * (F (atHeight x 0)).re :=
        mul_le_mul_of_nonneg_left (h.real_mono_x haTx (hx.trans hx') h₀) hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.real_mono_y (hx.trans hx') h₀ hy hy.1) hd.le
  have hPhi : d * (F (atHeight x' y')).re ≤ P b := by
    calc
      _ ≤ d * (F (atHeight x' d)).re :=
        mul_le_mul_of_nonneg_left (h.real_mono_y hx' hy' h₁ hy'.2) hd.le
      _ = d * (F (atHeight (seamT L.im x') 0)).re := by rw [hre x' hx']
      _ ≤ d * (F (atHeight b 0)).re := mul_le_mul_of_nonneg_left
        (h.real_mono_x hx'Tb hb h₀) hd.le
      _ ≤ _ := (hP b hb).1
  obtain ⟨q, hq, hqP⟩ := horizontal_primitive_mvt hJa hJ' hab hb h₀ h₁
  have hq₀ := hq.2.trans hb
  have hqT := seamT_shift_bounds hL hq₀
  have hHeight : stripHeight F (atHeight q d) - stripHeight F (atHeight q 0) ≤ 2 * Real.pi := by
    rw [him q hq₀]
    linarith [h.height_anti_x hqT.1 hqT.2.2 h₀]
  have hrate : 2 * Real.pi ≤ 1.28 * d := by
    dsimp [d, stripWidth]
    linarith [Real.pi_gt_d6, hL.precise_bounds.2.2.2]
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ P b - P a := by rw [mul_sub]; exact sub_le_sub hPhi hPlo
    _ ≤ (2 * Real.pi) * (b - a) := by
      change P b - P a = _ at hqP
      rw [hqP]
      exact mul_le_mul_of_nonneg_right hHeight (sub_nonneg.mpr hab)
    _ ≤ (1.28 * d) * (b - a) := mul_le_mul_of_nonneg_right hrate (sub_nonneg.mpr hab)
    _ = _ := by dsimp [b, a]; ring

theorem StripMap.real_increment {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F) (hL : UpperFixed L)
    {x x' y y' : ℝ} (hx : x ≤ x') (hx' : x' ≤ 0)
    (hy : y ∈ Icc 0 (stripWidth L)) (hy' : y' ∈ Icc 0 (stripWidth L)) :
    (F (atHeight x' y')).re - (F (atHeight x y)).re ≤ 1.28 * (x' - x + 0.64) := by
  have hm := h.real_increment_bounded hL hx hx' hy hy'
  linarith only [hm, min_le_right 0 (x' + 0.32)]

end FiniteJulia
