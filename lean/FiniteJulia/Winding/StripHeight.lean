import FiniteJulia.Winding.StripEdgeMid

/-! Interior height estimates from the derivative tilt of a strip map. -/

open Complex Set

namespace FiniteJulia

/-- The imaginary coordinate of a strip map. -/
def stripHeight (F : ℂ → ℂ) (z : ℂ) : ℝ := (F z).im

namespace StripMap

variable {L : ℂ} {F : ℂ → ℂ}

private theorem height_line_deriv (h : StripMap L F) (a m x : ℝ)
    (hx : atHeight x (a + m * x) ∈ closedStrip L) :
    HasDerivAt (fun t : ℝ => stripHeight F (atHeight t (a + m * t)))
      ((deriv F (atHeight x (a + m * x))).im + m * (deriv F (atHeight x (a + m * x))).re) x := by
  let V (t : ℂ) := t * (1 + (m : ℂ) * I) + (a : ℂ) * I
  have hVRule (t : ℝ) : V (t : ℂ) = atHeight t (a + m * t) := by
    dsimp [V, atHeight]
    push_cast
    ring
  have hD : HasDerivAt V (1 + (m : ℂ) * I) (x : ℂ) := by
    simpa only [V, id_eq, one_mul] using
      (((hasDerivAt_id (x : ℂ)).mul_const (1 + (m : ℂ) * I)).add_const ((a : ℂ) * I))
  have hF := (h.hol _ hx).differentiableAt.hasDerivAt
  have hcomp := (hF.comp_of_eq (x : ℂ) hD (hVRule x).symm).comp_ofReal
  have hproj := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hcomp
  simpa [stripHeight, Function.comp_apply, hVRule, Complex.mul_im, Complex.mul_re,
    mul_comm, add_comm] using hproj

private theorem height_line_increment (h : StripMap L F) {a m x : ℝ} (hx : x < 0)
    (hm : ∀ t ∈ Icc x 0, atHeight t (a + m * t) ∈ closedStrip L) :
    ∃ q ∈ Ioo x 0,
      stripHeight F (atHeight 0 a) - stripHeight F (atHeight x (a + m * x)) =
        ((deriv F (atHeight q (a + m * q))).im + m * (deriv F (atHeight q (a + m * q))).re) * (0 - x) := by
  obtain ⟨q, hq, he⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => stripHeight F (atHeight t (a + m * t)))
    (fun t : ℝ => (deriv F (atHeight t (a + m * t))).im +
      m * (deriv F (atHeight t (a + m * t))).re) hx
    (fun t ht => (h.height_line_deriv a m t (hm t ht)).continuousAt.continuousWithinAt)
    (fun t ht => h.height_line_deriv a m t (hm t (Ioo_subset_Icc_self ht)))
  refine ⟨q, hq, ?_⟩
  simpa only [mul_zero, add_zero] using (div_eq_iff (sub_ne_zero.mpr hx.ne')).mp he.symm

/-- Moving horizontally to the right edge cannot increase the image height. -/
theorem edge_height_le (h : StripMap L F) {z : ℂ} (hz : z ∈ closedStrip L) :
    stripHeight F (atHeight 0 z.im) ≤ stripHeight F z := by
  rcases hz.1.lt_or_eq with hx | hx
  · have hm (t : ℝ) (ht : t ∈ Icc z.re 0) : atHeight t (z.im + 0 * t) ∈ closedStrip L := by
      simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im, zero_mul, add_zero] using
        And.intro ht.2 hz.2
    obtain ⟨q, hq, hEq⟩ := h.height_line_increment (m := 0) (a := z.im) hx hm
    simp only [zero_mul, add_zero, atHeight_re_im] at hEq
    have hsign := h.neg _ (hm q (Ioo_subset_Icc_self hq))
    simp only [zero_mul, add_zero] at hsign
    exact sub_nonpos.mp (hEq.symm ▸ mul_nonpos_of_nonpos_of_nonneg hsign (sub_nonneg.mpr hx.le))
  · rw [← hx, atHeight_re_im]

/-- Moving to the right edge along a line of slope `0.26` cannot decrease
the image height, provided the segment stays in the strip. -/
theorem height_le_tilt_edge (h : StripMap L F) {z : ℂ} (hz : z ∈ closedStrip L)
    (hcap : z.im - 0.26 * z.re ≤ stripWidth L) :
    stripHeight F z ≤ stripHeight F (atHeight 0 (z.im - 0.26 * z.re)) := by
  let a := z.im - 0.26 * z.re
  rcases hz.1.lt_or_eq with hx | hx
  · have hm (t : ℝ) (ht : t ∈ Icc z.re 0) : atHeight t (a + 0.26 * t) ∈ closedStrip L := by
      simp only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im]
      change a ≤ stripWidth L at hcap
      refine ⟨ht.2, ?_, hcap.trans' (by linarith [ht.2])⟩
      dsimp [a]
      linarith [hz.2.1, ht.1]
    obtain ⟨q, hq, hEq⟩ := h.height_line_increment (a := a) (m := 0.26) hx hm
    have hstart : a + 0.26 * z.re = z.im := by dsimp [a]; ring
    rw [hstart, atHeight_re_im] at hEq
    have htilt := h.tilt _ (hm q (Ioo_subset_Icc_self hq))
    have hsign : 0 ≤ (deriv F (atHeight q (a + 0.26 * q))).im +
        0.26 * (deriv F (atHeight q (a + 0.26 * q))).re := by linarith only [htilt]
    exact sub_nonneg.mp (hEq.symm ▸ mul_nonneg hsign (sub_nonneg.mpr hx.le))
  · have hEq : z.im - 0.26 * z.re = z.im := by rw [hx, mul_zero, sub_zero]
    rw [hEq, ← hx, atHeight_re_im]

/-- The image height on the entire closed strip is at least its value at the origin. -/
theorem height_ge_origin (h : StripMap L F) (hL : UpperFixed L) {z : ℂ}
    (hz : z ∈ closedStrip L) : stripHeight F 0 ≤ stripHeight F z := by
  have h0 : (0 : ℝ) ∈ Icc 0 (stripWidth L) := ⟨le_rfl, hL.stripWidth_pos.le⟩
  have he : stripHeight F (atHeight 0 0) ≤ stripHeight F (atHeight 0 z.im) :=
    h.edge_height_strictMono.monotoneOn h0 hz.2 hz.2.1
  simpa only [atHeight, ofReal_zero, zero_mul, zero_add] using he.trans (h.edge_height_le hz)

/-- The midpoint level is below height `π` and stays above the lower tip
height until far to the left. -/
theorem height_mid_geometry (h : StripMap L F) (hL : UpperFixed L) {z : ℂ}
    (hz : z ∈ closedStrip L) (hm : stripHeight F z = stripMid L F) :
    z.im ≤ Real.pi ∧ (Real.pi - L.im < z.im ∨ z.re < -(4.30 : ℝ)) := by
  obtain ⟨y, ⟨hy, hym⟩, _⟩ := h.stripMid_right_sharp hL
  have hπW : Real.pi ≤ stripWidth L := by unfold stripWidth; linarith [hL.lt, Real.pi_pos]
  have hyJ : y ∈ Icc 0 (stripWidth L) :=
    ⟨by linarith [hy.1, hL.lt, Real.pi_pos], hy.2.trans hπW⟩
  have hyEq : stripHeight F (atHeight 0 y) = stripMid L F := hym
  have hzY : z.im ≤ y := by
    by_contra! hlt
    have hcmp : stripHeight F (atHeight 0 y) < stripHeight F (atHeight 0 z.im) :=
      h.edge_height_strictMono hyJ hz.2 hlt
    exact (hm.trans hyEq.symm ▸ h.edge_height_le hz).not_gt hcmp
  refine ⟨hzY.trans hy.2, ?_⟩
  by_contra! hbad
  let v := z.im - 0.26 * z.re
  have hv : v < y := by
    dsimp [v]
    linarith [hy.1, hbad.1, hbad.2]
  have hvJ : v ∈ Icc 0 (stripWidth L) :=
    ⟨by dsimp [v]; linarith [hz.1, hz.2.1], hv.le.trans hyJ.2⟩
  have hcmp : stripHeight F (atHeight 0 v) < stripHeight F (atHeight 0 y) :=
    h.edge_height_strictMono hvJ hyJ hv
  exact ((h.height_le_tilt_edge hz hvJ.2).trans_lt hcmp).ne (hm.trans hyEq.symm)

/-- Points at or below the lower midpoint level have height less than `0.71`. -/
theorem height_le_mid_sub_pi_im_lt (h : StripMap L F) (hL : UpperFixed L) {z : ℂ}
    (hz : z ∈ closedStrip L) (hlow : stripHeight F z ≤ stripMid L F - Real.pi) : z.im < 0.71 := by
  obtain ⟨y, ⟨hy, hY⟩, _⟩ := h.stripMid_left hL
  have hyJ : y ∈ Icc 0 (stripWidth L) := ⟨hy.1.le, hy.2.le.trans (by
    unfold stripWidth
    linarith [hL.lt, Real.pi_gt_three])⟩
  have hEq : stripHeight F (atHeight 0 y) = stripMid L F - Real.pi := hY
  have hzY : z.im ≤ y := by
    by_contra! hlt
    have hcmp : stripHeight F (atHeight 0 y) < stripHeight F (atHeight 0 z.im) :=
      h.edge_height_strictMono hyJ hz.2 hlt
    have hbound := (h.edge_height_le hz).trans hlow
    rw [← hEq] at hbound
    exact hbound.not_gt hcmp
  exact hzY.trans_lt hy.2

theorem height_mid_sub_pi_im_lt (h : StripMap L F) (hL : UpperFixed L) {z : ℂ}
    (hz : z ∈ closedStrip L) (he : stripHeight F z = stripMid L F - Real.pi) : z.im < 0.71 :=
  h.height_le_mid_sub_pi_im_lt hL hz he.le

end StripMap

end FiniteJulia
