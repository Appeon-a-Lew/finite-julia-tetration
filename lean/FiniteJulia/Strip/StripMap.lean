import FiniteJulia.Strip.ClosedStrip
import FiniteJulia.Strip.StripRange
import FiniteJulia.Strip.StripEnd

open Complex Filter Set Topology

namespace FiniteJulia

/-- A normalized straightening map on the closed strip, with controlled
derivative and the seam identification modulo a full turn. -/
structure StripMap (L : ℂ) (F : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ F (closedStrip L)
  pos : ∀ z ∈ closedStrip L, 0 < (deriv F z).re
  neg : ∀ z ∈ closedStrip L, (deriv F z).im ≤ 0
  tilt : ∀ z ∈ closedStrip L, -(0.26 : ℝ) * (deriv F z).re ≤ (deriv F z).im
  edge : ∀ z ∈ closedStrip L, z.re = 0 → (F z).re = 0
  seam : ∀ x : ℝ, x ≤ 0 → ∀ᶠ w in 𝓝 (x : ℂ),
    F (w + (stripWidth L : ℂ) * I) = F (seamC L.im w) + 2 * (Real.pi : ℂ) * I
  limit : ∃ a : ℂ, 0 < a.re ∧ Tendsto (deriv F) (stripEnd L) (𝓝 a)

namespace StripMap

variable {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)

private theorem atHeight_mem {x y : ℝ} (hx : x ≤ 0) (hy₀ : 0 ≤ y) (hy₁ : y ≤ stripWidth L) :
    atHeight x y ∈ closedStrip L := by
  simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im] using And.intro hx ⟨hy₀, hy₁⟩

include h

private theorem horizontal_derivative {x y : ℝ} (hx : x ≤ 0) (hy₀ : 0 ≤ y) (hy₁ : y ≤ stripWidth L) :
    HasDerivAt (fun t : ℝ => (F (atHeight t y)).re) (deriv F (atHeight x y)).re x := by
  have hF := (h.hol _ (atHeight_mem hx hy₀ hy₁)).differentiableAt.hasDerivAt
  have hshift := (hasDerivAt_id (x : ℂ)).add_const ((y : ℂ) * I)
  simpa only [atHeight, Function.comp_apply, id_eq, mul_one] using
    (hF.comp (x : ℂ) hshift).real_of_complex

private theorem horizontal_slope {x w y : ℝ} (hxw : x < w) (hw : w ≤ 0)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ stripWidth L) :
    ∃ q ∈ Ioo x w, (deriv F (atHeight q y)).re =
      ((F (atHeight w y)).re - (F (atHeight x y)).re) / (w - x) := by
  exact exists_hasDerivAt_eq_slope _ _ hxw
    (fun t ht => (h.horizontal_derivative (ht.2.trans hw) hy₀ hy₁).continuousAt.continuousWithinAt)
    (fun t ht => h.horizontal_derivative (ht.2.le.trans hw) hy₀ hy₁)

theorem negative {z : ℂ} (hz : z ∈ edgedStrip L) : (F z).re < 0 := by
  obtain ⟨q, hq, hq_eq⟩ := h.horizontal_slope hz.1 le_rfl hz.2.1 hz.2.2
  have hzero := h.edge _ (atHeight_mem le_rfl hz.2.1 hz.2.2) (atHeight_re 0 z.im)
  have hpos := h.pos _ (atHeight_mem hq.2.le hz.2.1 hz.2.2)
  rw [hq_eq, hzero, atHeight_re_im, zero_sub] at hpos
  exact neg_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hz.1)).mp hpos)

/-- The real part tends uniformly to minus infinity along the closed strip. -/
theorem left (hL : UpperFixed L) : Tendsto (fun z => (F z).re) (stripEnd L) atBot := by
  obtain ⟨a, ha, hd⟩ := h.limit
  have hhalf : a.re / 2 < a.re := half_lt_self ha
  have hdnear : ∀ᶠ z in stripEnd L, a.re / 2 < (deriv F z).re :=
    (continuous_re.continuousAt.tendsto.comp hd).eventually (lt_mem_nhds hhalf)
  obtain ⟨d, hdcut⟩ := eventually_stripEnd.mp hdnear
  let c := min (d - 1) (-stripWidth L)
  have hc : c < 0 := (min_le_right _ _).trans_lt (neg_neg_of_pos hL.stripWidth_pos)
  have hcd : c < d := (min_le_left _ _).trans_lt (sub_lt_self _ zero_lt_one)
  let m := a.re / 2
  have hm : 0 < m := half_pos ha
  apply tendsto_atBot.mpr
  intro t
  refine eventually_stripEnd.mpr ⟨min c (c + t / m), fun z hz hz₀ hz₁ => ?_⟩
  have hzc : z.re < c := hz.trans_le (min_le_left _ _)
  obtain ⟨q, hq, hq_eq⟩ := h.horizontal_slope hzc hc.le hz₀ hz₁
  have hq_pos : m < (deriv F (atHeight q z.im)).re :=
    hdcut _ (by rw [atHeight_re]; exact hq.2.trans hcd)
      (by simpa only [atHeight_im] using hz₀) (by simpa only [atHeight_im] using hz₁)
  rw [hq_eq, atHeight_re_im] at hq_pos
  have hgap := (lt_div_iff₀ (sub_pos.mpr hzc)).mp hq_pos
  have hneg : (F (atHeight c z.im)).re < 0 := h.negative (by
    simpa only [edgedStrip, mem_setOf_eq, atHeight_re, atHeight_im] using And.intro hc ⟨hz₀, hz₁⟩)
  have hlinear : (z.re - c) * m < t :=
    (lt_div_iff₀ hm).mp (sub_lt_iff_lt_add'.mpr (hz.trans_le (min_le_right _ _)))
  linarith only [hgap, hneg, hlinear]

theorem levels (hL : UpperFixed L) : StripLevels L F 0 0 := by
  refine ⟨fun x y hx hy₀ hy₁ => h.hol _ (atHeight_mem hx hy₀ hy₁),
    fun x y hx hy₀ hy₁ => h.pos _ (atHeight_mem hx hy₀ hy₁), ?_, ?_⟩
  · intro y hy₀ hy₁
    exact (h.edge _ (atHeight_mem le_rfl hy₀ hy₁) (atHeight_re 0 y)).ge
  · intro y hy₀ hy₁
    exact (h.left hL).comp (stripEnd_horizontal hy₀ hy₁)

private theorem seam_atHeight (hL : UpperFixed L) (x : ℝ) (hx : x ≤ 0) :
    F (atHeight x (stripWidth L)) = F (seamT L.im x) + 2 * (Real.pi : ℂ) * I := by
  simpa only [atHeight, hL.seamC_ofReal] using (h.seam x hx).self_of_nhds

/-- The exponential of a strip map parametrizes the punctured unit disk,
using only one representative of the seam. -/
theorem bijOn (hL : UpperFixed L) :
    BijOn (fun z => exp (F z)) {z : ℂ | z.re < 0 ∧ 0 ≤ z.im ∧ z.im < stripWidth L}
      {w | w ≠ 0 ∧ ‖w‖ < 1} := by
  have hT {x : ℝ} (hx : x < 0) : seamT L.im x < 0 := by
    have hπ : L.im < Real.pi := by linarith [hL.lt, Real.pi_pos]
    simpa only [seamT_zero] using seamT_strictMono hL.pos hπ hx
  have he : levelDomain L F 0 0 = {z : ℂ | z.re < 0 ∧ 0 ≤ z.im ∧ z.im < stripWidth L} := by
    ext z
    exact ⟨fun hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩,
      fun hz => ⟨hz.1, hz.2.1, hz.2.2, h.negative ⟨hz.1, hz.2.1, hz.2.2.le⟩⟩⟩
  simpa only [he, Real.exp_zero] using
    (h.levels hL).exp_bijOn_levelDomain hL le_rfl (fun _ hx _ => hT hx)
      (fun x hx => h.seam_atHeight hL x hx.le)

theorem edge_height_strictMono :
    StrictMonoOn (fun y => (F (atHeight 0 y)).im) (Icc 0 (stripWidth L)) := by
  intro y hy y' hy' hyy'
  let a := atHeight 0 y
  let b := atHeight 0 y'
  have ha : a ∈ closedStrip L := atHeight_mem le_rfl hy.1 hy.2
  have hb : b ∈ closedStrip L := atHeight_mem le_rfl hy'.1 hy'.2
  have hs := re_dslope_pos_of_convex (closedStrip_convex L)
    (fun z hz => (h.hol z hz).differentiableAt) h.pos ha hb
  have he := congrArg Complex.im (sub_smul_dslope F a b)
  simp only [a, b, smul_eq_mul, Complex.mul_im, Complex.sub_re, Complex.sub_im, atHeight_re,
    atHeight_im, sub_self, zero_mul, zero_add] at he
  change (F a).im < (F b).im
  exact sub_pos.mp (he ▸ mul_pos (sub_pos.mpr hyy') hs)

theorem edge_height_diff (hL : UpperFixed L) :
    (F (atHeight 0 (stripWidth L))).im - (F (atHeight 0 0)).im = 2 * Real.pi := by
  have he := congrArg Complex.im (h.seam_atHeight hL 0 le_rfl)
  simp [seamT_zero, Complex.mul_im] at he
  rw [he, show atHeight 0 0 = 0 by simp [atHeight], add_sub_cancel_left]

theorem edge_height_sub_le_two_pi (hL : UpperFixed L) {y y' : ℝ}
    (hy : y ∈ Icc 0 (stripWidth L)) (hy' : y' ∈ Icc 0 (stripWidth L)) :
    (F (atHeight 0 y')).im - (F (atHeight 0 y)).im ≤ 2 * Real.pi := by
  rw [← h.edge_height_diff hL]
  have hm := h.edge_height_strictMono.monotoneOn
  exact sub_le_sub (hm hy' ⟨hL.stripWidth_pos.le, le_rfl⟩ hy'.2)
    (hm ⟨le_rfl, hL.stripWidth_pos.le⟩ hy hy.1)

end StripMap
end FiniteJulia
