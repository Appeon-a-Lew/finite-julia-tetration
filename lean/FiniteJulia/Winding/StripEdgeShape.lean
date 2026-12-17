import FiniteJulia.Strip.StripMap
import Mathlib.Analysis.Convex.Deriv

/-! Monotonicity and bounds for the derivative on the vertical strip edge. -/

open Complex Filter Set Topology

namespace FiniteJulia

namespace StripMap

variable {L : ℂ} {F : ℂ → ℂ}

private theorem edge_mem {x y : ℝ} (hx : x ≤ 0) (hy : y ∈ Icc 0 (stripWidth L)) :
    atHeight x y ∈ closedStrip L := by
  simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im] using And.intro hx hy

private theorem vertical_derivatives {f : ℂ → ℂ} {a : ℂ} {y : ℝ}
    (h : HasDerivAt f a (atHeight 0 y)) :
    HasDerivAt (fun u : ℝ => (f (atHeight 0 u)).re) (-a.im) y ∧
      HasDerivAt (fun u : ℝ => (f (atHeight 0 u)).im) a.re y := by
  have hh : HasDerivAt (fun u : ℂ => f (u * I)) (a * I) (y : ℂ) := by
    have h' : HasDerivAt f a ((y : ℂ) * I) := by simpa [atHeight] using h
    simpa only [Function.comp_apply, id_eq, one_mul] using
      h'.comp (y : ℂ) ((hasDerivAt_id (y : ℂ)).mul_const I)
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hh.comp_ofReal
  exact ⟨by simpa only [atHeight, ofReal_zero, zero_add, Complex.mul_I_re] using hh.real_of_complex,
    by simpa only [atHeight, ofReal_zero, zero_add, Complex.imCLM_apply, Complex.mul_I_im] using hi⟩

/-- The derivative is real on the vertical edge, including the two corners. -/
theorem edge_deriv_real (h : StripMap L F) (hL : UpperFixed L) {y : ℝ}
    (hy : y ∈ Icc 0 (stripWidth L)) : (deriv F (atHeight 0 y)).im = 0 := by
  have hD := (vertical_derivatives (h.hol _ (edge_mem le_rfl hy)).differentiableAt.hasDerivAt).1
  have hzero (u : ℝ) (hu : u ∈ Icc 0 (stripWidth L)) : (F (atHeight 0 u)).re = 0 :=
    h.edge _ (edge_mem le_rfl hu) (atHeight_re 0 u)
  have hc : HasDerivWithinAt (fun u : ℝ => (F (atHeight 0 u)).re) 0 (Icc 0 (stripWidth L)) y :=
    (hasDerivAt_const y (0 : ℝ)).hasDerivWithinAt.congr hzero (hzero y hy)
  have hu := uniqueDiffOn_Icc hL.stripWidth_pos y hy
  exact neg_eq_zero.mp ((hD.hasDerivWithinAt.derivWithin hu).symm.trans (hc.derivWithin hu))

private theorem edge_second_deriv_im_nonneg (h : StripMap L F) (hL : UpperFixed L) {y : ℝ}
    (hy : y ∈ Icc 0 (stripWidth L)) : 0 ≤ (deriv (deriv F) (atHeight 0 y)).im := by
  let G (x : ℝ) := (deriv F (atHeight x y)).im
  have hhol := (h.hol _ (edge_mem le_rfl hy)).deriv
  have hbase := hhol.differentiableAt.hasDerivAt
  have hz : G 0 = 0 := h.edge_deriv_real hL hy
  have hh := hbase.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).add_const ((y : ℂ) * I))
  have hH := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hh.comp_ofReal
  have hD : HasDerivAt G (deriv (deriv F) (atHeight 0 y)).im 0 := by
    simpa only [G, atHeight, id_eq, Function.comp_apply, Complex.imCLM_apply, mul_one, ofReal_zero,
      zero_add] using hH
  have hmono : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ (fun x (hx : x < 0) => ne_of_lt hx)
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hD).mono_left hmono)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x < 0 := hx
  have hn : G x ≤ 0 := h.neg _ (edge_mem hx'.le hy)
  rw [slope_def_module, smul_eq_mul, hz, sub_zero, sub_zero]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hx'.le) hn

/-- The real derivative decreases with height on the vertical boundary. -/
theorem edge_deriv_antitone (h : StripMap L F) (hL : UpperFixed L) :
    AntitoneOn (fun y => (deriv F (atHeight 0 y)).re) (Icc 0 (stripWidth L)) := by
  let g (y : ℝ) := (deriv F (atHeight 0 y)).re
  have hg (y : ℝ) (hy : y ∈ Icc 0 (stripWidth L)) :
      HasDerivAt g (-(deriv (deriv F) (atHeight 0 y)).im) y :=
    (vertical_derivatives (h.hol _ (edge_mem le_rfl hy)).deriv.differentiableAt.hasDerivAt).1
  change AntitoneOn g (Icc 0 (stripWidth L))
  apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
  · exact fun y hy => (hg y hy).continuousAt.continuousWithinAt
  · exact fun y hy => (hg y (interior_subset hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [(hg y (interior_subset hy)).deriv]
    exact neg_nonpos.mpr (h.edge_second_deriv_im_nonneg hL (interior_subset hy))

/-- The edge-height derivative is the real part of the strip map's derivative. -/
theorem edge_height_derivative (h : StripMap L F) {y : ℝ}
    (hy : y ∈ Icc 0 (stripWidth L)) :
    HasDerivAt (fun y => (F (atHeight 0 y)).im) (deriv F (atHeight 0 y)).re y :=
  (vertical_derivatives (h.hol _ (edge_mem le_rfl hy)).differentiableAt.hasDerivAt).2

/-- The image height on the vertical boundary is concave. -/
theorem edge_concave (h : StripMap L F) (hL : UpperFixed L) :
    ConcaveOn ℝ (Icc 0 (stripWidth L)) (fun y => (F (atHeight 0 y)).im) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc ..)
    (fun y hy => (h.edge_height_derivative hy).continuousAt.continuousWithinAt)
    (fun y hy => (h.edge_height_derivative (interior_subset hy)).differentiableAt.differentiableWithinAt)
  intro y hy z hz hyz
  rw [(h.edge_height_derivative (interior_subset hy)).deriv,
    (h.edge_height_derivative (interior_subset hz)).deriv]
  exact h.edge_deriv_antitone hL (interior_subset hy) (interior_subset hz) hyz

/-- Differentiating the seam identification relates the two corner derivatives. -/
theorem edge_deriv_ratio (h : StripMap L F) (hL : UpperFixed L) :
    (deriv F (atHeight 0 (stripWidth L))).re =
      deriv (seamT L.im) 0 * (deriv F (atHeight 0 0)).re := by
  let d := (stripWidth L : ℂ) * I
  let E := seamC L.im
  have hE₀ : E 0 = 0 := by simpa only [E, Complex.ofReal_zero, seamT_zero] using hL.seamC_ofReal 0
  have hd : d ∈ closedStrip L := by
    simpa only [d, atHeight, ofReal_zero, zero_add] using
      edge_mem (L := L) le_rfl ⟨hL.stripWidth_pos.le, le_rfl⟩
  have h0 : (0 : ℂ) ∈ closedStrip L := by
    simpa only [atHeight, ofReal_zero, zero_mul, zero_add] using
      edge_mem (L := L) le_rfl ⟨le_rfl, hL.stripWidth_pos.le⟩
  have hT : HasDerivAt (fun w : ℂ => F (w + d)) (deriv F d) 0 := by
    have hd' : HasDerivAt F (deriv F d) ((0 : ℂ) + d) := (zero_add d).symm ▸
      (h.hol _ hd).differentiableAt.hasDerivAt
    simpa only [Function.comp_apply, id_eq, mul_one] using
      hd'.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).add_const d)
  have hB : HasDerivAt (fun w => F (E w) + 2 * (Real.pi : ℂ) * I)
      (deriv F 0 * deriv E 0) 0 := by
    have h0' : HasDerivAt F (deriv F 0) (E 0) := hE₀.symm ▸
      (h.hol _ h0).differentiableAt.hasDerivAt
    have hE : HasDerivAt E (deriv E 0) 0 := by
      simpa only [E, ofReal_zero] using (hL.seamC_analyticAt 0).differentiableAt.hasDerivAt
    exact (h0'.comp (0 : ℂ) hE).add_const _
  have he := h.seam 0 le_rfl
  have hp := hT.unique (hB.congr_of_eventuallyEq (by simpa only [ofReal_zero] using he))
  have hE' : deriv E 0 = ((deriv (seamT L.im) 0 : ℝ) : ℂ) := by
    simpa only [E, ofReal_zero] using hL.seamC_deriv_ofReal 0
  rw [hE'] at hp
  simpa [atHeight, d, Complex.mul_re, mul_comm] using congrArg Complex.re hp

/-- The endpoint ratio and the mean slope give uniform bounds along the vertical edge. -/
theorem edge_deriv_bounds (h : StripMap L F) (hL : UpperFixed L) {y : ℝ}
    (hy : y ∈ Icc 0 (stripWidth L)) :
    (0.9 : ℝ) ≤ (deriv F (atHeight 0 y)).re ∧ (deriv F (atHeight 0 y)).re ≤ 1.78 := by
  let W := stripWidth L
  let D (v : ℝ) := (deriv F (atHeight 0 v)).re
  let H (v : ℝ) := (F (atHeight 0 v)).im
  have hW : 0 < W := hL.stripWidth_pos
  have h0 : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl, hW.le⟩
  have ht : W ∈ Icc 0 W := ⟨hW.le, le_rfl⟩
  obtain ⟨u, hu, hEq⟩ := exists_hasDerivAt_eq_slope H D hW
    (fun v hv => (h.edge_height_derivative hv).continuousAt.continuousWithinAt)
    (fun v hv => h.edge_height_derivative (Ioo_subset_Icc_self hv))
  have hspan : H W - H 0 = 2 * Real.pi := h.edge_height_diff hL
  have hu' : D u = 2 * seamLambda L := by
    rw [hEq, hspan, sub_zero]
    unfold W stripWidth seamLambda
    ring
  have hm := h.edge_deriv_antitone hL
  have hl : D W ≤ D u := hm (Ioo_subset_Icc_self hu) ht hu.2.le
  have hr : D u ≤ D 0 := hm h0 (Ioo_subset_Icc_self hu) hu.1.le
  have hDylo : D W ≤ D y := hm hy ht hy.2
  have hDyhi : D y ≤ D 0 := hm h0 hy hy.1
  have hratio : D W = deriv (seamT L.im) 0 * D 0 := h.edge_deriv_ratio hL
  have hD0 : 0 < D 0 := h.pos _ (edge_mem le_rfl h0)
  have hT := (seamT_deriv_bounds hL 0).1
  have hlo : 0.72 * D 0 ≤ D W := by rw [hratio]; exact mul_le_mul_of_nonneg_right hT hD0.le
  have hΛ := seamLambda_bounds hL
  change (0.9 : ℝ) ≤ D y ∧ D y ≤ 1.78
  constructor
  · linarith only [hDylo, hlo, hr, hu', hΛ.1]
  · linarith only [hDyhi, hlo, hl, hu', hΛ.2]

end StripMap

end FiniteJulia
