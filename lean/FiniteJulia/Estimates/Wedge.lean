import Mathlib.Analysis.Complex.HasPrimitives

/-! A primitive adapted to a region swept out by horizontal segments.
This avoids a global simply-connectedness assumption or a general residue theorem. -/

open Complex MeasureTheory Metric Set Filter Topology
open scoped Interval
namespace FiniteJulia
noncomputable section

/-- Integrate on the axis Re z = a first, then go horizontally to z. -/
def horizontalPrimitive (a : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∫ x : ℝ in a..z.re, f (x + z.im * I)) + I • (∫ y : ℝ in 0..z.im, f (a + y * I))

private theorem box_near_segment {a : ℝ} {z : ℂ} {U : Set ℂ} (ho : IsOpen U)
    (hh : ∀ x ∈ [[a, z.re]], (x : ℂ) + z.im * I ∈ U) :
    ∀ᶠ w in 𝓝 z, Rectangle ((a : ℂ) + z.im * I) w ⊆ U := by
  let pt := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I
  have hs : [[a, z.re]] ×ˢ {z.im} ⊆ pt ⁻¹' U := by
    rintro ⟨x,y⟩ ⟨hx, hy⟩
    change y = z.im at hy
    subst y
    exact hh _ hx
  obtain ⟨X, Y, hoX, hoY, hX, hY, hsub⟩ :=
    generalized_tube_lemma isCompact_uIcc isCompact_singleton
      (ho.preimage (show Continuous pt by unfold pt; fun_prop)) hs
  obtain ⟨r, hr, hrX⟩ := Metric.isOpen_iff.mp hoX _ (hX right_mem_uIcc)
  obtain ⟨s, hs, hsY⟩ := Metric.isOpen_iff.mp hoY _ (hY (mem_singleton _))
  filter_upwards [continuous_re.continuousAt.preimage_mem_nhds (ball_mem_nhds z.re hr),
    continuous_im.continuousAt.preimage_mem_nhds (ball_mem_nhds z.im hs)] with w hwr hwi
  intro v hv
  simp only [Rectangle, mem_reProdIm, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero,
    add_zero, add_im, mul_I_im, zero_add] at hv
  have vx : v.re ∈ X := by
    rcases uIcc_subset_uIcc_union_uIcc (b := z.re) hv.1 with hx | hx
    · exact hX hx
    · exact hrX ((Real.dist_right_le_of_mem_uIcc
        (show v.re ∈ [[w.re, z.re]] by rw [uIcc_comm]; exact hx)).trans_lt hwr)
  have vy : v.im ∈ Y := by
    apply hsY
    rw [mem_ball, dist_comm]
    exact (Real.dist_left_le_of_mem_uIcc hv.2).trans_lt (by rw [dist_comm]; exact hwi)
  simpa [pt] using (show pt (v.re, v.im) ∈ U from hsub ⟨vx, vy⟩)

theorem hasDerivAt_horizontalPrimitive {a : ℝ} {z : ℂ} {f : ℂ → ℂ}
    (hv : IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume 0 z.im)
    (hh : ∀ x ∈ [[a, z.re]], AnalyticAt ℂ f (x + z.im * I)) :
    HasDerivAt (horizontalPrimitive a f) (f z) z := by
  let U := {w | AnalyticAt ℂ f w}
  have ho : IsOpen U := isOpen_analyticAt ℂ f
  have hd : DifferentiableOn ℂ f U := fun _ hw =>
    (AnalyticAt.differentiableAt hw).differentiableWithinAt
  have hz : z ∈ U := by simpa [U] using hh _ right_mem_uIcc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho z hz
  have localDeriv := (hd.mono hball).isConservativeOn.hasDerivAt_wedgeIntegral
    (hd.continuousOn.mono hball) (mem_ball_self hr)
  apply (localDeriv.const_add (horizontalPrimitive a f z)).congr_of_eventuallyEq
  filter_upwards [box_near_segment ho hh] with w hw
  have hbox {x y : ℝ} (hx : x ∈ [[a, w.re]]) (hy : y ∈ [[z.im, w.im]]) :
      (x : ℂ) + y * I ∈ U := hw (by simpa [Rectangle, mem_reProdIm] using And.intro hx hy)
  have hva : IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume z.im w.im :=
    (hd.continuousOn.comp (by fun_prop) (fun _ hy => hbox left_mem_uIcc hy)).intervalIntegrable
  have hhz : IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume a z.re :=
    (hd.continuousOn.comp (by fun_prop) (fun _ hx => hh _ hx)).intervalIntegrable
  have hhw : IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume a w.re :=
    (hd.continuousOn.comp (by fun_prop) (fun _ hx => hbox hx left_mem_uIcc)).intervalIntegrable
  have rect := hd.isConservativeOn _ _ hw
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq] at rect
  simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im,
    zero_add] at rect
  change horizontalPrimitive a f w = _ + wedgeIntegral z w f
  rw [horizontalPrimitive, horizontalPrimitive, wedgeIntegral,
    ← intervalIntegral.integral_add_adjacent_intervals hv hva, smul_add,
    ← intervalIntegral.integral_interval_sub_left hhw hhz]
  linear_combination (norm := abel) -rect

end
end FiniteJulia
