import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Topology.Piecewise

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate Interval Topology

namespace FiniteJulia
noncomputable section

private def rectangleBoundary (F : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ x : ℝ in x₁..x₂, F (x + y₁ * I)) - (∫ x : ℝ in x₁..x₂, F (x + y₂ * I)) +
    I • (∫ y : ℝ in y₁..y₂, F (x₂ + y * I)) - I • (∫ y : ℝ in y₁..y₂, F (x₁ + y * I))

private theorem rectangleBoundary_split (F : ℂ → ℂ) (x₁ x₂ y₁ y₂ y₃ : ℝ)
    (h₁ : IntervalIntegrable (fun y : ℝ => F (x₁ + y * I)) volume y₁ y₂)
    (h₂ : IntervalIntegrable (fun y : ℝ => F (x₁ + y * I)) volume y₂ y₃)
    (h₃ : IntervalIntegrable (fun y : ℝ => F (x₂ + y * I)) volume y₁ y₂)
    (h₄ : IntervalIntegrable (fun y : ℝ => F (x₂ + y * I)) volume y₂ y₃) :
    rectangleBoundary F x₁ x₂ y₁ y₃ =
      rectangleBoundary F x₁ x₂ y₁ y₂ + rectangleBoundary F x₁ x₂ y₂ y₃ := by
  unfold rectangleBoundary
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    ← intervalIntegral.integral_add_adjacent_intervals h₃ h₄, smul_add, smul_add]
  abel

private theorem rectangleBoundary_eq_zero_of_one_side {D : Set ℂ} {F : ℂ → ℂ}
    (hC : ContinuousOn F D) (hF : ∀ z ∈ D, z.im ≠ 0 → DifferentiableAt ℂ F z)
    {z w : ℂ} (hR : Rectangle z w ⊆ D) (him : z.im ≤ w.im)
    (hside : 0 ≤ z.im ∨ w.im ≤ 0) : rectangleBoundary F z.re w.re z.im w.im = 0 := by
  apply Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F z w (hC.mono hR)
  intro v hv
  obtain ⟨hre, him'⟩ := mem_reProdIm.mp hv
  have hvR : v ∈ Rectangle z w := mem_reProdIm.mpr ⟨⟨hre.1.le, hre.2.le⟩, ⟨him'.1.le, him'.2.le⟩⟩
  apply (hF v (hR hvR) ?_).differentiableWithinAt
  rw [min_eq_left him, max_eq_right him] at him'
  rcases hside with h | h
  · exact ne_of_gt (h.trans_lt him'.1)
  · exact ne_of_lt (him'.2.trans_le h)

private theorem verticalContinuousOn {D : Set ℂ} {F : ℂ → ℂ} (hC : ContinuousOn F D)
    {z w : ℂ} (hR : Rectangle z w ⊆ D) {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
    ContinuousOn (fun y : ℝ => F (x + y * I)) [[z.im, w.im]] := by
  let v (y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I
  have hv : Continuous v := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  apply hC.comp hv.continuousOn
  intro y hy
  apply hR
  exact mem_reProdIm.mpr ⟨by simpa [v] using hx, by simpa [v] using hy⟩

private theorem rectangleBoundary_eq_zero {D : Set ℂ} {F : ℂ → ℂ}
    (hC : ContinuousOn F D) (hF : ∀ z ∈ D, z.im ≠ 0 → DifferentiableAt ℂ F z)
    {z w : ℂ} (hR : Rectangle z w ⊆ D) (him : z.im ≤ w.im) :
    rectangleBoundary F z.re w.re z.im w.im = 0 := by
  by_cases hlo : 0 ≤ z.im
  · exact rectangleBoundary_eq_zero_of_one_side hC hF hR him (Or.inl hlo)
  by_cases hhi : w.im ≤ 0
  · exact rectangleBoundary_eq_zero_of_one_side hC hF hR him (Or.inr hhi)
  have hz : z.im ≤ 0 := le_of_not_ge hlo
  have hw : 0 ≤ w.im := le_of_not_ge hhi
  have h0 : (0 : ℝ) ∈ [[z.im, w.im]] := mem_uIcc_of_le hz hw
  have hleft : [[z.im, 0]] ⊆ [[z.im, w.im]] := uIcc_subset_uIcc_left h0
  have hright : [[0, w.im]] ⊆ [[z.im, w.im]] := uIcc_subset_uIcc_right h0
  have hL : Rectangle z (w.re : ℂ) ⊆ D := by
    intro v hv
    change v.re ∈ [[z.re, w.re]] ∧ v.im ∈ [[z.im, 0]] at hv
    apply hR
    exact ⟨hv.1, hleft hv.2⟩
  have hU : Rectangle (z.re : ℂ) w ⊆ D := by
    intro v hv
    change v.re ∈ [[z.re, w.re]] ∧ v.im ∈ [[0, w.im]] at hv
    apply hR
    exact ⟨hv.1, hright hv.2⟩
  have hL₀ : rectangleBoundary F z.re w.re z.im 0 = 0 :=
    rectangleBoundary_eq_zero_of_one_side (z := z) (w := (w.re : ℂ)) hC hF hL hz (Or.inr le_rfl)
  have hU₀ : rectangleBoundary F z.re w.re 0 w.im = 0 :=
    rectangleBoundary_eq_zero_of_one_side (z := (z.re : ℂ)) (w := w) hC hF hU hw (Or.inl le_rfl)
  have hV₁ := verticalContinuousOn (x := z.re) hC hR left_mem_uIcc
  have hV₂ := verticalContinuousOn (x := w.re) hC hR right_mem_uIcc
  calc
    _ = rectangleBoundary F z.re w.re z.im 0 + rectangleBoundary F z.re w.re 0 w.im :=
      rectangleBoundary_split F z.re w.re z.im 0 w.im
        (hV₁.mono hleft).intervalIntegrable (hV₁.mono hright).intervalIntegrable
        (hV₂.mono hleft).intervalIntegrable (hV₂.mono hright).intervalIntegrable
    _ = 0 := by rw [hL₀, hU₀, add_zero]

/-- A continuous function on an open set which is holomorphic off the real axis is holomorphic
on the entire open set. -/
theorem differentiableOn_of_continuousOn_off_real {D : Set ℂ} (hD : IsOpen D) {F : ℂ → ℂ}
    (hC : ContinuousOn F D) (hF : ∀ z ∈ D, z.im ≠ 0 → DifferentiableAt ℂ F z) :
    DifferentiableOn ℂ F D := by
  apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hD).mp
  refine ⟨?_, hC⟩
  have hordered (z w : ℂ) (hR : Rectangle z w ⊆ D) (him : z.im ≤ w.im) :
      wedgeIntegral z w F = -wedgeIntegral w z F := by
    rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
    exact rectangleBoundary_eq_zero hC hF hR him
  intro z w hR
  rcases le_total z.im w.im with h | h
  · exact hordered z w hR h
  · have hRW : Rectangle w z ⊆ D := by
      simpa only [Rectangle, uIcc_comm z.re w.re, uIcc_comm z.im w.im] using hR
    rw [hordered w z hRW h, neg_neg]

/-- The extension of `f` to the lower half-plane by complex conjugation. -/
def realReflection (f : ℂ → ℂ) (z : ℂ) : ℂ := if 0 ≤ z.im then f z else conj (f (conj z))

private theorem conj_mem_real_center_ball {a r : ℝ} {z : ℂ} (hz : z ∈ ball (a : ℂ) r) :
    conj z ∈ ball (a : ℂ) r := by
  rw [mem_ball, Complex.dist_conj_comm, Complex.conj_ofReal]
  exact hz

/-- Schwarz reflection across the real diameter of a disk. -/
theorem schwarzReflection_analyticOnNhd {a r : ℝ} {f : ℂ → ℂ}
    (hhol : DifferentiableOn ℂ f (ball (a : ℂ) r ∩ {z | 0 < z.im}))
    (hcont : ContinuousOn f (ball (a : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hreal : ∀ z ∈ ball (a : ℂ) r, z.im = 0 → (f z).im = 0) :
    AnalyticOnNhd ℂ (realReflection f) (ball (a : ℂ) r) := by
  let D := ball (a : ℂ) r
  have hPos : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hNeg : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hC : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hCl : closure {z : ℂ | ¬0 ≤ z.im} ⊆ {z : ℂ | z.im ≤ 0} :=
    closure_minimal (fun _ hz => (lt_of_not_ge hz).le) (isClosed_le Complex.continuous_im continuous_const)
  have hCont : ContinuousOn (realReflection f) D := by
    unfold realReflection
    apply ContinuousOn.if
    · intro z hz
      have hz₁ : 0 ≤ z.im := by simpa only [hC.closure_eq] using hz.2.1
      have hz₂ : z.im ≤ 0 := by
        by_contra! hzpos
        have hsub : {w : ℂ | 0 < w.im} ⊆ {w | 0 ≤ w.im} := by
          intro w hw
          exact (show 0 < w.im from hw).le
        exact hz.2.2 (interior_maximal hsub hPos hzpos)
      have hz₀ := le_antisymm hz₂ hz₁
      rw [Complex.conj_eq_iff_im.mpr hz₀, Complex.conj_eq_iff_im.mpr (hreal z hz.1 hz₀)]
    · simpa only [hC.closure_eq] using hcont
    · apply Complex.continuous_conj.comp_continuousOn
      apply hcont.comp Complex.continuous_conj.continuousOn
      intro z hz
      have him : z.im ≤ 0 := hCl hz.2
      exact ⟨conj_mem_real_center_ball hz.1, by simpa using neg_nonneg.mpr him⟩
  apply (differentiableOn_of_continuousOn_off_real isOpen_ball hCont ?_).analyticOnNhd isOpen_ball
  intro z hz hz₀
  rcases lt_or_gt_of_ne hz₀ with hn | hp
  · have hcz : conj z ∈ ball (a : ℂ) r ∩ {w | 0 < w.im} :=
      ⟨conj_mem_real_center_ball hz, by simpa using neg_pos.mpr hn⟩
    have hd := (hhol.differentiableAt ((isOpen_ball.inter hPos).mem_nhds hcz)).conj_conj
    rw [conj_conj] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [hNeg.mem_nhds hn] with w hw
    simp only [realReflection, if_neg (not_le_of_gt (show w.im < 0 from hw)), Function.comp_apply]
  · have hd := hhol.differentiableAt ((isOpen_ball.inter hPos).mem_nhds ⟨hz, hp⟩)
    apply hd.congr_of_eventuallyEq
    filter_upwards [hPos.mem_nhds hp] with w hw
    simp only [realReflection, if_pos (show 0 < w.im from hw).le]

theorem schwarzReflection_analyticAt {a r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hhol : DifferentiableOn ℂ f (ball (a : ℂ) r ∩ {z | 0 < z.im}))
    (hcont : ContinuousOn f (ball (a : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hreal : ∀ z ∈ ball (a : ℂ) r, z.im = 0 → (f z).im = 0) :
    AnalyticAt ℂ (realReflection f) (a : ℂ) :=
  schwarzReflection_analyticOnNhd hhol hcont hreal _ (mem_ball_self hr)

end
end FiniteJulia
