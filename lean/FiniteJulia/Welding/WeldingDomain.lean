import FiniteJulia.Growth.ChartEstimates
import Mathlib.Analysis.Complex.OpenMapping

open Bornology Filter Metric Set Topology

namespace FiniteJulia

/-- The part of the welding domain formed by the critical disk and the two
images of the interior chart. -/
def weldingCore (X : ℂ → ℂ) : Set ℂ :=
  (ball (0 : ℂ) R ∪ X '' ball (0 : ℂ) 1) ∪ (Complex.exp ∘ X) '' ball (0 : ℂ) 1

private theorem sphere_image_mem_closure {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall (0 : ℂ) 1)) {b : ℂ} (hb : ‖b‖ = 1) :
    F b ∈ closure (F '' ball (0 : ℂ) 1) := by
  have hb' := mem_closedBall_zero_iff.mpr hb.le
  have hbc : b ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
  exact ((hF b hb').mono ball_subset_closedBall).mem_closure_image hbc

private theorem unit_ball_image_open {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (ball 0 1)) {b : ℂ} (hb : ‖b‖ = 1) (hne : F 0 ≠ F b) :
    IsOpen (F '' ball (0 : ℂ) 1) := by
  rcases (hF.differentiableOn.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | hopen
  · have himage : F '' ball (0 : ℂ) 1 ⊆ {w} := by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_singleton_iff.mpr (hw z hz)
    have he : F b = w := mem_singleton_iff.mp
      (closure_minimal himage isClosed_singleton (sphere_image_mem_closure hF.continuousOn_ball hb))
    exact (hne ((hw 0 (mem_ball_self zero_lt_one)).trans he.symm)).elim
  · exact hopen _ subset_rfl isOpen_ball

/-- A sphere around the upper tip covered by the closure of the core allows
the welding domain to include the full disk it bounds. The boundary matching
is needed only where the exterior chart leaves the critical disk. -/
theorem exists_juliaWelding {X Y : ℂ → ℂ}
    (hx : DiffContOnCl ℂ X (ball 0 1)) (h0 : X 0 = 0)
    (htip : ∃ p : ℂ, ‖p‖ = 1 ∧ X p = upperFixedPoint) (hy : ExteriorChart Y)
    (haround : ∃ r > 0, sphere upperFixedPoint r ⊆ closure (weldingCore X))
    (hmatch : ∀ b : ℂ, ‖b‖ = 1 →
      ChartContact (weldingCore X) X Y b ∨
        (Y b = X b ∧ Y b = Complex.exp (X b) ∧ ‖Y b‖ ≤ R)) :
    ∃ U : Set ℂ, JuliaWelding U X Y := by
  let L := upperFixedPoint
  let E := Complex.exp ∘ X
  let V := weldingCore X
  obtain ⟨r, hr, hrV⟩ := haround
  let U := V ∪ ball L r
  have hR : 1 < R := upperFixedPoint_spec.one_lt
  have hD₀ : (0 : ℂ) ∈ ball 0 R := mem_ball_self (zero_lt_one.trans hR)
  have hD₁ : (1 : ℂ) ∈ ball 0 R := by simpa only [mem_ball_zero_iff, norm_one] using hR
  have hB₀ : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hE₀ : E 0 = 1 := by rw [show E 0 = Complex.exp (X 0) from rfl, h0, Complex.exp_zero]
  have hXne : (0 : ℂ) ≠ L := by
    intro he
    change 1 < ‖L‖ at hR
    rw [← he, norm_zero] at hR
    norm_num at hR
  have hEne : (1 : ℂ) ≠ L := by
    intro he
    change 1 < ‖L‖ at hR
    rw [← he, norm_one] at hR
    exact lt_irrefl _ hR
  have hE : DiffContOnCl ℂ E (ball 0 1) := Complex.differentiable_exp.comp_diffContOnCl hx
  obtain ⟨p, hp, hpX⟩ := htip
  have hpE : E p = L := by rw [show E p = Complex.exp (X p) from rfl, hpX, upperFixedPoint_spec.fixed]
  have hXopen : IsOpen (X '' ball (0 : ℂ) 1) :=
    unit_ball_image_open hx hp (by rw [h0, hpX]; exact hXne)
  have hEopen : IsOpen (E '' ball (0 : ℂ) 1) :=
    unit_ball_image_open hE hp (by rw [hE₀, hpE]; exact hEne)
  have hVopen : IsOpen V := (isOpen_ball.union hXopen).union hEopen
  have hUopen : IsOpen U := hVopen.union isOpen_ball
  have hXpre : IsPreconnected (X '' ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _
      (hx.continuousOn_ball.mono ball_subset_closedBall)
  have hEpre : IsPreconnected (E '' ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _
      (hE.continuousOn_ball.mono ball_subset_closedBall)
  have hVpre : IsPreconnected V := by
    have hXmem : (0 : ℂ) ∈ X '' ball (0 : ℂ) 1 := ⟨0, hB₀, h0⟩
    have hEmem : (1 : ℂ) ∈ E '' ball (0 : ℂ) 1 := ⟨0, hB₀, hE₀⟩
    have hh := IsPreconnected.union 0 hD₀ hXmem (convex_ball (0 : ℂ) R).isPreconnected hXpre
    exact IsPreconnected.union 1 (Or.inl hD₁) hEmem hh hEpre
  have htipV : L ∈ closure V := by
    have htr := sphere_image_mem_closure hx.continuousOn_ball hp
    rw [hpX] at htr
    exact closure_mono (subset_union_right.trans subset_union_left) htr
  have hUpre : IsPreconnected U := by
    obtain ⟨w, hwB, hwV⟩ := mem_closure_iff_nhds.mp htipV _ (ball_mem_nhds L hr)
    exact IsPreconnected.union w hwV hwB hVpre (convex_ball L r).isPreconnected
  have hCX : IsCompact (X '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn hx.continuousOn_ball
  have hCE : IsCompact (E '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn hE.continuousOn_ball
  have hUbounded : IsBounded U := by
    have hBX : IsBounded (X '' ball (0 : ℂ) 1) :=
      hCX.isBounded.subset (image_mono ball_subset_closedBall)
    have hBE : IsBounded (E '' ball (0 : ℂ) 1) :=
      hCE.isBounded.subset (image_mono ball_subset_closedBall)
    exact ((isBounded_ball.union hBX).union hBE).union isBounded_ball
  have hUaround : closedBall L r ⊆ closure U := by
    rw [← closure_ball _ hr.ne']
    exact closure_mono subset_union_right
  have hmatchVal (b : ℂ) (hb : ‖b‖ = 1) :
      (Y b = X b ∧ E b ∈ V) ∨ (Y b = E b ∧ X b ∈ V) ∨ (Y b = X b ∧ Y b = E b) := by
    rcases hmatch b hb with hm | hh
    · rcases hm.2 with ⟨hY, hV⟩ | ⟨hY, hV⟩
      · exact Or.inl ⟨hY.self_of_nhds hb.ge, hV⟩
      · exact Or.inr (Or.inl ⟨hY.self_of_nhds hb.ge, hV⟩)
    · exact Or.inr (Or.inr ⟨hh.1, hh.2.1⟩)
  have hUtrace (b : ℂ) (hb : b ∈ sphere 0 1) :
      X b ∈ closure U ∧ E b ∈ closure U ∧ Y b ∈ closure U := by
    have hb' := mem_sphere_zero_iff_norm.mp hb
    have hXu : X b ∈ closure U :=
      closure_mono (show X '' ball (0 : ℂ) 1 ⊆ U from
        subset_union_right.trans (subset_union_left.trans subset_union_left))
        (sphere_image_mem_closure hx.continuousOn_ball hb')
    have hEu : E b ∈ closure U :=
      closure_mono (show E '' ball (0 : ℂ) 1 ⊆ U from subset_union_right.trans subset_union_left)
        (sphere_image_mem_closure hE.continuousOn_ball hb')
    refine ⟨hXu, hEu, ?_⟩
    rcases hmatchVal b hb' with hh | hh | hh
    · rwa [hh.1]
    · rwa [hh.1]
    · rwa [hh.1]
  have hCV : closure V ⊆
      (closedBall (0 : ℂ) R ∪ X '' closedBall (0 : ℂ) 1) ∪ E '' closedBall (0 : ℂ) 1 :=
    closure_minimal (union_subset_union
      (union_subset_union ball_subset_closedBall (image_mono ball_subset_closedBall))
      (image_mono ball_subset_closedBall))
      ((isClosed_closedBall.union hCX.isClosed).union hCE.isClosed)
  have hcover (z : ℂ) (hz : z ∈ frontier U) (hzR : R < ‖z‖) :
      ∃ b ∈ sphere (0 : ℂ) 1, Y b = z := by
    have hzout : z ∉ U := by rw [frontier, hUopen.interior_eq] at hz; exact hz.2
    have hcl : z ∈ closure V ∪ closedBall L r := by
      have hh := frontier_subset_closure hz
      rwa [show U = V ∪ ball L r from rfl, closure_union, closure_ball _ hr.ne'] at hh
    have hzV : z ∈ closure V := by
      rcases hcl with hh | hh
      · exact hh
      · apply hrV
        apply mem_sphere.mpr
        exact le_antisymm (mem_closedBall.mp hh) (le_of_not_gt fun hh' => hzout (Or.inr hh'))
    rcases hCV hzV with (hd | ⟨b, hb, hbe⟩) | ⟨b, hb, hbe⟩
    · exact (hzR.not_ge (mem_closedBall_zero_iff.mp hd)).elim
    · have hb₁ : ‖b‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hb)
        (le_of_not_gt fun hh => hzout (Or.inl (Or.inl (Or.inr
          ⟨b, mem_ball_zero_iff.mpr hh, hbe⟩))))
      refine ⟨b, mem_sphere_zero_iff_norm.mpr hb₁, ?_⟩
      rcases hmatchVal b hb₁ with hY | hY | hY
      · exact hY.1.trans hbe
      · exact (hzout (Or.inl (hbe ▸ hY.2))).elim
      · exact hY.1.trans hbe
    · have hb₁ : ‖b‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hb)
        (le_of_not_gt fun hh => hzout (Or.inl (Or.inr ⟨b, mem_ball_zero_iff.mpr hh, hbe⟩)))
      refine ⟨b, mem_sphere_zero_iff_norm.mpr hb₁, ?_⟩
      rcases hmatchVal b hb₁ with hY | hY | hY
      · exact (hzout (Or.inl (hbe ▸ hY.2))).elim
      · exact hY.1.trans hbe
      · exact hY.2.trans hbe
  refine ⟨U, hUopen, hUpre, hUbounded, Or.inl (Or.inl (Or.inl hD₀)), ⟨r, hr, hUaround⟩,
    hx, h0, ⟨p, hp, hpX⟩, hy, hUtrace, hcover, ?_⟩
  intro b hb hbR
  rcases hmatch b hb with hc | hh
  · refine ⟨hc.1, ?_⟩
    rcases hc.2 with ⟨hY, hV⟩ | ⟨hY, hV⟩
    · exact Or.inl ⟨hY, Or.inl hV⟩
    · exact Or.inr ⟨hY, Or.inl hV⟩
  · exact (hbR.not_ge hh.2.2).elim

end FiniteJulia
