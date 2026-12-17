import FiniteJulia.Selection.StripLowContact
import FiniteJulia.Selection.StripRealContact

/-! The companion of each straightened welding edge belongs to the
interior image where it will be evaluated. -/

namespace FiniteJulia

open Complex Metric Set

namespace StripMap

variable {L : ℂ} {F : ℂ → ℂ}

private theorem preimage_re_neg {u : ℂ} (h : StripMap L F) (hu : u ∈ halfStrip L)
    (hneg : (F u).re < 0) : u.re < 0 :=
  hu.1.lt_of_ne fun he => hneg.ne (h.edge _ (halfStrip_subset L hu) he)

private theorem zero_turn_mem_upper (h : StripMap L F) (hL : UpperFixed L)
    {v : ℂ} (hv : v ∈ halfStrip L) (hvx : v.re < 0)
    (hlo : stripMid L F < stripHeight F v) (hhi : stripHeight F v < stripMid L F + Real.pi) :
    stripBase L v ∈ stripLift L F '' openUpperBand := by
  have he := h.lift_image hL hv hvx (n := 0)
    (by simpa only [Nat.cast_zero, zero_mul, sub_zero] using hlo)
    (by simpa only [Nat.cast_zero, zero_mul, sub_zero] using hhi)
  simpa only [Function.iterate_zero_apply] using he

theorem exp_stripLift_lower_edge_strict (h : StripMap L F) (hL : UpperFixed L)
    (x : ℝ) (hx : x < 0) :
    exp (stripLift L F (x : ℂ)) ∈ stripLift L F '' openUpperBand := by
  apply union_self _ ▸ h.exp_stripLift_lower_edge_of_central hL x hx.le (S := _)
  intro u hu he hm _ _ _
  obtain ⟨v, hv, hvx, h₀, h₁, hE⟩ :=
    h.central_exp_returns hL hu (preimage_re_neg h hu (he.symm ▸ hx)) hm
  rw [← hE]
  exact h.zero_turn_mem_upper hL hv hvx h₀ h₁

theorem stripLift_upper_edge_strict (h : StripMap L F) (hL : UpperFixed L)
    (x : ℝ) (hx : x < 0) :
    stripLift L F ((x : ℂ) + Real.pi * I) ∈ (exp ∘ stripLift L F) '' openUpperBand := by
  apply union_self _ ▸ h.stripLift_upper_edge_of_central hL x hx.le (S := _)
  · intro u hu he hm _ hy
    obtain ⟨v, hv, hvx, h₀, h₁, hE⟩ :=
      h.central_log_returns_low hL hu (preimage_re_neg h hu (he.symm ▸ hx)) hm hy
    rw [← hE, image_comp]
    exact mem_image_of_mem _ (h.zero_turn_mem_upper hL hv hvx h₀ h₁)
  · intro u hu _ hm _ hy
    obtain ⟨v, hv, hvx, h₀, h₁, hE⟩ := h.central_log_returns_high hL hu hm hy
    rw [← hE, image_comp]
    exact mem_image_of_mem _ (h.zero_turn_mem_upper hL hv hvx h₀ h₁)

end StripMap

namespace LiftedCharts

/-- At either welding edge, the opposite value has a representative
strictly inside the corresponding analytic chart. -/
theorem strict_companion_contact {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    (x : ℝ) (hx : x ≤ 0) :
    exp (stripLift upperFixedPoint F (x : ℂ)) ∈ X '' ball 0 1 ∧
      stripLift upperFixedPoint F ((x : ℂ) + Real.pi * I) ∈ (exp ∘ X) '' ball 0 1 := by
  rcases hx.lt_or_eq with hx | rfl
  · refine ⟨hc.image (h.exp_stripLift_lower_edge_strict upperFixedPoint_spec x hx), ?_⟩
    have hb := h.stripLift_upper_edge_strict upperFixedPoint_spec x hx
    rw [image_comp] at hb ⊢
    exact image_mono hc.image hb
  · simpa only [ofReal_zero, zero_add] using hc.real_companion_contact h

end LiftedCharts
end FiniteJulia
