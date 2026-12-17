import FiniteJulia.Welding.CriticalWelding
import FiniteJulia.Selection.WeldingBranchProof
import FiniteJulia.Selection.WeldProjection
import FiniteJulia.Tip.TipForm

/-!
Geometric input of the preprint. This file packages the checked properties
of the interior chart, the exterior chart, the displacement logarithm,
and the comparison with the Kneser cylinder. It does not import the
interval convergence theorem.
-/

namespace FiniteJulia.Preprint
open Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

/-- An interval in the interior image of the chart on the disk. -/
theorem inside_segment (s : WeldSystem) {x : ℝ}
    (hl : (s.X (-1)).re < x) (hr : x < (s.X 1).re) : (x : ℂ) ∈ s.X '' ball (0 : ℂ) 1 := by
  rw [s.charts.endpoint_values.1] at hl
  rw [s.charts.endpoint_values.2] at hr
  obtain ⟨t, ht, he⟩ := s.charts.real_interval_in_inside hl hr
  exact ⟨t, mem_ball_zero_iff.mpr (by rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]; exact ht), he⟩

theorem endpoint_order (s : WeldSystem) :
    (s.X (-1)).re < 0 ∧ Real.exp (s.X (-1)).re < (s.X 1).re ∧ 0 < (s.X 1).re := by
  have he := (s.charts.real_companion_contact_diameter s.strip).1
  obtain ⟨hl,hu⟩ := s.strip.lift_real_endpoint_comparison upperFixedPoint_spec
  rw [← s.charts.endpoint_values.1] at hl
  rw [← s.charts.endpoint_values.2] at hu
  exact ⟨hl.trans_lt (neg_neg_of_pos (zero_lt_one.trans upperFixedPoint_spec.one_lt)),
    he,upperFixedPoint_spec.re_pos.trans_le hu⟩

/-- The images overlap on the positive real axis. Both endpoints of [0,1]
are interior points of their union. -/
theorem core_covers (s : WeldSystem) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x : ℂ) ∈ liveCore s.X := by
  obtain ⟨hl,ho,hr⟩ := endpoint_order s
  rcases lt_or_ge x (s.X 1).re with h|h
  · exact Or.inl (inside_segment s (hl.trans_le hx.1) h)
  · have hp := hr.trans_le h
    have ha := (Real.lt_log_iff_exp_lt hp).mpr (ho.trans_le h)
    obtain ⟨v,hv,he⟩ := inside_segment s ha ((Real.log_nonpos hp.le hx.2).trans_lt hr)
    exact Or.inr ⟨v, hv, by rw [Function.comp_apply,he,← ofReal_exp,Real.exp_log hp]⟩

theorem core_connected (s : WeldSystem) : IsPreconnected (liveCore s.X) := by
  have hc := (convex_ball (0 : ℂ) 1).isPreconnected
  have hcX := s.charts.inside.differentiableOn.continuousOn
  obtain ⟨hl,ho,hr⟩ := endpoint_order s
  let x := (Real.exp (s.X (-1)).re + (s.X 1).re) / 2
  have he : Real.exp (s.X (-1)).re < x := by unfold x; linarith
  have hp : 0 < x := (Real.exp_pos _).trans he
  have hs := inside_segment s (hl.trans hp) (show x < (s.X 1).re by unfold x; linarith)
  have hright : x < Real.exp (s.X 1).re :=
    (show x < (s.X 1).re by unfold x; linarith).trans
      (by linarith [Real.add_one_le_exp (s.X 1).re])
  obtain ⟨v,hv,hv'⟩ := inside_segment s ((Real.lt_log_iff_exp_lt hp).mpr he)
    ((Real.log_lt_iff_lt_exp hp).mpr hright)
  exact (hc.image _ hcX).union (x := (x : ℂ)) hs
    ⟨v,hv,by rw [Function.comp_apply,hv',← ofReal_exp,Real.exp_log hp]⟩
    (hc.image _ (continuous_exp.comp_continuousOn hcX))

/-- The geometric input, with the same charts in every clause.
The fields of WeldSystem include the logarithm branch and cylinder transition. -/
theorem geometry :
    ∃ s : WeldSystem,
      IsOpen (liveCore s.X) ∧ IsPreconnected (liveCore s.X) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ liveCore s.X) ∧
      RegularLift s.δ s.X s.Y ∧ Nonempty (TipForm (stripLift upperFixedPoint s.F)) ∧
      (∀ w : ℂ, ‖w‖ = 1 → w ≠ s.u → w ≠ conj s.u →
        ChartContact (liveCore s.X) s.X s.Y w) ∧
      (∀ w ∈ s.V, 0 < (s.X w).im ∧ (s.X w).im < Real.pi ∧ s.X w ≠ upperFixedPoint) ∧
      (∀ w ∈ s.V, s.η w ∈ s.Ω) ∧
      AnalyticOnNhd ℂ s.Λ s.V ∧ (∀ w ∈ s.V, s.Λ w ≠ 0) ∧
      Tendsto s.Λ (𝓝[s.V] s.u) (𝓝 0) := by
  obtain ⟨F,h⟩ := upperFixedPoint_spec.exists_stripMap
  obtain ⟨X,Y,hc⟩ := (h.welding_lift upperFixedPoint_spec).charts
  obtain ⟨r,hr⟩ := WeldingBranch.exists h hc
  obtain ⟨χ,g,hχ,hg⟩ := upperFixedPoint_spec.exists_angularLift
  obtain ⟨κ,ho,hb,hh,hd,h0,he⟩ := hχ.firstCylinder_transition hg
  let s : WeldSystem := ⟨F,X,Y,r,χ,g,κ,h,hc,hr,hχ,hg,ho,hb,hh,hd,h0,he⟩
  refine ⟨s, ?_, core_connected s, core_covers s, hc.regular h, h.tipForm,
    hc.strict_match_circle h, ?_, fun _ hw => s.η_mem hw, s.Λ_hol, s.Λ_ne, s.Λ_tip⟩
  · have hopen (G : ℂ → ℂ) (hG : ∀ w ∈ ball (0 : ℂ) 1,
        AnalyticAt ℂ G w ∧ deriv G w ≠ 0) : IsOpen (G '' ball (0 : ℂ) 1) := by
      apply isOpen_iff_mem_nhds.mpr
      rintro _ ⟨w,hw,rfl⟩
      exact map_nhds_of_analytic_regular (hG w hw).1 (hG w hw).2
        (Filter.image_mem_map (isOpen_ball.mem_nhds hw))
    have hx (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : AnalyticAt ℂ X w ∧ deriv X w ≠ 0 := by
      have hn := mem_ball_zero_iff.mp hw
      exact (hc.regular h).xin w hn.le (fun he => hn.ne (he ▸ weldingUnit_norm _))
        (fun he => hn.ne (he ▸ (norm_conj _).trans (weldingUnit_norm _)))
    refine (hopen X hx).union (hopen (exp ∘ X) ?_)
    intro w hw
    obtain ⟨ha,hd⟩ := hx w hw
    have he := (Complex.hasDerivAt_exp (X w)).comp w ha.differentiableAt.hasDerivAt
    exact ⟨analyticAt_cexp.comp ha, he.deriv ▸ mul_ne_zero (exp_ne_zero _) hd⟩
  · intro w hw
    obtain ⟨hp,hp',hn,_⟩ := hc.upper_geometry h hw.1 hw.2.1 hw.2.2
    exact ⟨hp,hp',hn⟩

end
end FiniteJulia.Preprint
