import FiniteJulia.Selection.WeldProjection

/-! The projected field has the same value on the seam and at its interior
representative. This follows from the logarithmic derivative of the Koenigs
equation, with the factors of the exponential derivative kept explicitly. -/

namespace FiniteJulia
open Complex Filter Set Topology
noncomputable section
namespace WeldSystem
variable (s : WeldSystem)

theorem J_eq {G : ℂ → ℂ} {w : ℂ} (hw : w ∈ s.V) :
    s.J G w = (G w / (s.X w - upperFixedPoint)) *
      ((s.X w - upperFixedPoint) * deriv s.g (s.X w) + 1) *
      (s.η w * deriv s.κ (s.η w) / s.κ (s.η w)) / upperFixedPoint := by
  have hd : deriv s.Λ w = deriv s.κ (s.η w) * deriv s.η w :=
    ((s.kh _ (s.η_mem hw)).differentiableAt.hasDerivAt.comp w
      (s.η_hol _ hw).differentiableAt.hasDerivAt).deriv
  have hf : stripFrequency upperFixedPoint = fullTurn / upperFixedPoint := rfl
  have hT : fullTurn ≠ 0 := two_pi_I_ne_zero
  have hL := upperFixedPoint_spec.ne_zero'
  have hX := (s.Xreg (s.regular hw)).2
  have hZ := sub_ne_zero.mpr (s.geometry hw).2.2.1
  have hκ : s.κ (s.η w) ≠ 0 := s.Λ_ne _ hw
  rw [J,hd,s.η_deriv hw,Λ,hf]
  field_simp

theorem J_koenigs {G : ℂ → ℂ} {w : ℂ} (hw : w ∈ s.V) :
    s.J G w = (G w * deriv s.χ (s.X w) / s.χ (s.X w)) *
      (s.η w * deriv s.κ (s.η w) / s.κ (s.η w)) / upperFixedPoint := by
  have hh : s.X w ∈ upperPlane := (s.geometry hw).1
  have h₁ := sub_ne_zero.mpr (s.geometry hw).2.2.1
  have h₂ := exp_ne_zero (s.g (s.X w))
  rw [s.J_eq hw,(s.χ_deriv hh).deriv,← s.lift.factor _ hh]
  congr 2
  field_simp

theorem χ_step {z : ℂ} (hz : 0 < z.im) (hl : z.im < Real.pi) :
    s.χ (exp z) = upperFixedPoint * s.χ z := by
  have he : exp z ∈ upperPlane := by
    change 0 < (exp z).im
    rw [exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz hl)
  have hd : dslope log upperFixedPoint (exp z) ≠ 0 := by
    intro hh
    have ht := upperFixedPoint_spec.log_slope_im_neg he
    rw [hh,zero_im] at ht
    exact lt_irrefl _ ht
  have hs := s.lift.step (exp z) he
  rw [log_exp (by linarith [Real.pi_pos]) hl.le] at hs
  have hu : s.g (exp z) = s.g z + upperFixedPoint + log (dslope log upperFixedPoint (exp z)) :=
    by rw [hs]; ring
  have hk : (exp z-upperFixedPoint)*dslope log upperFixedPoint (exp z) = z-upperFixedPoint := by
    simpa only [smul_eq_mul, log_exp (by linarith [Real.pi_pos] : -Real.pi < z.im) hl.le,
      upperFixedPoint_spec.log_fixed] using sub_smul_dslope log upperFixedPoint (exp z)
  rw [← s.lift.factor _ he,← s.lift.factor _ hz,hu,exp_add,exp_add,exp_log hd,
    upperFixedPoint_spec.fixed]
  linear_combination exp (s.g z) * upperFixedPoint * hk

theorem χ_step_deriv {z : ℂ} (hz : 0 < z.im) (hl : z.im < Real.pi) :
    deriv s.χ (exp z) * exp z = upperFixedPoint * deriv s.χ z := by
  have he : exp z ∈ upperPlane := by
    change 0 < (exp z).im
    rw [exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz hl)
  have hh : s.χ ∘ exp =ᶠ[𝓝 z] fun y => upperFixedPoint * s.χ y := by
    filter_upwards [continuous_im.continuousAt.eventually
      (isOpen_Ioo.eventually_mem (show z.im ∈ Ioo 0 Real.pi from ⟨hz,hl⟩))] with y hy
    exact s.χ_step hy.1 hy.2
  have ha := (s.χ_deriv he).differentiableAt.hasDerivAt.comp z (Complex.hasDerivAt_exp z)
  have hb := (s.χ_deriv hz).differentiableAt.hasDerivAt.const_mul upperFixedPoint
  exact ha.unique (hb.congr_of_eventuallyEq hh)

theorem J_step {G : ℂ → ℂ} {w v : ℂ} (hw : w ∈ s.V) (hv : v ∈ s.V)
    (he : s.X v = exp (s.X w))
    (hr : s.r w = s.r v + log (dslope log upperFixedPoint (s.X v)))
    (hG : G v = exp (s.X w) * G w) :
    s.Λ v = s.Λ w ∧ s.J G v = s.J G w := by
  have hh := s.η_step hw he hr
  refine ⟨congrArg s.κ hh.symm, ?_⟩
  obtain ⟨h₁,h₂,_⟩ := s.geometry hw
  rw [s.J_koenigs hv, s.J_koenigs hw, ← hh, he, hG, s.χ_step h₁ h₂]
  have hd := s.χ_step_deriv h₁ h₂
  have hm : exp (s.X w) * G w * deriv s.χ (exp (s.X w)) =
      upperFixedPoint * (G w * deriv s.χ (s.X w)) := by linear_combination G w * hd
  rw [hm,mul_div_mul_left _ _ upperFixedPoint_spec.ne_zero']

theorem seam {f G : ℂ → ℂ} (hG : WeldField s.u s.X f G)
    (w : ℂ) (hw : w ∈ s.V) (hn : ‖w‖ = 1) :
    ∃ v ∈ weldInterior, s.Λ v = s.Λ w ∧ s.J G v = s.J G w := by
  obtain ⟨v,hv,he⟩ := s.branch.contact w hw hn
  refine ⟨v,hv,?_⟩
  have hf := hG.eq_interior s.unit hv
  have hb : v ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hv.2
  rcases he with ⟨he,hr⟩|⟨he,hr⟩
  · apply s.J_step hw (s.sub hv) he hr
    have hmem : exp (s.X w) ∈ liveCore s.X := Or.inl ⟨v,hb,he⟩
    rw [hf,he,hG.next _ (s.regular hw) hmem]
  · have hm : G w = exp (s.X v) * G v := by
      have hmem : s.X w ∈ liveCore s.X := Or.inr ⟨v,hb,he.symm⟩
      have hnxt : exp (s.X v) ∈ liveCore s.X := Or.inr ⟨v,hb,rfl⟩
      rw [hG.base _ (s.regular hw) hmem,hG.next _ (s.regular (s.sub hv)) hnxt,he]
    have h := s.J_step (s.sub hv) hw he hr hm
    exact ⟨h.1.symm,h.2.symm⟩

end WeldSystem
end
end FiniteJulia
