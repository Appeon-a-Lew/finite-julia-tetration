import FiniteJulia.Selection.WeldField
import FiniteJulia.Selection.WeldTipBranch
import FiniteJulia.Selection.WeldRealProjection
import FiniteJulia.Selection.DiskComplement
import FiniteJulia.Selection.WeldMaximum
import FiniteJulia.Kneser.Uniqueness

/-! The two coordinates for the upper half of the welding chart. The first
one uses the continued displacement logarithm, and the second is the
normalized coordinate from the Kneser cylinder. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology
noncomputable section

structure WeldSystem where
  F : ℂ → ℂ
  X : ℂ → ℂ
  Y : ℂ → ℂ
  r : ℂ → ℂ
  χ : ℂ → ℂ
  g : ℂ → ℂ
  κ : ℂ → ℂ
  strip : StripMap upperFixedPoint F
  charts : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y
  branch : WeldingBranch (weldingUnit (stripLiftAngle upperFixedPoint F)) X r
  lift : AngularLift upperFixedPoint χ g
  gh : AnalyticOnNhd ℂ g upperPlane
  op : IsOpen (firstCylinderDomain upperFixedPoint g)
  bij : BijOn κ (firstCylinderDomain upperFixedPoint g) (ball 0 1)
  kh : AnalyticOnNhd ℂ κ (firstCylinderDomain upperFixedPoint g)
  kd : ∀ z ∈ firstCylinderDomain upperFixedPoint g, deriv κ z ≠ 0
  k0 : κ 0 = 0
  transition : ∀ z ∈ upperDisk upperFixedPoint,
    κ (firstCylinder upperFixedPoint g z) = cylinder kneser z

namespace WeldSystem
variable (s : WeldSystem)

abbrev δ := stripLiftAngle upperFixedPoint s.F
abbrev u := weldingUnit s.δ
abbrev Ω := firstCylinderDomain upperFixedPoint s.g
abbrev V := weldTop s.u
abbrev S := weldRegular s.u
def η (w : ℂ) := liftedCylinder upperFixedPoint s.g (s.X w) (s.r w)
def Λ (w : ℂ) := s.κ (s.η w)

/-- Push the Julia vector through the cylinder and take its logarithmic
derivative. On a real Abel chart this equals G(w) times the Abel derivative. -/
def J (G : ℂ → ℂ) (w : ℂ) :=
  G w * deriv s.Λ w / (fullTurn * s.Λ w * deriv s.X w)

theorem unit : ‖s.u‖ = 1 := weldingUnit_norm _
theorem height : 0 < s.u.im := s.charts.unit_pos
theorem sub : weldInterior ⊆ s.V := interior_weldTop s.unit
theorem regular : s.V ⊆ s.S := weldTop_regular
theorem zero_mem : (0 : ℂ) ∈ s.Ω := mem_insert _ _
theorem Xreg {w : ℂ} (hw : w ∈ s.S) : AnalyticAt ℂ s.X w ∧ deriv s.X w ≠ 0 :=
  s.charts.X_regular (s.charts.regular s.strip) hw
theorem geometry {w : ℂ} (hw : w ∈ s.V) :
    0 < (s.X w).im ∧ (s.X w).im < Real.pi ∧ s.X w ≠ upperFixedPoint ∧
    0 < (exp (s.X w)).im :=
  s.charts.upper_geometry s.strip hw.1 hw.2.1 hw.2.2

theorem η_hol : AnalyticOnNhd ℂ s.η s.V := by
  intro w hw
  have hX := (s.Xreg (s.regular hw)).1
  have hr := s.branch.hol w (s.regular hw)
  have hg := s.gh _ (s.geometry hw).1
  exact (analyticAt_const.fun_mul ((hg.comp' hX).fun_add hr)).cexp

theorem η_ne (w : ℂ) : s.η w ≠ 0 := exp_ne_zero _

theorem η_tip : Tendsto s.η (𝓝[s.V] s.u) (𝓝 0) := by
  obtain ⟨d⟩ := s.strip.tipForm
  exact d.liftedCylinder_tip s.charts s.branch.hol s.branch.lift
    (s.gh _ upperFixedPoint_spec.pos).continuousAt

theorem η_step {w v : ℂ} (hw : w ∈ s.V) (he : s.X v = exp (s.X w))
    (hr : s.r w = s.r v + log (dslope log upperFixedPoint (s.X v))) :
    s.η w = s.η v := by
  obtain ⟨h₁,h₂,_,h₃⟩ := s.geometry hw
  rw [η,η,he]
  rw [he] at hr
  exact s.lift.liftedCylinder_forward h₁ h₂ h₃ hr

theorem η_seam (w : ℂ) (hw : w ∈ s.V) (hn : ‖w‖ = 1) :
    ∃ v ∈ weldInterior, s.η v = s.η w := by
  obtain ⟨v,hv,(⟨he,hr⟩|⟨he,hr⟩)⟩ := s.branch.contact w hw hn
  · exact ⟨v,hv,(s.η_step hw he hr).symm⟩
  · exact ⟨v,hv,s.η_step (s.sub hv) he hr⟩

theorem real_chart {w : ℂ} (hw : w ∈ weldClosed) (hi : w.im = 0) :
    ∃ b : Bool, (w = 0 → b = false) ∧
      let T := fun z : ℂ => if b then exp z else z
      T (s.X w) ∈ disk upperFixedPoint ∧
      ∀ᶠ v in 𝓝[s.V] w, T (s.X v) ∈ upperDisk upperFixedPoint ∧
        s.η v = firstCylinder upperFixedPoint s.g (T (s.X v)) :=
  s.charts.real_projection s.strip s.branch s.lift hw hi

end WeldSystem
end
end FiniteJulia
