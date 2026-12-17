import FiniteJulia.Selection.WeldRatio
import FiniteJulia.Selection.WeldRatioTip
import FiniteJulia.Selection.WeldRatioReal
import FiniteJulia.Selection.WeldConvergence
import FiniteJulia.Welding.CriticalWelding

/-! Identification of the subsequential limits in the open core. A
compatible lift of the logarithm is all the remaining geometric input
to this part of the argument. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology

namespace WeldSystem
variable (s : WeldSystem)

theorem J_tip {f G : ℂ → ℂ} (hf : CoreJulia s.δ s.X f) (hG : WeldField s.u s.X f G) :
    ∃ B : ℝ, ∀ᶠ w in 𝓝[s.V] s.u, ‖s.J G w‖ ≤ B :=
  s.J_tip_of_formula hf hG (fun _ hw => s.J_eq hw)

theorem core_unique {f : ℂ → ℂ} (hf : CoreJulia s.δ s.X f) : f =ᶠ[𝓝 0] P := by
  obtain ⟨G,hG⟩ := hf.exists_trace s.strip s.charts
  obtain ⟨c,hc⟩ := weld_ratio_constant s.unit s.height
    (s.J_hol hG) s.Λ_hol s.Λ_ne s.Λ_tip (s.J_tip hf hG) s.Λ_real (s.J_real hG) (s.seam hG)
  exact s.eq_kneser_germ hf hG hc

theorem core_unique_of_branch {F X Y r f : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    (hr : WeldingBranch (weldingUnit (stripLiftAngle upperFixedPoint F)) X r)
    (hf : CoreJulia (stripLiftAngle upperFixedPoint F) X f) : f =ᶠ[𝓝 0] P := by
  obtain ⟨χ,g,hχ,hg⟩ := upperFixedPoint_spec.exists_angularLift
  obtain ⟨κ,ho,hb,hh,hd,h0,he⟩ := hχ.firstCylinder_transition hg
  let t : WeldSystem := ⟨F,X,Y,r,χ,g,κ,h,hc,hr,hχ,hg,ho,hb,hh,hd,h0,he⟩
  exact t.core_unique hf

end WeldSystem

/-- From the compatible angular lift to all three convergence statements. -/
theorem convergence_of_welding_branch {F X Y r : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    (hr : WeldingBranch (weldingUnit (stripLiftAngle upperFixedPoint F)) X r) :
    (∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ U) ∧ U ⊆ ball (0 : ℂ) R ∧
        TendstoLocallyUniformlyOn juliaEval P atTop U) ∧
    TendstoUniformlyOn (fun n (x : ℝ) => juliaEval n (x : ℂ)) (fun x => P (x : ℂ))
      atTop (Icc (0 : ℝ) 1) ∧
    (∀ j : ℕ, Tendsto (fun n => (juliaPoly n).coeff j) atTop
      (𝓝 (iteratedDeriv j P 0 / (j.factorial : ℂ)))) := by
  apply hc.convergence_of_core_unique h
  intro f hf h0 hj hreal hB
  exact WeldSystem.core_unique_of_branch h hc hr ⟨hf,h0,hj,hreal,hB⟩

end FiniteJulia
