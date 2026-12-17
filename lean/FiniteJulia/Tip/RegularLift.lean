import FiniteJulia.Welding.WeldingTrace

/-! Analytic regularity of the two charts and their derivatives at the ends. -/

namespace FiniteJulia
open Complex Filter Set Topology
open scoped ComplexConjugate

structure RegularLift (δ : ℝ) (X Y : ℂ → ℂ) : Prop where
  xin : ∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ weldingUnit δ → w ≠ conj (weldingUnit δ) →
    AnalyticAt ℂ X w ∧ deriv X w ≠ 0
  yout : ∀ w : ℂ, 1 < ‖w‖ → AnalyticAt ℂ Y w ∧ deriv Y w ≠ 0
  pole : ∃ a : ℂ, a ≠ 0 ∧ Tendsto (deriv Y) (Bornology.cobounded ℂ) (𝓝 a)
  xtip : ∀ p ∈ ({weldingUnit δ, conj (weldingUnit δ)} : Set ℂ),
    Tendsto (fun w => (deriv X w)⁻¹) (𝓝[{w : ℂ | ‖w‖ ≤ 1 ∧ w ≠ p}] p) (𝓝 0)
  ytip : ∀ p ∈ ({weldingUnit δ, conj (weldingUnit δ)} : Set ℂ),
    Tendsto (fun w => (deriv Y w)⁻¹) (𝓝[{w : ℂ | 1 < ‖w‖}] p) (𝓝 0)

end FiniteJulia
