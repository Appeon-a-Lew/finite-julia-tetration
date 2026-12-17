import FiniteJulia.Winding.WeldingMobius
import FiniteJulia.Constants.Parameters

/-! Data above a cut through a punctured disk in logarithmic coordinates.
The upper half of the horizontal band supplies the interior chart.
The lower half supplies the exterior chart with a pole on its edge. -/

namespace FiniteJulia
open Complex Filter Set Topology
noncomputable section

def liftPole (δ : ℝ) : ℂ := -(δ:ℂ) * I
def liftZero (δ : ℝ) : ℂ := (δ:ℂ) * I

def leftBand : Set ℂ :=
  {q | q.re ≤ 0 ∧ -Real.pi ≤ q.im ∧ q.im ≤ Real.pi}

def openUpperBand : Set ℂ :=
  {q | q.re < 0 ∧ 0 < q.im ∧ q.im < Real.pi}

def liftUpper (δ : ℝ) (Z : ℂ → ℂ) (L w : ℂ) : ℂ :=
  if w = weldingUnit δ then L else Z (weldingLogUpper δ w w)

def liftLower (δ : ℝ) (Z : ℂ → ℂ) (L w : ℂ) : ℂ :=
  if w = weldingUnit δ then L else Z (weldingLogLower δ w w)

structure WeldingLift (L : ℂ) (δ : ℝ) (Z : ℂ → ℂ) : Prop where
  pos : 0 < δ
  lt : δ < Real.pi
  hol : ∀ q ∈ leftBand, q ≠ liftPole δ →
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f q ∧ ∀ᶠ p in 𝓝 q, p.re ≤ 0 → Z p = f p
  real : ∀ q ∈ leftBand, q.re = 0 → (Z q).im = 0
  zero : Z (liftZero δ) = 0
  pole : ∃ g : ℂ → ℂ, AnalyticAt ℂ g (liftPole δ) ∧ g (liftPole δ) = 0 ∧
    deriv g (liftPole δ) ≠ 0 ∧ ∀ᶠ p in 𝓝 (liftPole δ), p.re ≤ 0 → Z p = (g p)⁻¹
  seam : ∀ x : ℝ, x ≤ 0 →
    Z ((x:ℂ) - Real.pi * I) = exp (Z ((x:ℂ) + Real.pi * I))
  tip : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ q ∈ leftBand, q.re < A → ‖Z q - L‖ < ε

end
end FiniteJulia
