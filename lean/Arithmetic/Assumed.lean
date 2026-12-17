import FiniteJulia.Constants.Exponents
import Arithmetic.SchanuelInput

/-! Arithmetic consequences of the explicit Schanuel assumption.
The two exponents satisfy α + ρ = 1/2, so each appears in a separate tuple. -/

open scoped Real
namespace FiniteJulia.AssumingSchanuel

theorem independent_constants :
    AlgebraicIndependent ℚ ![upperFixedPoint.re, upperFixedPoint.im, π, Real.exp 1] :=
  schanuel.independent_constants

theorem independent_angle_rate :
    AlgebraicIndependent ℚ ![upperFixedPoint.im, ρ, π, Real.exp 1] :=
  schanuel.independent_angle_rate

theorem independent_angle_exponent :
    AlgebraicIndependent ℚ ![upperFixedPoint.im, 1 / 2 - ρ, π, Real.exp 1] :=
  schanuel.independent_angle_exponent

theorem independent_exponent :
    AlgebraicIndependent ℚ ![1 / 2 - ρ, π, Real.exp 1] :=
  schanuel.independent_exponent

theorem rate_transcendental : Transcendental ℚ ρ :=
  independent_angle_rate.transcendental 1

theorem exponent_transcendental : Transcendental ℚ ((1 / 2 : ℝ) - ρ) :=
  independent_exponent.transcendental 0

theorem rate_irrational : Irrational ρ := rate_transcendental.irrational

theorem exponent_irrational : Irrational ((1 / 2 : ℝ) - ρ) := exponent_transcendental.irrational

end FiniteJulia.AssumingSchanuel
