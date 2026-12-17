import FiniteJulia.Constants.Parameters
import FiniteJulia.Constants.Transcendence

/-! The arithmetic result at precisely the fixed point and exponents used in
the error estimates. Schanuel is an explicit hypothesis here. The optional
arithmetic library instantiates it in `lean/Arithmetic/SchanuelInput.lean`. -/

open scoped Real
namespace FiniteJulia
noncomputable section

theorem alpha_eq_half_sub_rate (L : ℂ) :
    alpha L.re L.im = 1 / 2 - rate L := by
  unfold alpha rate sectorExponent beta
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

theorem exponent_sine_formula :
    1 / 2 - ρ = 1 / 2 - (1 - upperFixedPoint.im / π) *
      (2 * π * Real.sin upperFixedPoint.im ^ 2 / upperFixedPoint.im - 1) := by
  rw [show (1 / 2 - ρ) = alpha upperFixedPoint.re upperFixedPoint.im from
    (alpha_eq_half_sub_rate upperFixedPoint).symm]
  exact alpha_sin upperFixedPoint_spec.fixed upperFixedPoint_spec.pos

private theorem angle_lt_pi : upperFixedPoint.im < π :=
  upperFixedPoint_spec.lt.trans (half_lt_self Real.pi_pos)

theorem Schanuel.independent_constants (sc : Schanuel) :
    AlgebraicIndependent ℚ ![upperFixedPoint.re, upperFixedPoint.im, π, Real.exp 1] :=
  constants_independent sc upperFixedPoint_spec.fixed upperFixedPoint_spec.re_pos
    upperFixedPoint_spec.pos

theorem Schanuel.independent_angle_rate (sc : Schanuel) :
    AlgebraicIndependent ℚ ![upperFixedPoint.im, ρ, π, Real.exp 1] :=
  angle_rho_independent sc upperFixedPoint_spec.fixed upperFixedPoint_spec.pos angle_lt_pi

theorem Schanuel.independent_angle_exponent (sc : Schanuel) :
    AlgebraicIndependent ℚ ![upperFixedPoint.im, 1 / 2 - ρ, π, Real.exp 1] := by
  simpa only [alpha_eq_half_sub_rate] using
    angle_alpha_independent sc upperFixedPoint_spec.fixed upperFixedPoint_spec.pos angle_lt_pi

theorem Schanuel.independent_exponent (sc : Schanuel) :
    AlgebraicIndependent ℚ ![1 / 2 - ρ, π, Real.exp 1] := by
  simpa only [alpha_eq_half_sub_rate] using
    alpha_independent sc upperFixedPoint_spec.fixed upperFixedPoint_spec.pos angle_lt_pi

end
end FiniteJulia
