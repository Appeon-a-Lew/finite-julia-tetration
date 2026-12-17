import FiniteJulia.Strip.StripSlope
import FiniteJulia.Estimates.StripDescent

/-! The quotient of two exponents. No asymptotic statement about
the Julia polynomials is used in, or follows just from, this identity. -/

open Complex

namespace FiniteJulia
noncomputable section

def rotationFrequency (L : ℂ) : ℝ := 4 * Real.pi * L.re / ‖L‖ ^ 2

/-- Dividing the cap frequency by the derivative at the complementary
strip end subtracts one. This algebraic identity only needs a nonzero L. -/
theorem stripFrequency_div_gamma {L : ℂ} (hne : L ≠ 0) :
    stripFrequency L / stripGamma L = stripFrequency L - 1 := by
  have hp : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [stripFrequency, stripGamma, stripPeriod_eq, div_div_eq_mul_div]
  field_simp

/-- Real and imaginary coordinates of the geometric exponent
before conjugation. -/
theorem stripFrequency_components {L : ℂ} (hne : L ≠ 0) :
    stripFrequency L / stripGamma L =
      ((beta L - 1 : ℝ) : ℂ) + (↑(rotationFrequency L / 2) : ℂ) * I := by
  rw [stripFrequency_div_gamma hne]
  have hn : 0 < normSq L := normSq_pos.mpr hne
  apply Complex.ext <;>
    simp [stripFrequency, beta, rotationFrequency, Complex.div_re, Complex.div_im,
      Complex.mul_re, Complex.mul_im, Complex.sq_norm] <;> field_simp
  ring

end
end FiniteJulia
