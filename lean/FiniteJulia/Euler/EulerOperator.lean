import Mathlib.Analysis.Complex.CauchyIntegral

/-! A differential operator annihilating a prescribed list of positive monomials. -/

namespace FiniteJulia
noncomputable section

def eulerStep (e : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - (x / (e : ℝ)) * deriv f x

def eulerApply : List ℕ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | e :: es, f => eulerApply es (eulerStep e f)

end
end FiniteJulia
