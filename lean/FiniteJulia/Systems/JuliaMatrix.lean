import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! Rational data of the truncated Julia equation, with column j corresponding
to the coefficient of degree j + 1. -/
namespace FiniteJulia

def linearSystem (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (j.val : ℚ) ^ i.val / (i.val.factorial : ℚ) -
    if i.val = j.val + 1 then 1 else 0

def forcing (n : ℕ) (i : Fin n) : ℚ :=
  (if i.val = 0 then 1 else 0) - (-1 : ℚ) ^ i.val / (i.val.factorial : ℚ)

end FiniteJulia
