import Arithmetic.RankBridge

/-! This module is the trust boundary of the optional arithmetic project.
It assumes the finite-tuple transcendence-degree statement used by
`OAI.NumberTheory.Transcendence.schanuel`. The convergence proof never imports
this file. -/

namespace FiniteJulia.AssumingSchanuel

/-- Schanuel's conjecture, explicitly assumed. -/
axiom schanuel_trdeg (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z) :
    (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem schanuel : FiniteJulia.Schanuel :=
  schanuel_of_trdeg schanuel_trdeg

end FiniteJulia.AssumingSchanuel
