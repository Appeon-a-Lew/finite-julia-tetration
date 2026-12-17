import FiniteJulia.Selection.WeldingBranchBase

/-! Logarithm branches for the displacement in the welded disk. -/

namespace FiniteJulia

open Complex Set

/-- A logarithm of the displacement, normalized on the real diameter and
compatible with moving between the two interior representatives. -/
structure WeldingBranch (u : ℂ) (X r : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ r (weldClosed \ {u})
  lift : ∀ w ∈ weldClosed \ {u}, exp (r w) = X w - upperFixedPoint
  real : ∀ w ∈ weldClosed, w.im = 0 → r w = log (X w - upperFixedPoint)
  contact : ∀ w ∈ weldTop u, ‖w‖ = 1 → ∃ v ∈ weldInterior,
    (X v = exp (X w) ∧ r w = r v + log (dslope log upperFixedPoint (X v))) ∨
      (X w = exp (X v) ∧ r v = r w + log (dslope log upperFixedPoint (X w)))

end FiniteJulia
