import FiniteJulia.Kneser.UpperMaps

/-! The open upper half disk, its regular upper part, and its closure. -/

open Complex Metric Set

namespace FiniteJulia

def weldInterior : Set ℂ := {w | 0 < w.im ∧ ‖w‖ < 1}

def weldTop (u : ℂ) : Set ℂ := {w | 0 < w.im ∧ ‖w‖ ≤ 1 ∧ w ≠ u}

def weldClosed : Set ℂ := {w | 0 ≤ w.im ∧ ‖w‖ ≤ 1}

theorem weldInterior_open : IsOpen weldInterior :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_norm continuous_const)

theorem weldInterior_preconnected : IsPreconnected weldInterior := by
  have h : weldInterior = upperPlane ∩ ball (0 : ℂ) 1 := by
    ext w
    simp only [weldInterior, upperPlane, mem_setOf_eq, mem_inter_iff, mem_ball_zero_iff]
  rw [h]
  exact (upperPlane_convex.inter (convex_ball _ _)).isPreconnected

theorem weldClosed_compact : IsCompact weldClosed := by
  have h : weldClosed = closedBall (0 : ℂ) 1 ∩ {w : ℂ | 0 ≤ w.im} := by
    ext w
    simp only [weldClosed, mem_setOf_eq, mem_inter_iff, mem_closedBall_zero_iff, and_comm]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)

end FiniteJulia
