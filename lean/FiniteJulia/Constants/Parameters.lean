import FiniteJulia.Constants.FixedPoint

/-! The parameters shared by the analytic and arithmetic proofs. -/
open Complex
open scoped Real
namespace FiniteJulia
noncomputable section

/-- The power sending the sector at the tips to a half-plane. -/
def sectorExponent (L : ℂ) : ℝ := Real.pi / (Real.pi - L.im)

def beta (L : ℂ) : ℝ := 2 * π * L.im / ‖L‖ ^ 2

def rate (L : ℂ) : ℝ := rho (beta L) (sectorExponent L)

structure UpperFixed (L : ℂ) : Prop where
  fixed : exp L = L
  pos : 0 < L.im
  lt : L.im < π / 2

variable {L : ℂ}

theorem exists_unique_upper : ∃! L : ℂ, UpperFixed L := by
  obtain ⟨L,h,h₁,h₂⟩ := exists_fixedPoint
  exact ⟨L, ⟨h,h₁,h₂⟩, fun M hM =>
    fixedPoint_unique hM.fixed h hM.pos hM.lt h₁ h₂⟩

theorem UpperFixed.re_pos (h : UpperFixed L) : 0 < L.re :=
  (fixedPoint_bounds h.fixed h.pos h.lt).1

theorem UpperFixed.one_lt (h : UpperFixed L) : 1 < ‖L‖ := by
  have hn := Complex.norm_exp L
  rw [h.fixed] at hn
  rw [hn]
  exact Real.one_lt_exp_iff.mpr h.re_pos

theorem UpperFixed.rate_gt_one (h : UpperFixed L) : 1 < rate L :=
  fixedPoint_rho_gt_one h.fixed h.pos h.lt

/-- The unique fixed point with imaginary part strictly between 0 and π/2. -/
def upperFixedPoint : ℂ := exists_unique_upper.exists.choose

theorem upperFixedPoint_spec : UpperFixed upperFixedPoint :=
  exists_unique_upper.exists.choose_spec

theorem UpperFixed.eq_upperFixedPoint (h : UpperFixed L) : L = upperFixedPoint :=
  exists_unique_upper.unique h upperFixedPoint_spec

abbrev R : ℝ := ‖upperFixedPoint‖
abbrev ρ : ℝ := rate upperFixedPoint
end
end FiniteJulia
