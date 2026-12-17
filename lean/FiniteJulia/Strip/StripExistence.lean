import FiniteJulia.Strip.AngleJump
import FiniteJulia.Strip.AngleIntegration
import FiniteJulia.Strip.StripClosure
import FiniteJulia.Strip.StripSlope

/-! Uniformization of the strip complementary to the Kneser cap,
with the horizontal sides paired by the exponential seam. -/

namespace FiniteJulia
open Complex Filter Set Topology

/-- The bounded angle solves the derivative matching problem. The limiting
coordinate is determined by the local multiplier at the exponential fixed point. -/
theorem UpperFixed.exists_stripMap {L : ℂ} (h : UpperFixed L) :
    ∃ F : ℂ → ℂ, StripMap L F := by
  obtain ⟨σ,C,hol,hb,hedge,hseam⟩ := h.closed_strip_angle
  obtain ⟨rfl,A,hlim⟩ := h.angle_jump_zero hol hb hseam
  apply h.integrate_strip_angle hol hb hedge _ hlim
  intro x hx
  simpa only [ofReal_zero,add_zero] using hseam x hx

/-- The tip corresponds to an infinite end. Both limiting components
are uniform over the whole closed transverse interval. -/
theorem UpperFixed.strip_at_infinity {L : ℂ} (h : UpperFixed L) :
    ∃ F : ℂ → ℂ, StripMap L F ∧
      BijOn (fun z => exp (F z)) {z : ℂ | z.re < 0 ∧ 0 ≤ z.im ∧ z.im < stripWidth L}
        {w | w ≠ 0 ∧ ‖w‖ < 1} ∧
      Tendsto (fun z => (F z).re) (stripEnd L) atBot ∧
      Tendsto (fun z => (F z).im) (stripEnd L) atTop ∧
      Tendsto (deriv F) (stripEnd L) (𝓝 (stripGamma L)) ∧
      1 < (stripGamma L).re ∧ (stripGamma L).im < 0 := by
  obtain ⟨F,hF⟩ := h.exists_stripMap
  exact ⟨F,hF,hF.bijOn h,hF.left h,hF.height_tendsto h,hF.slope h,
    h.stripGamma_re_gt_one,h.stripGamma_im_neg⟩

end FiniteJulia
