import FiniteJulia.Kneser.GlobalKoenigs

open Filter Set Topology

namespace FiniteJulia

/-- The normalized Koenigs field on the upper half-plane has a unique zero
and transforms by the derivative of the exponential. -/
theorem UpperFixed.exists_koenigs_field {L : ℂ} (h : UpperFixed L) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G upperPlane ∧ G L = 0 ∧ deriv G L = 1 ∧
      (∀ z ∈ upperPlane, G z = 0 → z = L) ∧
      (∀ z ∈ upperPlane, G z = z * G (Complex.log z)) := by
  obtain ⟨χ, hχ, hreg, hinj, hzero, hderiv, hlog⟩ := h.exists_global_koenigs
  have hL : L ∈ upperPlane := h.pos
  let G : ℂ → ℂ := χ / deriv χ
  have hGa : AnalyticOnNhd ℂ G upperPlane :=
    fun z hz => (hχ z hz).div (hχ z hz).deriv (hreg z hz)
  refine ⟨G, hGa, ?_, ?_, ?_, ?_⟩
  · change χ L / deriv χ L = 0
    rw [hzero, zero_div]
  · change deriv (χ / deriv χ) L = 1
    rw [deriv_div (hχ _ hL).differentiableAt (hχ _ hL).deriv.differentiableAt
      (hreg _ hL), hderiv, hzero]
    simp
  · intro z hz he
    change χ z / deriv χ z = 0 at he
    exact hinj hz hL (((div_eq_zero_iff.mp he).resolve_right (hreg z hz)).trans hzero.symm)
  · intro z hz
    have hlogz := log_mapsTo_upperPlane hz
    have hslit : z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hz))
    have hz₀ := Complex.slitPlane_ne_zero hslit
    have hL₀ : L ≠ 0 := by
      exact Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt h.pos)))
    have hEq : χ =ᶠ[𝓝 z] fun w => L * χ (Complex.log w) :=
      (isOpen_upperPlane.eventually_mem hz).mono fun _ hw => hlog _ hw
    have hder : deriv χ z = L * (deriv χ (Complex.log z) * z⁻¹) :=
      ((((hχ _ hlogz).differentiableAt.hasDerivAt.comp z
        (Complex.hasDerivAt_log hslit)).const_mul L).congr_of_eventuallyEq hEq).deriv
    change χ z / deriv χ z = z * (χ (Complex.log z) / deriv χ (Complex.log z))
    rw [hlog z hz, hder]
    field_simp [hL₀, hz₀, hreg _ hlogz]

end FiniteJulia
