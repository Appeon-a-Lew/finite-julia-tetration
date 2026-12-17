import FiniteJulia.Growth.ExteriorChart

open Filter Metric Set Topology

namespace FiniteJulia

/-- Boundary points with an exterior limit have a convergent subsequence
of representatives on the chart's unit circle. -/
theorem chart_peak {Y : ℂ → ℂ} (hY : ExteriorChart Y) {U : Set ℂ} {R : ℝ}
    (hc : ∀ z ∈ frontier U, R < ‖z‖ → ∃ b ∈ sphere (0 : ℂ) 1, Y b = z)
    {z : ℕ → ℂ} {a : ℂ} (hz : Tendsto z atTop (𝓝 a))
    (hf : ∀ k, z k ∈ frontier U) (ha : R < ‖a‖) :
    ∃ (v : ℕ → ℕ) (b : ℕ → ℂ) (p : ℂ), StrictMono v ∧
      (∀ k, ‖b k‖ = 1) ∧ (∀ k, Y (b k) = z (v k)) ∧ Tendsto b atTop (𝓝 p) ∧
      ‖p‖ = 1 ∧ Y p = a := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hz.norm.eventually (lt_mem_nhds ha))
  have hrep (k : ℕ) : ∃ w ∈ sphere (0 : ℂ) 1, Y w = z (k + N) :=
    hc _ (hf _) (hN _ (Nat.le_add_left _ _))
  choose c hc₀ hc₁ using hrep
  obtain ⟨p, hp, u, hu, hup⟩ := (isCompact_sphere (0 : ℂ) 1).isSeqCompact hc₀
  let v (k : ℕ) := u k + N
  have hv : StrictMono v := fun _ _ hkl => Nat.add_lt_add_right (hu hkl) N
  have hp₁ := mem_sphere_zero_iff_norm.mp hp
  have hnorm (k : ℕ) : ‖(c ∘ u) k‖ = 1 := mem_sphere_zero_iff_norm.mp (hc₀ (u k))
  refine ⟨v, c ∘ u, p, hv, hnorm, fun k => hc₁ (u k), hup, hp₁, ?_⟩
  have huw : Tendsto (c ∘ u) atTop (𝓝[{w : ℂ | 1 ≤ ‖w‖}] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hup, Eventually.of_forall fun k => (hnorm k).ge⟩
  have hYlim : Tendsto (fun k => Y ((c ∘ u) k)) atTop (𝓝 (Y p)) :=
    (hY.continuousOn p hp₁.ge).tendsto.comp huw
  have hzlim : Tendsto (fun k => Y ((c ∘ u) k)) atTop (𝓝 a) := by
    apply (hz.comp hv.tendsto_atTop).congr'
    exact Eventually.of_forall fun k => (hc₁ (u k)).symm
  exact tendsto_nhds_unique hYlim hzlim

end FiniteJulia
