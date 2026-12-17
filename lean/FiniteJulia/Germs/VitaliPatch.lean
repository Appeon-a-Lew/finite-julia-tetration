import FiniteJulia.Kneser.Montel
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Vitali convergence on a connected open set from pointwise limits at an accumulation point. -/

open Filter Set Topology

namespace FiniteJulia

/-- A locally bounded holomorphic sequence converges locally uniformly to a
holomorphic candidate when it converges to that candidate at points accumulating
inside the domain. -/
theorem vitali_patch {D : Set ℂ} (ho : IsOpen D) (hc : IsPreconnected D)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) D)
    (hb : ∀ x ∈ D, ∃ S ∈ 𝓝 x, ∃ M : ℝ, ∀ n, ∀ z ∈ S, ‖f n z‖ ≤ M)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F D) {z₀ : ℂ} (hz : z₀ ∈ D)
    (hconv : ∃ᶠ z in 𝓝[≠] z₀, Tendsto (fun n => f n z) atTop (𝓝 (F z))) :
    TendstoLocallyUniformlyOn f F atTop D := by
  have hD : ∀ᶠ z in 𝓝[≠] z₀, z ∈ D := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr
  intro K hKD hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hn
  have hbad : ∃ᶠ n : ℕ in atTop, ¬ ∀ z ∈ K, dist (F z) (f n z) < ε := by
    simpa only [Filter.Frequently, not_not] using hn
  obtain ⟨v, hv, hvbad⟩ := extraction_of_frequently_atTop hbad
  have hvdiff (n : ℕ) : DifferentiableOn ℂ ((f ∘ v) n) D := hf (v n)
  obtain ⟨u, G, hu, hG, hGdiff⟩ := montel_subsequence_of_locally_bounded ho hvdiff (by
    intro x hx
    obtain ⟨S, hS, M, hM⟩ := hb x hx
    exact ⟨S, hS, M, fun n z hzS => hM (v n) z hzS⟩)
  have hEqFreq : ∃ᶠ z in 𝓝[≠] z₀, G z = F z :=
    (hconv.and_eventually hD).mono fun z ⟨hFz, hzD⟩ =>
      tendsto_nhds_unique (hG.tendsto_at hzD) (hFz.comp (hv.comp hu).tendsto_atTop)
  have hEq : EqOn G F D :=
    (hGdiff.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
      (hF.analyticOnNhd ho) hc hz hEqFreq
  have hgood := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp
    (hG.congr_right hEq) K hKD hK
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hgood ε hε).exists
  exact hvbad (u n) hn

/-- Pointwise convergence at points accumulating inside the domain suffices to
produce a locally uniform holomorphic limit. -/
theorem vitali_patch_exists {D : Set ℂ} (ho : IsOpen D) (hc : IsPreconnected D)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) D)
    (hb : ∀ x ∈ D, ∃ S ∈ 𝓝 x, ∃ M : ℝ, ∀ n, ∀ z ∈ S, ‖f n z‖ ≤ M)
    {z₀ : ℂ} (hz : z₀ ∈ D)
    (hconv : ∃ᶠ z in 𝓝[≠] z₀, ∃ w : ℂ, Tendsto (fun n => f n z) atTop (𝓝 w)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F D ∧ TendstoLocallyUniformlyOn f F atTop D := by
  obtain ⟨u, F, hu, hFu, hF⟩ := montel_subsequence_of_locally_bounded ho hf hb
  refine ⟨F, hF, vitali_patch ho hc hf hb hF hz ?_⟩
  have hD : ∀ᶠ z in 𝓝[≠] z₀, z ∈ D := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)
  apply (hconv.and_eventually hD).mono
  rintro z ⟨⟨w, hw⟩, hzD⟩
  have heq : F z = w := tendsto_nhds_unique (hFu.tendsto_at hzD) (hw.comp hu.tendsto_atTop)
  simpa only [heq] using hw

end FiniteJulia
