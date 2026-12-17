import FiniteJulia.Kneser.Kneser
import FiniteJulia.Kneser.RadialEstimate

/-! The conditional convergence theorem for finite Julia polynomials. The compact estimate has no
growth or chart hypotheses. The normalized real Abel coordinate is constructed
inside Lean. Only the convergence corollaries require control of the sequence. -/
open Filter Set Metric Topology
namespace FiniteJulia
noncomputable section

abbrev P := target kneser
abbrev M := boundaryMax upperFixedPoint

theorem rate_lower : 1.97 < ρ := upperFixedPoint_spec.rate_gt_197

/-- Estimate (1), for the unique rational family defined by the finite Julia systems. -/
theorem compact_estimate {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ ball 0 R) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ z ∈ K, ‖(juliaPoly n).eval z - P z‖ ≤
      C * (n : ℝ) ^ (-ρ) * M n :=
  kneser_chart.disk_estimate hk hs

/-- The only hypothesis is Mₙ = o(n^ρ). -/
theorem conditional_convergence
    (hg : Tendsto (fun n : ℕ => M n / (n : ℝ) ^ ρ) atTop (𝓝 0)) :
    (∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 R →
      TendstoUniformlyOn juliaEval P atTop K) ∧
    (∀ j : ℕ, Tendsto (fun n => (juliaPoly n).coeff j) atTop
      (𝓝 (iteratedDeriv j P 0 / (j.factorial : ℂ)))) :=
  ⟨(kneser_chart.julia_limit hg).compact,(kneser_chart.julia_limit hg).coeff⟩

theorem convergence_of_linear {C : ℝ} (hg : ∀ᶠ n : ℕ in atTop, M n ≤ C * n) :
    JuliaLimit upperFixedPoint kneser :=
  kneser_chart.julia_limit (Growth.of_linear upperFixedPoint_spec hg)

theorem convergence_of_quadratic {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ n j : ℕ, ‖(juliaPoly n).coeff j‖ * R ^ j ≤ D * ((j : ℝ) + 1) ^ 2) :
    JuliaLimit upperFixedPoint kneser ∧ ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 R →
      ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ z ∈ K, ‖juliaEval n z - P z‖ ≤
        C * (n : ℝ) ^ (-((beta upperFixedPoint - 4) / sectorExponent upperFixedPoint)) :=
  kneser_chart.quadratic_limit hD hw

end
end FiniteJulia
