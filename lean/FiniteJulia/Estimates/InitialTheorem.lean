import FiniteJulia.Estimates.Conditional
import FiniteJulia.Estimates.CapExtension

/-! The estimate using only initial data on the cap. The analytic
continuation and both end estimates are part of the conclusion or proof. -/
open Filter Metric Set Topology
namespace FiniteJulia
noncomputable section

theorem InitialAbel.conditional_theorem {L : ℂ} {A : ℂ → ℂ} (h : InitialAbel L A) :
    ∃ B : ℂ → ℂ, RealAbelChart L B ∧
      EqOn B A {z | ‖z‖ < ‖L‖ ∧ L.re ≤ z.re} ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 ‖L‖ →
        ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ z ∈ K,
          ‖juliaEval n z - target B z‖ ≤ C * (n : ℝ) ^ (-rate L) * boundaryMax L n) ∧
      (Growth L → JuliaLimit L B) := by
  obtain ⟨B,hb,hs,heq⟩ := h.extend
  have hB : RealAbelChart L B := ⟨hb,hs⟩
  exact ⟨B,hB,heq,fun _ => hB.disk_estimate, hB.julia_limit⟩

end
end FiniteJulia
