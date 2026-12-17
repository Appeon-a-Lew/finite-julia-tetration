import FiniteJulia.Estimates.DiskEstimate
import FiniteJulia.Estimates.TipEstimates
import FiniteJulia.Estimates.Increments

/-! The compact estimate and its consequences, with no tip hypotheses. -/

open Set Filter Metric Topology
open scoped Real ComplexConjugate
namespace FiniteJulia
noncomputable section

/-- Normalized real Abel coordinate on the disk, with injectivity modulo
integer translation required only on the original half-open cap. -/
structure RealAbelChart (L : ℂ) (A : ℂ → ℂ) : Prop extends AbelChart L A where
  conj_eq : ∀ z ∈ disk L, A (conj z) = conj (A z)

/-- The circle growth condition in the note, in quotient form. -/
def Growth (L : ℂ) : Prop :=
  Tendsto (fun n : ℕ => boundaryMax L n / (n : ℝ) ^ rate L) atTop (𝓝 0)

/-- Compact-uniform convergence and the convergence of all fixed coefficients. -/
structure JuliaLimit (L : ℂ) (A : ℂ → ℂ) : Prop where
  compact : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 ‖L‖ →
    TendstoUniformlyOn juliaEval (target A) atTop K
  coeff : ∀ j : ℕ, Tendsto (fun n => (juliaPoly n).coeff j) atTop
    (𝓝 (iteratedDeriv j (target A) 0 / (j.factorial : ℂ)))

variable {L : ℂ} {A : ℂ → ℂ} {C : ℝ} {K : Set ℂ}

theorem JuliaLimit.of_compact (hL : UpperFixed L)
    (hc : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 ‖L‖ →
      TendstoUniformlyOn juliaEval (target A) atTop K) : JuliaLimit L A :=
  ⟨hc, coeff_tendsto_of_uniformOn_compacts (q := juliaPoly)
    (lt_trans zero_lt_one hL.one_lt) hc⟩

/-- Estimate (1) holds independently of any growth assumption. -/
theorem RealAbelChart.disk_estimate (h : RealAbelChart L A) (hK : IsCompact K)
    (hsub : K ⊆ ball 0 ‖L‖) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ z ∈ K, ‖juliaEval n z - target A z‖ ≤
      C * (n : ℝ) ^ (-rate L) * boundaryMax L n :=
  h.toAbelChart.estimate (h.toAbelChart.endBounds h.conj_eq) hK hsub

theorem RealAbelChart.julia_limit (h : RealAbelChart L A) (hg : Growth L) :
    JuliaLimit L A :=
  JuliaLimit.of_compact h.toUpperFixed fun _ =>
    h.toAbelChart.convergence (h.toAbelChart.endBounds h.conj_eq) hg

theorem Growth.of_linear (h : UpperFixed L)
    (hm : ∀ᶠ n : ℕ in atTop, boundaryMax L n ≤ C * n) : Growth L :=
  linear_growth h.rate_gt_one (fun _ => circleMax_nonneg _ _) C hm

theorem Growth.of_weights (h : UpperFixed L)
    (hw : ∀ᶠ n in atTop, ∀ j : Fin n, |(weights n j : ℝ)| * ‖L‖ ^ (j.val + 1) ≤ C) :
    Growth L :=
  juliaPoly_circleMax_growth_of_weighted_bound h.rate_gt_one (norm_nonneg _) hw

theorem Growth.of_increments (h : UpperFixed L)
    (hd : ∀ n, incrementBound ‖L‖ n ≤ C) : Growth L :=
  juliaPoly_circleMax_growth_of_increment_bound h.rate_gt_one (norm_nonneg _) hd

theorem Growth.of_summable (h : UpperFixed L)
    (hd : Summable (incrementBound ‖L‖)) : Growth L :=
  juliaPoly_circleMax_growth_of_summable_increments
    (lt_trans zero_lt_one h.rate_gt_one) (norm_nonneg _) hd

end
end FiniteJulia
