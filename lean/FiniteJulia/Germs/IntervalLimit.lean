import FiniteJulia.Euler.EulerMoments
import FiniteJulia.Germs.JuliaStrip
import FiniteJulia.Germs.ConnectedGerm

/-! The unscaled Julia polynomials are a normal family on a fixed connected
open neighborhood of the real unit interval. -/

open Filter Metric Set Topology
namespace FiniteJulia

theorem julia_bound_strip :
    ∃ B A : ℝ, 0 ≤ B ∧ 1 ≤ A ∧
      ∀ n : ℕ, ∀ x : ℝ, 0 < x → x < 1 →
        ∀ t : ℂ, ‖t‖ ≤ 1 / (2 * A) → ‖juliaEval n ((x : ℂ) * Complex.exp t)‖ ≤ B :=
  julia_strip_of_moments julia_euler_moments

theorem julia_interval_bounded :
    ∃ B : ℝ, ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖juliaEval n x‖ ≤ B := by
  obtain ⟨B,A,_,hA,h⟩ := julia_bound_strip
  refine ⟨max 1 B,fun n x hx hx1 => ?_⟩
  rcases hx.eq_or_lt with rfl|hx
  · rw [Complex.ofReal_zero,juliaEval,(juliaPoly_system n).2.1,norm_one]
    exact le_max_left _ _
  rcases hx1.eq_or_lt with rfl|hx1
  · rw [Complex.ofReal_one,juliaEval,juliaPoly_eval_one,norm_one]
    exact le_max_left _ _
  have hA' := zero_lt_one.trans_le hA
  simpa only [Complex.exp_zero,mul_one] using
    (h n x hx hx1 0 (by rw [norm_zero]; positivity)).trans (le_max_right 1 B)

/-- Every subsequence has a further subsequence giving a single analytic
Julia solution across the entire real unit interval. The theorem does not
claim independence of the extracted subsequence. -/
theorem julia_interval_subsequence :
    ∃ d > (0 : ℝ), ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → (x : ℂ) ∈ U) ∧
      ball (0 : ℂ) d ⊆ U ∧ (∀ z ∈ ball (0 : ℂ) d, Complex.exp z ∈ U) ∧
      ∀ v : ℕ → ℕ, StrictMono v →
        ∃ (u : ℕ → ℕ) (F : ℂ → ℂ), StrictMono u ∧
          TendstoLocallyUniformlyOn (juliaEval ∘ v ∘ u) F atTop U ∧
          DifferentiableOn ℂ F U ∧ F 0 = 1 ∧ F 1 = 1 ∧
          ∀ z ∈ ball (0 : ℂ) d, F (Complex.exp z) = Complex.exp z * F z :=
  connected_germ_of_strip julia_bound_strip

end FiniteJulia
