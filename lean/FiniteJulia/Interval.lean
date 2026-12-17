import FiniteJulia.Selection.WeldSelection
import FiniteJulia.Selection.WeldingBranchProof
import FiniteJulia.Divergence

/-! Unconditional convergence of the finite Julia polynomials to the
normalized Kneser field near the closed real unit interval. The final two
statements take only the original order condition and finite normalization.
They make no assumption on the sequence at the critical radius. -/

namespace FiniteJulia
open Asymptotics Filter Metric Set Topology

/-- The original family, including every positive degree in order. -/
theorem julia_kneser_limits :
    (∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ U) ∧ U ⊆ ball (0 : ℂ) R ∧
      TendstoLocallyUniformlyOn juliaEval P atTop U) ∧
    TendstoUniformlyOn (fun n (x : ℝ) => juliaEval n (x : ℂ)) (fun x => P (x : ℂ))
      atTop (Icc (0 : ℝ) 1) ∧
    (∀ j : ℕ, Tendsto (fun n => (juliaPoly n).coeff j) atTop
      (𝓝 (iteratedDeriv j P 0 / (j.factorial : ℂ)))) := by
  obtain ⟨F,h⟩ := upperFixedPoint_spec.exists_stripMap
  obtain ⟨X,Y,hc⟩ := (h.welding_lift upperFixedPoint_spec).charts
  obtain ⟨r,hr⟩ := WeldingBranch.exists h hc
  exact convergence_of_welding_branch h hc hr

/-- Uniform convergence on the closed interval, with neither an input
chart nor any growth or subsequence hypothesis. -/
theorem julia_interval_convergence :
    TendstoUniformlyOn (fun n (x : ℝ) => (juliaPoly n).eval (x : ℂ))
      (fun x => deriv kneser 1 / deriv kneser (x : ℂ)) atTop (Icc (0 : ℝ) 1) :=
  julia_kneser_limits.2.1

/-- Every fixed Taylor coefficient converges, in spite of exponential
growth attained by coefficients whose index varies with the degree. -/
theorem julia_coefficient_convergence (j : ℕ) :
    Tendsto (fun n => (juliaPoly n).coeff j) atTop
      (𝓝 (iteratedDeriv j P 0 / (j.factorial : ℂ))) :=
  julia_kneser_limits.2.2 j

/-- Uniform convergence for any realization of the finite systems specified
by the original big-O condition. No conditions on degree zero are needed. -/
theorem finite_julia_interval_convergence (p : ℕ → Polynomial ℂ)
    (hp : ∀ n : ℕ, 0 < n → (p n).natDegree ≤ n ∧ (p n).eval 0 = 1 ∧
      (fun z : ℂ => Complex.exp (-z) * (p n).eval (Complex.exp z) - (p n).eval z)
        =O[𝓝[≠] (0 : ℂ)] (fun z => z^n)) :
    TendstoUniformlyOn (fun n (x : ℝ) => (p n).eval (x : ℂ))
      (fun x => deriv kneser 1 / deriv kneser (x : ℂ)) atTop (Icc (0 : ℝ) 1) := by
  apply julia_interval_convergence.congr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [juliaPoly_unique (juliaSystem_iff_bigO.mpr (hp n hn))]
  exact fun _ _ => rfl

/-- A connected open complex neighborhood works for the full sequence.
The neighborhood can be chosen independently of the solver and degree. -/
theorem finite_julia_neighborhood_convergence :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ U) ∧ U ⊆ ball (0 : ℂ) R ∧
      ∀ p : ℕ → Polynomial ℂ,
        (∀ n : ℕ, 0 < n → (p n).natDegree ≤ n ∧ (p n).eval 0 = 1 ∧
          (fun z : ℂ => Complex.exp (-z) * (p n).eval (Complex.exp z) - (p n).eval z)
            =O[𝓝[≠] (0 : ℂ)] (fun z => z^n)) →
        TendstoLocallyUniformlyOn (fun n => (p n).eval) P atTop U ∧
        ∀ j : ℕ, Tendsto (fun n => (p n).coeff j) atTop
          (𝓝 (iteratedDeriv j P 0 / (j.factorial : ℂ))) := by
  obtain ⟨U,ho,hc,hI,hR,hU⟩ := julia_kneser_limits.1
  refine ⟨U,ho,hc,hI,hR,fun p hp => ?_⟩
  have he : ∀ᶠ n in atTop, p n = juliaPoly n :=
    (eventually_gt_atTop 0).mono fun n hn => juliaPoly_unique (juliaSystem_iff_bigO.mpr (hp n hn))
  constructor
  · apply (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr
    intro K hs hk
    apply ((tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hU K hs hk).congr
    filter_upwards [he] with n hn
    rw [hn]
    exact fun _ _ => rfl
  · intro j
    apply (julia_coefficient_convergence j).congr'
    filter_upwards [he] with n hn
    rw [hn]

end FiniteJulia
