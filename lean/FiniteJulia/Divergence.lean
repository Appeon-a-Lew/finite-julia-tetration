import FiniteJulia.Angular.JuliaAngles

/-! The angular divergence theorem in terms of the original finite systems.
The hypotheses are imposed only in positive degrees. They use big-O on a
punctured neighborhood and do not refer to the choice of matrix solver. -/

namespace FiniteJulia
open Asymptotics Filter MeasureTheory Metric Set Topology

/-- For a polynomial the order condition on the holomorphic residual
is equivalent to the analytic factorization used by the finite solver. -/
theorem juliaSystem_iff_bigO {p : Polynomial ℂ} {n : ℕ} :
    JuliaSystem p n ↔ p.natDegree ≤ n ∧ p.eval 0 = 1 ∧
      (fun z : ℂ => Complex.exp (-z) * p.eval (Complex.exp z) - p.eval z)
        =O[𝓝[≠] (0:ℂ)] (fun z => z^n) := by
  let F := residual p.eval
  have hF : Differentiable ℂ F := by unfold F residual; fun_prop
  change JuliaSystem p n ↔ p.natDegree ≤ n ∧ p.eval 0 = 1 ∧
    F =O[𝓝[≠] (0:ℂ)] (fun z => z^n)
  constructor
  · rintro ⟨hd,h0,g,hg,he⟩
    obtain ⟨C,hC⟩ := hg.continuousAt.tendsto.norm.isBoundedUnder_le
    change ∀ᶠ z in 𝓝 (0:ℂ), ‖g z‖ ≤ C at hC
    refine ⟨hd,h0,isBigO_iff.mpr ⟨C,?_⟩⟩
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [he,hC] with z hz hb
    rw [show F z = _ from hz,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · rintro ⟨hd,h0,hO⟩
    let f (z : ℂ) := F z / z^n
    obtain ⟨C,hC⟩ := (isBigO_iff_div_isBoundedUnder
      (show ∀ᶠ z in 𝓝[≠] (0:ℂ), z^n = 0 → F z = 0 from
        (show ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 from self_mem_nhdsWithin).mono fun _ hz he => (pow_ne_zero _ hz he).elim)).mp hO
    change ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖f z‖ ≤ C at hC
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp hC
    have hf : DifferentiableOn ℂ f (ball (0:ℂ) r \ {0}) := fun z hz =>
      ((hF z).div (differentiableAt_id.pow n) (pow_ne_zero n hz.2)).differentiableWithinAt
    let g := Function.update f 0 (limUnder (𝓝[≠] (0:ℂ)) f)
    have hg : DifferentiableOn ℂ g (ball 0 r) := by
      apply Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ hr) hf
      refine ⟨C,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      exact hb hz
    have ha := hg.analyticOnNhd isOpen_ball _ (mem_ball_self hr)
    refine ⟨hd,h0,g,ha,?_⟩
    apply ((hF.analyticAt 0).frequently_eq_iff_eventually_eq
      ((analyticAt_id.pow n).mul ha)).mp
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with z hz
    change F z = z^n * g z
    unfold g
    rw [Function.update_of_ne (show z ≠ 0 from hz)]
    exact (mul_div_cancel₀ (F z) (pow_ne_zero n hz)).symm

/-- The statement uses only the fixed-point equations, the finite Julia
conditions, and standard complex and measure-theoretic operations. -/
theorem finite_julia_angular_divergence
    (L : ℂ) (hfix : Complex.exp L = L) (hi : 0 < L.im) (hi' : L.im < Real.pi/2)
    (p : ℕ → Polynomial ℂ)
    (hp : ∀ n : ℕ, 0 < n → (p n).natDegree ≤ n ∧ (p n).eval 0 = 1 ∧
      (fun z : ℂ => Complex.exp (-z) * (p n).eval (Complex.exp z) - (p n).eval z)
        =O[𝓝[≠] (0:ℂ)] (fun z => z^n)) :
    (∃ s : ℝ, 1 < s ∧
      (∀ᶠ n : ℕ in atTop, ∃ z : ℂ, ‖z‖ = ‖L‖ ∧ s^n < ‖(p n).eval z‖) ∧
      ∀ r : ℝ, ‖L‖/s < r → r ≤ ‖L‖ → ∀ b : ℝ, 1 < b → b < s*r/‖L‖ →
      ∀ v : ℕ → ℕ, StrictMono v →
        let t := Real.sqrt (b / (s*r/‖L‖))
        0 < (1-t)/(2*(1+t)) ∧
        (1-t)/(2*(1+t)) ≤ volume.real {θ : ℝ | θ ∈ Ioc 0 (2 * Real.pi) ∧
          ∃ᶠ k in atTop, b^(v k) ≤
            ‖(p (v k)).eval ((r:ℂ) * Complex.exp ((θ:ℂ) * Complex.I))‖} / (2 * Real.pi)) ∧
    (∀ v : ℕ → ℕ, StrictMono v → ∀ F : ℂ → ℂ,
      ¬ ∀ z : ℂ, ‖z‖ < ‖L‖ → Tendsto (fun k => (p (v k)).eval z) atTop (𝓝 (F z))) := by
  have hL : UpperFixed L := ⟨hfix,hi,hi'⟩
  rw [hL.eq_upperFixedPoint]
  have he (n : ℕ) (hn : 0 < n) : p n = juliaPoly n :=
    juliaPoly_unique (juliaSystem_iff_bigO.mpr (hp n hn))
  obtain ⟨s,hs,hM,ha⟩ := julia_angular_obstruction
  refine ⟨⟨s,hs,?_,?_⟩,?_⟩
  · filter_upwards [hM,eventually_gt_atTop (0:ℕ)] with n hmax hn
    obtain ⟨z,hz,hg⟩ := exists_peak_of_lt_circleMax (pow_nonneg (zero_le_one.trans hs.le) _) hmax
    rw [he _ hn]
    exact ⟨z,mem_sphere_zero_iff_norm.mp hz,hg⟩
  · intro r hr hr' b hb hb' v hv
    have h := (ha r hr hr' b hb hb').1
    refine ⟨h.1,?_⟩
    apply (h.2.2 v hv).trans
    change _ ≤ angularMeasure {θ : ℝ | ∃ᶠ k in atTop, b^(v k) ≤
      ‖(p (v k)).eval ((r:ℂ) * Complex.exp ((θ:ℂ) * Complex.I))‖}
    apply angularMeasure_mono
    intro θ hθ
    change ∃ᶠ k in atTop, b^(v k) ≤ ‖juliaEval (v k) (circleMap 0 r θ)‖ at hθ
    apply (hθ.and_eventually (hv.tendsto_atTop.eventually_gt_atTop 0)).mono
    rintro k ⟨hk,hk'⟩
    rw [he _ hk',← circleMap_zero]
    exact hk
  · intro v hv F h
    apply julia_no_pointwise_subsequence hv F
    intro z hz
    apply (h _ (mem_ball_zero_iff.mp hz)).congr'
    filter_upwards [hv.tendsto_atTop.eventually_gt_atTop 0] with k hk
    rw [he _ hk]
    rfl

end FiniteJulia
