import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Local uniqueness of analytic continuations from either semicircle. -/

namespace FiniteJulia

open Complex Filter Set Topology

/-- Two analytic germs agreeing on the upper unit arc at a point
of that arc agree in a neighborhood of the point. -/
theorem upper_arc_identity {b : ℂ} {f g : ℂ → ℂ} (hb : ‖b‖ = 1) (hi : 0 ≤ b.im)
    (hf : AnalyticAt ℂ f b) (hg : AnalyticAt ℂ g b)
    (he : ∀ᶠ w in 𝓝 b, 0 ≤ w.im → ‖w‖ = 1 → f w = g w) : f =ᶠ[𝓝 b] g := by
  let d : ℝ := if 0 ≤ b.re then 1 else -1
  let arc (t : ℝ) : ℂ := b * exp (((d * t : ℝ) : ℂ) * I)
  have harc : Tendsto arc (𝓝[>] (0 : ℝ)) (𝓝 b) := by
    have hc : Continuous arc :=
      continuous_const.mul (continuous_exp.comp
        ((continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
    have h0 : arc 0 = b := by simp [arc]
    rw [← h0]
    exact hc.continuousWithinAt
  have hts : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t < Real.pi := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with t ht hπ
    exact ⟨ht, hπ⟩
  have hsin {t : ℝ} (ht : 0 < t ∧ t < Real.pi) :
      Real.sin (d * t) ≠ 0 ∧ 0 ≤ b.re * Real.sin (d * t) := by
    have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    by_cases hd : 0 ≤ b.re
    · simp only [d, if_pos hd, one_mul]
      exact ⟨hs.ne', mul_nonneg hd hs.le⟩
    · simp only [d, if_neg hd, neg_one_mul, Real.sin_neg]
      exact ⟨neg_ne_zero.mpr hs.ne', mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hd)
        (neg_nonpos.mpr hs.le)⟩
  have hn (t : ℝ) : ‖arc t‖ = 1 := by
    dsimp only [arc]
    rw [norm_mul, hb, norm_exp_ofReal_mul_I, mul_one]
  have hne : ∀ᶠ t in 𝓝[>] (0 : ℝ), arc t ∈ ({b} : Set ℂ)ᶜ := by
    filter_upwards [hts] with t ht
    show arc t ≠ b
    intro heq
    have hb₀ : b ≠ 0 := by
      intro e
      simp [e] at hb
    have hExp : exp (((d * t : ℝ) : ℂ) * I) = 1 :=
      mul_left_cancel₀ hb₀ (heq.trans (mul_one b).symm)
    exact (hsin ht).1 (by simpa [exp_im] using congrArg Complex.im hExp)
  have habove : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (arc t).im := by
    rcases hi.eq_or_lt with hi₀ | hi₀
    · filter_upwards [hts] with t ht
      simpa [arc, mul_im, exp_im, ← hi₀] using (hsin ht).2
    · exact (harc.eventually (continuous_im.continuousAt.eventually
        (Ioi_mem_nhds hi₀))).mono fun _ h => h.le
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  have hpunct : Tendsto arc (𝓝[>] (0 : ℝ)) (𝓝[≠] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨harc, hne⟩
  exact hpunct.frequently <| (show ∀ᶠ t in 𝓝[>] (0 : ℝ), f (arc t) = g (arc t) from by
    filter_upwards [harc.eventually he, habove] with t ht hi'
    exact ht hi' (hn t)).frequently

/-- Two analytic germs agreeing on the lower unit arc at a point
of that arc agree in a neighborhood of the point. -/
theorem lower_arc_identity {b : ℂ} {f g : ℂ → ℂ} (hb : ‖b‖ = 1) (hi : b.im ≤ 0)
    (hf : AnalyticAt ℂ f b) (hg : AnalyticAt ℂ g b)
    (he : ∀ᶠ w in 𝓝 b, w.im ≤ 0 → ‖w‖ = 1 → f w = g w) : f =ᶠ[𝓝 b] g := by
  have hneg : ∀ z : ℂ, Tendsto (fun w : ℂ => -w) (𝓝 z) (𝓝 (-z)) :=
    fun _ => continuous_neg.continuousAt
  have hn : Tendsto (fun w : ℂ => -w) (𝓝 (-b)) (𝓝 b) := by simpa using hneg (-b)
  have ha : AnalyticAt ℂ (fun w : ℂ => -w) (-b) := analyticAt_id.neg
  have hf' : AnalyticAt ℂ f (- -b) := by simpa only [neg_neg] using hf
  have hg' : AnalyticAt ℂ g (- -b) := by simpa only [neg_neg] using hg
  have hfn : AnalyticAt ℂ (fun w => f (-w)) (-b) := hf'.comp ha
  have hgn : AnalyticAt ℂ (fun w => g (-w)) (-b) := hg'.comp ha
  have h := upper_arc_identity (b := -b) (by simpa using hb) (by simpa using hi) hfn hgn (by
    filter_upwards [hn.eventually he] with w hw hi' hb'
    exact hw (by simpa using hi') (by simpa using hb'))
  simpa only [neg_neg] using (hneg b).eventually h

end FiniteJulia
