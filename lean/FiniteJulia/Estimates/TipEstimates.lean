import FiniteJulia.Estimates.Reality
import FiniteJulia.Estimates.Descent
import Mathlib.Analysis.Calculus.LogDeriv

/-! Passing from removal in the strip coordinate to growth in the physical plane.
The descended analytic germ need not be assumed to have a simple zero. A zero
of any finite order has bounded logarithmic derivative after multiplying by t. -/
open Complex Filter Set Topology
open scoped Real ComplexConjugate
namespace FiniteJulia
noncomputable section

variable {L : ℂ} {A χ G : ℂ → ℂ}

private theorem logDeriv_bound (hg : AnalyticAt ℂ G 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0 : ℂ), ‖t * logDeriv G t‖ ≤ C := by
  by_cases hz : ∀ᶠ t in 𝓝 (0 : ℂ), G t = 0
  · refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [hz] with t ht
    simp [logDeriv_apply, ht]
  obtain ⟨m,g,hg',hg₀,hfactor⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
  have hlog : ContinuousAt (fun t : ℂ => (m : ℂ) + t * logDeriv g t) 0 :=
    continuousAt_const.add (continuousAt_id.mul
      (hg'.deriv.continuousAt.div hg'.continuousAt hg₀))
  refine ⟨‖(m : ℂ) + 0 * logDeriv g 0‖ + 1,by positivity,?_⟩
  filter_upwards [hlog.norm.eventually (gt_mem_nhds (lt_add_one _)),
    eventually_eventually_nhds.mpr hfactor, hg'.eventually_analyticAt,
    hg'.continuousAt.eventually_ne hg₀] with t hu ht ha hn
  by_cases ht₀ : t = 0
  · rw [ht₀, zero_mul, norm_zero]
    positivity
  have hEq : G =ᶠ[𝓝 t] fun z => z ^ m * g z := by
    simpa only [EventuallyEq, sub_zero, smul_eq_mul] using ht
  have hderiv : logDeriv G t = (m : ℂ) / t + logDeriv g t := by
    rw [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds, ← logDeriv_apply,
      logDeriv_mul (f := fun u => u ^ m) (g := g) t (pow_ne_zero _ ht₀)
        hn (by fun_prop) ha.differentiableAt, logDeriv_pow]
  rw [hderiv, mul_add, mul_div_cancel₀ _ ht₀]
  exact hu.le

private theorem germ_linear_bound (hg : AnalyticAt ℂ G 0) (h0 : G 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0 : ℂ), ‖G t‖ ≤ C * ‖t‖ := by
  refine ⟨‖dslope G 0 0‖ + 1,by positivity,?_⟩
  filter_upwards [(analyticAt_dslope hg 0).continuousAt.norm.eventually
    (gt_mem_nhds (lt_add_one _))] with t ht
  have h := sub_smul_dslope G 0 t
  rw [h0,sub_zero,sub_zero,smul_eq_mul] at h
  rw [← h,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)

private theorem tip_deriv_eq (h : AbelChart L A)
    {z : ℂ} (hz : z ∈ disk L) (ht : AnalyticAt ℂ (tipLog L χ) z)
    (hg : AnalyticAt ℂ G (stripExp L (tipLog L χ z)))
    (heq : cylinder A =ᶠ[𝓝 z] G ∘ (fun w => stripExp L (tipLog L χ w))) :
    let t := stripExp L (tipLog L χ z)
    deriv A z = t * logDeriv G t / L * deriv (tipLog L χ) z := by
  let T := fun w => stripExp L (tipLog L χ w)
  have hd : HasDerivAt T (T z * (stripFrequency L * deriv (tipLog L χ) z)) z :=
    (ht.differentiableAt.hasDerivAt.const_mul (stripFrequency L)).cexp
  have eq : logDeriv (cylinder A) z = logDeriv (G ∘ T) z := by
    rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
  rw [logDeriv_comp (g := T) hg.differentiableAt hd.differentiableAt, hd.deriv,
    logDeriv_apply, h.cylinder_deriv hz, mul_div_cancel_left₀ _ (cylinder_ne_zero A z)] at eq
  apply mul_left_cancel₀
    (show (2 * (π : ℂ) * I) ≠ 0 from mul_ne_zero
      (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  rw [eq]
  dsimp only [T, stripFrequency]
  ring

theorem AbelChart.smallEnd_of_descent (h : AbelChart L A)
    (hχ : AnalyticAt ℂ χ L) (hd : deriv χ L = 1)
    (hg : AnalyticAt ℂ G 0) (hg₀ : G 0 = 0)
    (hrep : ∀ᶠ z in 𝓝[disk L] L, cylinder A z = G (stripExp L (tipLog L χ z))) :
    SmallEnd L A (cylinder A) L := by
  have hL := h.toUpperFixed
  have ht := tipLog_stripExp_tendsto hL hχ hd
  obtain ⟨B,hB,hb⟩ := tipLog_stripExp_bound hL hχ hd
  obtain ⟨D,hD,hd'⟩ := tipLog_deriv_bound hL hχ hd
  obtain ⟨E,hE,he⟩ := logDeriv_bound hg
  obtain ⟨F,hF,hf⟩ := germ_linear_bound hg hg₀
  have ho : IsOpen (disk L) := isOpen_lt continuous_norm continuous_const
  have hlocal : ∀ᶠ z in 𝓝[disk L] L,
      cylinder A =ᶠ[𝓝 z] G ∘ (fun w => stripExp L (tipLog L χ w)) := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hrep)).filter_mono
        nhdsWithin_le_nhds] with z hz hu
    filter_upwards [hu, ho.eventually_mem hz] with w hw hw' using hw hw'
  refine ⟨max (E / ‖L‖ * D) (F * B), lt_max_of_lt_right (mul_pos hF hB), ?_⟩
  filter_upwards [hlocal,tipLog_analytic hL hχ hd, ht.eventually hg.eventually_analyticAt,
    hb, hd',ht.eventually he,ht.eventually hf,eventually_mem_nhdsWithin]
      with z hloc han hg' hb' hd'' he' hf' hz
  constructor
  · rw [tip_deriv_eq h hz han hg' hloc, norm_mul, norm_div, mul_assoc]
    exact le_max_of_le_left (mul_le_mul
      (div_le_div_of_nonneg_right he' (norm_nonneg _)) hd''
      (by positivity) (by positivity))
  · rw [hloc.eq_of_nhds, Function.comp_apply]
    apply hf'.trans
    apply (mul_le_mul_of_nonneg_left hb' hF.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

/-- Both tip estimates follow from the real Abel chart. In particular no
asymptotic assumption on the chart or the Julia polynomials is needed. -/
theorem AbelChart.endBounds (h : AbelChart L A)
    (hs : ∀ z ∈ disk L, A (conj z) = conj (A z)) : EndBounds L A := by
  obtain ⟨χ,G,hχ,_,hd,hg,hg₀,hrep⟩ := h.descends_cylinder
    (h.cylinder_bounded_upper_of_conj hs)
  exact h.endBounds_of_conj hs (h.smallEnd_of_descent hχ hd hg hg₀ hrep)

end
end FiniteJulia
