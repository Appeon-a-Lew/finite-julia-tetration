import FiniteJulia.Strip.SeamNeighborhood
import FiniteJulia.Kneser.AnalyticLog
import FiniteJulia.Strip.PerronComparison

open Complex Filter Metric Set Topology
open scoped Interval

namespace FiniteJulia

/-- The ordinary strip used for the strip-angle function. -/
def angleStrip (L : ℂ) : Set ℂ := {z | z.re < 0 ∧ 0 < z.im ∧ z.im < stripWidth L}

theorem angleStrip_open (L : ℂ) : IsOpen (angleStrip L) :=
  (isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))

theorem angleStrip_convex (L : ℂ) : Convex ℝ (angleStrip L) :=
  (convex_halfSpace_lt ⟨Complex.add_re, Complex.smul_re⟩ 0).inter
    ((convex_halfSpace_gt ⟨Complex.add_im, Complex.smul_im⟩ 0).inter
      (convex_halfSpace_lt ⟨Complex.add_im, Complex.smul_im⟩ (stripWidth L)))

/-- Holomorphic functions on the ordinary strip admit a holomorphic primitive. -/
theorem UpperFixed.strip_primitive {L : ℂ} (h : UpperFixed L) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (angleStrip L)) :
    ∃ F : ℂ → ℂ, ∀ z ∈ angleStrip L, HasDerivAt F (f z) z := by
  let b := stripWidth L / 2
  have hb : 0 < b := half_pos h.stripWidth_pos
  have hb' : b < stripWidth L := half_lt_self h.stripWidth_pos
  apply isExactOn_of_horizontal_paths hf (-1) b
  · intro z hz y hy
    simp only [angleStrip, mem_setOf_eq, add_re, add_im, mul_I_re, mul_I_im, ofReal_re,
      ofReal_im, neg_zero, add_zero, zero_add]
    refine ⟨by norm_num, ?_⟩
    rcases mem_uIcc.mp hy with hy | hy
    · exact ⟨hb.trans_le hy.1, hy.2.trans_lt hz.2.2⟩
    · exact ⟨hz.2.1.trans_le hy.1, hy.2.trans_lt hb'⟩
  · intro z hz x hx
    simp only [angleStrip, mem_setOf_eq, add_re, add_im, mul_I_re, mul_I_im, ofReal_re,
      ofReal_im, neg_zero, add_zero, zero_add]
    refine ⟨?_, hz.2⟩
    rcases mem_uIcc.mp hx with hx | hx
    · exact hx.2.trans_lt hz.1
    · exact hx.2.trans_lt (by norm_num)

private theorem fderiv_re_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (v : ℂ) :
    fderiv ℝ (fun w => (f w).re) z v = (deriv f z * v).re := by
  have hh := reCLM.hasFDerivAt.comp z hf.hasDerivAt.complexToReal_fderiv
  change HasFDerivAt (fun w => (f w).re) _ z at hh
  rw [hh.fderiv]
  simp [smul_eq_mul]

private noncomputable def complexPartial (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ u z 1 : ℂ) - I * (fderiv ℝ u z I : ℂ)

private theorem complexPartial_eq_deriv {f : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (he : (fun w => (f w).re) =ᶠ[𝓝 z] u) :
    complexPartial u z = deriv f z := by
  have hd : fderiv ℝ u z = fderiv ℝ (fun w => (f w).re) z := he.symm.fderiv_eq
  rw [complexPartial, hd, fderiv_re_apply hf, fderiv_re_apply hf]
  apply Complex.ext <;> simp [mul_re, mul_im]

/-- A locally representable real part on the ordinary strip is the imaginary
part of one holomorphic function on the entire strip. -/
theorem UpperFixed.angle_primitive {L : ℂ} (h : UpperFixed L) {u : ℂ → ℝ}
    (hu : ∀ z ∈ angleStrip L, RealPartAt u z) :
    ∃ σ : ℂ → ℂ, AnalyticOnNhd ℂ σ (angleStrip L) ∧ ∀ z ∈ angleStrip L, (σ z).im = u z := by
  let V := angleStrip L
  have ho : IsOpen V := angleStrip_open L
  have hc : IsPreconnected V := (angleStrip_convex L).isPreconnected
  have hg : AnalyticOnNhd ℂ (complexPartial u) V := by
    intro z hz
    obtain ⟨G, hG, he⟩ := hu z hz
    change (fun w => (G w).re) =ᶠ[𝓝 z] u at he
    apply hG.deriv.congr
    filter_upwards [hG.eventually_analyticAt, he.eventuallyEq_nhds] with w hw hw'
    exact (complexPartial_eq_deriv hw.differentiableAt hw').symm
  obtain ⟨F, hF⟩ := h.strip_primitive hg
  have hFd : DifferentiableOn ℂ F V := fun z hz => (hF z hz).differentiableAt.differentiableWithinAt
  have hFa := hFd.analyticOnNhd ho
  have hFre : DifferentiableOn ℝ (fun z => (F z).re) V :=
    reCLM.differentiable.comp_differentiableOn (hFd.restrictScalars (𝕜 := ℝ))
  have hud : DifferentiableOn ℝ u V := by
    intro z hz
    obtain ⟨G, hG, he⟩ := hu z hz
    change (fun w => (G w).re) =ᶠ[𝓝 z] u at he
    have hGd : DifferentiableAt ℝ (fun w => (G w).re) z :=
      reCLM.differentiableAt.comp z (hG.differentiableAt.restrictScalars (𝕜 := ℝ))
    exact (hGd.congr_of_eventuallyEq he.symm).differentiableWithinAt
  have hd : EqOn (fderiv ℝ (fun w => (F w).re)) (fderiv ℝ u) V := by
    intro z hz
    obtain ⟨G, hG, he⟩ := hu z hz
    change (fun w => (G w).re) =ᶠ[𝓝 z] u at he
    have heq := (hF z hz).deriv.trans (complexPartial_eq_deriv hG.differentiableAt he)
    rw [← he.fderiv_eq (𝕜 := ℝ)]
    ext v
    rw [fderiv_re_apply (hF z hz).differentiableAt, fderiv_re_apply hG.differentiableAt, heq]
  obtain ⟨c, he⟩ := ho.exists_eq_add_of_fderiv_eq hc hFre hud hd
  refine ⟨fun z => (F z - (c : ℂ)) * I, fun z hz =>
    ((hFa z hz).sub analyticAt_const).fun_mul analyticAt_const, ?_⟩
  intro z hz
  have hh : (F z).re = u z + c := he hz
  rw [mul_I_im, sub_re, ofReal_re, hh, add_sub_cancel_right]

/-- Holomorphic functions with the same real part differ by a constant on an
open preconnected domain. -/
theorem exists_eq_add_of_re_eq {D : Set ℂ} (ho : IsOpen D) (hc : IsPreconnected D)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D)
    (he : ∀ z ∈ D, (f z).re = (g z).re) : ∃ c : ℂ, EqOn f (fun z => g z + c) D := by
  apply ho.exists_eq_add_of_deriv_eq hc hf.differentiableOn hg.differentiableOn
  intro z hz
  have heq : (fun w => (f w).re) =ᶠ[𝓝 z] fun w => (g w).re :=
    (ho.eventually_mem hz).mono fun w hw => he w hw
  exact (complexPartial_eq_deriv (hf z hz).differentiableAt heq).symm.trans
    (complexPartial_eq_deriv (hg z hz).differentiableAt EventuallyEq.rfl)

/-- Holomorphic functions with the same imaginary part differ by a constant
on an open preconnected domain. -/
theorem exists_eq_add_of_im_eq {D : Set ℂ} (ho : IsOpen D) (hc : IsPreconnected D)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D)
    (he : ∀ z ∈ D, (f z).im = (g z).im) : ∃ c : ℂ, EqOn f (fun z => g z + c) D := by
  have hfI : AnalyticOnNhd ℂ (fun z => f z * I) D :=
    fun z hz => (hf z hz).fun_mul analyticAt_const
  have hgI : AnalyticOnNhd ℂ (fun z => g z * I) D :=
    fun z hz => (hg z hz).fun_mul analyticAt_const
  obtain ⟨c, hI⟩ := exists_eq_add_of_re_eq ho hc hfI hgI (by
    intro z hz
    simp only [mul_I_re, he z hz])
  refine ⟨c / I, fun z hz => ?_⟩
  apply mul_right_cancel₀ I_ne_zero
  change f z * I = (g z + c / I) * I
  simpa only [add_mul, div_mul_cancel₀ _ I_ne_zero] using hI hz

end FiniteJulia
