import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Horizontal contour shifts for the logarithmic coordinates near a tip.
We use real Fourier frequencies ξ, with angular frequency 2πξ. -/

open Filter Set MeasureTheory Complex
open scoped FourierTransform Topology ComplexConjugate
namespace FiniteJulia
noncomputable section

def lineAt (F : ℂ → ℂ) (y x : ℝ) := F (x + (y:ℂ) * I)

def bandDecay (F : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ y ∈ Icc a b, ∀ x : ℝ,
    ‖lineAt F y x‖ ≤ C * Real.exp (-d * |x|)

theorem integrable_exp_tail {d : ℝ} (hd : 0 < d) :
    Integrable (fun x : ℝ => Real.exp (-d * |x|)) := by
  rw [← integrableOn_univ, ← (show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
  exact ((integrableOn_exp_mul_Iic hd 0).congr_fun (fun _ hx => by
    rw [abs_of_nonpos (mem_Iic.mp hx),neg_mul_neg]) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0).congr_fun
      (fun _ hx => by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi)

theorem lineAt_continuous {F : ℂ → ℂ} (hF : Continuous F) (y : ℝ) :
    Continuous (lineAt F y) :=
  hF.comp (continuous_ofReal.add continuous_const)

theorem bandDecay.integrable {F : ℂ → ℂ} {a b y : ℝ} (h : bandDecay F a b)
    (hF : Continuous F) (hy : y ∈ Icc a b) : Integrable (lineAt F y) := by
  obtain ⟨C,d,_,hd,hb⟩ := h
  exact ((integrable_exp_tail hd).const_mul C).mono'
    (lineAt_continuous hF y).aestronglyMeasurable (Eventually.of_forall (hb y hy))

theorem bandDecay.mono {F : ℂ → ℂ} {a b a' b' : ℝ} (h : bandDecay F a b)
    (ha : a ≤ a') (hb : b' ≤ b) : bandDecay F a' b' := by
  obtain ⟨C,d,hC,hd,hbound⟩ := h
  exact ⟨C,d,hC,hd,fun y hy => hbound y (Icc_subset_Icc ha hb hy)⟩

/-- The vertical sides in the rectangular contour tend to zero,
uniformly under one exponential bound on the band. -/
theorem line_integrals_equal {F : ℂ → ℂ} {a b : ℝ} (hF : Differentiable ℂ F)
    (hab : a ≤ b) (h : bandDecay F a b) :
    (∫ x, lineAt F a x) = ∫ x, lineAt F b x := by
  have h₁ := h.integrable hF.continuous (left_mem_Icc.mpr hab)
  have h₂ := h.integrable hF.continuous (right_mem_Icc.mpr hab)
  obtain ⟨C,d,hC,hd,hbd⟩ := h
  let V (t : ℝ) := ∫ y in a..b, F ((t:ℂ) + y * I)
  have hv (t : ℝ) : ‖V t‖ ≤ C * Real.exp (-d * |t|) * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    exact hbd _ (uIcc_of_le hab ▸ uIoc_subset_uIcc hy) _
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-d * |t|) * |b - a|) atTop (𝓝 0) := by
    have he : Tendsto (fun t : ℝ => -d * |t|) atTop atBot := by
      simp_rw [neg_mul]
      exact (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hd
        (tendsto_atTop_mono (fun x : ℝ => le_abs_self x) tendsto_id)))
    simpa using ((Real.tendsto_exp_atBot.comp he).const_mul C).mul_const |b-a|
  have hR := squeeze_zero_norm hv hlim
  have hL : Tendsto (fun t : ℝ => V (-t)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by simpa only [abs_neg] using hv (-t)) hlim
  have hdiff := (((intervalIntegral_tendsto_integral h₁ tendsto_neg_atTop_atBot tendsto_id).sub
     (intervalIntegral_tendsto_integral h₂ tendsto_neg_atTop_atBot tendsto_id)).add
     (hR.const_smul I)).sub (hL.const_smul I)
  rw [smul_zero,add_zero,sub_zero] at hdiff
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique hdiff
  apply tendsto_const_nhds.congr'
  filter_upwards with t
  exact (Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨-t,a⟩ ⟨t,b⟩
    hF.differentiableOn).symm

private def modulation (F : ℂ → ℂ) (k : ℝ) (z : ℂ) :=
  exp (-I * k * z) * F z

private theorem modulation_line (F : ℂ → ℂ) (k x y : ℝ) :
    lineAt (modulation F k) y x =
      (Real.exp (k*y) : ℂ) * (exp (↑(-k*x) * I) * lineAt F y x) := by
  simp only [lineAt, modulation, ofReal_exp,ofReal_mul,ofReal_neg,← mul_assoc,← exp_add]
  congr 2
  linear_combination (-(k:ℂ) * y) * I_mul_I

theorem line_fourier_shift {F : ℂ → ℂ} {a b : ℝ} (hF : Differentiable ℂ F)
    (hab : a ≤ b) (h : bandDecay F a b) (ξ : ℝ) :
    𝓕 (lineAt F b) ξ = (Real.exp (-(2*Real.pi*ξ)*(b-a)) : ℂ) * 𝓕 (lineAt F a) ξ := by
  let k := 2*Real.pi*ξ
  have hd : Differentiable ℂ (modulation F k) := by unfold modulation; fun_prop
  have hdec : bandDecay (modulation F k) a b := by
    obtain ⟨C,d,hC,hd',hb⟩ := h
    refine ⟨Real.exp (max (k*a) (k*b)) * C,d,by positivity,hd',fun y hy x => ?_⟩
    have hky : k * y ≤ max (k*a) (k*b) := by
      rcases le_total 0 k with hk|hk
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 hk)
      · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 hk)
    rw [modulation_line, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
      norm_exp_ofReal_mul_I, one_mul,mul_assoc _ C]
    exact mul_le_mul (Real.exp_le_exp.mpr hky) (hb y hy x) (norm_nonneg _) (Real.exp_pos _).le
  have hh (y : ℝ) : (∫ x, lineAt (modulation F k) y x) =
      (Real.exp (k*y) : ℂ) * 𝓕 (lineAt F y) ξ := by
    simp_rw [modulation_line, integral_const_mul, Real.fourierIntegral_real_eq_integral_exp_smul,
      smul_eq_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [show -k*x = -2 * Real.pi * x * ξ by unfold k; ring]
  have he := line_integrals_equal hd hab hdec
  rw [hh,hh] at he
  change _ = (Real.exp (-k*(b-a)) : ℂ) * _
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos (k*b)).ne')
  rw [← he,← mul_assoc, ← ofReal_mul,← Real.exp_add, show k*b + -k*(b-a) = k*a by ring]


theorem line_fourier_continuous {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf

theorem line_fourier_bound (f : ℝ → ℂ) (ξ : ℝ) :
    ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- Inside the band the Fourier transform has integrable tails on both sides.
At positive frequencies use the lower edge, and at negative ones the upper edge. -/
theorem line_fourier_integrable {F : ℂ → ℂ} {a b y : ℝ} (hF : Differentiable ℂ F)
    (hy : y ∈ Ioo a b) (h : bandDecay F a b) : Integrable (𝓕 (lineAt F y)) := by
  let d := 2 * Real.pi * min (y-a) (b-y)
  have hd : 0 < d := mul_pos Real.two_pi_pos (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
  let C (t : ℝ) := ∫ x, ‖lineAt F t x‖
  have hc := line_fourier_continuous (h.integrable hF.continuous (Ioo_subset_Icc_self hy))
  apply ((integrable_exp_tail hd).const_mul (max (C a) (C b))).mono' hc.aestronglyMeasurable
  filter_upwards with ξ
  rw [mul_comm (max _ _)]
  rcases le_total 0 ξ with hξ | hξ
  · rw [line_fourier_shift hF hy.1.le (h.mono le_rfl hy.2.le),norm_mul,
      Complex.norm_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hξ]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_)
      ((line_fourier_bound _ _).trans (le_max_left _ _)) (norm_nonneg _) (Real.exp_nonneg _)
    dsimp [d]
    rw [neg_mul,neg_mul,neg_le_neg_iff,mul_right_comm]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg Real.two_pi_pos.le hξ)
  · have hh := line_fourier_shift hF hy.2.le (h.mono hy.1.le le_rfl) ξ
    have he : 𝓕 (lineAt F y) ξ =
        (Real.exp (2*Real.pi*ξ*(b-y)) : ℂ) * 𝓕 (lineAt F b) ξ := by
      rw [hh, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_mul,add_neg_cancel,
        Real.exp_zero, ofReal_one, one_mul]
    rw [he, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _), abs_of_nonpos hξ]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_)
      ((line_fourier_bound _ _).trans (le_max_right _ _)) (norm_nonneg _) (Real.exp_nonneg _)
    dsimp [d]
    rw [neg_mul_neg,mul_right_comm]
    exact mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_left (min_le_right _ _) Real.two_pi_pos.le) hξ


/-- Exchange the Fourier transform between the two sides of a pairing.
Only the second transform needs to be integrable. -/
theorem line_fourier_pair {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hgc : Continuous g) (hG : Integrable (𝓕 g)) :
    (∫ x, f x * conj (g x)) = ∫ ξ, 𝓕 f ξ * conj (𝓕 g ξ) := by
  let G (ξ : ℝ) := conj (𝓕 g ξ)
  have hGi : Integrable G := hG.norm.mono'
    (continuous_conj.comp (line_fourier_continuous hg)).aestronglyMeasurable
    (Eventually.of_forall fun _ => (norm_conj _).le)
  have he (x : ℝ) : 𝓕 G x = conj (g x) := by
    have ha := hg.fourier_inversion hG (hgc.continuousAt (x := x))
    rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,Real.fourierIntegral_real_eq_integral_exp_smul] at ha
    rw [Real.fourierIntegral_real_eq_integral_exp_smul,← ha, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [smul_eq_mul,G,map_mul,←exp_conj, map_mul,conj_I,conj_ofReal,mul_neg,ofReal_neg,
      neg_mul,neg_neg]
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hGi
  have hsymm : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  rw [hsymm] at hflip
  change (∫ ξ, 𝓕 f ξ * G ξ) = (∫ x, f x * 𝓕 G x) at hflip
  simp_rw [he] at hflip
  exact hflip.symm


theorem integrable_fourier_pair {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) (hG : Integrable (𝓕 g)) :
    Integrable (fun ξ => 𝓕 f ξ * conj (𝓕 g ξ)) := by
  have hGi : Integrable (fun ξ => conj (𝓕 g ξ)) := hG.norm.mono'
    (continuous_conj.comp (line_fourier_continuous hg)).aestronglyMeasurable
    (Eventually.of_forall fun _ => (norm_conj _).le)
  exact hGi.bdd_mul (line_fourier_continuous hf).aestronglyMeasurable
    ⟨_,line_fourier_bound f⟩

theorem fourier_translate (f : ℝ → ℂ) (s ξ : ℝ) :
    𝓕 (fun x => f (x+s)) ξ = exp (↑(2 * Real.pi * ξ * s) * I) * 𝓕 f ξ := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,
    Real.fourierIntegral_real_eq_integral_exp_smul, ← integral_const_mul]
  conv_rhs => rw [← integral_add_right_eq_self _ s]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,← mul_assoc,← exp_add,← add_mul,← ofReal_add]
  ring_nf

end
end FiniteJulia
