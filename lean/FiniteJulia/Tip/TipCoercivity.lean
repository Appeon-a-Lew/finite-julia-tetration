import FiniteJulia.Tip.TipLines

/-! The two boundary pairings of a possible tip profile have positive
combined real part at each nonzero Fourier coefficient. -/

open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform ComplexConjugate Real
namespace FiniteJulia
noncomputable section

private theorem pairing_real (D θ t : ℝ) (u : ℂ) :
    ((u - exp (↑D + ↑θ * I) * u) * conj ((Real.exp t : ℂ) * u)).re =
      Real.exp t * (1 - Real.exp D * Real.cos θ) * ‖u‖^2 := by
  have he (v : ℂ) : (u-v*u) * conj ((Real.exp t : ℂ)*u) =
      (Real.exp t : ℂ) * (1-v) * (‖u‖^2 : ℝ) := by
    rw [map_mul,conj_ofReal,ofReal_pow,← mul_conj']
    ring
  rw [he, mul_re,ofReal_re, ofReal_im,mul_zero,sub_zero,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    sub_re,one_re,exp_re]
  simp

private theorem paired_symbol (D θ k σ τ ε : ℝ)
    (U V : ℂ) (hV : V = exp (↑(-(σ + k*(τ-π))) - ↑θ * I) * U) :
    (((U-exp (↑(-D)-↑θ*I)*U) * conj ((Real.exp (-k*ε) : ℂ)*U) +
      (V-exp ((D:ℂ)+↑θ*I)*V) * conj ((Real.exp (k*ε) : ℂ)*V))).re =
    Real.exp (-k*ε) * ‖U‖^2 * ((1-Real.exp (-D)*Real.cos θ) +
      Real.exp (-2*(σ+k*(τ-π-ε))) * (1-Real.exp D*Real.cos θ)) := by
  have hnorm : ‖V‖^2 = Real.exp (-2*(σ+k*(τ-π))) * ‖U‖^2 := by
    rw [hV,norm_mul,mul_pow,norm_exp,sub_re,mul_I_re,ofReal_im,ofReal_re,neg_zero,
      sub_zero,sq,← Real.exp_add]
    ring_nf
  have he : Real.exp (k*ε) * Real.exp (-2*(σ+k*(τ-π))) =
      Real.exp (-k*ε) * Real.exp (-2*(σ+k*(τ-π-ε))) := by
    rw [← Real.exp_add,← Real.exp_add]
    ring_nf
  have hj : (↑(-D):ℂ) - ↑θ * I = (↑(-D):ℂ) + ↑(-θ) * I := by rw [ofReal_neg θ, neg_mul, sub_eq_add_neg]
  rw [add_re, hj, pairing_real, pairing_real, Real.cos_neg, hnorm]
  linear_combination ‖U‖^2 * (1-Real.exp D*Real.cos θ) * he

private theorem transform_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  rw [Real.fourierIntegral_eq,Real.fourierIntegral_eq,Real.fourierIntegral_eq]
  simp_rw [smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hf)
    ((Real.fourierIntegral_convergent_iff ξ).mpr hg)

namespace TipProfile

def density (F : ℂ → ℂ) (ε ξ : ℝ) :=
  (stripSpectrum (fun x => lineAt F 0 x - lineAt F (-2*π) x)
    (fun x => lineAt F (-π) x - lineAt F π x) (lineAt F 0) (lineAt F (-π)) ε ξ).re

variable {K : ℂ} {F : ℂ → ℂ} (h : TipProfile K F)
include h

theorem density_eq (hτ : 7.94 ≤ K.im ∧ K.im ≤ 7.96) (ε ξ : ℝ) :
    let k := 2*π*ξ
    let D := K.re + k*(K.im-2*π)
    let θ := K.im-k*K.re
    density F ε ξ = Real.exp (-k*ε) * ‖𝓕 (lineAt F 0) ξ‖^2 *
      ((1-Real.exp (-D)*Real.cos θ) +
      Real.exp (-2*(K.re+k*(K.im-π-ε))) * (1-Real.exp D*Real.cos θ)) := by
  intro k D θ
  have hle : -2*π ≤ -π := by linarith [Real.pi_pos]
  have hi₁ := h.pos.integrable h.hol.continuous (left_mem_Icc.mpr Real.pi_pos.le)
  have hi₂ := h.pos.integrable h.hol.continuous (right_mem_Icc.mpr Real.pi_pos.le)
  have hi₃ := h.neg.integrable h.hol.continuous (left_mem_Icc.mpr hle)
  have hi₄ := h.neg.integrable h.hol.continuous (right_mem_Icc.mpr hle)
  have hplus := h.frequency_shift hτ (left_mem_Icc.mpr hle) ξ
  have hminus := h.frequency_shift hτ (right_mem_Icc.mpr hle) ξ
  dsimp only at hplus hminus
  rw [neg_mul, ← sub_eq_add_neg] at hplus
  rw [← sub_eq_add_neg] at hminus
  have hπ : 𝓕 (lineAt F π) ξ = exp ((D:ℂ)+↑θ*I) * 𝓕 (lineAt F (-π)) ξ := by
    rw [hminus,line_fourier_shift h.hol Real.pi_pos.le h.pos ξ,sub_zero,
      ofReal_exp,← mul_assoc,← exp_add]
    congr 2
    unfold D θ k
    push_cast
    ring
  rw [density,stripSpectrum,transform_sub hi₁ hi₃,transform_sub hi₄ hi₂,neg_mul (2:ℝ) π,hplus,hπ]
  exact paired_symbol D θ k K.re K.im ε _ _ hminus


theorem spectrum_zero (hσ : 0.51 ≤ K.re ∧ K.re ≤ 0.513)
    (hτ : 7.94 ≤ K.im ∧ K.im ≤ 7.96) (ξ : ℝ) : 𝓕 (lineAt F 0) ξ = 0 := by
  have hle : -2*π ≤ -π := by linarith [Real.pi_pos]
  have hi₁ := h.pos.integrable h.hol.continuous (left_mem_Icc.mpr Real.pi_pos.le)
  have hi₂ := h.pos.integrable h.hol.continuous (right_mem_Icc.mpr Real.pi_pos.le)
  have hi₃ := h.neg.integrable h.hol.continuous (left_mem_Icc.mpr hle)
  have hi₄ := h.neg.integrable h.hol.continuous (right_mem_Icc.mpr hle)
  have hp : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ ξ, 0 ≤ density F ε ξ := by
    intro ε hε ξ
    rw [h.density_eq hτ]
    exact mul_nonneg (by positivity)
      (tip_symbol_positive hσ hτ ⟨hε.1.le,hε.2⟩ _).le
  have hnp : density F 0 ξ ≤ 0 := band_pairing_nonpos h.hol (hi₁.sub hi₃) (hi₄.sub hi₂)
    (h.pos.mono le_rfl (by linarith [Real.pi_gt_three]))
    (h.neg.mono (by linarith [Real.pi_gt_three]) le_rfl) h.orthogonal hp ξ
  rw [h.density_eq hτ] at hnp
  by_contra hn
  have hpos := norm_pos_iff.mpr hn
  exact (mul_pos (by positivity : (0:ℝ) < Real.exp (-(2*π*ξ)*0) * ‖𝓕 (lineAt F 0) ξ‖^2)
    (tip_symbol_positive hσ hτ (ε := 0) ⟨le_rfl,zero_le_one⟩ _)).not_ge hnp

/-- Rigidity of a tip profile. This includes the boundary layer where
degree and inverse distance to the tip have comparable sizes. -/
theorem zero (hσ : 0.51 ≤ K.re ∧ K.re ≤ 0.513)
    (hτ : 7.94 ≤ K.im ∧ K.im ≤ 7.96) (z : ℂ) : F z = 0 := by
  have hi := h.pos.integrable h.hol.continuous (left_mem_Icc.mpr Real.pi_pos.le)
  have he : 𝓕 (lineAt F 0) = (fun _ => 0) := funext (h.spectrum_zero hσ hτ)
  have hf : Integrable (𝓕 (lineAt F 0)) := by rw [he]; exact integrable_zero _ _ _
  have hreal (x : ℝ) : F (x:ℂ) = 0 := by
    have hx := hi.fourier_inversion hf ((lineAt_continuous h.hol.continuous 0).continuousAt (x := x))
    rw [he,Real.fourierIntegralInv_eq] at hx
    simpa only [smul_zero,integral_zero,lineAt,ofReal_zero,zero_mul,add_zero] using hx.symm
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ofReal_ne_zero.mpr hx
  have ha : AnalyticOnNhd ℂ F univ := fun x _ => h.hol.analyticAt x
  exact ha.eqOn_of_preconnected_of_frequently_eq (g := fun _ => 0) analyticOnNhd_const
    isPreconnected_univ (mem_univ 0) (ht.frequently (Frequently.of_forall hreal)) (mem_univ z)

end TipProfile
end
end FiniteJulia
