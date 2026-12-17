import FiniteJulia.Tip.StripFourier

/-! Passing an integral pairing to the edge without assuming integrability
of the boundary Fourier transforms. -/

open Filter Set MeasureTheory Complex
open scoped FourierTransform Topology ComplexConjugate
namespace FiniteJulia
noncomputable section

theorem vanishing_spectral_integral {G : ℝ → ℝ → ℂ}
    (hc : Continuous (fun p : ℝ × ℝ => (G p.1 p.2).re))
    (hi : ∀ᶠ ε in 𝓝[>] (0:ℝ), Integrable (G ε))
    (hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ξ, 0 ≤ (G ε ξ).re)
    (ht : Tendsto (fun ε => ∫ ξ, G ε ξ) (𝓝[>] (0:ℝ)) (𝓝 0)) (ξ : ℝ) :
    (G 0 ξ).re ≤ 0 := by
  by_contra! h
  let c := (G 0 ξ).re / 2
  have hc₀ : 0 < c := half_pos h
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp
    (hc.continuousAt (x := ((0:ℝ),ξ)) (lt_mem_nhds (half_lt_self h)))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hV
  let K := Icc (ξ - r/2) (ξ + r/2)
  have hk : K ⊆ V := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change ξ - r/2 ≤ x ∧ x ≤ ξ + r/2 at hx
    constructor <;> linarith
  have hk₀ : 0 < volume.real K := by
    rw [show K = _ from rfl,Real.volume_real_Icc]
    exact lt_max_of_lt_left (by linarith)
  apply (mul_pos hk₀ hc₀).not_ge
  have ht' : Tendsto (fun ε => (∫ ξ, G ε ξ).re) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    (continuous_re.tendsto 0).comp ht
  refine ge_of_tendsto ht' ?_
  filter_upwards [hi,hp,mem_nhdsWithin_of_mem_nhds hU] with ε hi' hp' hε
  have hreal : Integrable (fun x => (G ε x).re) := hi'.re
  have hrw : (∫ ξ, G ε ξ).re = ∫ ξ, (G ε ξ).re := (integral_re hi').symm
  rw [hrw]
  apply le_trans _ (setIntegral_le_integral hreal (s := K) (Eventually.of_forall hp'))
  rw [← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const (by exact measure_Icc_lt_top.ne))
    hreal.integrableOn measurableSet_Icc (fun x hx => (show c < (G ε x).re from
      hsub (show (ε,x) ∈ U ×ˢ V from ⟨hε,hk hx⟩)).le)

theorem bandDecay.pair_limit {F : ℂ → ℂ} {a b y : ℝ} (h : bandDecay F a b)
    (hF : Continuous F) {f : ℝ → ℂ} (hi : Integrable f)
    {r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 y))
    (hr' : ∀ᶠ ε in 𝓝[>] (0:ℝ), r ε ∈ Icc a b) :
    Tendsto (fun ε => ∫ x, f x * conj (lineAt F (r ε) x)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, f x * conj (lineAt F y x))) := by
  obtain ⟨C,d,hC,hd,hb⟩ := h
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ * C)
    (Eventually.of_forall (fun ε => hi.aestronglyMeasurable.mul
      (continuous_conj.comp (lineAt_continuous hF _)).aestronglyMeasurable)) ?_
    (hi.norm.mul_const C) ?_
  · filter_upwards [hr'] with ε hε
    filter_upwards with x
    rw [norm_mul, norm_conj]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (hb _ hε _).trans (mul_le_of_le_one_right hC.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))))
  · filter_upwards with x
    exact (continuous_conj.continuousAt.tendsto.comp
      (hF.continuousAt.tendsto.comp ((hr.ofReal.mul_const I).const_add (x:ℂ)))).const_mul (f x)

def stripSpectrum (f g u v : ℝ → ℂ) (ε ξ : ℝ) : ℂ :=
  𝓕 f ξ * conj ((Real.exp (-(2*Real.pi*ξ)*ε) : ℂ) * 𝓕 u ξ) +
  𝓕 g ξ * conj ((Real.exp ((2*Real.pi*ξ)*ε) : ℂ) * 𝓕 v ξ)

theorem stripSpectrum_continuous {f g u v : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hu : Integrable u) (hv : Integrable v) :
    Continuous (fun p : ℝ × ℝ => (stripSpectrum f g u v p.1 p.2).re) := by
  have cf := line_fourier_continuous hf
  have cg := line_fourier_continuous hg
  have cu := line_fourier_continuous hu
  have cv := line_fourier_continuous hv
  unfold stripSpectrum
  fun_prop


private theorem spectrum_step {F fG : ℂ → ℂ} {f g : ℝ → ℂ} {a b ε : ℝ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ fG)
    (hf : Integrable f) (hg : Integrable g)
    (hA : bandDecay F a (a+2)) (hB : bandDecay fG (b-2) b)
    (hε : ε ∈ Ioc (0 : ℝ) 1) :
    Integrable (stripSpectrum f g (lineAt F a) (lineAt fG b) ε) ∧
    (∫ ξ, stripSpectrum f g (lineAt F a) (lineAt fG b) ε ξ) =
       (∫ x, f x * conj (lineAt F (a+ε) x)) +
       (∫ x, g x * conj (lineAt fG (b-ε) x)) := by
  have ha : a + ε ∈ Ioo a (a+2) := by constructor <;> linarith [hε.1,hε.2]
  have hb : b - ε ∈ Ioo (b-2) b := by constructor <;> linarith [hε.1,hε.2]
  have haF := hA.integrable hF.continuous (Ioo_subset_Icc_self ha)
  have hbG := hB.integrable hG.continuous (Ioo_subset_Icc_self hb)
  have ha' := line_fourier_integrable hF ha hA
  have hb' := line_fourier_integrable hG hb hB
  have hs : stripSpectrum f g (lineAt F a) (lineAt fG b) ε = fun ξ =>
      𝓕 f ξ * conj (𝓕 (lineAt F (a+ε)) ξ) +
      𝓕 g ξ * conj (𝓕 (lineAt fG (b-ε)) ξ) := by
    funext ξ
    have h₁ := line_fourier_shift hF ha.1.le (hA.mono le_rfl ha.2.le) ξ
    have h₂ := line_fourier_shift hG hb.2.le (hB.mono hb.1.le le_rfl) ξ
    rw [add_sub_cancel_left] at h₁
    rw [sub_sub_cancel,neg_mul] at h₂
    rw [stripSpectrum,h₁,h₂,← mul_assoc (Real.exp _ : ℂ),← ofReal_mul,← Real.exp_add,
      add_neg_cancel,Real.exp_zero,ofReal_one,one_mul]
  have hu := integrable_fourier_pair hf haF ha'
  have hv := integrable_fourier_pair hg hbG hb'
  rw [hs]
  refine ⟨hu.add hv,?_⟩
  rw [integral_add hu hv,line_fourier_pair hf haF (lineAt_continuous hF.continuous _) ha',
    line_fourier_pair hg hbG (lineAt_continuous hG.continuous _) hb']

/-- If the frequency pairings are nonnegative at the regularized lines
and the original pairing is zero, the limiting density cannot be positive
at any frequency. -/
theorem band_pairing_nonpos {F : ℂ → ℂ} {f g : ℝ → ℂ} {a b : ℝ}
    (hF : Differentiable ℂ F) (hf : Integrable f) (hg : Integrable g)
    (hA : bandDecay F a (a+2)) (hB : bandDecay F (b-2) b)
    (he : (∫ x, f x * conj (lineAt F a x)) + (∫ x, g x * conj (lineAt F b x)) = 0)
    (hp : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ ξ, 0 ≤ (stripSpectrum f g (lineAt F a) (lineAt F b) ε ξ).re)
    (ξ : ℝ) : (stripSpectrum f g (lineAt F a) (lineAt F b) 0 ξ).re ≤ 0 := by
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0:ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  have h₁ : Tendsto (fun ε => a+ε) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) _).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).const_add a
  have h₂ : Tendsto (fun ε => b-ε) (𝓝[>] (0:ℝ)) (𝓝 b) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) _).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).const_sub b
  have ha := hA.pair_limit hF.continuous hf h₁
    (hε.mono (fun ε ht => by constructor <;> linarith [ht.1,ht.2]))
  have hb := hB.pair_limit hF.continuous hg h₂
    (hε.mono (fun ε ht => by constructor <;> linarith [ht.1,ht.2]))
  have hlim := ha.add hb
  rw [he] at hlim
  have hu := hA.integrable hF.continuous (left_mem_Icc.mpr (by linarith))
  have hv := hB.integrable hF.continuous (right_mem_Icc.mpr (by linarith))
  exact vanishing_spectral_integral (stripSpectrum_continuous hf hg hu hv)
    (hε.mono fun _ hh => (spectrum_step hF hF hf hg hA hB hh).1)
    (hε.mono hp)
    (hlim.congr' (hε.mono fun _ hh => (spectrum_step hF hF hf hg hA hB hh).2.symm)) ξ

end
end FiniteJulia
