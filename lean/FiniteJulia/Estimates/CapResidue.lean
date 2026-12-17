import FiniteJulia.Estimates.UniformKernel

/-! Application of the paired two-pole formula to the Abel chart. -/
open Set Filter Topology Complex MeasureTheory
open scoped Real ComplexConjugate
namespace FiniteJulia
noncomputable section

variable {L x z q : ℂ} {A : ℂ → ℂ} {ε t : ℝ}

def transport (A p : ℂ → ℂ) (z : ℂ) := deriv A z * p z

def capRegular (A p : ℂ → ℂ) (x : ℂ) :=
  regularPair (transport A p) (cylinder A) x 1

theorem AbelChart.regular_holo (h : AbelChart L A) (hc : GoodCut L ε)
    (hx : CutPole L ε x) (h1 : CutPole L ε 1) (hz : z ∈ sweptCap L ε)
    {p : ℂ → ℂ} (hp : AnalyticAt ℂ p z) :
    AnalyticAt ℂ (capRegular A p x) z :=
  regularPair_analytic ((h.holo z (hc.norm_lt hz)).deriv.fun_mul hp)
    (h.cylinder_holo (hc.norm_lt hz)) (h.cylinder_regular (hc.norm_lt hx.mem))
    (h.cylinder_regular (hc.norm_lt h1.mem))
    (h.pole_unique hc hx hz) (h.pole_unique hc h1 hz)

theorem AbelChart.regular_eq (h : AbelChart L A) (hc : GoodCut L ε)
    (hx : CutPole L ε x) (h1 : CutPole L ε 1) (hz : z ∈ sweptCap L ε)
    (hzx : z ≠ x) (hz1 : z ≠ 1) (p : ℂ → ℂ) :
    capRegular A p x z + transport A p x * (z - x)⁻¹ - transport A p 1 * (z - 1)⁻¹ =
    weightedKernel A x z * p z := by
  rw [capRegular, regularPair_identity _ (h.cylinder_regular (hc.norm_lt hx.mem))
    (h.cylinder_regular (hc.norm_lt h1.mem)) (mt (h.pole_unique hc hx hz) hzx)
    (mt (h.pole_unique hc h1 hz) hz1), weightedKernel, transport]
  ring

private theorem regular_locally_bounded (he : EndBounds L A) (h : AbelChart L A)
    (hc : GoodCut L ε) (hx : CutPole L ε x) (h1 : CutPole L ε 1)
    (hq : q = L ∨ q = conj L) {p : ℂ → ℂ} (hp : ContinuousAt p q) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[sweptCap L ε] q, ‖capRegular A p x z‖ ≤ C := by
  obtain ⟨C,hC,hk⟩ := he.kernel_at_tip h (hc.norm_lt hx.mem) hq
  have hqn : ‖q‖ = ‖L‖ := by rcases hq with rfl | rfl <;> simp
  have hqx : q ≠ x := fun e => (hc.norm_lt hx.mem).ne (by rw [← e, hqn])
  have hq1 : q ≠ 1 := fun e => (hc.norm_lt h1.mem).ne (by rw [← e, hqn])
  have hs : Tendsto (fun z => (x,z)) (𝓝[sweptCap L ε] q) (𝓝 x ×ˢ 𝓝[disk L] q) :=
    tendsto_const_nhds.prodMk (tendsto_id.mono_right (nhdsWithin_mono _ (fun _ hz => hc.norm_lt hz)))
  let corr := fun z => transport A p 1 * (z - 1)⁻¹ - transport A p x * (z - x)⁻¹
  have hcorr : ContinuousAt corr q :=
    (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
      (sub_ne_zero.mpr hq1))).sub (continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hqx)))
  let bound := fun z => C * ‖z - q‖ ^ (beta L - 2) * ‖p z‖ + ‖corr z‖
  have hb : ContinuousAt bound q := by
    have hpow : ContinuousAt (fun z => ‖z - q‖ ^ (beta L - 2)) q :=
      (continuousAt_id.sub continuousAt_const).norm.rpow_const
        (Or.inr (by linarith [h.toUpperFixed.beta_gt_two]))
    exact ((continuousAt_const.mul hpow).mul hp.norm).add hcorr.norm
  refine ⟨bound q + 1, ?_⟩
  filter_upwards [hs.eventually hk, eventually_mem_nhdsWithin,
    (eventually_ne_nhds hqx).filter_mono nhdsWithin_le_nhds,
    (eventually_ne_nhds hq1).filter_mono nhdsWithin_le_nhds,
    hb.continuousWithinAt.eventually (gt_mem_nhds (lt_add_one _))] with z hz hzs hz' hz'' hbound
  have hh : capRegular A p x z = weightedKernel A x z * p z + corr z := by
    unfold corr
    linear_combination (norm := abel) h.regular_eq hc hx h1 hzs hz' hz'' p
  rw [hh]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hz (norm_nonneg (p z))) _).trans hbound.le

theorem EndBounds.regular_bounded (he : EndBounds L A) (h : AbelChart L A)
    (hc : GoodCut L ε) (hx : CutPole L ε x) (h1 : CutPole L ε 1)
    (p : Polynomial ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ sweptCap L ε, ‖capRegular A p.eval x z‖ ≤ C := by
  apply bound_on_of_locally_bounded (isCompact_closure_sweptCap L ε)
  intro z hz
  rcases closure_sweptCap_subset h.fixed h.pos ε hz with hz' | ht
  · have hd := (h.regular_holo hc hx h1 hz' (p.differentiable.analyticAt z)).continuousAt.norm
    exact ⟨_, (hd.continuousWithinAt.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun _ hh => hh.le⟩
  · exact regular_locally_bounded he h hc hx h1 ht p.continuous.continuousAt

theorem AbelChart.kernel_jump (h : AbelChart L A) (hc : GoodCut L ε)
    (hx : CutPole L ε x) (h1 : CutPole L ε 1) (ht : |t| < L.im) (p : ℂ → ℂ) :
    let γ := seam L ε
    let δ := exp ∘ γ
    let Q := fun z => capRegular A p x z + transport A p x * (z - x)⁻¹ -
      transport A p 1 * (z - 1)⁻¹
    Q (δ t) * deriv δ t - Q (γ t) * deriv γ t =
      weightedKernel A x (γ t) * deriv γ t * residual p (γ t) := by
  have hz := hc.left t ht
  have hd : deriv (exp ∘ seam L ε) t = exp (seam L ε t) * deriv (seam L ε) t :=
    ((Complex.hasDerivAt_exp _).comp t (seam_diff L ε t).hasDerivAt).deriv
  dsimp only
  rw [hd, Function.comp_apply,
    h.regular_eq hc hx h1 (seam_mem_sweptCap ε ht) (hx.ne_seam ht) (h1.ne_seam ht),
    h.regular_eq hc hx h1 (seam_exp_mem_sweptCap ε ht) (hx.ne_exp_seam ht) (h1.ne_exp_seam ht)]
  have h₁ : deriv A (exp (seam L ε t)) = deriv A (seam L ε t) / exp (seam L ε t) :=
    (eq_div_iff (exp_ne_zero _)).mpr (h.deriv_eq hz)
  have h₂ : deriv (cylinder A) (exp (seam L ε t)) =
      deriv (cylinder A) (seam L ε t) / exp (seam L ε t) :=
    (eq_div_iff (exp_ne_zero _)).mpr (h.cylinder_deriv_eq hz)
  simp only [weightedKernel, kernel, h.cylinder_eq hz, h₁, h₂, residual, exp_neg]
  have hn := exp_ne_zero (seam L ε t)
  field_simp

private theorem axis_integrable {H : ℂ → ℂ} {C : ℝ} (hb : 0 < L.im)
    (hH : ∀ z ∈ sweptCap L ε, AnalyticAt ℂ H z)
    (hC : ∀ z ∈ sweptCap L ε, ‖H z‖ ≤ C) :
    IntervalIntegrable (fun t : ℝ => H (L.re + t * I)) volume (-L.im) L.im := by
  have hc : ContinuousOn (fun t : ℝ => H (L.re + t * I)) (Ioo (-L.im) L.im) := by
    intro t ht
    have hh := (hH _ (axis_mem_sweptCap ε (abs_lt.mpr ht))).continuousAt
    exact (hh.comp (f := fun t : ℝ => (L.re : ℂ) + t * I) (x := t)
      (by fun_prop)).continuousWithinAt
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -L.im ≤ L.im)).mpr
  apply (integrableOn_const (C := C) measure_Ioo_lt_top.ne).mono'
    (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC _ (axis_mem_sweptCap ε (abs_lt.mpr ht))

/-- The contour comparison, before using any estimate on the residual. -/
theorem EndBounds.residue_bound (he : EndBounds L A) (h : AbelChart L A)
    (hc : GoodCut L ε) (hx : CutPole L ε x) (h1 : CutPole L ε 1)
    (p : Polynomial ℂ) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo (-L.im) L.im))
    (hj : ∀ t : ℝ, |t| < L.im →
      ‖weightedKernel A x (seam L ε t) * deriv (seam L ε) t *
        residual p.eval (seam L ε t)‖ ≤ g t) :
    ‖transport A p.eval x - transport A p.eval 1‖ * (2 * π) ≤
      ∫ t in Ioo (-L.im) L.im, g t := by
  have ha (z : ℂ) (hz : z ∈ sweptCap L ε) :=
    h.regular_holo hc hx h1 hz (p.differentiable.analyticAt z)
  obtain ⟨C,_,hC⟩ := he.regular_bounded h hc hx h1 p
  have hv := axis_integrable h.pos ha hC
  apply paired_poles h.pos (h.toUpperFixed.left_arc ε) (h.toUpperFixed.right_arc hc)
    (hx.straddles h.toUpperFixed hc) (h1.straddles h.toUpperFixed hc) hv
    (swept_segments ha).1 (swept_segments ha).2
    (swept_segments hC).1 (swept_segments hC).2 hg
  intro t ht
  exact (congrArg norm (h.kernel_jump hc hx h1 (abs_lt.mpr ht) p.eval)).le.trans
    (hj t (abs_lt.mpr ht))

end
end FiniteJulia
