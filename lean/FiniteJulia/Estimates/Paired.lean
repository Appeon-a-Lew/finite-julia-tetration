import FiniteJulia.Estimates.Wedge
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A two-pole integral estimate for a lens bounded by two arcs.
The curves are allowed to meet at singular endpoints. Only the regular
part of the differential must stay bounded there. -/
open Complex MeasureTheory Set Filter Topology
open scoped Interval Real
namespace FiniteJulia
noncomputable section

/-- A smooth arc from a−ib to a+ib staying between these two heights. -/
structure LensArc (a b : ℝ) (γ : ℝ → ℂ) : Prop where
  diff : Differentiable ℝ γ
  bottom : γ (-b) = a - b * I
  top : γ b = a + b * I
  heights : ∀ t ∈ Icc (-b) b, (γ t).im ∈ Icc (-b) b

/-- The horizontal segments exclude the two tips. -/
def OnSegments (a b : ℝ) (γ : ℝ → ℂ) (Q : ℂ → Prop) : Prop :=
  ∀ t ∈ Ioo (-b) b, ∀ x ∈ [[a, (γ t).re]], Q (x + (γ t).im * I)

variable {a b : ℝ} {γ δ : ℝ → ℂ} {H : ℂ → ℂ}

private theorem zero_in_height (hb : 0 < b) : (0 : ℝ) ∈ [[-b, b]] := by
  rw [uIcc_of_le (by linarith)]
  exact ⟨by linarith, hb.le⟩

theorem LensArc.primitive_deriv (h : LensArc a b γ) (hb : 0 < b)
    (hv : IntervalIntegrable (fun y : ℝ => H (a + y * I)) volume (-b) b)
    (ha : OnSegments a b γ (AnalyticAt ℂ H)) {t : ℝ} (ht : t ∈ Ioo (-b) b) :
    HasDerivAt (horizontalPrimitive a H ∘ γ) (H (γ t) * deriv γ t) t := by
  have hi := h.heights _ (Ioo_subset_Icc_self ht)
  rw [← uIcc_of_le (by linarith : -b ≤ b)] at hi
  exact (hasDerivAt_horizontalPrimitive
    (hv.mono_set (uIcc_subset_uIcc (zero_in_height hb) hi)) (ha _ ht)).comp t
    (h.diff t).hasDerivAt

theorem LensArc.primitive_continuous (h : LensArc a b γ) (hb : 0 < b)
    (hv : IntervalIntegrable (fun y : ℝ => H (a + y * I)) volume (-b) b)
    (ha : OnSegments a b γ (AnalyticAt ℂ H))
    {C : ℝ} (hC : OnSegments a b γ (fun z => ‖H z‖ ≤ C)) :
    ContinuousOn (horizontalPrimitive a H ∘ γ) (Icc (-b) b) := by
  have hb' : -b ≤ b := by linarith
  let J := fun t => ∫ x : ℝ in a..(γ t).re, H (x + (γ t).im * I)
  have hend (t : ℝ) (ht : t ∈ Icc (-b) b) (ho : t ∉ Ioo (-b) b) : (γ t).re = a := by
    have ht' : t = -b ∨ t = b := by simp only [mem_Icc, mem_Ioo] at *; grind
    rcases ht' with rfl | rfl <;> simp [h.bottom, h.top]
  have bound (t : ℝ) (ht : t ∈ Icc (-b) b) : ‖J t‖ ≤ C * |(γ t).re - a| := by
    by_cases ho : t ∈ Ioo (-b) b
    · exact intervalIntegral.norm_integral_le_of_norm_le_const
        (fun x hx => hC _ ho x (uIoc_subset_uIcc hx))
    · simp [J, hend t ht ho]
  have hV := intervalIntegral.continuousOn_primitive_interval' hv (zero_in_height hb)
  rw [uIcc_of_le hb'] at hV
  have hV' := hV.comp (continuous_im.comp h.diff.continuous).continuousOn h.heights
  intro t ht
  by_cases ho : t ∈ Ioo (-b) b
  · exact (h.primitive_deriv hb hv ha ho).continuousAt.continuousWithinAt
  have hj : ContinuousWithinAt J (Icc (-b) b) t := by
    have hh : Continuous (fun u => C * |(γ u).re - a|) :=
      continuous_const.mul (((continuous_re.comp h.diff.continuous).sub continuous_const).abs)
    change Tendsto J _ (𝓝 (J t))
    rw [show J t = 0 by simp [J, hend t ht ho] ]
    apply squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun u hu => bound u hu)
    simpa [ContinuousWithinAt, hend t ht ho] using hh.continuousWithinAt (s := Icc (-b) b) (x := t)
  exact hj.add ((hV' t ht).const_smul I)

private theorem endpoint_log_pos {z : ℂ} (hz : 0 < z.im) :
    log z - log (-z) = π * I := by
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hz, ofReal_sub]
  ring

private theorem endpoint_log_neg {z : ℂ} (hz : z.im < 0) :
    log z - log (-z) = -(π * I) := by
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hz, ofReal_add]
  ring

/-- The left arc uses the negative of z−x so that both logarithms avoid
their branch cuts, even when an arc crosses the vertical through x. -/
def logGap (γ δ : ℝ → ℂ) (x : ℂ) (t : ℝ) :=
  log (δ t - x) - log (x - γ t)

structure Straddles (b : ℝ) (γ δ : ℝ → ℂ) (x : ℂ) : Prop where
  height : |x.im| < b
  slit : ∀ t ∈ Icc (-b) b, x - γ t ∈ slitPlane ∧ δ t - x ∈ slitPlane

variable {x : ℂ}

theorem Straddles.logGap_endpoints (hx : Straddles b γ δ x)
    (hl : LensArc a b γ) (hr : LensArc a b δ) :
    logGap γ δ x b - logGap γ δ x (-b) = 2 * π * I := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hx.height
  simp only [logGap, hl.top, hr.top, hl.bottom, hr.bottom]
  rw [← neg_sub ((a : ℂ) + b * I) x, ← neg_sub ((a : ℂ) - b * I) x,
    endpoint_log_pos (by simp; linarith), endpoint_log_neg (by simp; linarith)]
  ring

theorem Straddles.logGap_deriv (hx : Straddles b γ δ x)
    (hl : LensArc a b γ) (hr : LensArc a b δ) {t : ℝ} (ht : t ∈ Icc (-b) b) :
    HasDerivAt (logGap γ δ x)
      ((δ t - x)⁻¹ * deriv δ t - (γ t - x)⁻¹ * deriv γ t) t := by
  obtain ⟨h₁,h₂⟩ := hx.slit t ht
  have hδ := (hasDerivAt_log h₂).comp t ((hr.diff t).hasDerivAt.sub_const x)
  have hγ := (hasDerivAt_log h₁).comp t ((hl.diff t).hasDerivAt.const_sub x)
  convert hδ.sub hγ using 1
  rw [← neg_sub (γ t) x, inv_neg, neg_mul_neg]

theorem norm_increment_le {u v : ℝ} {F : ℝ → ℂ} {g : ℝ → ℝ}
    (huv : u ≤ v) (hf : ContinuousOn F (Icc u v)) (hg : IntegrableOn g (Ioo u v))
    (hd : ∀ t ∈ Ioo u v, DifferentiableAt ℝ F t ∧ ‖deriv F t‖ ≤ g t) :
    ‖F v - F u‖ ≤ ∫ t in Ioo u v, g t := by
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo u v), ‖deriv F t‖ ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hd t ht).2
  have hi := hg.mono' (aestronglyMeasurable_deriv F _) hbound
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hf
    (fun t ht => (hd t ht).1.hasDerivAt)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le huv).mpr hi)
  rw [← h, intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
  exact norm_integral_le_of_norm_le hg hbound

/-- A regular differential contributes no endpoint jump. Two simple poles
contribute the difference of their coefficients times 2πi. The regular part
need only be analytic along the indicated segments, and can be arbitrary
at the tips. -/
theorem paired_poles {x y A B : ℂ} {C : ℝ} {g : ℝ → ℝ}
    (hb : 0 < b) (hl : LensArc a b γ) (hr : LensArc a b δ)
    (hx : Straddles b γ δ x) (hy : Straddles b γ δ y)
    (hv : IntervalIntegrable (fun t : ℝ => H (a + t * I)) volume (-b) b)
    (hal : OnSegments a b γ (AnalyticAt ℂ H))
    (har : OnSegments a b δ (AnalyticAt ℂ H))
    (hbl : OnSegments a b γ (fun z => ‖H z‖ ≤ C))
    (hbr : OnSegments a b δ (fun z => ‖H z‖ ≤ C))
    (hg : IntegrableOn g (Ioo (-b) b))
    (hj : ∀ t ∈ Ioo (-b) b,
      ‖(H (δ t) + A * (δ t - x)⁻¹ - B * (δ t - y)⁻¹) * deriv δ t -
        (H (γ t) + A * (γ t - x)⁻¹ - B * (γ t - y)⁻¹) * deriv γ t‖ ≤ g t) :
    ‖A - B‖ * (2 * π) ≤ ∫ t in Ioo (-b) b, g t := by
  let F := fun t => horizontalPrimitive a H (δ t) - horizontalPrimitive a H (γ t) +
    A * logGap γ δ x t - B * logGap γ δ y t
  have hc : ContinuousOn F (Icc (-b) b) :=
    (((hr.primitive_continuous hb hv har hbr).sub
      (hl.primitive_continuous hb hv hal hbl)).add
      (continuousOn_const.mul fun t ht =>
        (hx.logGap_deriv hl hr ht).continuousAt.continuousWithinAt)).sub
      (continuousOn_const.mul fun t ht =>
        (hy.logGap_deriv hl hr ht).continuousAt.continuousWithinAt)
  have ht : F b - F (-b) = (A - B) * (2 * π * I) := by
    dsimp only [F]
    rw [hl.top, hr.top, hl.bottom, hr.bottom]
    linear_combination A * hx.logGap_endpoints hl hr - B * hy.logGap_endpoints hl hr
  have hn : ‖F b - F (-b)‖ = ‖A - B‖ * (2 * π) := by
    rw [ht, norm_mul, norm_mul, norm_I, mul_one, norm_mul, norm_ofNat, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [← hn]
  apply norm_increment_le (by linarith) hc hg
  intro t ht'
  have hd := (((hr.primitive_deriv hb hv har ht').sub (hl.primitive_deriv hb hv hal ht')).add
    ((hx.logGap_deriv hl hr (Ioo_subset_Icc_self ht')).const_mul A)).sub
    ((hy.logGap_deriv hl hr (Ioo_subset_Icc_self ht')).const_mul B)
  refine ⟨hd.differentiableAt, ?_⟩
  rw [show deriv F t = _ from hd.deriv]
  convert hj t ht' using 2
  ring

end
end FiniteJulia
