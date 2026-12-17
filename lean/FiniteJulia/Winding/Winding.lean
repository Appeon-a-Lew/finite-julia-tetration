import FiniteJulia.Strip.StripSlope
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Arc length of the winding end. Along every horizontal ray the
integrated length and the pointwise speed have the same limiting
ratio to radius and radial speed respectively. -/

namespace FiniteJulia
open Complex Filter MeasureTheory Set Topology
noncomputable section

/-- The image of a horizontal line in the punctured disk. -/
def stripRay (F : ℂ → ℂ) (y x : ℝ) : ℂ := exp (F (atHeight x y))

def windingFactor (L : ℂ) : ℝ := ‖stripGamma L‖ / (stripGamma L).re

private theorem radial_integral {r : ℝ → ℝ} {T : ℝ}
    (hr : ∀ t ∈ Iic T, 0 ≤ r t)
    (hd : ∀ t ∈ Iic T, DifferentiableAt ℝ r t)
    (hc : ContinuousOn (deriv r) (Iic T))
    (hp : ∀ t ∈ Iic T, 0 ≤ deriv r t)
    (hz : Tendsto r atBot (𝓝 0)) :
    IntegrableOn (deriv r) (Iic T) ∧ (∫ t in Iic T, deriv r t) = r T := by
  have hi : IntegrableOn (deriv r) (Iic T) := by
    apply integrableOn_Iic_of_intervalIntegral_norm_bounded (r T) T _
      (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot)
    · filter_upwards [Iic_mem_atBot T] with a ha
      have hs : uIcc a T ⊆ Iic T := by rw [uIcc_of_le ha]; exact Icc_subset_Iic_self
      have hnorm : EqOn (fun t => ‖deriv r t‖) (deriv r) (uIcc a T) :=
        fun t ht => (Real.norm_eq_abs _).trans (abs_of_nonneg (hp t (hs ht)))
      rw [id_eq, intervalIntegral.integral_congr hnorm,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => (hd t (hs ht)).hasDerivAt)
          (hc.mono hs).intervalIntegrable]
      exact sub_le_self _ (hr _ ha)
    · exact fun _ => ((hc.mono Icc_subset_Iic_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨hi, ?_⟩
  simpa using integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x hx => (hd x hx).hasDerivAt) hi hz

namespace StripMap
variable {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
include h

private theorem ray_derivatives {y t : ℝ} (hy : y ∈ Icc 0 (stripWidth L)) (ht : t ≤ 0) :
    HasDerivAt (stripRay F y) (stripRay F y t * deriv F (atHeight t y)) t ∧
    HasDerivAt (fun s => ‖stripRay F y s‖) (‖stripRay F y t‖ * (deriv F (atHeight t y)).re) t := by
  have hm : atHeight t y ∈ closedStrip L := by simpa [closedStrip] using And.intro ht hy
  have hd := (h.hol _ hm).differentiableAt.hasDerivAt
  have hg : HasDerivAt (fun z : ℂ => F (z + (y : ℂ) * I)) (deriv F (atHeight t y)) (t : ℂ) := by
    simpa only [atHeight, Function.comp_apply, id_eq, mul_one] using
      hd.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).add_const ((y : ℂ) * I))
  exact ⟨hg.comp_ofReal.cexp, by simpa only [stripRay, norm_exp] using hg.real_of_complex.exp⟩

theorem ray_radius_deriv_pos {y t : ℝ} (hy : y ∈ Icc 0 (stripWidth L)) (ht : t ≤ 0) :
    0 < deriv (fun s => ‖stripRay F y s‖) t := by
  rw [(h.ray_derivatives hy ht).2.deriv]
  exact mul_pos (norm_pos_iff.mpr (exp_ne_zero _))
    (h.pos _ (by simpa [closedStrip] using And.intro ht hy))

theorem ray_distortion {y t : ℝ} (hy : y ∈ Icc 0 (stripWidth L)) (ht : t ≤ 0) :
    ‖deriv (stripRay F y) t‖ / |deriv (fun s => ‖stripRay F y s‖) t| =
      ‖deriv F (atHeight t y)‖ / (deriv F (atHeight t y)).re := by
  rw [abs_of_pos (h.ray_radius_deriv_pos hy ht), (h.ray_derivatives hy ht).1.deriv,
    (h.ray_derivatives hy ht).2.deriv, norm_mul,
    mul_div_mul_left _ _ (show ‖stripRay F y t‖ ≠ 0 from norm_ne_zero_iff.mpr (exp_ne_zero _))]

theorem ray_distortion_tendsto (hL : UpperFixed L) {y : ℝ}
    (hy : y ∈ Icc 0 (stripWidth L)) :
    Tendsto (fun t => ‖deriv (stripRay F y) t‖ / |deriv (fun s => ‖stripRay F y s‖) t|)
      atBot (𝓝 (windingFactor L)) := by
  have ht := (h.slope hL).comp (stripEnd_horizontal hy.1 hy.2)
  exact (ht.norm.div (continuous_re.continuousAt.tendsto.comp ht)
    (zero_lt_one.trans hL.stripGamma_re_gt_one).ne').congr'
      ((eventually_le_atBot (0 : ℝ)).mono fun _ ht => (h.ray_distortion hy ht).symm)

private theorem ray_continuity {y T : ℝ} (hy : y ∈ Icc 0 (stripWidth L)) (ht : T ≤ 0) :
    ContinuousOn (deriv (stripRay F y)) (Iic T) ∧
    ContinuousOn (deriv (fun s => ‖stripRay F y s‖)) (Iic T) := by
  have hu : ContinuousOn (stripRay F y) (Iic T) :=
    fun t hT => (h.ray_derivatives hy (hT.trans ht)).1.continuousAt.continuousWithinAt
  have hv : ContinuousOn (fun t => deriv F (atHeight t y)) (Iic T) := by
    intro t hT
    have hm : atHeight t y ∈ closedStrip L := by
      simpa [closedStrip] using And.intro (hT.trans ht) hy
    have hc : Continuous (fun t => atHeight t y) := continuous_ofReal.add continuous_const
    exact ((h.hol _ hm).deriv.continuousAt.comp (f := fun t => atHeight t y) hc.continuousAt).continuousWithinAt
  exact ⟨(hu.mul hv).congr fun t hT => (h.ray_derivatives hy (hT.trans ht)).1.deriv,
    (hu.norm.mul (continuous_re.comp_continuousOn hv)).congr
      fun t hT => (h.ray_derivatives hy (hT.trans ht)).2.deriv⟩

/-- Both bounds hold with a common cutoff for all heights, down to
and including the two edges. Integrability is part of the conclusion. -/
theorem ray_length_bounds (hL : UpperFixed L) {A C : ℝ}
    (ha : A < windingFactor L) (hc : windingFactor L < C) :
    ∀ᶠ T in atBot, ∀ y ∈ Icc 0 (stripWidth L),
      IntegrableOn (deriv (stripRay F y)) (Iic T) ∧
      A * ‖stripRay F y T‖ ≤ (∫ t in Iic T, ‖deriv (stripRay F y) t‖) ∧
      (∫ t in Iic T, ‖deriv (stripRay F y) t‖) ≤ C * ‖stripRay F y T‖ := by
  have hd : Tendsto (fun z => ‖deriv F z‖ / (deriv F z).re) (stripEnd L) (𝓝 (windingFactor L)) :=
    (h.slope hL).norm.div (continuous_re.continuousAt.tendsto.comp (h.slope hL))
      (zero_lt_one.trans hL.stripGamma_re_gt_one).ne'
  obtain ⟨m, hm⟩ := eventually_stripEnd.mp (hd.eventually (Ioo_mem_nhds ha hc))
  filter_upwards [eventually_lt_atBot m, eventually_le_atBot (0:ℝ)] with T hT h0
  intro y hy
  let r := fun t => ‖stripRay F y t‖
  have hz : Tendsto r atBot (𝓝 0) := by
    simpa only [r, stripRay, norm_exp, Function.comp_def] using
      Real.tendsto_exp_atBot.comp ((h.left hL).comp (stripEnd_horizontal hy.1 hy.2))
  obtain ⟨hcu,hcr⟩ := h.ray_continuity hy h0
  obtain ⟨hi,he⟩ := radial_integral (r := r) (T := T) (fun t _ => norm_nonneg _)
    (fun t ht => (h.ray_derivatives hy (ht.trans h0)).2.differentiableAt) hcr
    (fun t ht => (h.ray_radius_deriv_pos hy (ht.trans h0)).le) hz
  have hp (t : ℝ) (ht : t ∈ Iic T) :
      A * deriv r t ≤ ‖deriv (stripRay F y) t‖ ∧
      ‖deriv (stripRay F y) t‖ ≤ C * deriv r t := by
    have hq := hm (atHeight t y) (by simpa using ht.trans_lt hT)
      (by simpa using hy.1) (by simpa using hy.2)
    have hr := h.ray_radius_deriv_pos hy (ht.trans h0)
    rw [← h.ray_distortion hy (ht.trans h0), abs_of_pos hr] at hq
    exact ⟨((lt_div_iff₀ hr).mp hq.1).le, ((div_lt_iff₀ hr).mp hq.2).le⟩
  have hcu' : IntegrableOn (deriv (stripRay F y)) (Iic T) :=
    (hi.const_mul C).mono' (hcu.aestronglyMeasurable measurableSet_Iic)
      ((ae_restrict_mem measurableSet_Iic).mono fun t ht => (hp t ht).2)
  have hlo := setIntegral_mono_on (hi.const_mul A) hcu'.norm measurableSet_Iic
    (fun t ht => (hp t ht).1)
  have hhi := setIntegral_mono_on hcu'.norm (hi.const_mul C) measurableSet_Iic
    (fun t ht => (hp t ht).2)
  rw [integral_const_mul, he] at hlo hhi
  exact ⟨hcu',hlo,hhi⟩

/-- Any factor strictly above the limiting one controls the full remaining
length, uniformly in the transverse coordinate. -/
theorem ray_length_le (hL : UpperFixed L) {C : ℝ} (hc : windingFactor L < C) :
    ∀ᶠ T in atBot, ∀ y ∈ Icc 0 (stripWidth L),
      IntegrableOn (deriv (stripRay F y)) (Iic T) ∧
      (∫ t in Iic T, ‖deriv (stripRay F y) t‖) ≤ C * ‖stripRay F y T‖ := by
  filter_upwards [h.ray_length_bounds hL (sub_lt_self _ zero_lt_one) hc] with T ht y hy
  exact ⟨(ht y hy).1, (ht y hy).2.2⟩

/-- The exact asymptotic for arc length holds uniformly over the closed strip. -/
theorem ray_length_tendsto (hL : UpperFixed L) :
    Tendsto (fun z : ℂ =>
      (∫ t in Iic z.re, ‖deriv (stripRay F z.im) t‖) / ‖stripRay F z.im z.re‖)
      (stripEnd L) (𝓝 (windingFactor L)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh := half_pos hε
  obtain ⟨m, hm⟩ := eventually_atBot.mp
    (h.ray_length_bounds hL (sub_lt_self _ hh) (lt_add_of_pos_right _ hh))
  refine eventually_stripEnd.mpr ⟨m,fun z hz hy hy' => ?_⟩
  obtain ⟨_, hlo, hhi⟩ := hm z.re hz.le z.im ⟨hy,hy'⟩
  have hr : 0 < ‖stripRay F z.im z.re‖ := norm_pos_iff.mpr (exp_ne_zero _)
  have hl := (le_div_iff₀ hr).mpr hlo
  have hu := (div_le_iff₀ hr).mpr hhi
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end StripMap
end
end FiniteJulia
