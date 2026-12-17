import FiniteJulia.Kneser.AnalyticLog
import FiniteJulia.Kneser.Reflection
import Mathlib.Topology.MetricSpace.Lipschitz

open Complex Filter MeasureTheory Metric Set
open scoped Interval NNReal Topology

namespace FiniteJulia
noncomputable section

private def rectPoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

@[simp] private theorem rectPoint_re (x y : ℝ) : (rectPoint x y).re = x := by simp [rectPoint]

@[simp] private theorem rectPoint_im (x y : ℝ) : (rectPoint x y).im = y := by simp [rectPoint]

private theorem uniform_re_near_interval {a b : ℝ} {f : ℂ → ℂ}
    (hlim : ∀ x ∈ Icc a b, Tendsto (fun z : ℂ => (f z).re) (𝓝[upperPlane] (x : ℂ)) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Ioo 0 δ,
      |(f (rectPoint x y)).re| < ε := by
  let U : Set ℂ := {z | z ∈ upperPlane → |(f z).re| < ε}
  let K : Set ℂ := Complex.ofReal '' Icc a b
  have hK : K ⊆ interior U := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_interior_iff_mem_nhds]
    apply eventually_nhdsWithin_iff.mp
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp (hlim x hx) ε hε
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open
    isOpen_interior hK
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy
  have hp : rectPoint x y ∈ thickening δ K := by
    refine mem_thickening_iff.mpr ⟨(x : ℂ), ⟨x, hx, rfl⟩, ?_⟩
    simpa only [dist_eq_norm, rectPoint, add_sub_cancel_left, norm_mul, norm_I, mul_one,
      Complex.norm_of_nonneg hy.1.le] using hy.2
  have hu : rectPoint x y ∈ U := interior_subset (hδU hp)
  exact hu (by simpa [upperPlane] using hy.1)

private theorem horizontal_deriv_re {G : ℂ → ℂ} {c : ℂ} {x y : ℝ}
    (h : HasDerivAt G c (rectPoint x y)) :
    HasDerivAt (fun t : ℝ => (G (rectPoint t y)).re) c.re x := by
  have h₁ : HasDerivAt (fun t : ℝ => rectPoint t y) (1 : ℂ) x := by
    simpa only [rectPoint, Complex.ofRealCLM_apply, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  have h₂ : HasDerivAt (fun t : ℝ => G (rectPoint t y)) c x := by
    simpa only [Function.comp_apply, one_smul] using h.scomp x h₁
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h₂

private theorem vertical_deriv_im {G : ℂ → ℂ} {c : ℂ} {x y : ℝ}
    (h : HasDerivAt G c (rectPoint x y)) :
    HasDerivAt (fun t : ℝ => (G (rectPoint x t)).im) c.re y := by
  have h₁ : HasDerivAt (fun t : ℝ => rectPoint x t) I y := by
    simpa only [rectPoint, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  have h₂ : HasDerivAt (fun t : ℝ => G (rectPoint x t)) (I * c) y := by
    simpa only [Function.comp_apply, smul_eq_mul] using h.scomp y h₁
  simpa only [Complex.imCLM_apply, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_add] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h₂

section Primitive

variable {a b H : ℝ} {G f : ℂ → ℂ}
variable (hG : ∀ x ∈ Icc a b, ∀ y ∈ Ioo 0 H, HasDerivAt G (f (rectPoint x y)) (rectPoint x y))

include hG

private theorem primitive_continuousOn_rect : ContinuousOn G (Icc a b ×ℂ Ioo 0 H) := by
  intro z hz
  obtain ⟨hx, hy⟩ := mem_reProdIm.mp hz
  simpa only [rectPoint, Complex.re_add_im] using (hG z.re hx z.im hy).continuousAt.continuousWithinAt

private theorem horizontal_continuousOn {y : ℝ} (hy : y ∈ Ioo 0 H) :
    ContinuousOn (fun x : ℝ => G (rectPoint x y)) (Icc a b) := by
  have hc : Continuous (fun x : ℝ => rectPoint x y) := Complex.continuous_ofReal.add continuous_const
  refine (primitive_continuousOn_rect hG).comp hc.continuousOn ?_
  intro x hx
  exact mem_reProdIm.mpr (by simpa using And.intro hx hy)

private theorem vertical_continuousOn {x : ℝ} (hx : x ∈ Icc a b) :
    ContinuousOn (fun y : ℝ => G (rectPoint x y)) (Ioo 0 H) := by
  have hc : Continuous (fun y : ℝ => rectPoint x y) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine (primitive_continuousOn_rect hG).comp hc.continuousOn ?_
  intro y hy
  exact mem_reProdIm.mpr (by simpa using And.intro hx hy)

private theorem primitive_im_extension (hH : 0 < H) (M : ℝ≥0)
    (hM : ∀ x ∈ Icc a b, ∀ y ∈ Ioo 0 H, |(f (rectPoint x y)).re| ≤ M) :
    ∃ V : ℝ → ℝ, ContinuousOn V (Icc a b) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Ioo 0 H, |(G (rectPoint x y)).im - V x| ≤ M * y := by
  classical
  have hLip (x : Icc a b) : LipschitzOnWith M (fun y => (G (rectPoint x y)).im) (Ioo 0 H) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy t ht
    simp only [dist_eq_norm]
    exact (convex_Ioo ..).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun v => (f (rectPoint x v)).re)
      (fun v hv => (vertical_deriv_im (hG x x.property v hv)).hasDerivWithinAt)
      (fun v hv => by simpa only [Real.norm_eq_abs] using hM x x.property v hv) ht hy
  choose W hW hEq using fun x => (hLip x).extend_real
  let V (x : ℝ) := if hx : x ∈ Icc a b then W ⟨x, hx⟩ 0 else 0
  have herr (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Ioo 0 H) :
      |(G (rectPoint x y)).im - V x| ≤ M * y := by
    have h := (hW ⟨x, hx⟩).dist_le_mul y 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hy.1] at h
    change |(G (rectPoint x y)).im - V x| ≤ M * y
    have he : (G (rectPoint x y)).im = W ⟨x, hx⟩ y := hEq ⟨x, hx⟩ hy
    rw [he]
    simpa only [V, dif_pos hx] using h
  refine ⟨V, ?_, herr⟩
  have hunif : TendstoUniformlyOn (fun y x => (G (rectPoint x y)).im) V (𝓝[>] (0 : ℝ)) (Icc a b) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ht : Tendsto (fun y : ℝ => (M : ℝ) * y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h₀ : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0) := tendsto_id
      simpa only [id_eq, mul_zero] using
        (h₀.const_mul (M : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    filter_upwards [Ioo_mem_nhdsGT hH, ht.eventually (Iio_mem_nhds hε)] with y hy hlt x hx
    rw [Real.dist_eq, abs_sub_comm]
    exact (herr x hx y hy).trans_lt hlt
  apply hunif.continuousOn
  filter_upwards [Ioo_mem_nhdsGT hH] with y hy
  exact Complex.continuous_im.comp_continuousOn (horizontal_continuousOn hG hy)

private def integral_re (G : ℂ → ℂ) (a b y : ℝ) : ℝ :=
  ∫ x : ℝ in a..b, (G (rectPoint x y)).re

omit hG in
private theorem rect_uIcc_subset_Ioo {y t : ℝ} (hy : y ∈ Ioo 0 H) (ht : t ∈ Ioo 0 H) :
    [[y, t]] ⊆ Ioo 0 H := by
  intro v hv
  rcases mem_uIcc.mp hv with hv | hv
  · exact ⟨hy.1.trans_le hv.1, hv.2.trans_lt ht.2⟩
  · exact ⟨ht.1.trans_le hv.1, hv.2.trans_lt hy.2⟩

private theorem integral_re_sub_eq (hab : a < b) {y t : ℝ} (hy : y ∈ Ioo 0 H) (ht : t ∈ Ioo 0 H) :
    integral_re G a b y - integral_re G a b t =
      (∫ v : ℝ in y..t, (G (rectPoint b v)).im) - (∫ v : ℝ in y..t, (G (rectPoint a v)).im) := by
  have hY := rect_uIcc_subset_Ioo hy ht
  have hRect : DifferentiableOn ℂ G (Rectangle (rectPoint a y) (rectPoint b t)) := by
    intro z hz
    have hz' : z.re ∈ [[a, b]] ∧ z.im ∈ [[y, t]] := by
      simpa only [Rectangle, mem_reProdIm, rectPoint_re, rectPoint_im] using hz
    have hX : z.re ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using hz'.1
    simpa only [rectPoint, Complex.re_add_im] using
      (hG z.re hX z.im (hY hz'.2)).differentiableAt.differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G (rectPoint a y) (rectPoint b t) hRect
  simp only [rectPoint_re, rectPoint_im] at h
  have hRe := congrArg Complex.re h
  simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re, I_re, I_im, zero_mul,
    one_mul, zero_sub, Complex.zero_re] at hRe
  have hAy : IntervalIntegrable (fun x => G (rectPoint x y)) volume a b :=
    (horizontal_continuousOn hG hy).intervalIntegrable_of_Icc hab.le
  have hAt : IntervalIntegrable (fun x => G (rectPoint x t)) volume a b :=
    (horizontal_continuousOn hG ht).intervalIntegrable_of_Icc hab.le
  have hVa : IntervalIntegrable (fun v => G (rectPoint a v)) volume y t :=
    ((vertical_continuousOn hG (left_mem_Icc.mpr hab.le)).mono hY).intervalIntegrable
  have hVb : IntervalIntegrable (fun v => G (rectPoint b v)) volume y t :=
    ((vertical_continuousOn hG (right_mem_Icc.mpr hab.le)).mono hY).intervalIntegrable
  change (∫ x : ℝ in a..b, G (rectPoint x y)).re - (∫ x : ℝ in a..b, G (rectPoint x t)).re +
    -(∫ v : ℝ in y..t, G (rectPoint b v)).im - -(∫ v : ℝ in y..t, G (rectPoint a v)).im = 0 at hRe
  have reAy := Complex.reCLM.intervalIntegral_comp_comm hAy
  have reAt := Complex.reCLM.intervalIntegral_comp_comm hAt
  have imVa := Complex.imCLM.intervalIntegral_comp_comm hVa
  have imVb := Complex.imCLM.intervalIntegral_comp_comm hVb
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at reAy reAt imVa imVb
  rw [← reAy, ← reAt, ← imVa, ← imVb] at hRe
  dsimp only [integral_re]
  linarith only [hRe]

private theorem integral_re_lipschitz (hab : a < b) (hH : 0 < H) {M : ℝ≥0} {V : ℝ → ℝ}
    (hV : ∀ x ∈ Icc a b, ∀ y ∈ Ioo 0 H, |(G (rectPoint x y)).im - V x| ≤ M * y) :
    LipschitzOnWith ⟨|V a| + |V b| + 2 * M * H, by positivity⟩ (integral_re G a b) (Ioo 0 H) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy t ht
  rw [Real.dist_eq, Real.dist_eq, integral_re_sub_eq hG hab hy ht]
  have hY := (uIoc_subset_uIcc (a := y) (b := t)).trans (rect_uIcc_subset_Ioo hy ht)
  have hI (x : ℝ) (hx : x ∈ Icc a b) :
      |∫ v : ℝ in y..t, (G (rectPoint x v)).im| ≤ (M * H + |V x|) * |t - y| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    have hv' := hY hv
    rw [Real.norm_eq_abs]
    calc
      _ = |((G (rectPoint x v)).im - V x) + V x| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add_right ((hV x hx v hv').trans
        (mul_le_mul_of_nonneg_left hv'.2.le M.coe_nonneg)) _
  change |(∫ v : ℝ in y..t, (G (rectPoint b v)).im) - ∫ v : ℝ in y..t, (G (rectPoint a v)).im| ≤
    (|V a| + |V b| + 2 * M * H) * |y - t|
  calc
    _ ≤ |∫ v : ℝ in y..t, (G (rectPoint b v)).im| + |∫ v : ℝ in y..t, (G (rectPoint a v)).im| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (∫ v : ℝ in y..t, (G (rectPoint b v)).im) 0 (∫ v : ℝ in y..t, (G (rectPoint a v)).im)
    _ ≤ (M * H + |V b|) * |t - y| + (M * H + |V a|) * |t - y| :=
      add_le_add (hI b (right_mem_Icc.mpr hab.le)) (hI a (left_mem_Icc.mpr hab.le))
    _ = _ := by rw [abs_sub_comm t y]; ring

omit hG in
private theorem mean_deviation {g : ℝ → ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b))
    {x C : ℝ} (hC : ∀ t ∈ Icc a b, |g x - g t| ≤ C) :
    |g x - (∫ t : ℝ in a..b, g t) / (b - a)| ≤ C := by
  have hwidth := sub_pos.mpr hab
  have hI : |∫ t : ℝ in a..b, g x - g t| ≤ C * (b - a) := by
    rw [← Real.norm_eq_abs, ← abs_of_pos hwidth]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Real.norm_eq_abs]
    exact hC t (Ioc_subset_Icc_self (uIoc_of_le hab.le ▸ ht))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable_of_Icc hab.le),
    intervalIntegral.integral_const, smul_eq_mul] at hI
  have hMul : |g x - (∫ t : ℝ in a..b, g t) / (b - a)| * (b - a) ≤ C * (b - a) := by
    calc
      _ = |(g x - (∫ t : ℝ in a..b, g t) / (b - a)) * (b - a)| := by
        rw [abs_mul, abs_of_pos hwidth]
      _ = |(b - a) * g x - ∫ t : ℝ in a..b, g t| := by
        congr 1
        rw [sub_mul, div_mul_cancel₀ _ hwidth.ne', mul_comm (g x)]
      _ ≤ _ := hI
  exact (mul_le_mul_iff_left₀ hwidth).mp hMul

private theorem primitive_re_extension (hab : a < b) (hH : 0 < H) {M : ℝ≥0} {V : ℝ → ℝ}
    (hV : ∀ x ∈ Icc a b, ∀ y ∈ Ioo 0 H, |(G (rectPoint x y)).im - V x| ≤ M * y)
    (hsmall : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Ioo 0 δ, |(f (rectPoint x y)).re| < ε) :
    ∃ c : ℝ, ∀ ε > 0, ∃ δ > 0, δ ≤ H ∧ ∀ x ∈ Icc a b, ∀ y ∈ Ioo 0 δ,
      |(G (rectPoint x y)).re - c| < ε := by
  let C : ℝ := |V a| + |V b| + 2 * M * H
  let ℓ := b - a
  have hℓ : 0 < ℓ := sub_pos.mpr hab
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨m, hm, hmEq⟩ := (integral_re_lipschitz hG hab hH hV).extend_real
  let c := m 0 / ℓ
  have havg (y : ℝ) (hy : y ∈ Ioo 0 H) : |integral_re G a b y / ℓ - c| ≤ (C / ℓ) * y := by
    have h := hm.dist_le_mul y 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hy.1, ← hmEq hy] at h
    dsimp only [c]
    rw [← sub_div, abs_div, abs_of_pos hℓ, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h hℓ.le
  refine ⟨c, ?_⟩
  intro ε hε
  have he : 0 < ε / 2 / ℓ := div_pos (half_pos hε) hℓ
  obtain ⟨δ₁, hδ₁, hfδ⟩ := hsmall _ he
  let B := C / ℓ + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (div_nonneg hC hℓ.le) zero_lt_one
  let δ := min H (min δ₁ (ε / 2 / B))
  refine ⟨δ, lt_min hH (lt_min hδ₁ (div_pos (half_pos hε) hB)), min_le_left _ _, ?_⟩
  intro x hx y hy
  have hyH : y ∈ Ioo 0 H := ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
  have hy₁ : y ∈ Ioo 0 δ₁ := ⟨hy.1, hy.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hyB : B * y < ε / 2 := by
    rw [mul_comm, ← lt_div_iff₀ hB]
    exact hy.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hos (t : ℝ) (ht : t ∈ Icc a b) : |(G (rectPoint x y)).re - (G (rectPoint t y)).re| ≤ ε / 2 := by
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun w => (f (rectPoint w y)).re)
      (fun w hw => (horizontal_deriv_re (hG w hw y hyH)).hasDerivWithinAt)
      (fun w hw => by simpa only [Real.norm_eq_abs] using (hfδ w hw y hy₁).le) ht hx
    have hx₁ := hx.1
    have hx₂ := hx.2
    have ht₁ := ht.1
    have ht₂ := ht.2
    have hdist : |x - t| ≤ ℓ := abs_le.mpr ⟨by dsimp only [ℓ]; linarith, by dsimp only [ℓ]; linarith⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hdist he.le).trans_eq (div_mul_cancel₀ _ hℓ.ne'))
  have hMean := mean_deviation hab (Complex.continuous_re.comp_continuousOn (horizontal_continuousOn hG hyH)) hos
  change |(G (rectPoint x y)).re - integral_re G a b y / ℓ| ≤ ε / 2 at hMean
  have hAvg := (havg y hyH).trans_lt
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : C / ℓ ≤ B) hy.1.le).trans_lt hyB)
  calc
    _ = |((G (rectPoint x y)).re - integral_re G a b y / ℓ) + (integral_re G a b y / ℓ - c)| := by
      congr 1
      ring
    _ ≤ _ := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hMean hAvg
    _ = ε := by ring

omit hG in
private def primitiveBoundary (G : ℂ → ℂ) (c : ℝ) (V : ℝ → ℝ) (z : ℂ) : ℂ :=
  if 0 < z.im then G z else rectPoint c (V z.re)

private theorem primitiveBoundary_continuousOn {D : Set ℂ}
    (hD : ∀ z ∈ D, z.re ∈ Ioo a b ∧ z.im < H) {M : ℝ≥0} {V : ℝ → ℝ} {c : ℝ}
    (hV : ContinuousOn V (Icc a b))
    (hIm : ∀ x ∈ Icc a b, ∀ y ∈ Ioo 0 H, |(G (rectPoint x y)).im - V x| ≤ M * y)
    (hRe : ∀ ε > 0, ∃ δ > 0, δ ≤ H ∧ ∀ x ∈ Icc a b, ∀ y ∈ Ioo 0 δ,
      |(G (rectPoint x y)).re - c| < ε) :
    ContinuousOn (primitiveBoundary G c V) (D ∩ {z | 0 ≤ z.im}) := by
  let T := D ∩ {z : ℂ | 0 ≤ z.im}
  have hPos : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  intro z hz
  by_cases hp : 0 < z.im
  · have h : ContinuousAt G z := by
      simpa only [rectPoint, Complex.re_add_im] using
        (hG z.re (Ioo_subset_Icc_self (hD z hz.1).1) z.im ⟨hp, (hD z hz.1).2⟩).continuousAt
    apply ContinuousAt.continuousWithinAt
    apply h.congr_of_eventuallyEq
    filter_upwards [hPos.mem_nhds hp] with w hw
    simp only [primitiveBoundary, if_pos (show 0 < w.im from hw)]
  have hz₀ : z.im = 0 := le_antisymm (le_of_not_gt hp) hz.2
  have hVAt : ContinuousAt V z.re :=
    (hV.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds (hD z hz.1).1)
  have hVT : Tendsto (fun w : ℂ => V w.re) (𝓝[T] z) (𝓝 (V z.re)) :=
    (hVAt.comp Complex.continuous_re.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hImT : Tendsto Complex.im (𝓝[T] z) (𝓝 0) := by
    simpa only [hz₀] using (Complex.continuous_im.continuousAt (x := z)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := T))
  have hMulT : Tendsto (fun w : ℂ => (M : ℝ) * w.im) (𝓝[T] z) (𝓝 0) := by
    simpa only [mul_zero] using hImT.const_mul (M : ℝ)
  change Tendsto (primitiveBoundary G c V) (𝓝[T] z) (𝓝 (primitiveBoundary G c V z))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, _, hδRe⟩ := hRe (ε / 3) hthird
  filter_upwards [eventually_mem_nhdsWithin, hImT.eventually (Iio_mem_nhds hδ),
    hMulT.eventually (Iio_mem_nhds hthird), Metric.tendsto_nhds.mp hVT (ε / 3) hthird]
    with w hw hwδ hwM hwV
  rw [Real.dist_eq] at hwV
  have hPz : primitiveBoundary G c V z = rectPoint c (V z.re) := if_neg hp
  rw [dist_eq_norm, hPz]
  by_cases hwpos : 0 < w.im
  · rw [show primitiveBoundary G c V w = G w from if_pos hwpos]
    have hx : w.re ∈ Icc a b := Ioo_subset_Icc_self (hD w hw.1).1
    have hwr := hδRe w.re hx w.im ⟨hwpos, hwδ⟩
    have hwi := hIm w.re hx w.im ⟨hwpos, (hD w hw.1).2⟩
    simp only [rectPoint, Complex.re_add_im] at hwr hwi
    have hwi' := abs_sub_le (G w).im (V w.re) (V z.re)
    have h := Complex.norm_le_abs_re_add_abs_im (G w - rectPoint c (V z.re))
    simp only [Complex.sub_re, Complex.sub_im, rectPoint_re, rectPoint_im] at h
    exact h.trans_lt (by linarith)
  · rw [show primitiveBoundary G c V w = rectPoint c (V w.re) from if_neg hwpos]
    have h := Complex.norm_le_abs_re_add_abs_im (rectPoint c (V w.re) - rectPoint c (V z.re))
    simp only [Complex.sub_re, Complex.sub_im, rectPoint_re, rectPoint_im, sub_self, abs_zero, zero_add] at h
    exact h.trans_lt (hwV.trans (by linarith))

end Primitive

/-- Weak Schwarz reflection. Only the real part must converge to zero on the real interval. -/
theorem weak_schwarzReflection {a r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hhol : AnalyticOnNhd ℂ f (upperHalfBall a r))
    (hlim : ∀ x : ℝ, |x - a| < r → Tendsto (fun z : ℂ => (f z).re)
      (𝓝[upperPlane] (x : ℂ)) (𝓝 0)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (a : ℂ) ∧
      ∀ᶠ z in 𝓝[upperPlane] (a : ℂ), F z = f z := by
  obtain ⟨G, hG⟩ := isExactOn_upperHalfBall hr hhol
  let l := a - r / 4
  let u := a + r / 4
  have hlu : l < u := by dsimp only [l, u]; linarith
  have hx (x : ℝ) (hx : x ∈ Icc l u) : |x - a| ≤ r / 4 := by
    have hl := hx.1
    have hu := hx.2
    dsimp only [l, u] at hl hu
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlimI (x : ℝ) (hx' : x ∈ Icc l u) := hlim x ((hx x hx').trans_lt (by linarith))
  have hsmall (ε : ℝ) (hε : 0 < ε) := uniform_re_near_interval hlimI hε
  obtain ⟨η, hη, hbound⟩ := hsmall 1 zero_lt_one
  let H := min (r / 4) η
  have hH : 0 < H := lt_min (by positivity) hη
  have hrect (x : ℝ) (hx' : x ∈ Icc l u) (y : ℝ) (hy : y ∈ Ioo 0 H) :
      rectPoint x y ∈ upperHalfBall a r := by
    refine ⟨?_, by simpa only [upperPlane, mem_setOf_eq, rectPoint_im] using hy.1⟩
    rw [mem_ball, dist_eq_norm]
    have hyR : y ≤ r / 4 := hy.2.le.trans (min_le_left _ _)
    calc
      ‖rectPoint x y - (a : ℂ)‖ = ‖((x - a : ℝ) : ℂ) + (y : ℂ) * I‖ := by
        congr 1
        simp only [rectPoint, Complex.ofReal_sub]
        ring
      _ ≤ |x - a| + y := by
        simpa only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hy.1] using
          norm_add_le ((x - a : ℝ) : ℂ) ((y : ℂ) * I)
      _ < r := by linarith [hx x hx']
  have hP (x : ℝ) (hx' : x ∈ Icc l u) (y : ℝ) (hy : y ∈ Ioo 0 H) := hG _ (hrect x hx' y hy)
  have hM (x : ℝ) (hx' : x ∈ Icc l u) (y : ℝ) (hy : y ∈ Ioo 0 H) : |(f (rectPoint x y)).re| ≤ 1 :=
    (hbound x hx' y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩).le
  obtain ⟨V, hV, hIm⟩ := primitive_im_extension hP hH 1 (by simpa only [NNReal.coe_one] using hM)
  obtain ⟨c, hRe⟩ := primitive_re_extension hP hlu hH hIm hsmall
  let ρ := min (r / 8) (H / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (half_pos hH)
  have hρr : ρ ≤ r := (min_le_left _ _).trans (by linarith)
  have hD (z : ℂ) (hz : z ∈ ball (a : ℂ) ρ) : z.re ∈ Ioo l u ∧ z.im < H := by
    have hn : ‖z - (a : ℂ)‖ < ρ := by simpa only [mem_ball, dist_eq_norm] using hz
    have hRe' : |z.re - a| < r / 8 := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using
        (Complex.abs_re_le_norm (z - (a : ℂ))).trans_lt (hn.trans_le (min_le_left _ _))
    have hIm' : |z.im| < H / 2 := by
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (Complex.abs_im_le_norm (z - (a : ℂ))).trans_lt (hn.trans_le (min_le_right _ _))
    have hre := abs_lt.mp hRe'
    exact ⟨⟨by dsimp only [l]; linarith [hre.1], by dsimp only [u]; linarith [hre.2]⟩,
      by linarith [hIm', le_abs_self z.im]⟩
  let P (z : ℂ) := -I * (primitiveBoundary G c V z - (c : ℂ))
  have hPcont : ContinuousOn P (ball (a : ℂ) ρ ∩ {z | 0 ≤ z.im}) :=
    continuousOn_const.mul ((primitiveBoundary_continuousOn hP hD hV hIm hRe).sub continuousOn_const)
  have hPder (z : ℂ) (hz : z ∈ ball (a : ℂ) ρ) (hzpos : 0 < z.im) :
      HasDerivAt P (-I * f z) z := by
    apply ((hG z ⟨ball_subset_ball hρr hz, hzpos⟩).sub_const (c : ℂ) |>.const_mul (-I)).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzpos] with w hw
    simp only [P, primitiveBoundary, if_pos (show 0 < w.im from hw)]
  have hPhol : DifferentiableOn ℂ P (ball (a : ℂ) ρ ∩ {z | 0 < z.im}) :=
    fun z hz => (hPder z hz.1 hz.2).differentiableAt.differentiableWithinAt
  have hPre (z : ℂ) (_hz : z ∈ ball (a : ℂ) ρ) (hz₀ : z.im = 0) : (P z).im = 0 := by
    simp [P, primitiveBoundary, hz₀, Complex.mul_im]
  have hReflect := schwarzReflection_analyticAt hρ hPhol hPcont hPre
  refine ⟨fun z => I * deriv (realReflection P) z, analyticAt_const.fun_mul hReflect.deriv, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a : ℂ) hρ), eventually_mem_nhdsWithin]
    with z hz hzpos
  have hD' : HasDerivAt (realReflection P) (-I * f z) z := by
    apply (hPder z hz hzpos).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzpos] with w hw
    simp only [realReflection, if_pos (show 0 < w.im from hw).le]
  rw [hD'.deriv, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

end
end FiniteJulia
