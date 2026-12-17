import FiniteJulia.Strip.SeamNeighborhood
import Mathlib.Analysis.Complex.RealDeriv

/-! Constant real-part sections for holomorphic functions on a left strip. -/

open Complex Filter Set Topology

namespace FiniteJulia

/-- A complex point with the specified horizontal coordinate and height. -/
noncomputable def atHeight (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

@[simp] theorem atHeight_re (x y : ℝ) : (atHeight x y).re = x := by
  simp [atHeight, Complex.mul_re]

@[simp] theorem atHeight_im (x y : ℝ) : (atHeight x y).im = y := by
  simp [atHeight, Complex.mul_im]

@[simp] theorem atHeight_re_im (z : ℂ) : atHeight z.re z.im = z := Complex.re_add_im z

/-- A holomorphic map with positive real derivative on a convex set has
positive real divided differences throughout that set. -/
theorem re_dslope_pos_of_convex {D : Set ℂ} (hD : Convex ℝ D) {F : ℂ → ℂ}
    (hf : ∀ z ∈ D, DifferentiableAt ℂ F z) (hpos : ∀ z ∈ D, 0 < (deriv F z).re)
    {a b : ℂ} (ha : a ∈ D) (hb : b ∈ D) : 0 < (dslope F a b).re := by
  by_cases hab : a = b
  · subst b
    rw [dslope_same]
    exact hpos a ha
  let d := b - a
  have hba : b ≠ a := Ne.symm hab
  have hd : d ≠ 0 := sub_ne_zero.mpr hba
  let γ (t : ℂ) := a + t * d
  let G (t : ℂ) := F (γ t) / d
  let g (t : ℝ) := (G t).re
  have hγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ D := by
    have hm := hD ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
    have he : (1 - t) • a + t • b = γ t := by
      simp [γ, d, Complex.real_smul]
      ring
    exact he ▸ hm
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (deriv F (γ t)).re t := by
    have hder := (((hf (γ t) (hγ t ht)).hasDerivAt.comp (t : ℂ)
      (((hasDerivAt_id (t : ℂ)).mul_const d).const_add a)).div_const d).real_of_complex
    simpa only [g, G, γ, id_eq, one_mul, mul_div_cancel_right₀ _ hd, Function.comp_apply] using hder
  obtain ⟨t, ht, hgt⟩ := exists_deriv_eq_slope g zero_lt_one
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have h0 : g 0 = (F a / d).re := by simp [g, G, γ]
  have h1 : g 1 = (F b / d).re := by simp [g, G, γ, d]
  rw [(hg t (Ioo_subset_Icc_self ht)).deriv, h0, h1, sub_zero, div_one,
    ← Complex.sub_re, ← sub_div] at hgt
  rw [dslope_of_ne _ hba, slope_def_module, smul_eq_mul, ← div_eq_inv_mul, ← hgt]
  exact hpos (γ t) (hγ t (Ioo_subset_Icc_self ht))

/-- A horizontal strip truncated on the right, with a level below the
right-edge values and above the values at the left end. -/
structure StripLevels (L : ℂ) (F : ℂ → ℂ) (c t : ℝ) : Prop where
  hol : ∀ x y : ℝ, x ≤ c → 0 ≤ y → y ≤ stripWidth L → AnalyticAt ℂ F (atHeight x y)
  pos : ∀ x y : ℝ, x ≤ c → 0 ≤ y → y ≤ stripWidth L → 0 < (deriv F (atHeight x y)).re
  right : ∀ y : ℝ, 0 ≤ y → y ≤ stripWidth L → t ≤ (F (atHeight c y)).re
  left : ∀ y : ℝ, 0 ≤ y → y ≤ stripWidth L →
    Tendsto (fun x : ℝ => (F (atHeight x y)).re) atBot atBot

private theorem StripLevels.re_dslope_pos {L : ℂ} {F : ℂ → ℂ} {c t : ℝ}
    (h : StripLevels L F c t) {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : x₁ ≤ c) (hx₂ : x₂ ≤ c)
    (hy₁ : y₁ ∈ Icc 0 (stripWidth L)) (hy₂ : y₂ ∈ Icc 0 (stripWidth L)) :
    0 < (dslope F (atHeight x₁ y₁) (atHeight x₂ y₂)).re := by
  let D := Complex.reCLM ⁻¹' Iic c ∩ Complex.imCLM ⁻¹' Icc 0 (stripWidth L)
  have hD : Convex ℝ D := ((convex_Iic c).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap)
  apply re_dslope_pos_of_convex hD _ _ (by simpa [D] using And.intro hx₁ hy₁)
    (by simpa [D] using And.intro hx₂ hy₂)
  · intro z hz
    obtain ⟨hr, hi⟩ : z.re ≤ c ∧ z.im ∈ Icc 0 (stripWidth L) := hz
    simpa only [atHeight_re_im] using (h.hol z.re z.im hr hi.1 hi.2).differentiableAt
  · intro z hz
    obtain ⟨hr, hi⟩ : z.re ≤ c ∧ z.im ∈ Icc 0 (stripWidth L) := hz
    simpa only [atHeight_re_im] using h.pos z.re z.im hr hi.1 hi.2

/-- At a fixed height the real part is strictly increasing towards the right edge. -/
theorem StripLevels.strictMono_re {L : ℂ} {F : ℂ → ℂ} {c t : ℝ} (h : StripLevels L F c t)
    {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ stripWidth L) :
    StrictMonoOn (fun x : ℝ => (F (atHeight x y)).re) (Iic c) := by
  intro x hx x' hx' hxx'
  have hs := h.re_dslope_pos hx hx' ⟨hy₀, hy₁⟩ ⟨hy₀, hy₁⟩
  have he := congrArg re (sub_smul_dslope F (atHeight x y) (atHeight x' y))
  simp only [smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.sub_im, atHeight_re,
    atHeight_im, sub_self, zero_mul, sub_zero] at he
  exact sub_pos.mp (he ▸ mul_pos (sub_pos.mpr hxx') hs)

private theorem StripLevels.continuousAt_re_height {L : ℂ} {F : ℂ → ℂ} {c t : ℝ}
    (h : StripLevels L F c t) {x y : ℝ} (hx : x ≤ c) (hy : y ∈ Icc 0 (stripWidth L)) :
    ContinuousAt (fun u : ℝ => (F (atHeight x u)).re) y := by
  have hcont : Continuous (atHeight x) := continuous_const.add (continuous_ofReal.mul continuous_const)
  exact continuous_re.continuousAt.comp ((h.hol x y hx hy.1 hy.2).continuousAt.comp hcont.continuousAt)

/-- A constant real-part slice of a strip map is a continuous graph,
and its image height strictly increases along the graph. -/
theorem StripLevels.slice {L : ℂ} (_hL : UpperFixed L) {F : ℂ → ℂ} {c t s : ℝ}
    (h : StripLevels L F c t) (hs : s < t) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 (stripWidth L)) ∧
      (∀ y ∈ Icc 0 (stripWidth L), g y < c ∧ (F (atHeight (g y) y)).re = s ∧
        ∀ x ≤ c, (F (atHeight x y)).re = s → x = g y) ∧
      StrictMonoOn (fun y => (F (atHeight (g y) y)).im) (Icc 0 (stripWidth L)) := by
  classical
  let J := Icc 0 (stripWidth L)
  have hex (y : ℝ) (hy : y ∈ J) : ∃ x : ℝ, x < c ∧ (F (atHeight x y)).re = s := by
    obtain ⟨a, has, hac⟩ := (((h.left y hy.1 hy.2).eventually_lt_atBot s).and
      (eventually_lt_atBot c)).exists
    have hcont : ContinuousOn (fun u : ℝ => (F (atHeight u y)).re) (Icc a c) := by
      intro u hu
      have hc : Continuous (fun x : ℝ => atHeight x y) := continuous_ofReal.add continuous_const
      have hFc : ContinuousAt (fun x : ℝ => F (atHeight x y)) u :=
        (h.hol u y hu.2 hy.1 hy.2).continuousAt.comp' (f := fun x : ℝ => atHeight x y)
          hc.continuousAt
      exact (continuous_re.continuousAt.comp hFc).continuousWithinAt
    obtain ⟨x, hx, hxs⟩ := intermediate_value_Icc hac.le hcont
      (show s ∈ Icc (F (atHeight a y)).re (F (atHeight c y)).re from
        ⟨has.le, (hs.trans_le (h.right y hy.1 hy.2)).le⟩)
    have hxc : x < c := hx.2.lt_of_ne (fun he => (hs.trans_le (h.right y hy.1 hy.2)).ne'
      (he ▸ hxs))
    exact ⟨x, hxc, hxs⟩
  let g (y : ℝ) := if hy : y ∈ J then (hex y hy).choose else 0
  have hg (y : ℝ) (hy : y ∈ J) : g y < c ∧ (F (atHeight (g y) y)).re = s := by
    simpa only [g, dif_pos hy] using (hex y hy).choose_spec
  have huniq (y : ℝ) (hy : y ∈ J) (x : ℝ) (hx : x ≤ c) (hxs : (F (atHeight x y)).re = s) :
      x = g y := (h.strictMono_re hy.1 hy.2).injOn hx (hg y hy).1.le (hxs.trans (hg y hy).2.symm)
  refine ⟨g, ?_, fun y hy => ⟨(hg y hy).1, (hg y hy).2, fun x hx => huniq y hy x hx⟩, ?_⟩
  · intro y hy
    change Tendsto g (𝓝[J] y) (𝓝 (g y))
    apply tendsto_order.2
    constructor
    · intro a ha
      have hac : a ≤ c := (ha.trans (hg y hy).1).le
      have hlt : (F (atHeight a y)).re < s := by
        rw [← (hg y hy).2]
        exact h.strictMono_re hy.1 hy.2 hac (hg y hy).1.le ha
      have hnear := (h.continuousAt_re_height hac hy).tendsto.eventually (gt_mem_nhds hlt)
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with y' hnear' hy'
      by_contra! hge
      have hcmp := (h.strictMono_re hy'.1 hy'.2).monotoneOn (hg y' hy').1.le hac hge
      exact hnear'.not_ge ((hg y' hy').2 ▸ hcmp)
    · intro b hb
      let u := min b c
      have huc : u ≤ c := min_le_right _ _
      have hgu : g y < u := lt_min hb (hg y hy).1
      have hlt : s < (F (atHeight u y)).re := by
        rw [← (hg y hy).2]
        exact h.strictMono_re hy.1 hy.2 (hg y hy).1.le huc hgu
      have hnear := (h.continuousAt_re_height huc hy).tendsto.eventually (lt_mem_nhds hlt)
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with y' hnear' hy'
      suffices h : g y' < u from h.trans_le (min_le_left _ _)
      by_contra! hge
      have hcmp := (h.strictMono_re hy'.1 hy'.2).monotoneOn huc (hg y' hy').1.le hge
      exact hnear'.not_ge ((hg y' hy').2 ▸ hcmp)
  · intro y₁ hy₁ y₂ hy₂ hy
    let a := atHeight (g y₁) y₁
    let b := atHeight (g y₂) y₂
    have hab : a ≠ b := by
      intro he
      exact hy.ne (by simpa [a, b] using congrArg Complex.im he)
    have hD : 0 < (dslope F a b).re := h.re_dslope_pos (hg y₁ hy₁).1.le (hg y₂ hy₂).1.le hy₁ hy₂
    have hae : (F a).re = s := (hg y₁ hy₁).2
    have hbe : (F b).re = s := (hg y₂ hy₂).2
    have hfrac : (dslope F a b).re =
        ((F b).im - (F a).im) * (y₂ - y₁) / normSq (b - a) := by
      rw [dslope_of_ne _ hab.symm, slope_def_module, smul_eq_mul, ← div_eq_inv_mul, Complex.div_re]
      simp [Complex.sub_re, Complex.sub_im, hae, hbe, a, b]
    rw [hfrac] at hD
    have hm := (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr (sub_ne_zero.mpr hab.symm))).mp hD
    change (F a).im < (F b).im
    by_contra! hn
    exact hm.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (sub_nonneg.mpr hy.le))

end FiniteJulia
