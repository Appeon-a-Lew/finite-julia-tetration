import FiniteJulia.Strip.SeamComplex

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

/-- The width of the strip in the tip coordinate. -/
noncomputable def stripWidth (L : ℂ) : ℝ := 2 * Real.pi - L.im

/-- The principal angle of the derivative of the holomorphic seam transition. -/
noncomputable def seamAngle (L z : ℂ) : ℝ := (log (deriv (seamC L.im) z)).im

theorem UpperFixed.stripWidth_pos {L : ℂ} (h : UpperFixed L) : 0 < stripWidth L := by
  unfold stripWidth
  linarith [h.lt, Real.pi_pos]

theorem seamT_strictMono {b : ℝ} (hb : 0 < b) (hbπ : b < Real.pi) :
    StrictMono (seamT b) :=
  strictMono_of_deriv_pos (fun x => seamT_deriv_pos hb hbπ x)

theorem UpperFixed.seamAngle_ofReal {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    seamAngle L (x : ℂ) = 0 := by
  have hbπ : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  rw [seamAngle, h.seamC_deriv_ofReal, ← ofReal_log (seamT_deriv_pos h.pos hbπ x).le, ofReal_im]

/-- A disk on which the holomorphic seam transition preserves the local sides
of the seams, with a derivative admitting the principal logarithm. -/
structure SeamPatch (L p : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  inj : InjOn (seamC L.im) (ball p r)
  hol : AnalyticOnNhd ℂ (seamC L.im) (ball p r)
  der : ∀ z ∈ ball p r, deriv (seamC L.im) z ∈ slitPlane
  im_pos : ∀ z ∈ ball p r, 0 < (seamC L.im z).im ↔ 0 < z.im
  im_neg : ∀ z ∈ ball p r, (seamC L.im z).im < 0 ↔ z.im < 0
  re_neg : ∀ z ∈ ball p r, (seamC L.im z).re < 0 ↔ z.re < 0
  small : ∀ z ∈ ball p r, |z.im| < stripWidth L / 3 ∧ |(seamC L.im z).im| < stripWidth L / 3

private theorem sign_of_slope_error {a t s : ℝ} (ha : 0 < a)
    (h : |t - a * s| ≤ (a / 2) * |s|) :
    (0 < t ↔ 0 < s) ∧ (t < 0 ↔ s < 0) := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [abs_of_neg hs] at h
    have ht : t < 0 := by
      nlinarith [(abs_le.mp h).2, mul_neg_of_pos_of_neg ha hs]
    simp [hs, ht, hs.not_gt, ht.not_gt]
  · have ht : t = 0 := by simpa using h
    simp [ht]
  · rw [abs_of_pos hs] at h
    have ht : 0 < t := by
      nlinarith [(abs_le.mp h).1, mul_pos ha hs]
    simp [hs, ht, hs.not_gt, ht.not_gt]

private theorem seam_re_conditions {L : ℂ} (h : UpperFixed L) (x : ℝ) (hx : x ≤ 0) :
    ∀ᶠ z in 𝓝 (x : ℂ),
      (x = 0 → seamC L.im (-conj z) = -conj (seamC L.im z)) ∧
      (x < 0 → z.re < 0 ∧ (seamC L.im z).re < 0) := by
  rcases hx.lt_or_eq with hx | rfl
  · have hT : seamT L.im x < 0 := by
      have hπ : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
      simpa only [seamT_zero] using seamT_strictMono h.pos hπ hx
    have hpre : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), z.re < 0 :=
      continuous_re.continuousAt.eventually (gt_mem_nhds (by simpa only [ofReal_re] using hx))
    have hpost : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), (seamC L.im z).re < 0 :=
      (continuous_re.continuousAt.comp (h.seamC_analyticAt x).continuousAt).eventually
        (gt_mem_nhds (by simpa only [Function.comp_apply, h.seamC_ofReal, ofReal_re] using hT))
    exact (hpre.and hpost).mono fun _ hz => ⟨fun hn => (hx.ne hn).elim, fun _ => hz⟩
  · rw [ofReal_zero]
    exact h.seamC_neg_conj.mono fun _ hz => ⟨fun _ => hz, fun hn => (lt_irrefl _ hn).elim⟩

/-- At every nonpositive real point, the straight seam has a holomorphic
neighborhood where the transition preserves the required sides and strip bounds. -/
theorem UpperFixed.seamPatch {L : ℂ} (h : UpperFixed L) (x : ℝ) (hx : x ≤ 0) :
    ∃ r, SeamPatch L (x : ℂ) r := by
  let f := seamC L.im
  let a := deriv (seamT L.im) x
  have hbπ : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  have ha : 0 < a := seamT_deriv_pos h.pos hbπ x
  have hD : deriv f (x : ℂ) = (a : ℂ) := h.seamC_deriv_ofReal x
  have hax : AnalyticAt ℂ f (x : ℂ) := h.seamC_analyticAt x
  have hnear : ∀ᶠ z in 𝓝 (x : ℂ), ‖deriv f z - (a : ℂ)‖ < a / 2 := by
    have hc : ContinuousAt (fun z : ℂ => ‖deriv f z - (a : ℂ)‖) (x : ℂ) :=
      (hax.deriv.continuousAt.sub continuousAt_const).norm
    have hcenter : ‖deriv f (x : ℂ) - (a : ℂ)‖ < a / 2 := by
      rw [hD, sub_self, norm_zero]
      positivity
    exact hc.eventually (gt_mem_nhds hcenter)
  have hd : 0 < stripWidth L / 3 := by linarith [h.stripWidth_pos]
  have hzsmall : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), |z.im| < stripWidth L / 3 :=
    continuous_im.continuousAt.abs.eventually (gt_mem_nhds (by simpa only [ofReal_im, abs_zero] using hd))
  have hfsmall : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), |(f z).im| < stripWidth L / 3 := by
    have hfim : (f (x : ℂ)).im = 0 := by simp only [f, h.seamC_ofReal, ofReal_im]
    have hc : ContinuousAt (fun z : ℂ => |(f z).im|) (x : ℂ) :=
      (continuous_im.continuousAt.comp hax.continuousAt).abs
    have hcenter : |(f (x : ℂ)).im| < stripWidth L / 3 := by rwa [hfim, abs_zero]
    exact hc.eventually (gt_mem_nhds hcenter)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hax.eventually_analyticAt.and (hnear.and
      ((seam_re_conditions h x hx).and (hzsmall.and hfsmall))))
  have hhol : AnalyticOnNhd ℂ f (ball (x : ℂ) r) := fun _ hz => (hball hz).1
  let E (z : ℂ) := f z - (a : ℂ) * z
  have hE (z : ℂ) (hz : z ∈ ball (x : ℂ) r) :
      HasDerivAt E (deriv f z - (a : ℂ)) z := by
    simpa only [E, mul_one] using
      ((hhol z hz).differentiableAt.hasDerivAt.sub ((hasDerivAt_id z).const_mul (a : ℂ)))
  have hest {z w : ℂ} (hz : z ∈ ball (x : ℂ) r) (hw : w ∈ ball (x : ℂ) r) :
      ‖f z - f w - (a : ℂ) * (z - w)‖ ≤ (a / 2) * ‖z - w‖ := by
    have he := (convex_ball (x : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hE z hz).hasDerivWithinAt) (fun _ hz => (hball hz).2.1.le) hw hz
    convert he using 2
    dsimp [E]
    ring
  have him {z : ℂ} (hz : z ∈ ball (x : ℂ) r) :
      (0 < (f z).im ↔ 0 < z.im) ∧ ((f z).im < 0 ↔ z.im < 0) := by
    let w : ℂ := z.re
    have hw : w ∈ ball (x : ℂ) r := by
      rw [mem_ball, dist_eq_norm, show w = (z.re : ℂ) from rfl, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      exact (by simpa only [sub_re, ofReal_re] using abs_re_le_norm (z - (x : ℂ)) :
        |z.re - x| ≤ ‖z - (x : ℂ)‖).trans_lt (by simpa only [mem_ball, dist_eq_norm] using hz)
    have hnorm : ‖z - w‖ = |z.im| := by
      have he : z - w = (z.im : ℂ) * I := by
        apply Complex.ext <;> simp [w, mul_re, mul_im]
      rw [he, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    have hfw : (f w).im = 0 := by simp only [f, w, h.seamC_ofReal, ofReal_im]
    have hwi : w.im = 0 := ofReal_im _
    apply sign_of_slope_error ha
    simpa only [sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      hfw, hwi, sub_zero, hnorm] using
      (abs_im_le_norm (f z - f w - (a : ℂ) * (z - w))).trans (hest hz hw)
  refine ⟨r, hr, ?_, hhol, ?_, fun _ hz => (him hz).1, fun _ hz => (him hz).2, ?_, ?_⟩
  · intro z hz w hw he
    change f z = f w at he
    by_contra hne
    have hh := hest hz hw
    rw [he, sub_self, zero_sub, norm_neg, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha] at hh
    nlinarith [mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  · intro z hz
    have hd := (abs_re_le_norm (deriv f z - (a : ℂ))).trans_lt (hball hz).2.1
    rw [sub_re, ofReal_re] at hd
    exact mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_lt.mp hd).1]))
  · intro z hz
    rcases hx.lt_or_eq with hn | hzero
    · have hh := (hball hz).2.2.1.2 hn
      exact ⟨fun _ => hh.1, fun _ => hh.2⟩
    have hxz : (x : ℂ) = 0 := by rw [hzero, ofReal_zero]
    let w : ℂ := (z.im : ℂ) * I
    have hw : w ∈ ball (x : ℂ) r := by
      rw [hxz, mem_ball_zero_iff, show w = (z.im : ℂ) * I from rfl,
        norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
      exact (abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp (hxz ▸ hz))
    have hwfix : -conj w = w := by apply Complex.ext <;> simp [w, mul_re, mul_im]
    have hfw : (f w).re = 0 := by
      have he := congrArg Complex.re ((hball hw).2.2.1.1 hzero)
      change (f (-conj w)).re = (-conj (f w)).re at he
      rw [hwfix, neg_re, conj_re] at he
      linarith
    have hnorm : ‖z - w‖ = |z.re| := by
      have he : z - w = (z.re : ℂ) := by
        apply Complex.ext <;> simp [w, mul_re, mul_im]
      rw [he, norm_real, Real.norm_eq_abs]
    have hwr : w.re = 0 := by simp [w, mul_re]
    have hh : |(f z).re - a * z.re| ≤ (a / 2) * |z.re| := by
      simpa only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hfw, hwr, hnorm] using
        (abs_re_le_norm (f z - f w - (a : ℂ) * (z - w))).trans (hest hz hw)
    exact (sign_of_slope_error ha hh).2
  · intro z hz
    exact (hball hz).2.2.2

end FiniteJulia
