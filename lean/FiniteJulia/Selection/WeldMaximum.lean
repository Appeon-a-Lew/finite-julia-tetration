import FiniteJulia.Selection.WeldSets
import Mathlib.Analysis.Complex.AbsMax

/-! A maximum-modulus argument forces the Julia ratio to be constant when
the regular upper arc can be identified with interior points. -/

open Complex Filter Function Metric Set Topology

namespace FiniteJulia

private theorem zero_in_closure_weldInterior : (0 : ℂ) ∈ closure weldInterior := by
  let f (t : ℝ) := (t : ℂ) * I
  have hfc : Continuous f := continuous_ofReal.mul continuous_const
  have hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [f, ofReal_zero, zero_mul] using
      (hfc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply mem_closure_of_tendsto hf
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
  change 0 < ((t : ℂ) * I).im ∧ ‖(t : ℂ) * I‖ < 1
  rw [mul_I_im, ofReal_re, norm_mul, norm_I, mul_one, Complex.norm_of_nonneg (le_of_lt ht)]
  exact ⟨ht, ht'⟩

private theorem test_norm (Λ J : ℂ → ℂ) (m : ℝ) (w : ℂ) :
    ‖Λ w * exp ((m : ℂ) * I * J w)‖ = ‖Λ w‖ * Real.exp (-m * (J w).im) := by
  rw [norm_mul, norm_exp]
  simp [Complex.mul_re, Complex.mul_im, neg_mul]

/-- A nonvanishing auxiliary function supplies a positive weight in the
maximum-modulus test for every real multiple of the ratio. -/
theorem weld_ratio_constant {u : ℂ} (hu : ‖u‖ = 1) (hui : 0 < u.im)
    {J Λ : ℂ → ℂ} (hJ : AnalyticOnNhd ℂ J (weldTop u))
    (hΛ : AnalyticOnNhd ℂ Λ (weldTop u)) (hne : ∀ w ∈ weldTop u, Λ w ≠ 0)
    (hΛtip : Tendsto Λ (𝓝[weldTop u] u) (𝓝 0))
    (hJtip : ∃ B : ℝ, ∀ᶠ w in 𝓝[weldTop u] u, ‖J w‖ ≤ B)
    (hΛreal : ∀ x ∈ weldClosed, x.im = 0 →
      Tendsto (fun z => ‖Λ z‖) (𝓝[weldTop u] x) (𝓝 1))
    (hJreal : ∀ x ∈ weldClosed, x.im = 0 →
      Tendsto (fun z => (J z).im) (𝓝[weldTop u] x) (𝓝 0))
    (hseam : ∀ w ∈ weldTop u, ‖w‖ = 1 →
      ∃ v ∈ weldInterior, Λ v = Λ w ∧ J v = J w) :
    ∃ c : ℂ, ∀ w ∈ weldInterior, J w = c := by
  have hUT : weldInterior ⊆ weldClosed := fun _ hw => ⟨hw.1.le, hw.2.le⟩
  have hUV : weldInterior ⊆ weldTop u :=
    fun w hw => ⟨hw.1, hw.2.le, fun he => hw.2.ne (he ▸ hu)⟩
  have huT : u ∈ weldClosed := ⟨hui.le, hu.le⟩
  have hnorm (m : ℝ) (w : ℂ) (hw : w ∈ weldInterior) :
      ‖Λ w‖ * Real.exp (-m * (J w).im) ≤ 1 := by
    let F (z : ℂ) := Λ z * exp ((m : ℂ) * I * J z)
    let M (z : ℂ) : ℝ := if z = u then 0 else if z.im = 0 then 1 else ‖F z‖
    have hMtip : M u = 0 := if_pos rfl
    have hMreal (z : ℂ) (hz : z.im = 0) : M z = 1 :=
      (if_neg (by rintro rfl; linarith)).trans (if_pos hz)
    have hMtop (z : ℂ) (hz : z ∈ weldTop u) : M z = ‖F z‖ :=
      (if_neg hz.2.2).trans (if_neg hz.1.ne')
    have hFa (z : ℂ) (hz : z ∈ weldTop u) : AnalyticAt ℂ F z :=
      (hΛ z hz).fun_mul ((analyticAt_const.fun_mul (hJ z hz)).cexp)
    have hFtip : Tendsto (fun z => ‖F z‖) (𝓝[weldTop u] u) (𝓝 0) := by
      obtain ⟨B, hB⟩ := hJtip
      let A := Real.exp (|m| * B)
      have ht := hΛtip.norm.mul_const A
      rw [norm_zero, zero_mul] at ht
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall (fun _ => norm_nonneg _))
      filter_upwards [hB] with z hz
      have he : -m * (J z).im ≤ |m| * B := calc
        _ ≤ |m| * |(J z).im| := by rw [← abs_mul, neg_mul]; exact neg_le_abs _
        _ ≤ |m| * ‖J z‖ := mul_le_mul_of_nonneg_left (abs_im_le_norm _) (abs_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      change ‖Λ z * exp ((m : ℂ) * I * J z)‖ ≤ ‖Λ z‖ * A
      rw [test_norm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (norm_nonneg _)
    have hFreal (z : ℂ) (hz : z ∈ weldClosed) (hzi : z.im = 0) :
        Tendsto (fun w => ‖F w‖) (𝓝[weldTop u] z) (𝓝 1) := by
      have ht := (hΛreal z hz hzi).mul
        (Real.continuous_exp.continuousAt.tendsto.comp ((hJreal z hz hzi).const_mul (-m)))
      rw [mul_zero, Real.exp_zero, one_mul] at ht
      apply ht.congr'
      exact Eventually.of_forall (fun w => (test_norm Λ J m w).symm)
    have hMc : ContinuousOn M weldClosed := by
      intro z hz
      by_cases hzu : z = u
      · subst z
        change Tendsto M (𝓝[weldClosed] u) (𝓝 (M u))
        rw [hMtip]
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        have hNear := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hFtip ε hε)
        have hPos : ∀ᶠ w : ℂ in 𝓝 u, 0 < w.im :=
          continuous_im.continuousAt.eventually (lt_mem_nhds hui)
        filter_upwards [hNear.filter_mono nhdsWithin_le_nhds, hPos.filter_mono nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin] with w hnear hpos hwT
        by_cases hwu : w = u
        · simpa only [hwu, hMtip, dist_self] using hε
        have hwV : w ∈ weldTop u := ⟨hpos, hwT.2, hwu⟩
        rw [hMtop w hwV]
        exact hnear hwV
      by_cases hzi : z.im = 0
      · change Tendsto M (𝓝[weldClosed] z) (𝓝 (M z))
        rw [hMreal z hzi]
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        have hNear := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (hFreal z hz hzi) ε hε)
        have hAway : ∀ᶠ w in 𝓝 z, w ≠ u := isOpen_ne.mem_nhds hzu
        filter_upwards [hNear.filter_mono nhdsWithin_le_nhds, hAway.filter_mono nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin] with w hnear hwu hwT
        by_cases hwi : w.im = 0
        · simpa only [hMreal w hwi, dist_self] using hε
        have hwV : w ∈ weldTop u := ⟨lt_of_le_of_ne hwT.1 (Ne.symm hwi), hwT.2, hwu⟩
        rw [hMtop w hwV]
        exact hnear hwV
      · have hzi' : 0 < z.im := lt_of_le_of_ne hz.1 (Ne.symm hzi)
        have hzV : z ∈ weldTop u := ⟨hzi', hz.2, hzu⟩
        have hPos : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
          continuous_im.continuousAt.eventually (lt_mem_nhds hzi')
        have hAway : ∀ᶠ w in 𝓝 z, w ≠ u := isOpen_ne.mem_nhds hzu
        apply (hFa z hzV).continuousAt.norm.continuousWithinAt.congr_of_eventuallyEq _ (hMtop z hzV)
        filter_upwards [hPos.filter_mono nhdsWithin_le_nhds, hAway.filter_mono nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin] with w hwi hwu hwT
        exact hMtop w ⟨hwi, hwT.2, hwu⟩
    obtain ⟨b, hb, hmax⟩ := weldClosed_compact.exists_isMaxOn ⟨u, huT⟩ hMc
    have hmax₁ : M b ≤ 1 := by
      by_contra! hgt
      have hbu : b ≠ u := by
        intro he
        rw [he, hMtip] at hgt
        norm_num at hgt
      have hbi : 0 < b.im := by
        rcases hb.1.eq_or_lt with he | he
        · rw [hMreal b he.symm] at hgt
          exact (lt_irrefl _ hgt).elim
        · exact he
      have hbV : b ∈ weldTop u := ⟨hbi, hb.2, hbu⟩
      have hpeak : ∃ v ∈ weldInterior, ‖F v‖ = M b := by
        rcases hb.2.lt_or_eq with hbl | hbe
        · exact ⟨b, ⟨hbi, hbl⟩, (hMtop b hbV).symm⟩
        obtain ⟨v, hv, hΛv, hJv⟩ := hseam b hbV hbe
        exact ⟨v, hv, by dsimp only [F]; rw [hΛv, hJv, hMtop b hbV]⟩
      obtain ⟨v, hv, hev⟩ := hpeak
      have hmaxU : IsMaxOn (norm ∘ F) weldInterior v := by
        intro z hz
        change ‖F z‖ ≤ ‖F v‖
        rw [← hMtop z (hUV hz), hev]
        exact hmax (hUT hz)
      have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
        weldInterior_preconnected weldInterior_open (fun z hz => (hFa z (hUV hz)).differentiableAt.differentiableWithinAt)
        hv hmaxU
      have hMaps : MapsTo M weldInterior ({M b} : Set ℝ) := by
        intro z hz
        change M z = M b
        rw [hMtop z (hUV hz), ← hev]
        exact hconst hz
      have hzeroT : (0 : ℂ) ∈ weldClosed := by simp [weldClosed]
      have hM0 := (hMc 0 hzeroT).mono hUT
      have hcl := hM0.mem_closure zero_in_closure_weldInterior hMaps
      have he : M 0 = M b := by simpa using hcl
      rw [hMreal 0 (by simp)] at he
      exact hgt.ne he
    rw [← test_norm Λ J m w, ← hMtop w (hUV hw)]
    exact (hmax (hUT hw)).trans hmax₁
  have hreal (w : ℂ) (hw : w ∈ weldInterior) : (J w).im = 0 := by
    by_contra hj
    let a := ‖Λ w‖
    have ha : 0 < a := norm_pos_iff.mpr (hne w (hUV hw))
    let m := -(Real.log a⁻¹ + 1) / (J w).im
    have he : -m * (J w).im = Real.log a⁻¹ + 1 := by dsimp [m]; field_simp
    have hbad := hnorm m w hw
    rw [he, Real.exp_add, Real.exp_log (inv_pos.mpr ha)] at hbad
    change a * (a⁻¹ * Real.exp 1) ≤ 1 at hbad
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hbad
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).not_ge hbad
  let q : ℂ := (1 / 2 : ℂ) * I
  have hq : q ∈ weldInterior := by
    have hi : q.im = 1 / 2 := by simp [q]
    have hn : ‖q‖ = 1 / 2 := by norm_num [q, norm_mul, norm_div]
    exact ⟨by rw [hi]; norm_num, by rw [hn]; norm_num⟩
  have hol : AnalyticOnNhd ℂ J weldInterior := hJ.mono hUV
  rcases hol.is_constant_or_isOpen weldInterior_preconnected with ⟨c, hc⟩ | hopen
  · exact ⟨c, hc⟩
  have hOpen := hopen weldInterior subset_rfl weldInterior_open
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds (mem_image_of_mem J hq))
  have hp : J q + ((r / 2 : ℝ) : ℂ) * I ∈ ball (J q) r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
      Complex.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  obtain ⟨z, hz, he⟩ := hball hp
  have hi := hreal z hz
  rw [he, add_im, hreal q hq, zero_add, mul_I_im, ofReal_re] at hi
  exact ((half_pos hr).ne' hi).elim

end FiniteJulia
