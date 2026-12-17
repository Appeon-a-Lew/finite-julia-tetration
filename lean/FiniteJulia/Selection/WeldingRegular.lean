import FiniteJulia.Tip.RegularLift
import FiniteJulia.Welding.StripLiftEnd
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Nonvanishing of the chart derivatives away from the tips. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

theorem welding_logs_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {p : ℂ}
    (hp : 0 ≤ p.im) (hp₀ : p ≠ weldingUnit δ) :
    HasDerivAt (weldingLogUpper δ p) (deriv (weldingMobius δ) p / weldingMobius δ p) p ∧
    HasDerivAt (weldingLogLower δ p) (deriv (weldingMobius δ) p / weldingMobius δ p) p := by
  obtain ⟨hu, hl, he⟩ := weldingMobius_logs hδ hπ hp hp₀
  have hm : weldingMobius δ p ≠ 0 := (weldingMobius_eq_zero_iff hδ hπ hp).not.mpr hp₀
  have hlog {f : ℂ → ℂ} (hf : AnalyticAt ℂ f p)
      (hfE : ∀ᶠ w in 𝓝 p, exp (f w) = weldingMobius δ w) :
      HasDerivAt f (deriv (weldingMobius δ) p / weldingMobius δ p) p := by
    have hd := ((Complex.hasDerivAt_exp _).comp p hf.differentiableAt.hasDerivAt)
      |>.congr_of_eventuallyEq (hfE.mono fun _ h => h.symm)
    have heq : deriv (weldingMobius δ) p / weldingMobius δ p = deriv f p := by
      rw [hd.deriv, hfE.self_of_nhds, mul_comm, mul_div_cancel_right₀ _ hm]
    rw [heq]
    exact hf.differentiableAt.hasDerivAt
  exact ⟨hlog hu (he.mono fun _ h => h.1), hlog hl (he.mono fun _ h => h.2.1)⟩

private theorem frequent_radial {p : ℂ} (hp : p ≠ 0)
    {S : Set ℝ} [NeBot (𝓝[S] (1 : ℝ))] {P : ℂ → Prop}
    (h : ∀ᶠ t : ℝ in 𝓝[S] (1 : ℝ), t ≠ 1 ∧ P ((t : ℂ) * p)) :
    ∃ᶠ w in 𝓝[≠] p, P w := by
  have hc : ContinuousAt (fun t : ℝ => (t : ℂ) * p) 1 :=
    (continuous_ofReal.mul continuous_const).continuousAt
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * p) (𝓝[S] 1) (𝓝 p) := by
    simpa only [ofReal_one, one_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ t : ℝ in 𝓝[S] 1, (t : ℂ) * p ∈ ({p} : Set ℂ)ᶜ := by
    filter_upwards [h] with t ht he
    have he' := mul_right_cancel₀ hp (show (t : ℂ) * p = 1 * p by simpa using he)
    exact ht.1 (ofReal_injective (by simpa only [ofReal_one] using he'))
  exact (tendsto_nhdsWithin_iff.mpr ⟨ht, hn⟩).frequently (h.mono fun _ h => h.2).frequently

/-- Every point of the closed upper half disk is an accumulation point
of that half disk, including its real corners. -/
theorem frequently_upper_closedDisk {p : ℂ} (hp : 0 ≤ p.im) (hn : ‖p‖ ≤ 1) :
    ∃ᶠ w in 𝓝[≠] p, 0 ≤ w.im ∧ ‖w‖ ≤ 1 := by
  by_cases hp₀ : p = 0
  · subst p
    have ht : Tendsto ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      have hc : Tendsto ofReal (𝓝[>] (0 : ℝ)) (𝓝 (ofReal 0)) :=
        continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ⟨by simpa only [ofReal_zero] using hc, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht he
      exact ht.ne' (ofReal_injective (by simpa only [ofReal_zero] using he))
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
    have ht₀ : 0 < t := ht
    have ht₁ : t < 1 := ht'
    exact ⟨by simp, by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀] using ht₁.le⟩
  · apply frequent_radial hp₀ (S := Iio 1)
    filter_upwards [eventually_mem_nhdsWithin (s := Iio (1 : ℝ)),
      nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
    have ht₀ : 0 < t := ht'
    refine ⟨ht.ne, ?_, ?_⟩
    · rw [im_ofReal_mul]
      exact mul_nonneg ht₀.le hp
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]
      simpa only [one_mul] using mul_le_mul (show t ≤ 1 from ht.le) hn (norm_nonneg _) zero_le_one

theorem frequently_upper_exterior {p : ℂ} (hp : 0 ≤ p.im) (hn : 1 ≤ ‖p‖) :
    ∃ᶠ w in 𝓝[≠] p, 0 ≤ w.im ∧ 1 < ‖w‖ := by
  have hp₀ : p ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hn)
  apply frequent_radial hp₀ (S := Ioi 1)
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))] with t ht
  have ht' : 1 < t := ht
  have ht₀ : 0 < t := zero_lt_one.trans ht'
  refine ⟨ht'.ne', ?_, ?_⟩
  · rw [im_ofReal_mul]
    exact mul_nonneg ht₀.le hp
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]
    exact ht'.trans_le (le_mul_of_one_le_right ht₀.le hn)

theorem ExteriorChart.analyticAt {Y : ℂ → ℂ} (hY : ExteriorChart Y)
    {w : ℂ} (hw : 1 < ‖w‖) : AnalyticAt ℂ Y w := by
  obtain ⟨g,hg,he⟩ := hY
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hi : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv, inv_lt_one₀ (norm_pos_iff.mpr hw₀)]
    exact hw
  have hga := (hg.differentiableOn.analyticOnNhd isOpen_ball) _ hi
  have hR : AnalyticAt ℂ (fun w => w * g w⁻¹) w :=
    analyticAt_id.fun_mul (hga.comp (analyticAt_id.inv hw₀))
  apply hR.congr
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hw)] with z hz
  exact (he z hz.le).symm

/-- Analytic functions agreeing with their conjugate reflection on the closed
disk have conjugate derivatives there, including at regular boundary points. -/
theorem deriv_conj_closedDisk {G : ℂ → ℂ} {p : ℂ}
    (hG : AnalyticAt ℂ G p) (hGc : AnalyticAt ℂ G (conj p)) (hp : ‖p‖ ≤ 1)
    (hs : ∀ w : ℂ, ‖w‖ ≤ 1 → G (conj w) = conj (G w)) :
    deriv G (conj p) = conj (deriv G p) := by
  have hf : ∃ᶠ w in 𝓝[≠] (conj p), ‖w‖ ≤ 1 := by
    rcases le_or_gt 0 (conj p).im with hi | hi
    · exact (frequently_upper_closedDisk hi (by simpa using hp)).mono fun _ h => h.2
    · have hip : 0 ≤ p.im := by rw [conj_im] at hi; linarith
      have ht := continuous_conj.continuousAt (x := p)
      have ht' : Tendsto (conj : ℂ → ℂ) (𝓝[≠] p) (𝓝[≠] (conj p)) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨ht.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [eventually_mem_nhdsWithin (s := ({p} : Set ℂ)ᶜ)] with z hz he
        exact hz ((starRingEnd ℂ).injective he)
      exact ht'.frequently ((frequently_upper_closedDisk hip hp).mono fun z hz => by simpa using hz.2)
  have hR : AnalyticAt ℂ (fun w => conj (G (conj w))) (conj p) := by
    apply analyticAt_iff_eventually_differentiableAt.mpr
    have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (conj p)) (𝓝 p) := by
      simpa only [conj_conj] using (continuous_conj.continuousAt (x := conj p)).tendsto
    filter_upwards [ht.eventually hG.eventually_analyticAt] with z hz
    simpa only [Function.comp_apply, conj_conj] using hz.differentiableAt.conj_conj
  have he := (hGc.frequently_eq_iff_eventually_eq hR).mp (hf.mono fun w hw => by rw [hs w hw, conj_conj])
  exact (hG.differentiableAt.hasDerivAt.conj_conj.congr_of_eventuallyEq he).deriv

theorem deriv_conj_exterior {Y : ℂ → ℂ} {p : ℂ}
    (hY : AnalyticAt ℂ Y p) (hp : 1 < ‖p‖)
    (hs : ∀ w : ℂ, 1 ≤ ‖w‖ → Y (conj w) = conj (Y w)) :
    deriv Y (conj p) = conj (deriv Y p) := by
  have hpc : 1 < ‖conj p‖ := by simpa using hp
  have he : Y =ᶠ[𝓝 (conj p)] conj ∘ Y ∘ conj := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hpc)] with w hw
    simp only [Function.comp_apply, hs w hw.le, conj_conj]
  exact (hY.differentiableAt.hasDerivAt.conj_conj.congr_of_eventuallyEq he).deriv

namespace LiftedCharts
variable {F X Y : ℂ → ℂ}
variable (hc : LiftedCharts (stripLiftAngle upperFixedPoint F)
  (stripLift upperFixedPoint F) X Y) (h : StripMap upperFixedPoint F)
include hc h

omit h in
theorem inner_analyticAt {p : ℂ} (hn : ‖p‖ ≤ 1)
    (hp₀ : p ≠ weldingUnit (stripLiftAngle upperFixedPoint F))
    (hp₁ : p ≠ conj (weldingUnit (stripLiftAngle upperFixedPoint F))) : AnalyticAt ℂ X p := by
  rcases hn.lt_or_eq with hlt | he
  · exact hc.inside.differentiableOn.analyticOnNhd isOpen_ball p (mem_ball_zero_iff.mpr hlt)
  · exact hc.xg p he hp₀ hp₁

theorem inner_deriv_ne {p : ℂ} (hn : ‖p‖ ≤ 1)
    (hp₀ : p ≠ weldingUnit (stripLiftAngle upperFixedPoint F))
    (hp₁ : p ≠ conj (weldingUnit (stripLiftAngle upperFixedPoint F))) : deriv X p ≠ 0 := by
  let L := upperFixedPoint
  let δ := stripLiftAngle L F
  have hδ := hc.lift.pos
  have hπ := hc.lift.lt
  have hUpper {p : ℂ} (hp : 0 ≤ p.im) (hn : ‖p‖ ≤ 1) (hp₀ : p ≠ weldingUnit δ)
      (hp₁ : p ≠ conj (weldingUnit δ)) : deriv X p ≠ 0 := by
    let P := weldingLogUpper δ p
    obtain ⟨hq, hq₀⟩ := upper_log_band hδ hπ hp hp₀ hn
    obtain ⟨f,hf,hfd,hfe⟩ := h.lift_hol_regular upperFixedPoint_spec _ hq hq₀
    have hP := (weldingMobius_logs hδ hπ hp hp₀).1
    have hPd := (welding_logs_hasDerivAt hδ hπ hp hp₀).1
    have hG : AnalyticAt ℂ (f ∘ P) p := hf.comp hP
    have he : X =ᶠ[𝓝 p] f ∘ P := by
      apply ((hc.inner_analyticAt hn hp₀ hp₁).frequently_eq_iff_eventually_eq hG).mp
      apply (frequently_upper_closedDisk hp hn).and_eventually
        ((hP.continuousAt.tendsto.eventually hfe).and (weldingLogs_diagonal hδ hπ hp hp₀) |>.filter_mono nhdsWithin_le_nhds) |>.mono
      intro w ⟨⟨hwi,hwn⟩,hw,hwd⟩
      have hd := (hwd.2 hwi).1 hwn
      have hr := (upper_log_band hδ hπ hwi hwd.1 hwn).1.1
      rw [hd] at hr
      rw [hc.xu w hwi hwn, liftUpper, if_neg hwd.1, hd]
      exact hw hr
    rw [he.deriv_eq, (hf.differentiableAt.hasDerivAt.comp p hPd).deriv]
    exact mul_ne_zero hfd (div_ne_zero (weldingMobius_deriv_ne_zero hδ hπ hp)
      ((weldingMobius_eq_zero_iff hδ hπ hp).not.mpr hp₀))
  rcases le_or_gt 0 p.im with hp | hp
  · exact hUpper hp hn hp₀ hp₁
  · have hn' : ‖conj p‖ ≤ 1 := by simpa using hn
    have hp' : 0 ≤ (conj p).im := by rw [conj_im]; exact neg_nonneg.mpr hp.le
    have hp₀' : conj p ≠ weldingUnit δ := by
      intro he
      exact hp₁ (by rw [← he, conj_conj])
    have hp₁' : conj p ≠ conj (weldingUnit δ) := fun he => hp₀ ((starRingEnd ℂ).injective he)
    have he := deriv_conj_closedDisk (hc.inner_analyticAt hn hp₀ hp₁) (hc.inner_analyticAt hn' hp₀' hp₁') hn hc.xs
    exact fun hz => hUpper hp' hn' hp₀' hp₁' (by rw [he, hz, map_zero])

theorem exterior_deriv_ne {p : ℂ} (hn : 1 < ‖p‖) : deriv Y p ≠ 0 := by
  let L := upperFixedPoint
  let δ := stripLiftAngle L F
  have hδ := hc.lift.pos
  have hπ := hc.lift.lt
  have hUpper {p : ℂ} (hp : 0 ≤ p.im) (hn : 1 < ‖p‖) : deriv Y p ≠ 0 := by
    have hp₀ : p ≠ weldingUnit δ := fun he => hn.ne (weldingUnit_norm δ ▸ he.symm ▸ rfl)
    let P := weldingLogLower δ p
    obtain ⟨hq, hq₀⟩ := lower_log_band hδ hπ hp hp₀ hn.le
    obtain ⟨f,hf,hfd,hfe⟩ := h.lift_hol_regular upperFixedPoint_spec _ hq hq₀
    have hP := (weldingMobius_logs hδ hπ hp hp₀).2.1
    have hPd := (welding_logs_hasDerivAt hδ hπ hp hp₀).2
    have hG : AnalyticAt ℂ (f ∘ P) p := hf.comp hP
    have he : Y =ᶠ[𝓝 p] f ∘ P := by
      apply ((hc.outside.analyticAt hn).frequently_eq_iff_eventually_eq hG).mp
      apply (frequently_upper_exterior hp hn.le).and_eventually
        ((hP.continuousAt.tendsto.eventually hfe).and (weldingLogs_diagonal hδ hπ hp hp₀) |>.filter_mono nhdsWithin_le_nhds) |>.mono
      intro w ⟨⟨hwi,hwn⟩,hw,hwd⟩
      have hd := (hwd.2 hwi).2 hwn.le
      have hr := (lower_log_band hδ hπ hwi hwd.1 hwn.le).1.1
      rw [hd] at hr
      rw [hc.yu w hwi hwn.le, liftLower, if_neg hwd.1, hd]
      exact hw hr
    rw [he.deriv_eq, (hf.differentiableAt.hasDerivAt.comp p hPd).deriv]
    exact mul_ne_zero hfd (div_ne_zero (weldingMobius_deriv_ne_zero hδ hπ hp)
      ((weldingMobius_eq_zero_iff hδ hπ hp).not.mpr hp₀))
  rcases le_or_gt 0 p.im with hp | hp
  · exact hUpper hp hn
  · have hn' : 1 < ‖conj p‖ := by simpa using hn
    have hp' : 0 ≤ (conj p).im := by rw [conj_im]; exact neg_nonneg.mpr hp.le
    have he := deriv_conj_exterior (hc.outside.analyticAt hn) hn hc.ys
    exact fun hz => hUpper hp' hn' (by rw [he, hz, map_zero])

end LiftedCharts
end
end FiniteJulia
