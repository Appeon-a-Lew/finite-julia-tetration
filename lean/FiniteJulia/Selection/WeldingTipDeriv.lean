import FiniteJulia.Tip.LiftNormalForm
import FiniteJulia.Selection.WeldingRegular

/-! The analytic unit in the lifted normal form controls both chart
derivatives at each tip. -/

namespace FiniteJulia
open Complex Filter Set Topology
open scoped ComplexConjugate
noncomputable section

private theorem exp_mul_tip_tendsto {ι : Type*} {l : Filter ι} {q : ι → ℂ} {κ : ℂ}
    (hκ : 0 < κ.re) (hRe : Tendsto (fun w => (q w).re) l atBot)
    (hband : ∀ᶠ w in l, q w ∈ leftBand) :
    Tendsto (fun w => exp (κ * q w)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_exp]
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot.mpr
  intro a
  filter_upwards [tendsto_atBot.mp (hRe.const_mul_atBot hκ) (a - |κ.im| * Real.pi), hband]
    with w hw hb
  have hm : |κ.im * (q w).im| ≤ |κ.im| * Real.pi := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hb.2.1, hb.2.2⟩) (abs_nonneg _)
  rw [mul_re]
  linarith [neg_le_abs (κ.im * (q w).im)]

private theorem tip_model_derivative {A W P g ψ : ℂ → ℂ} {κ w : ℂ}
    (hA : AnalyticAt ℂ A w) (hW : AnalyticAt ℂ W w) (hP : AnalyticAt ℂ P w)
    (hPd : HasDerivAt P (deriv W w / W w) w) (hWn : W w ≠ 0)
    (hg : AnalyticAt ℂ g (W w))
    (hψ : AnalyticAt ℂ ψ (exp (κ * P w) * g (W w)))
    (he : ∃ᶠ v in 𝓝[≠] w, A v = ψ (exp (κ * P v) * g (W v))) :
    deriv A w = deriv ψ (exp (κ * P w) * g (W w)) *
      (exp (κ * P w) / W w) * deriv W w * (κ * g (W w) + W w * deriv g (W w)) := by
  let R (v : ℂ) := exp (κ * P v) * g (W v)
  have hE : AnalyticAt ℂ (fun v => exp (κ * P v)) w :=
    analyticAt_cexp.comp' (analyticAt_const.fun_mul hP)
  have hR : AnalyticAt ℂ R w := hE.fun_mul (hg.comp' hW)
  have hEr := (Complex.hasDerivAt_exp _).comp w (hPd.const_mul κ)
  have hgr := hg.differentiableAt.hasDerivAt.comp w hW.differentiableAt.hasDerivAt
  have hψr : HasDerivAt (fun v => ψ (R v))
      (deriv ψ (R w) * (exp (κ * P w) * (κ * (deriv W w / W w)) * g (W w) +
        exp (κ * P w) * (deriv g (W w) * deriv W w))) w :=
    hψ.differentiableAt.hasDerivAt.comp w (hEr.mul hgr)
  have hψR : AnalyticAt ℂ (fun v => ψ (R v)) w := hψ.comp' (f := R) hR
  have heq : A =ᶠ[𝓝 w] (fun v => ψ (R v)) := (hA.frequently_eq_iff_eventually_eq hψR).mp he
  rw [heq.deriv_eq, hψr.deriv]
  dsimp only [R]
  field_simp

private theorem tip_inverse_derivative_limit {l : Filter ℂ} {p : ℂ}
    {A W q g ψ : ℂ → ℂ} {κ : ℂ} {a : ℝ}
    (hl : l ≤ 𝓝 p) (hW : AnalyticAt ℂ W p) (hW₀ : W p = 0) (hWd : deriv W p ≠ 0)
    (hκ₀ : 0 < κ.re) (hκ₁ : κ.re < 1)
    (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 ≠ 0) (hψ : AnalyticAt ℂ ψ 0) (hψ₀ : deriv ψ 0 ≠ 0)
    (hq : ∀ᶠ w in l, q w ∈ leftBand ∧ exp (q w) = W w)
    (hmodel : ∀ᶠ w in l, (q w).re < a → AnalyticAt ℂ g (W w) →
      AnalyticAt ℂ ψ (exp (κ * q w) * g (W w)) →
      deriv A w = deriv ψ (exp (κ * q w) * g (W w)) *
        (exp (κ * q w) / W w) * deriv W w * (κ * g (W w) + W w * deriv g (W w))) :
    Tendsto (fun w => (deriv A w)⁻¹) l (𝓝 0) := by
  have hWlim : Tendsto W l (𝓝 0) := hW₀ ▸ hW.continuousAt.tendsto.mono_left hl
  have hWnorm : Tendsto (fun w => ‖W w‖) l (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [norm_zero] using hWlim.norm, ?_⟩
    exact hq.mono fun w hw => norm_pos_iff.mpr (hw.2 ▸ exp_ne_zero _)
  have hqRe : Tendsto (fun w => (q w).re) l atBot := by
    apply (Real.tendsto_log_nhdsGT_zero.comp hWnorm).congr'
    filter_upwards [hq] with w hw
    simp only [Function.comp_apply, ← hw.2, norm_exp, Real.log_exp]
  have hE : Tendsto (fun w => exp (κ * q w)) l (𝓝 0) :=
    exp_mul_tip_tendsto hκ₀ hqRe (hq.mono fun _ h => h.1)
  have hgW := hg.continuousAt.tendsto.comp hWlim
  let R (w : ℂ) := exp (κ * q w) * g (W w)
  have hR : Tendsto R l (𝓝 0) := by simpa only [R, zero_mul] using hE.mul hgW
  have hrec : Tendsto (fun w => exp ((1 - κ) * q w)) l (𝓝 0) :=
    exp_mul_tip_tendsto (by simp only [sub_re, one_re]; linarith) hqRe (hq.mono fun _ h => h.1)
  have hψlim : Tendsto (fun w => (deriv ψ (R w))⁻¹) l (𝓝 (deriv ψ 0)⁻¹) :=
    (hψ.deriv.continuousAt.tendsto.comp hR).inv₀ hψ₀
  have hWdlim : Tendsto (fun w => (deriv W w)⁻¹) l (𝓝 (deriv W p)⁻¹) :=
    (hW.deriv.continuousAt.tendsto.mono_left hl).inv₀ hWd
  have hκne : κ ≠ 0 := fun h => hκ₀.ne' (h ▸ zero_re)
  have hglim : Tendsto (fun w => (κ * g (W w) + W w * deriv g (W w))⁻¹) l (𝓝 (κ * g 0)⁻¹) := by
    have ht := (hgW.const_mul κ).add (hWlim.mul (hg.deriv.continuousAt.tendsto.comp hWlim))
    simpa only [zero_mul, add_zero] using
      (ht.inv₀ (by simpa only [zero_mul, add_zero] using mul_ne_zero hκne hg₀))
  have ht := ((hψlim.mul hrec).mul hWdlim).mul hglim
  simp only [mul_zero, zero_mul] at ht
  apply ht.congr'
  have hcut : ∀ᶠ w in l, (q w).re < a :=
    (tendsto_atBot.mp hqRe (a - 1)).mono fun _ hw => by linarith
  filter_upwards [hq, hmodel, hcut, hWlim.eventually hg.eventually_analyticAt,
    hR.eventually hψ.eventually_analyticAt] with w hw hd hwa hgw hψw
  have hdiv : (exp (κ * q w) / W w)⁻¹ = exp ((1 - κ) * q w) := by
    rw [inv_div, ← hw.2, ← exp_sub]
    congr 1
    ring
  rw [hd hwa hgw hψw, mul_inv_rev, mul_inv_rev, mul_inv_rev, hdiv]
  change (deriv ψ (R w))⁻¹ * exp ((1 - κ) * q w) * (deriv W w)⁻¹ *
      (κ * g (W w) + W w * deriv g (W w))⁻¹ = _
  ring

private theorem tip_comp_frequently {Z A W P g ψ : ℂ → ℂ} {w κ : ℂ} {a : ℝ}
    {S : Set ℂ} (hP : AnalyticAt ℂ P w) (hcut : (P w).re < a)
    (hfreq : ∃ᶠ v in 𝓝[≠] w, v ∈ S)
    (hpatch : ∀ᶠ v in 𝓝 w, v ∈ S → A v = Z (P v) ∧ P v ∈ leftBand ∧ exp (P v) = W v)
    (hf : ∀ q ∈ leftBand, q.re < a → Z q = ψ (exp (κ * q) * g (exp q))) :
    ∃ᶠ v in 𝓝[≠] w, A v = ψ (exp (κ * P v) * g (W v)) := by
  have hnear : ∀ᶠ v in 𝓝 w, (P v).re < a :=
    (continuous_re.continuousAt.comp hP.continuousAt).eventually (gt_mem_nhds hcut)
  exact (hfreq.and_eventually ((hpatch.and hnear).filter_mono nhdsWithin_le_nhds)).mono
    fun v ⟨hv, hp, hvc⟩ => by
      obtain ⟨he, hb, hw⟩ := hp hv
      rw [he, hf _ hb hvc, hw]

namespace LiftedCharts
variable {F X Y : ℂ → ℂ}
variable (hc : LiftedCharts (stripLiftAngle upperFixedPoint F)
  (stripLift upperFixedPoint F) X Y) (h : StripMap upperFixedPoint F)
include hc h

theorem upper_tip_inverse_derivs :
    let p := weldingUnit (stripLiftAngle upperFixedPoint F)
    Tendsto (fun w => (deriv X w)⁻¹) (𝓝[{w : ℂ | ‖w‖ ≤ 1 ∧ w ≠ p}] p) (𝓝 0) ∧
    Tendsto (fun w => (deriv Y w)⁻¹) (𝓝[{w : ℂ | 1 < ‖w‖}] p) (𝓝 0) := by
  let L := upperFixedPoint
  let δ := stripLiftAngle L F
  let κ := (stripGamma L)⁻¹
  let p := weldingUnit δ
  let W := weldingMobius δ
  let Z := stripLift L F
  have hδ := hc.lift.pos
  have hπ := hc.lift.lt
  have hp : 0 < p.im := by
    rw [weldingUnit_im]
    exact Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hp₁ : p ≠ conj p := by
    intro he
    have hie := congrArg Complex.im he
    rw [conj_im] at hie
    linarith
  have haW := weldingMobius_analyticAt hδ hπ hp.le
  have hW₀ : W p = 0 := (weldingMobius_eq_zero_iff hδ hπ hp.le).mpr rfl
  have hWd := weldingMobius_deriv_ne_zero hδ hπ hp.le
  have hκ₀ : 0 < κ.re := by
    change 0 < ((stripGamma L)⁻¹).re
    rw [stripGamma_inv_re, sub_pos, div_lt_one Real.two_pi_pos]
    linarith [upperFixedPoint_spec.lt, Real.pi_pos]
  have hκ₁ : κ.re < 1 := by
    change ((stripGamma L)⁻¹).re < 1
    rw [stripGamma_inv_re]
    linarith [div_pos upperFixedPoint_spec.pos Real.two_pi_pos]
  obtain ⟨ψ,g,a,hψ,hψL,hψd,_,hg,hg₀,hform⟩ := h.stripLift_normal_form upperFixedPoint_spec
  let Sx := {w : ℂ | ‖w‖ ≤ 1 ∧ w ≠ p}
  let Sy := {w : ℂ | 1 < ‖w‖}
  have hnear : ∀ᶠ w in 𝓝 p, 0 ≤ w.im ∧ w ≠ conj p :=
    ((continuous_im.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ h => h.le).and
      (isOpen_ne.mem_nhds hp₁)
  have hxnear : ∀ᶠ w in 𝓝[Sx] p, 0 ≤ w.im ∧ ‖w‖ ≤ 1 ∧ w ≠ p ∧ w ≠ conj p := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin (s := Sx)]
      with w hnear hw
    exact ⟨hnear.1, hw.1, hw.2, hnear.2⟩
  have hynear : ∀ᶠ w in 𝓝[Sy] p, 0 ≤ w.im ∧ 1 < ‖w‖ ∧ w ≠ p := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin (s := Sy)]
      with w hnear hw
    have hw' : 1 < ‖w‖ := hw
    exact ⟨hnear.1, hw', fun he => hw'.ne (by rw [he]; exact (weldingUnit_norm δ).symm)⟩
  let qx (w : ℂ) := weldingLogUpper δ w w
  let qy (w : ℂ) := weldingLogLower δ w w
  change Tendsto _ (𝓝[Sx] p) _ ∧ Tendsto _ (𝓝[Sy] p) _
  constructor
  · apply tip_inverse_derivative_limit (q := qx) (a := a) nhdsWithin_le_nhds
      haW hW₀ hWd hκ₀ hκ₁ hg hg₀ hψ hψd
    · filter_upwards [hxnear] with w ⟨hwi,hwn,hwnp,hwnc⟩
      exact ⟨(upper_log_band hδ hπ hwi hwnp hwn).1,
        (weldingMobius_logs hδ hπ hwi hwnp).2.2.self_of_nhds.1⟩
    · filter_upwards [hxnear] with w ⟨hwi,hwn,hwnp,hwnc⟩ hwa hgw hψw
      let P := weldingLogUpper δ w
      have hwa : (P w).re < a := hwa
      have hP := (weldingMobius_logs hδ hπ hwi hwnp).1
      have hPd := (welding_logs_hasDerivAt hδ hπ hwi hwnp).1
      have hf : ∃ᶠ v in 𝓝[≠] w, X v = ψ (exp (κ * P v) * g (W v)) := by
        apply tip_comp_frequently (Z := Z) hP hwa (frequently_upper_closedDisk hwi hwn) _ hform
        filter_upwards [weldingLogs_diagonal hδ hπ hwi hwnp,
          (weldingMobius_logs hδ hπ hwi hwnp).2.2] with v hv hlog hvS
        have he := (hv.2 hvS.1).1 hvS.2
        rw [hc.xu _ hvS.1 hvS.2, liftUpper, if_neg hv.1, he]
        exact ⟨rfl, he ▸ (upper_log_band hδ hπ hvS.1 hv.1 hvS.2).1, hlog.1⟩
      exact tip_model_derivative (P := P) (hc.inner_analyticAt hwn hwnp hwnc)
        (weldingMobius_analyticAt hδ hπ hwi) hP hPd
        ((weldingMobius_eq_zero_iff hδ hπ hwi).not.mpr hwnp) hgw hψw hf
  · apply tip_inverse_derivative_limit (q := qy) (a := a) nhdsWithin_le_nhds
      haW hW₀ hWd hκ₀ hκ₁ hg hg₀ hψ hψd
    · filter_upwards [hynear] with w ⟨hwi,hwn,hwnp⟩
      exact ⟨(lower_log_band hδ hπ hwi hwnp hwn.le).1,
        (weldingMobius_logs hδ hπ hwi hwnp).2.2.self_of_nhds.2.1⟩
    · filter_upwards [hynear] with w ⟨hwi,hwn,hwnp⟩ hwa hgw hψw
      let P := weldingLogLower δ w
      have hwa : (P w).re < a := hwa
      have hP := (weldingMobius_logs hδ hπ hwi hwnp).2.1
      have hPd := (welding_logs_hasDerivAt hδ hπ hwi hwnp).2
      have hf : ∃ᶠ v in 𝓝[≠] w, Y v = ψ (exp (κ * P v) * g (W v)) := by
        apply tip_comp_frequently (Z := Z) hP hwa (frequently_upper_exterior hwi hwn.le) _ hform
        filter_upwards [weldingLogs_diagonal hδ hπ hwi hwnp,
          (weldingMobius_logs hδ hπ hwi hwnp).2.2] with v hv hlog hvS
        have he := (hv.2 hvS.1).2 hvS.2.le
        rw [hc.yu _ hvS.1 hvS.2.le, liftLower, if_neg hv.1, he]
        exact ⟨rfl, he ▸ (lower_log_band hδ hπ hvS.1 hv.1 hvS.2.le).1, hlog.2.1⟩
      exact tip_model_derivative (P := P) (hc.outside.analyticAt hwn)
        (weldingMobius_analyticAt hδ hπ hwi) hP hPd
        ((weldingMobius_eq_zero_iff hδ hπ hwi).not.mpr hwnp) hgw hψw hf

end LiftedCharts
end
end FiniteJulia
