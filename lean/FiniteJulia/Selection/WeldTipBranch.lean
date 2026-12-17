import FiniteJulia.Selection.CoreTip
import FiniteJulia.Selection.WeldSets
import FiniteJulia.Kneser.AngleOrbit

/-! Behavior of the continued displacement logarithm and the Julia ratio
at the upper welding tip. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

private theorem weldTop_convex {u : ℂ} (hu : ‖u‖ = 1) : Convex ℝ (weldTop u) := by
  have hc : Convex ℝ (closedBall (0 : ℂ) 1 \ {u}) := by
    apply convex_iff_openSegment_subset.mpr
    intro x hx y hy z hz
    by_cases h : x = y
    · subst y
      rw [openSegment_same,mem_singleton_iff] at hz
      exact hz ▸ hx
    · have hi := (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset hx.1 hy.1 h hz
      rw [interior_closedBall _ one_ne_zero] at hi
      exact ⟨ball_subset_closedBall hi, fun he => by
        have he' : z = u := he
        subst z
        exact (mem_ball_zero_iff.mp hi).ne hu⟩
  have he : weldTop u = upperPlane ∩ (closedBall (0 : ℂ) 1 \ {u}) := by
    ext z
    simp [weldTop,upperPlane]
  rw [he]
  exact upperPlane_convex.inter hc

private theorem eq_constant_of_continuousOn_exp_eq_one {S : Set ℂ} (hS : IsPreconnected S)
    {f : ℂ → ℂ} (hf : ContinuousOn f S) (he : ∀ z ∈ S, exp (f z) = 1) :
    ∃ c : ℂ, ∀ z ∈ S, f z = c := by
  let F : S → ℂ := S.restrict f
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hF : Continuous F := hf.restrict
  have hE (z : S) : exp (F z) = 1 := he z z.property
  have hloc : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq F).mpr
    intro z
    have h₀ : (F z - F z).im ∈ Ioo (-Real.pi) Real.pi := by simp [Real.pi_pos]
    have ht : ContinuousAt (fun w : S => (F w - F z).im) z :=
      (continuous_im.comp (hF.sub continuous_const)).continuousAt
    filter_upwards [ht.eventually (isOpen_Ioo.mem_nhds h₀)] with w hw
    have hh := log_exp hw.1 hw.2.le
    rw [exp_sub, hE w, hE z, div_one, log_one] at hh
    exact sub_eq_zero.mp hh.symm
  obtain ⟨c,hc⟩ := hloc.exists_eq_const
  exact ⟨c, fun z hz => congrFun hc ⟨z,hz⟩⟩

private theorem weld_top_log_data {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {w : ℂ}
    (hw : w ∈ weldTop (weldingUnit δ)) :
    let q := weldingLogUpper δ w w
    q ∈ leftBand ∧ 0 ≤ q.im ∧ exp q = weldingMobius δ w ∧ q.re < 0 := by
  have he := (weldingMobius_logs hδ hπ hw.1.le hw.2.2).2.2.self_of_nhds
  have hnorm := weldingMobius_norm_lt_one hδ hπ hw.1
  rw [← he.1,norm_exp,Real.exp_lt_one_iff] at hnorm
  exact ⟨(upper_log_band hδ hπ hw.1.le hw.2.2 hw.2.1).1,(he.2.2.1 hw.2.1).1,he.1,hnorm⟩

private theorem weld_top_log_continuous {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ContinuousOn (fun w => weldingLogUpper δ w w) (weldTop (weldingUnit δ)) := by
  intro w hw
  apply ((weldingMobius_logs hδ hπ hw.1.le hw.2.2).1.continuousAt.continuousWithinAt)
    |>.congr_of_eventuallyEq_of_mem _ hw
  filter_upwards [(weldingLogs_diagonal hδ hπ hw.1.le hw.2.2).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with z hz hzT
  exact (hz.2 hzT.1.le).1 hzT.2.1

private theorem weld_top_log_re_tendsto {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    Tendsto (fun w => (weldingLogUpper δ w w).re)
      (𝓝[weldTop (weldingUnit δ)] (weldingUnit δ)) atBot := by
  let u := weldingUnit δ
  have hu : 0 < u.im := by rw [weldingUnit_im]; exact Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hW := weldingMobius_analyticAt hδ hπ hu.le
  have hW₀ : weldingMobius δ u = 0 := (weldingMobius_eq_zero_iff hδ hπ hu.le).mpr rfl
  have hnorm : Tendsto (fun w => ‖weldingMobius δ w‖) (𝓝[weldTop u] u) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hWt := hW.continuousAt.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := weldTop u))
    refine ⟨by simpa only [hW₀,norm_zero] using hWt,?_⟩
    filter_upwards [eventually_mem_nhdsWithin (s := weldTop u)] with w hw
    exact norm_pos_iff.mpr ((weldingMobius_eq_zero_iff hδ hπ hw.1.le).not.mpr hw.2.2)
  apply (Real.tendsto_log_nhdsGT_zero.comp hnorm).congr'
  filter_upwards [eventually_mem_nhdsWithin (s := weldTop u)] with w hw
  have he := (weld_top_log_data hδ hπ hw).2.2.1
  simp only [Function.comp_apply, ← he, norm_exp, Real.log_exp]

private theorem tipFrequency_mul_lambda :
    stripFrequency upperFixedPoint * tipLambda = stripFrequency tipDifferencePeriod := by
  have hd : tipDifferencePeriod ≠ 0 := fun he => by
    have h := tipDifferencePeriod_bounds.2.1
    rw [he,zero_im] at h
    norm_num at h
  unfold stripFrequency
  rw [← tipLambda_differencePeriod]
  field_simp [hd,tipLambda_ne]

namespace TipForm
variable {δ : ℝ} {Z X Y : ℂ → ℂ} (d : TipForm Z) (hc : LiftedCharts δ Z X Y)
include d hc

/-- The continued logarithmic displacement determines the same decay
exponent at the tip for any choice of the lift branch. -/
theorem liftedCylinder_tip {r g : ℂ → ℂ}
    (hr : AnalyticOnNhd ℂ r (weldClosed \ {weldingUnit δ}))
    (hrE : ∀ w ∈ weldClosed \ {weldingUnit δ}, exp (r w) = X w - upperFixedPoint)
    (hg : ContinuousAt g upperFixedPoint) :
    Tendsto (fun w => liftedCylinder upperFixedPoint g (X w) (r w))
      (𝓝[weldTop (weldingUnit δ)] (weldingUnit δ)) (𝓝 0) := by
  let u := weldingUnit δ
  let S := weldTop u
  let l := 𝓝[S] u
  let L := upperFixedPoint
  let W := weldingMobius δ
  let Q (w : ℂ) := weldingLogUpper δ w w
  let ν := stripFrequency L
  have hδ := hc.lift.pos
  have hπ := hc.lift.lt
  have hu : 0 < u.im := by rw [weldingUnit_im]; exact Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hW := weldingMobius_analyticAt hδ hπ hu.le
  have hW₀ : W u = 0 := (weldingMobius_eq_zero_iff hδ hπ hu.le).mpr rfl
  have hWt : Tendsto W l (𝓝 0) := hW₀ ▸ hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hQ := weld_top_log_continuous hδ hπ
  have hQt : Tendsto (fun w => (Q w).re) l atBot := weld_top_log_re_tendsto hδ hπ
  have hmem : ∀ᶠ w in l, w ∈ S := eventually_mem_nhdsWithin
  have hqd (w : ℂ) (hw : w ∈ S) := weld_top_log_data hδ hπ hw
  have hqB : ∀ᶠ w in l, |(Q w).im| ≤ 4 := hmem.mono fun w hw => by
    rw [abs_of_nonneg (hqd w hw).2.1]
    linarith [(hqd w hw).1.2.2,Real.pi_lt_d6]
  have hexp {κ : ℂ} (hκ : 0 < κ.re) : Tendsto (fun w => exp (κ * Q w)) l (𝓝 0) := by
    apply tendsto_def.mpr
    intro s hs
    obtain ⟨a,ha⟩ := exp_mul_left_eventually hκ (H := 4) (P := fun w => w ∈ s) hs
    filter_upwards [hQt.eventually_lt_atBot a, hqB] with w hw hwB
    exact ha (Q w) hw hwB
  let τ (w : ℂ) := exp (tipLambda * Q w) * d.g (W w)
  have hτt : Tendsto τ l (𝓝 0) := by
    simpa only [τ,zero_mul] using
      (hexp (κ := tipLambda) (by linarith [tipLambda_re.1])).mul (d.unitHol.continuousAt.tendsto.comp hWt)
  let U (w : ℂ) := d.g (W w) * dslope d.ψ 0 (τ w)
  let U₀ := d.g 0 * deriv d.ψ 0
  have hU₀ : U₀ ≠ 0 := mul_ne_zero d.unit d.reg
  have hUt : Tendsto U l (𝓝 U₀) := by
    simpa only [U,U₀,dslope_same] using (d.unitHol.continuousAt.tendsto.comp hWt).mul
      ((analyticAt_dslope d.hol 0).continuousAt.tendsto.comp hτt)
  let A (w : ℂ) := log (U w / U₀) + log U₀
  have hratio : Tendsto (fun w => U w / U₀) l (𝓝 1) := by
    simpa only [div_self hU₀] using hUt.div_const U₀
  have hAt : Tendsto A l (𝓝 (log U₀)) := by
    simpa only [A,log_one,zero_add] using
      (hratio.clog one_mem_slitPlane).add_const (log U₀)
  have hslit : ∀ᶠ w in l, U w / U₀ ∈ slitPlane :=
    hratio.eventually_mem (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
  have huTop : u ∈ weldClosed := ⟨hu.le,(weldingUnit_norm δ).le⟩
  have hXu : X u = L := hc.tip.1
  have hXt : Tendsto X l (𝓝 L) := by
    have hmemC : u ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr huTop.2
    have hcont := (hc.inside.continuousOn_ball u hmemC).mono
      (show S ⊆ closedBall (0 : ℂ) 1 from fun _ hw => mem_closedBall_zero_iff.mpr hw.2.1)
    have ht : Tendsto X l (𝓝 (X u)) := hcont
    rwa [hXu] at ht
  have hE : ∀ᶠ w in l, exp (r w) = exp (tipLambda * Q w + A w) := by
    filter_upwards [hmem,hQt.eventually_lt_atBot d.A,hslit] with w hw hwA hwS
    obtain ⟨hq, _, hqE, _⟩ := hqd w hw
    have hx : X w = d.ψ (τ w) := by
      rw [hc.xu w hw.1.le hw.2.1, liftUpper, if_neg hw.2.2]
      change Z (Q w) = _
      rw [d.chart _ hq hwA, hqE]
    have hfac : τ w * dslope d.ψ 0 (τ w) = X w - L := by
      simpa only [sub_zero,smul_eq_mul,d.base,← hx,L] using sub_smul_dslope d.ψ 0 (τ w)
    have hAn : exp (A w) = U w := by
      dsimp only [A]
      rw [exp_add,exp_log (slitPlane_ne_zero hwS), exp_log hU₀, div_mul_cancel₀ _ hU₀]
    rw [hrE w ⟨⟨hw.1.le,hw.2.1⟩,hw.2.2⟩, ← hfac,exp_add,hAn]
    dsimp only [τ,U]
    ring
  have hGana := hWt.eventually d.unitHol.eventually_analyticAt
  have hSlopeAna := hτt.eventually (analyticAt_dslope d.hol 0).eventually_analyticAt
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hGana.and (hSlopeAna.and (hslit.and hE))))
  let V := ball u ρ ∩ S
  have hVconv : Convex ℝ V := (convex_ball _ _).inter (weldTop_convex (weldingUnit_norm δ))
  have hVC : ContinuousOn W V := fun w hw =>
    (weldingMobius_analyticAt hδ hπ hw.2.1.le).continuousAt.continuousWithinAt
  have hQC : ContinuousOn Q V := hQ.mono inter_subset_right
  have hGC : ContinuousOn (fun w => d.g (W w)) V := fun w hw =>
    ((hball hw.1 hw.2).1.continuousAt.comp_continuousWithinAt (hVC w hw))
  have hτC : ContinuousOn τ V :=
    ((continuousOn_const.mul hQC).cexp).mul hGC
  have hUC : ContinuousOn U V := hGC.mul fun w hw =>
    (hball hw.1 hw.2).2.1.continuousAt.comp_continuousWithinAt (hτC w hw)
  have hAC : ContinuousOn A V := by
    intro w hw
    have hs : U w / U₀ ∈ slitPlane := (hball hw.1 hw.2).2.2.1
    have hlog : ContinuousWithinAt (fun z => log (U z / U₀)) V w :=
      (continuousAt_clog hs).comp_continuousWithinAt (f := fun z => U z / U₀)
        ((hUC w hw).div_const U₀)
    exact hlog.add continuousWithinAt_const
  have hrC : ContinuousOn r V := fun w hw =>
    (hr w ⟨⟨hw.2.1.le,hw.2.2.1⟩,hw.2.2.2⟩).continuousAt.continuousWithinAt
  let J (w : ℂ) := r w - (tipLambda * Q w + A w)
  have hJC : ContinuousOn J V := hrC.sub ((continuousOn_const.mul hQC).add hAC)
  have hJE (w : ℂ) (hw : w ∈ V) : exp (J w) = 1 := by
    dsimp only [J]
    rw [exp_sub, (hball hw.1 hw.2).2.2.2, div_self (exp_ne_zero _)]
  obtain ⟨c,hcst⟩ := eq_constant_of_continuousOn_exp_eq_one hVconv.isPreconnected hJC hJE
  have hJ : ∀ᶠ w in l, r w = tipLambda * Q w + A w + c := by
    have hbρ : ∀ᶠ w in 𝓝 u, w ∈ ball u ρ := ball_mem_nhds u hρ
    filter_upwards [hbρ.filter_mono nhdsWithin_le_nhds, hmem] with w hw hw'
    exact sub_eq_iff_eq_add'.mp (hcst w ⟨hw,hw'⟩)
  have hη₀ : Tendsto (fun w => exp (stripFrequency tipDifferencePeriod * Q w)) l (𝓝 0) :=
    hexp (by linarith [tipDifference_frequency_re])
  have hη₁ : Tendsto (fun w => exp (ν * (g (X w) + A w + c))) l (𝓝 (exp (ν * (g L + log U₀ + c)))) :=
    ((((hg.tendsto.comp hXt).add hAt).add_const c).const_mul ν).cexp
  have hη := hη₀.mul hη₁
  rw [zero_mul] at hη
  apply hη.congr'
  filter_upwards [hJ] with w hw
  rw [← exp_add]
  unfold liftedCylinder stripExp
  rw [hw]
  congr 1
  rw [← tipFrequency_mul_lambda]
  change ν * tipLambda * Q w + ν * (g (X w) + A w + c) = _
  ring

/-- Rewriting the raw band estimate through the welding Möbius map gives
a bounded Julia ratio in the upper interior chart at the tip. -/
theorem weldInterior_ratio_bound {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (liveCore X))
    (hj : ∀ z ∈ X '' ball (0 : ℂ) 1, f (exp z) = exp z * f z) {B : ℝ}
    (hb : ∀ w : ℂ, ‖w‖ < 1 → ‖edgePoly δ w‖ * ‖f (X w)‖ ^ 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝[weldInterior] (weldingUnit δ),
      ‖f (X w) / (X w - upperFixedPoint)‖ ≤ C := by
  obtain ⟨a,C,hC,hb'⟩ := d.core_tip_bounded hc hf hj hb
  refine ⟨C,hC,?_⟩
  let u := weldingUnit δ
  have hδ := hc.lift.pos
  have hπ := hc.lift.lt
  have hsub : weldInterior ⊆ weldTop u := fun w hw =>
    ⟨hw.1,hw.2.le,fun he => hw.2.ne (he ▸ weldingUnit_norm δ)⟩
  have ht := (weld_top_log_re_tendsto hδ hπ).mono_left (nhdsWithin_mono u hsub)
  filter_upwards [ht.eventually_lt_atBot (min a d.A), eventually_mem_nhdsWithin (s := weldInterior)]
    with w hwa hw
  let q := weldingLogUpper δ w w
  obtain ⟨hqb,hqi,hqE,hqr⟩ := weld_top_log_data hδ hπ (hsub hw)
  have hwi : 0 < (weldingMobius δ w).im := by
    rw [weldingMobius_im]
    have hd : w - conj u ≠ 0 := by
      intro he
      have hi := congrArg Complex.im (sub_eq_zero.mp he)
      rw [conj_im,weldingUnit_im] at hi
      linarith [hw.1, Real.sin_pos_of_pos_of_lt_pi hδ hπ]
    exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hδ hπ)
      (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hw.2 (by decide)))) (normSq_pos.mpr hd)
  rw [← hqE,exp_im] at hwi
  have hq : q ∈ openUpperBand := by
    refine ⟨hqr,hqi.lt_of_ne ?_, hqb.2.2.lt_of_ne ?_⟩
    · intro he
      rw [← he,Real.sin_zero,mul_zero] at hwi
      exact hwi.false
    · intro he
      rw [he,Real.sin_pi,mul_zero] at hwi
      exact hwi.false
  have hx : X w = d.raw q := by
    rw [hc.xu _ hw.1.le hw.2.le, liftUpper, if_neg (hsub hw).2.2]
    exact d.chart _ hqb (hwa.trans_le (min_le_right _ _))
  rw [hx,norm_div]
  by_cases hne : ‖d.raw q - upperFixedPoint‖ = 0
  · simp [hne,hC.le]
  · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (fun he => hne he.symm))).mpr
      (hb' q hq (hwa.trans_le (min_le_left _ _)))

end TipForm
end
end FiniteJulia
