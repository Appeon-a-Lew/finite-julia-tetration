import FiniteJulia.Selection.WeldingBranch
import FiniteJulia.Selection.WeldingRealOrder
import FiniteJulia.Selection.WeldingUpperGeometry
import FiniteJulia.Selection.StripRealContact
import FiniteJulia.Selection.FirstCylinder

/-! The lift near the real diameter agrees with the first cylinder after
at most one forward exponential step. -/

open Complex Filter Metric Set Topology

namespace FiniteJulia

theorem UpperFixed.displacementLog_eq_principal_of_im_lt {L z : ℂ} (hL : UpperFixed L)
    (hz : z ∈ disk L) (hzi : z.im < L.im) :
    displacementLog L z = log (z - L) := by
  let D := disk L ∩ {w : ℂ | w.im < L.im}
  have hD : IsOpen D := (disk_open L).inter (isOpen_lt continuous_im continuous_const)
  have hDp : IsPreconnected D := ((disk_convex L).inter
    (convex_halfSpace_lt ⟨Complex.add_im, Complex.smul_im⟩ L.im)).isPreconnected
  have h0 : (0 : ℂ) ∈ D := by
    refine ⟨?_, ?_⟩
    · change ‖(0 : ℂ)‖ < ‖L‖
      rw [norm_zero]
      exact zero_lt_one.trans hL.one_lt
    · simpa only [zero_im] using hL.pos
  have hne (w : ℂ) (hw : w ∈ D) : (w - L).im < 0 := by
    rw [sub_im]
    exact sub_neg.mpr hw.2
  have hhol : AnalyticOnNhd ℂ (fun w => log (w - L)) D := fun w hw =>
    (analyticAt_id.fun_sub analyticAt_const).clog (mem_slitPlane_iff.mpr (Or.inr (hne w hw).ne))
  have he0 : displacementLog L 0 = log ((0 : ℂ) - L) := by
    simp only [displacementLog, zero_sub, div_self (neg_ne_zero.mpr hL.ne_zero'), log_one, zero_add]
  apply eqOn_of_exp_eq hD hDp (fun w hw => hL.displacement_hol hw.1) hhol h0 he0 ?_ ⟨hz, hzi⟩
  intro w hw
  rw [hL.displacement_exp hw.1, exp_log]
  exact fun h => (hne w hw).ne (by rw [h, zero_im])

private theorem UpperFixed.principal_displacement_exp_step {L z : ℂ} (hL : UpperFixed L)
    (hz : 0 < z.im) (hzπ : z.im < Real.pi) (hzL : z.im < L.im)
    (heU : 0 < (exp z).im) (heL : (exp z).im < L.im) :
    log (z - L) = log (exp z - L) + logSlope L (exp z) := by
  have hp : (z - L).im < 0 := by rw [sub_im]; exact sub_neg.mpr hzL
  have hq : (exp z - L).im < 0 := by rw [sub_im]; exact sub_neg.mpr heL
  have hp₀ : z - L ≠ 0 := fun h => hp.ne (by rw [h, zero_im])
  have hq₀ : exp z - L ≠ 0 := fun h => hq.ne (by rw [h, zero_im])
  have hsl : exp z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr heU.ne')
  have hs := hL.exp_logSlope_mul_sub heU.le hsl
  rw [log_exp (by linarith [Real.pi_pos]) hzπ.le] at hs
  have he : exp (log (z - L)) = exp (log (exp z - L) + logSlope L (exp z)) := by
    rw [exp_add, exp_log hp₀, exp_log hq₀, mul_comm, hs]
  have hpi := neg_pi_lt_log_im (z - L)
  have hqi := neg_pi_lt_log_im (exp z - L)
  have hp' : (log (z - L)).im < 0 := by rw [log_im]; exact arg_neg_iff.mpr hp
  have hq' : (log (exp z - L)).im < 0 := by rw [log_im]; exact arg_neg_iff.mpr hq
  have hsi := hL.logSlope_im heU.le hsl
  apply eq_of_exp_eq_of_im_sub_bounds he
  · rw [add_im]; linarith only [hpi, hq', hsi.2, Real.pi_pos]
  · rw [add_im]; linarith only [hp', hqi, hsi.1]

/-- A forward exponential step preserves the cylinder when the displacement
logarithms differ by the logarithm of the divided slope. -/
theorem AngularLift.liftedCylinder_forward {L z t s : ℂ} {χ g : ℂ → ℂ}
    (h : AngularLift L χ g) (hz : 0 < z.im) (hzπ : z.im < Real.pi)
    (heU : 0 < (exp z).im)
    (ht : t = s + logSlope L (exp z)) :
    liftedCylinder L g z t = liftedCylinder L g (exp z) s := by
  have hs := h.step (exp z) heU
  rw [log_exp (by linarith [Real.pi_pos]) hzπ.le] at hs
  have he : g (exp z) + s = g z + t + L := by
    rw [hs, ht, logSlope]
    ring
  have hfreq : stripFrequency L * L = 2 * (Real.pi : ℂ) * I :=
    div_mul_cancel₀ _ h.toUpperFixed.ne_zero'
  simp only [liftedCylinder, stripExp, he, mul_add, exp_add, hfreq,
    exp_two_pi_mul_I, mul_one]

/-- Near the real diameter the lifted cylinder value has a representative
in the upper norm disk, using at most one exponential step. -/
theorem LiftedCharts.real_projection {F X Y r χ g : ℂ → ℂ}
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    (hF : StripMap upperFixedPoint F)
    (hr : WeldingBranch (weldingUnit (stripLiftAngle upperFixedPoint F)) X r)
    (hχ : AngularLift upperFixedPoint χ g) {w : ℂ}
    (hw : w ∈ weldClosed) (hwi : w.im = 0) :
    ∃ b : Bool, (w = 0 → b = false) ∧
      let T := fun z : ℂ => if b then exp z else z
      T (X w) ∈ disk upperFixedPoint ∧
      ∀ᶠ v in 𝓝[weldTop (weldingUnit (stripLiftAngle upperFixedPoint F))] w,
        T (X v) ∈ upperDisk upperFixedPoint ∧
        liftedCylinder upperFixedPoint g (X v) (r v) =
          firstCylinder upperFixedPoint g (T (X v)) := by
  let L := upperFixedPoint
  let δ := stripLiftAngle L F
  let u := weldingUnit δ
  let V := weldTop u
  have hL : UpperFixed L := upperFixedPoint_spec
  have hwU : w ≠ u := by
    intro he
    have hu : 0 < u.im := by
      rw [show u = weldingUnit δ from rfl, weldingUnit_im]
      exact Real.sin_pos_of_pos_of_lt_pi hc.lift.pos hc.lift.lt
    rw [he] at hwi
    linarith
  have hXwi : (X w).im = 0 := by
    rw [hc.xu w hwi.ge hw.2]
    exact hc.lift.upper_real hwi hw.2
  have hwr : (w.re : ℂ) = w := conj_eq_iff_re.mp (conj_eq_iff_im.mpr hwi)
  have hXwr : ((X w).re : ℂ) = X w := conj_eq_iff_re.mp (conj_eq_iff_im.mpr hXwi)
  have hwrI : w.re ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp ((abs_re_le_norm w).trans hw.2)
  have hXw_upper : (X w).re < ‖L‖ := by
    have hmono := (hc.real_strictMono hF).monotoneOn hwrI (by simp) hwrI.2
    rw [hwr, ofReal_one] at hmono
    exact hmono.trans_lt ((re_le_norm _).trans_lt (hc.real_upper_endpoint_norm_lt hF))
  have hclosed : V ⊆ closedBall (0 : ℂ) 1 := fun _ hz => mem_closedBall_zero_iff.mpr hz.2.1
  have hXc : ContinuousWithinAt X V w :=
    (hc.inside.continuousOn_ball w (mem_closedBall_zero_iff.mpr hw.2)).mono hclosed
  have hEc : ContinuousWithinAt (fun z => exp (X z)) V w :=
    continuous_exp.continuousAt.comp_continuousWithinAt hXc
  have hEwi : (exp (X w)).im = 0 := by rw [exp_im, hXwi, Real.sin_zero, mul_zero]
  have hXlow : ∀ᶠ v in 𝓝[V] w, (X v).im < L.im :=
    (continuous_im.continuousAt.tendsto.comp hXc.tendsto).eventually
      (gt_mem_nhds (show (X w).im < L.im by rw [hXwi]; exact hL.pos))
  have hElow : ∀ᶠ v in 𝓝[V] w, (exp (X v)).im < L.im :=
    (continuous_im.continuousAt.tendsto.comp hEc.tendsto).eventually
      (gt_mem_nhds (show (exp (X w)).im < L.im by rw [hEwi]; exact hL.pos))
  have hlog : ∀ᶠ v in 𝓝[V] w, r v = log (X v - L) := by
    have hra := hr.hol w ⟨hw, hwU⟩
    have hwlog : r w = log (X w - L) := hr.real w hw hwi
    have hlow : -Real.pi < (r w).im := by rw [hwlog]; exact neg_pi_lt_log_im _
    have hhigh : (r w).im < Real.pi := by
      rw [hwlog, log_im]
      have hneg : (X w - L).arg < 0 := by
        apply arg_neg_iff.mpr
        rw [sub_im, hXwi]
        exact sub_neg.mpr hL.pos
      exact hneg.trans Real.pi_pos
    have hnear := (continuous_im.continuousAt.comp hra.continuousAt).eventually_mem
      (Ioo_mem_nhds hlow hhigh)
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin (s := V)]
      with v hv hvV
    have he := hr.lift v ⟨⟨hvV.1.le, hvV.2.1⟩, hvV.2.2⟩
    exact (log_exp hv.1 hv.2.le).symm.trans (congrArg log he)
  have hGeom : ∀ᶠ v in 𝓝[V] w,
      0 < (X v).im ∧ (X v).im < Real.pi ∧ X v ≠ L ∧ 0 < (exp (X v)).im :=
    eventually_mem_nhdsWithin.mono fun v hv => hc.upper_geometry hF hv.1 hv.2.1 hv.2.2
  by_cases hXw_lower : -‖L‖ < (X w).re
  · have hXd : X w ∈ disk L := by
      change ‖X w‖ < ‖L‖
      rw [← hXwr, norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hXw_lower, hXw_upper⟩
    have hXnear := hXc.tendsto.eventually_mem ((disk_open L).mem_nhds hXd)
    refine ⟨false, fun _ => rfl, hXd, ?_⟩
    filter_upwards [hXnear, hXlow, hGeom, hlog] with v hv hvL hvg hvr
    refine ⟨⟨hv, hvg.1⟩, ?_⟩
    change liftedCylinder L g (X v) (r v) = firstCylinder L g (X v)
    rw [firstCylinder, hL.displacementLog_eq_principal_of_im_lt hv hvL, hvr]
  · have hw0 : w ≠ 0 := by
      rintro rfl
      rw [hc.zero, zero_re] at hXw_lower
      exact hXw_lower (neg_lt_zero.mpr (zero_lt_one.trans hL.one_lt))
    have hEd : exp (X w) ∈ disk L := by
      change ‖exp (X w)‖ < ‖L‖
      rw [norm_exp]
      have hwrneg : (X w).re ≤ 0 :=
        (le_of_not_gt hXw_lower).trans (neg_nonpos.mpr (norm_nonneg _))
      exact (Real.exp_le_one_iff.mpr hwrneg).trans_lt hL.one_lt
    have hEnear := hEc.tendsto.eventually_mem ((disk_open L).mem_nhds hEd)
    refine ⟨true, fun he => (hw0 he).elim, hEd, ?_⟩
    filter_upwards [hEnear, hXlow, hElow, hGeom, hlog] with v hv hvX hvE hvg hvr
    refine ⟨⟨hv, hvg.2.2.2⟩, ?_⟩
    change liftedCylinder L g (X v) (r v) = firstCylinder L g (exp (X v))
    rw [firstCylinder, hL.displacementLog_eq_principal_of_im_lt hv hvE]
    exact hχ.liftedCylinder_forward hvg.1 hvg.2.1 hvg.2.2.2 (hvr.trans
      (hL.principal_displacement_exp_step hvg.1 hvg.2.1 hvX hvg.2.2.2 hvE))

end FiniteJulia
