import FiniteJulia.Selection.WeldProjection
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The welded Julia ratio has real boundary values on the diameter, and
a constant upper ratio identifies the normalized Julia germ at zero. -/

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

private theorem kneser_im_zero {z : ℂ} (hz : z ∈ disk upperFixedPoint) (hi : z.im = 0) :
    (kneser z).im = 0 := by
  apply conj_eq_iff_im.mp
  exact (kneser_chart.conj_eq z hz).symm.trans (by rw [conj_eq_iff_im.mpr hi])

private theorem kneser_deriv_im_zero {z : ℂ} (hz : z ∈ disk upperFixedPoint) (hi : z.im = 0) :
    (deriv kneser z).im = 0 := by
  have hd := (kneser_chart.holo z hz).differentiableAt.hasDerivAt.conj_conj
  have hc : conj z = z := conj_eq_iff_im.mpr hi
  rw [hc] at hd
  have he : kneser =ᶠ[𝓝 z] conj ∘ kneser ∘ conj := by
    filter_upwards [(disk_open upperFixedPoint).eventually_mem hz] with v hv
    simp [Function.comp_def, kneser_chart.conj_eq v hv]
  exact conj_eq_iff_im.mp (hd.congr_of_eventuallyEq he).deriv.symm

private theorem kneser_cylinder_norm_real {z : ℂ} (hz : z ∈ disk upperFixedPoint)
    (hi : z.im = 0) : ‖cylinder kneser z‖ = 1 := by
  rw [cylinder, norm_exp]
  simp [Complex.mul_re, Complex.mul_im, kneser_im_zero hz hi]

private noncomputable def realChoice (b : Bool) (z : ℂ) : ℂ := if b then exp z else z

private theorem analyticAt_realChoice (b : Bool) (z : ℂ) : AnalyticAt ℂ (realChoice b) z := by
  cases b
  · exact analyticAt_id
  · exact analyticAt_cexp

private theorem realChoice_im_zero (b : Bool) {z : ℂ} (hi : z.im = 0) : (realChoice b z).im = 0 := by
  cases b
  · exact hi
  · change (exp z).im = 0
    rw [exp_im, hi, Real.sin_zero, mul_zero]

private theorem realChoice_deriv_im_zero (b : Bool) {z : ℂ} (hi : z.im = 0) :
    (deriv (realChoice b) z).im = 0 := by
  cases b
  · change (deriv id z : ℂ).im = 0
    rw [deriv_id, one_im]
  · change (deriv exp z).im = 0
    rw [(Complex.hasDerivAt_exp z).deriv, exp_im, hi, Real.sin_zero, mul_zero]

namespace WeldSystem

variable (s : WeldSystem)

private theorem real_chart_cylinder {x : ℂ} (hx : x ∈ weldClosed) (hi : x.im = 0) :
    ∃ b : Bool, (x = 0 → b = false) ∧ realChoice b (s.X x) ∈ disk upperFixedPoint ∧
      ∀ᶠ v in 𝓝[s.V] x, realChoice b (s.X v) ∈ upperDisk upperFixedPoint ∧
        s.Λ v = cylinder kneser (realChoice b (s.X v)) := by
  obtain ⟨b, h0, hbase, hnear⟩ := s.real_chart hx hi
  refine ⟨b, h0, hbase, ?_⟩
  filter_upwards [hnear] with v hv
  change realChoice b (s.X v) ∈ upperDisk upperFixedPoint ∧
    s.η v = firstCylinder upperFixedPoint s.g (realChoice b (s.X v)) at hv
  exact ⟨hv.1, (congrArg s.κ hv.2).trans (s.transition _ hv.1)⟩

private theorem real_choice_continuous {x : ℂ} (hx : x ∈ weldClosed) (b : Bool) :
    ContinuousWithinAt (fun w => realChoice b (s.X w)) s.V x := by
  have hXc : ContinuousWithinAt s.X s.V x :=
    (s.charts.inside.continuousOn_ball x (mem_closedBall_zero_iff.mpr hx.2)).mono
      (fun _ hw => mem_closedBall_zero_iff.mpr hw.2.1)
  exact (analyticAt_realChoice b (s.X x)).continuousAt.comp_continuousWithinAt hXc

theorem Λ_real (x : ℂ) (hx : x ∈ weldClosed) (hi : x.im = 0) :
    Tendsto (fun z => ‖s.Λ z‖) (𝓝[s.V] x) (𝓝 1) := by
  obtain ⟨b, _, hbd, hnear⟩ := s.real_chart_cylinder hx hi
  have hreal : (realChoice b (s.X x)).im = 0 := realChoice_im_zero b (s.charts.X_real hx hi)
  have hh : Tendsto (fun w => ‖cylinder kneser (realChoice b (s.X w))‖) (𝓝[s.V] x)
      (𝓝 ‖cylinder kneser (realChoice b (s.X x))‖) :=
    ((kneser_chart.cylinder_holo hbd).continuousAt.comp_continuousWithinAt
      (f := fun w => realChoice b (s.X w))
    (s.real_choice_continuous hx b)).tendsto.norm
  rw [kneser_cylinder_norm_real hbd hreal] at hh
  exact hh.congr' (hnear.mono fun _ hv => congrArg norm hv.2.symm)

private theorem ratio_of_real_chart (hΛ : AnalyticOnNhd ℂ s.Λ s.V) {G : ℂ → ℂ}
    {x : ℂ} {b : Bool}
    (hnear : ∀ᶠ v in 𝓝[s.V] x, realChoice b (s.X v) ∈ upperDisk upperFixedPoint ∧
      s.Λ v = cylinder kneser (realChoice b (s.X v))) :
    ∀ᶠ v in 𝓝[s.V] x,
      s.J G v = G v * deriv kneser (realChoice b (s.X v)) * deriv (realChoice b) (s.X v) := by
  have hNearV := eventually_eventually_nhdsWithin.mpr hnear
  filter_upwards [hnear, hNearV, eventually_mem_nhdsWithin] with v hv hve hvV
  have hX := s.Xreg (s.regular hvV)
  have hT := analyticAt_realChoice b (s.X v)
  have hTX : AnalyticAt ℂ (fun w => realChoice b (s.X w)) v := hT.comp' hX.1
  have hG : AnalyticAt ℂ (fun w => cylinder kneser (realChoice b (s.X w))) v :=
    (kneser_chart.cylinder_holo hv.1.1).comp' (f := fun w => realChoice b (s.X w)) hTX
  have hE : s.Λ =ᶠ[𝓝 v] fun w => cylinder kneser (realChoice b (s.X w)) :=
    analytic_germs_agree_of_within weldInterior_open (weldClosed_closure (s.regular hvV).1)
      (hΛ v hvV) hG ((hve.filter_mono (nhdsWithin_mono v s.sub)).mono fun _ hw => hw.2)
  have hTXd : HasDerivAt (fun w => realChoice b (s.X w))
      (deriv (realChoice b) (s.X v) * deriv s.X v) v :=
    hT.differentiableAt.hasDerivAt.comp v hX.1.differentiableAt.hasDerivAt
  have hKd : HasDerivAt (cylinder kneser)
      (deriv (cylinder kneser) (realChoice b (s.X v))) (realChoice b (s.X v)) :=
    (kneser_chart.cylinder_holo hv.1.1).differentiableAt.hasDerivAt
  have hcomp := hKd.comp v hTXd
  have hd : deriv s.Λ v = deriv (cylinder kneser) (realChoice b (s.X v)) *
      (deriv (realChoice b) (s.X v) * deriv s.X v) := by
    rw [hE.deriv_eq]
    exact hcomp.deriv
  have hturn : fullTurn ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  unfold J
  rw [hd, hv.2, kneser_chart.cylinder_deriv hv.1.1]
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero hturn (cylinder_ne_zero _ _)) hX.2)).mpr
  dsimp [fullTurn]
  ring

theorem J_real {f G : ℂ → ℂ}
    (hG : WeldField s.u s.X f G) (x : ℂ) (hx : x ∈ weldClosed) (hi : x.im = 0) :
    Tendsto (fun z => (s.J G z).im) (𝓝[s.V] x) (𝓝 0) := by
  obtain ⟨b, _, hbd, hnear⟩ := s.real_chart_cylinder hx hi
  have hform := s.ratio_of_real_chart (G := G) s.Λ_hol hnear
  have hxR := s.charts.real_regular hx hi
  have hGc := (hG.hol x hxR).continuousAt.continuousWithinAt (s := s.V)
  have hXc := (s.Xreg hxR).1.continuousAt.continuousWithinAt (s := s.V)
  have hTc : ContinuousWithinAt (fun w => deriv (realChoice b) (s.X w)) s.V x :=
    (analyticAt_realChoice b (s.X x)).deriv.continuousAt.comp_continuousWithinAt hXc
  have hAc : ContinuousWithinAt (fun w => deriv kneser (realChoice b (s.X w))) s.V x :=
    (kneser_chart.holo _ hbd).deriv.continuousAt.comp_continuousWithinAt
      (f := fun w => realChoice b (s.X w)) (s.real_choice_continuous hx b)
  have hh := ((hGc.mul hAc).mul hTc).tendsto
  have hTi := realChoice_deriv_im_zero b (s.charts.X_real hx hi)
  have hAi := kneser_deriv_im_zero hbd (realChoice_im_zero b (s.charts.X_real hx hi))
  have hGi := hG.real x hx hi
  have hzero :
      (G x * deriv kneser (realChoice b (s.X x)) * deriv (realChoice b) (s.X x)).im = 0 := by
    simp [mul_im, hTi, hAi, hGi]
  have ht := continuous_im.continuousAt.tendsto.comp hh
  rw [hzero] at ht
  exact ht.congr' (hform.mono fun _ hv => congrArg im hv.symm)

theorem eq_kneser_germ {f G : ℂ → ℂ}
    (hf : CoreJulia s.δ s.X f) (hG : WeldField s.u s.X f G) {c : ℂ}
    (hj : ∀ w ∈ weldInterior, s.J G w = c) :
    f =ᶠ[𝓝 0] P := by
  have h0T : (0 : ℂ) ∈ weldClosed := by simp [weldClosed]
  obtain ⟨b, hb, hbd, hnear⟩ := s.real_chart_cylinder h0T (by simp)
  have hb0 := hb rfl
  subst b
  have hproj := s.ratio_of_real_chart (G := G) s.Λ_hol hnear
  have h0S := s.charts.real_regular h0T (by simp)
  have hX := s.Xreg h0S
  have h0Core : (0 : ℂ) ∈ liveCore s.X :=
    Or.inl ⟨0, mem_ball_self zero_lt_one, s.charts.zero⟩
  have hX0Core : s.X 0 ∈ liveCore s.X := s.charts.zero.symm ▸ h0Core
  let H (w : ℂ) := f (s.X w) * deriv kneser (s.X w)
  have hHa : AnalyticAt ℂ H 0 :=
    ((hf.hol _ hX0Core).comp' hX.1).fun_mul
      ((kneser_chart.holo _ hbd).deriv.comp' (f := s.X) hX.1)
  have hHe : H =ᶠ[𝓝[weldInterior] (0 : ℂ)] fun _ => c := by
    filter_upwards [hproj.filter_mono (nhdsWithin_mono 0 s.sub), eventually_mem_nhdsWithin]
      with w hw hwI
    have hw' := hj w hwI
    change s.J G w = G w * deriv kneser (s.X w) * deriv id (s.X w) at hw
    rw [deriv_id, mul_one, hG.eq_interior s.unit hwI] at hw
    exact hw.symm.trans hw'
  have hH' := analytic_germs_agree_of_within weldInterior_open (weldClosed_closure h0T)
    hHa analyticAt_const hHe
  let U := {w : ℂ | H w = c}
  have hU : U ∈ 𝓝 (0 : ℂ) := hH'
  have hImg : s.X '' U ∈ 𝓝 (0 : ℂ) := by
    simpa only [s.charts.zero] using
      map_nhds_of_analytic_regular hX.1 hX.2 (Filter.image_mem_map hU)
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), f z * deriv kneser z = c := by
    filter_upwards [hImg] with z hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact hw
  have hc : deriv kneser 0 = c := by
    have h0 := he.self_of_nhds
    rwa [hf.zero, one_mul] at h0
  have h0L : (0 : ℂ) ∈ leftDomain upperFixedPoint := by
    refine ⟨?_, ?_⟩
    · change ‖(0 : ℂ)‖ < R
      rw [norm_zero]
      exact zero_lt_one.trans upperFixedPoint_spec.one_lt
    · simpa only [zero_re] using upperFixedPoint_spec.re_pos
  have hder := kneser_chart.deriv_eq h0L
  rw [exp_zero, mul_one] at hder
  have hC : c = deriv kneser 1 := hc.symm.trans hder.symm
  filter_upwards [he, (disk_open upperFixedPoint).eventually_mem h0L.1] with z hz hzD
  exact (eq_div_iff (kneser_chart.conformal z hzD)).mpr (hz.trans hC)

end WeldSystem
end FiniteJulia
