import FiniteJulia.Kneser.WeakReflection

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

namespace FiniteJulia
noncomputable section

private theorem disk_eq_ball_at_zero (L : ℂ) : disk L = ball 0 ‖L‖ := by
  ext z
  exact mem_ball_zero_iff.symm

private theorem upperPlane_nhdsWithin_neBot {z : ℂ} (hz : 0 ≤ z.im) :
    NeBot (𝓝[upperPlane] z) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, upperPlane, Complex.closure_setOf_lt_im]
  exact hz

private theorem upper_real_germ {L : ℂ} {A : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ A (upperDisk L))
    (hi : ∀ x : ℝ, |x| < ‖L‖ → Tendsto (fun z : ℂ => (A z).im)
      (𝓝[upperPlane] (x : ℂ)) (𝓝 0)) {x : ℝ} (hx : |x| < ‖L‖) :
    ∃ r > 0, ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball (x : ℂ) r) ∧
      EqOn G A (ball (x : ℂ) r ∩ upperPlane) := by
  let δ := ‖L‖ - |x|
  have hδ : 0 < δ := sub_pos.mpr hx
  have hball : ball (x : ℂ) δ ⊆ disk L := by
    intro z hz
    have h := norm_add_le (z - (x : ℂ)) (x : ℂ)
    rw [sub_add_cancel, norm_real, Real.norm_eq_abs] at h
    have hz' : ‖z - (x : ℂ)‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hz
    exact h.trans_lt (by dsimp only [δ] at hz'; linarith)
  let f (z : ℂ) := -I * A z
  have hhol : AnalyticOnNhd ℂ f (upperHalfBall x δ) := fun z hz =>
    analyticAt_const.fun_mul (ha z ⟨hball hz.1, hz.2⟩)
  have hlim' (y : ℝ) (hy : |y - x| < δ) : Tendsto (fun z : ℂ => (f z).re)
      (𝓝[upperPlane] (y : ℂ)) (𝓝 0) := by
    have hyB : (y : ℂ) ∈ ball (x : ℂ) δ := by
      rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, norm_real, Real.norm_eq_abs]
    have hyD : |y| < ‖L‖ := by simpa only [disk, mem_setOf_eq, norm_real, Real.norm_eq_abs] using hball hyB
    simpa only [f, Complex.mul_re, Complex.neg_re, Complex.neg_im, I_re, I_im, neg_zero, zero_mul,
      neg_one_mul, zero_sub, neg_neg] using hi y hyD
  obtain ⟨F, hFa, hF⟩ := weak_schwarzReflection hδ hhol hlim'
  let G (z : ℂ) := I * F z
  have hGa : AnalyticAt ℂ G (x : ℂ) := analyticAt_const.fun_mul hFa
  have hG : ∀ᶠ z in 𝓝[upperPlane] (x : ℂ), G z = A z := by
    filter_upwards [hF] with z hz
    rw [show G z = I * F z from rfl, hz, show f z = -I * A z from rfl,
      ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hN : {z | AnalyticAt ℂ G z ∧ (z ∈ upperPlane → G z = A z)} ∈ 𝓝 (x : ℂ) := by
    filter_upwards [hGa.eventually_analyticAt, eventually_nhdsWithin_iff.mp hG] with z hza hze
    exact ⟨hza, hze⟩
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp hN
  exact ⟨r, hr, G, fun z hz => (hR hz).1, fun z hz => (hR hz.1).2 hz.2⟩

/-- Reflect a holomorphic function from the upper half of the fixed point disk when its imaginary
part tends to zero at every point on the real diameter. -/
theorem UpperFixed.reflect_disk {L : ℂ} (_h : UpperFixed L) {A : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ A (upperDisk L))
    (hi : ∀ x : ℝ, |x| < ‖L‖ → Tendsto (fun z : ℂ => (A z).im)
      (𝓝[upperPlane] (x : ℂ)) (𝓝 0)) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B (disk L) ∧
      (∀ z ∈ disk L, B (conj z) = conj (B z)) ∧ EqOn B A (upperDisk L) := by
  classical
  let C (z : ℂ) := if z ∈ upperPlane then A z else limUnder (𝓝[upperPlane] z) A
  let U := disk L ∩ {z : ℂ | 0 ≤ z.im}
  have hEqUpper : EqOn C A (upperDisk L) := fun z hz => if_pos hz.2
  have hboundary (x : ℝ) (hx : |x| < ‖L‖) :
      ContinuousWithinAt C U (x : ℂ) ∧ (C x).im = 0 := by
    obtain ⟨r, hr, G, hGa, hEq⟩ := upper_real_germ ha hi hx
    have hLim (z : ℂ) (hz : z ∈ ball (x : ℂ) r) : Tendsto A (𝓝[upperPlane] z) (𝓝 (G z)) := by
      apply ((hGa z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz), eventually_mem_nhdsWithin]
        with v hvB hvU
      exact hEq ⟨hvB, hvU⟩
    have hlocal (z : ℂ) (hz : z ∈ ball (x : ℂ) r) (hzim : 0 ≤ z.im) : C z = G z := by
      by_cases hzU : z ∈ upperPlane
      · exact (if_pos hzU).trans (hEq ⟨hz, hzU⟩).symm
      · haveI := upperPlane_nhdsWithin_neBot hzim
        exact (if_neg hzU).trans (hLim z hz).limUnder_eq
    have hxU : (x : ℂ) ∈ U := ⟨by simpa only [disk, mem_setOf_eq, norm_real, Real.norm_eq_abs] using hx,
      by simp⟩
    have hxB := mem_ball_self (x := (x : ℂ)) hr
    have hxEq : C x = G x := hlocal _ hxB (by simp)
    constructor
    · apply (hGa _ hxB).continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hxU
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hr), eventually_mem_nhdsWithin]
        with v hvB hvU
      exact hlocal v hvB hvU.2
    · haveI := upperPlane_nhdsWithin_neBot (show 0 ≤ (x : ℂ).im by simp)
      have hImag := Complex.continuous_im.continuousAt.tendsto.comp (hLim _ hxB)
      exact (congrArg Complex.im hxEq).trans (tendsto_nhds_unique hImag (hi x hx))
  have hC : ContinuousOn C U := by
    intro z hz
    by_cases hp : z ∈ upperPlane
    · apply ContinuousAt.continuousWithinAt
      apply (ha z ⟨hz.1, hp⟩).continuousAt.congr_of_eventuallyEq
      filter_upwards [isOpen_upperPlane.mem_nhds hp] with w hw
      exact if_pos hw
    · have hzim : z.im = 0 := le_antisymm (le_of_not_gt hp) hz.2
      lift z to ℝ using hzim
      have hzD : |z| < ‖L‖ := by
        simpa only [disk, mem_setOf_eq, norm_real, Real.norm_eq_abs] using hz.1
      exact (hboundary z hzD).1
  have hReal (z : ℂ) (hz : z ∈ disk L) (hzim : z.im = 0) : (C z).im = 0 := by
    lift z to ℝ using hzim
    have hzD : |z| < ‖L‖ := by simpa only [disk, mem_setOf_eq, norm_real, Real.norm_eq_abs] using hz
    exact (hboundary z hzD).2
  have hHol : DifferentiableOn ℂ C (upperDisk L) := ha.differentiableOn.congr (fun _ hz => hEqUpper hz)
  have hB : AnalyticOnNhd ℂ (realReflection C) (disk L) := by
    rw [disk_eq_ball_at_zero]
    apply schwarzReflection_analyticOnNhd (a := 0)
    · simpa only [upperDisk, disk_eq_ball_at_zero, Complex.ofReal_zero, upperPlane] using hHol
    · simpa only [U, disk_eq_ball_at_zero, Complex.ofReal_zero] using hC
    · simpa only [disk_eq_ball_at_zero, Complex.ofReal_zero] using hReal
  refine ⟨realReflection C, hB, ?_, ?_⟩
  · intro z hz
    rcases lt_trichotomy z.im 0 with hlo | hzero | hhi
    · have hcz : 0 ≤ (conj z).im := by simpa using hlo.le
      simp only [realReflection, if_pos hcz, if_neg (not_le_of_gt hlo), conj_conj]
    · rw [Complex.conj_eq_iff_im.mpr hzero]
      simp only [realReflection, if_pos hzero.ge]
      exact (Complex.conj_eq_iff_im.mpr (hReal z hz hzero)).symm
    · have hcz : ¬0 ≤ (conj z).im := by simpa using hhi
      simp only [realReflection, if_pos hhi.le, if_neg hcz, conj_conj]
  · intro z hz
    exact (show realReflection C z = C z from if_pos (show 0 < z.im from hz.2).le).trans (hEqUpper hz)

end
end FiniteJulia
