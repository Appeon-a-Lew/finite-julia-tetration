import FiniteJulia.Kneser.Puncture
import FiniteJulia.Kneser.TipOmission
import FiniteJulia.Kneser.UnitBoundary

/-! Uniformization of the upper half of the exponential cylinder.
The tip is moved to zero and the norm tends to one at every real point. -/
open Complex Metric Set Filter Topology
open scoped Real
namespace FiniteJulia
noncomputable section

structure PuncturedDiskChart (L : ℂ) (F : ℂ → ℂ) : Prop extends CapEmbedding L F where
  bound : ∀ z ∈ upperDisk L, ‖F z‖ < 1
  nonzero : ∀ z ∈ upperDisk L, F z ≠ 0
  onto : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → ∃ z ∈ upperDisk L, F z = w
  tip : Tendsto F (𝓝[upperDisk L] L) (𝓝 0)

variable {L : ℂ} {A F : ℂ → ℂ}

theorem UpperFixed.uniformization (h : UpperFixed L) : ∃ F, PuncturedDiskChart L F := by
  obtain ⟨p,F,hF⟩ := h.extremal
  obtain ⟨c,hc,ht⟩ := hF.toNormalizedEmbedding.tip_limit
  have he := hF.toCapEmbedding.shift hF.bound hc
  have hlim : Tendsto (fun z => diskShift c (F z)) (𝓝[upperDisk L] L) (𝓝 0) := by
    simpa only [diskShift_self,Function.comp_def] using
      ((diskShift_analyticAt hc hc.le).continuousAt.tendsto.comp ht)
  refine ⟨_,he,fun z hz => diskShift_norm_lt_one hc (hF.bound z hz),
    he.tip_omitted hlim,?_,hlim⟩
  intro w hw hw₀
  obtain ⟨a,ha,rfl⟩ := diskShift_surjOn hc (mem_ball_zero_iff.mpr hw)
  have hne : a ≠ c := by rintro rfl; simp at hw₀
  obtain ⟨z,hz,heq⟩ := hF.surjective_off_tip hc ht (mem_ball_zero_iff.mp ha) hne
  exact ⟨z,hz,congrArg (diskShift c) heq⟩

theorem PuncturedDiskChart.real_norm (h : PuncturedDiskChart L F)
    (x : ℝ) (hx : |x| < ‖L‖) :
    Tendsto (fun z => ‖F z‖) (𝓝[upperPlane] (x : ℂ)) (𝓝 1) :=
  h.toCapEmbedding.tendsto_norm_real h.bound h.nonzero h.onto h.tip x hx

lemma PuncturedDiskChart.congr (h : PuncturedDiskChart L F)
    (he : EqOn A F (upperDisk L)) : PuncturedDiskChart L A := by
  have ha : AnalyticOnNhd ℂ A (upperDisk L) := by
    intro z hz
    have hg : A =ᶠ[𝓝 z] F :=
      ((upperDisk_open L).eventually_mem hz).mono fun _ hw => he hw
    exact (h.hol z hz).congr hg.symm
  refine ⟨⟨⟨h.toUpperFixed,ha,?_⟩,?_⟩,?_,?_,?_,?_⟩
  · intro z hz
    rw [he (h.toUpperFixed.exp_upperDisk hz),h.per _ hz,he (upperLeft_subset _ hz)]
  · intro x hx y hy heq
    rw [he hx.1,he hy.1] at heq
    exact h.single hx hy heq
  · intro z hz
    rw [he hz]
    exact h.bound z hz
  · intro z hz
    rw [he hz]
    exact h.nonzero z hz
  · intro w hw hw₀
    obtain ⟨z,hz,heq⟩ := h.onto w hw hw₀
    exact ⟨z,hz,(he hz).trans heq⟩
  · exact h.tip.congr' (eventually_mem_nhdsWithin.mono fun z hz => (he hz).symm)

lemma log_cylinder_norm (A : ℂ → ℂ) (z : ℂ) :
    (A z).im = -(Real.log ‖cylinder A z‖) / (2 * π) := by
  rw [cylinder,norm_exp,Real.log_exp]
  simp only [mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,re_ofNat,im_ofNat]
  field_simp
  ring

/-- Lift the punctured-disk mapping back to the upper half-plane. -/
theorem UpperFixed.upper_abel (h : UpperFixed L) :
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A (upperDisk L) ∧ PuncturedDiskChart L (cylinder A) ∧
      (∀ z ∈ upperDisk L, 0 < (A z).im) ∧
      (∀ x : ℝ, |x| < ‖L‖ → Tendsto (fun z => (A z).im) (𝓝[upperPlane] (x : ℂ)) (𝓝 0)) := by
  obtain ⟨F,hF⟩ := h.uniformization
  obtain ⟨g,hg,he⟩ := h.exists_analytic_log_upperDisk hF.hol hF.nonzero
  let A := fun z => g z / (2 * π * I)
  have hn : (2 * (π : ℂ) * I) ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hC : PuncturedDiskChart L (cylinder A) := by
    apply hF.congr
    intro z hz
    rw [cylinder,show A z = _ from rfl,mul_div_cancel₀ _ hn,he z hz]
  refine ⟨A,fun z hz => (hg z hz).fun_div analyticAt_const hn,hC,?_,?_⟩
  · intro z hz
    rw [log_cylinder_norm]
    exact div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (hC.nonzero z hz))
      (hC.bound z hz))) (by positivity)
  · intro x hx
    have ht := (((hC.real_norm x hx).log one_ne_zero).neg).div_const (2 * π)
    rw [Real.log_one,neg_zero,zero_div] at ht
    exact ht.congr fun z => (log_cylinder_norm A z).symm

end
end FiniteJulia
