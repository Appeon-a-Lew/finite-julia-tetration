import FiniteJulia.Kneser.AbelChart
import FiniteJulia.Estimates.EndBounds
import FiniteJulia.Estimates.Orbit
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Conjugation carries the upper cylinder estimate to the lower end. -/
open Complex Metric Set Filter
open scoped ComplexConjugate Real Topology

namespace FiniteJulia

noncomputable section

variable {L z : ℂ} {A : ℂ → ℂ}

private theorem disk_open (L : ℂ) : IsOpen (disk L) :=
  isOpen_lt continuous_norm continuous_const

private theorem conj_mem_disk (hz : z ∈ disk L) : conj z ∈ disk L := by
  simpa [disk] using hz

private theorem AbelChart.im_ne_zero_of_conj (h : AbelChart L A)
    (hs : ∀ z ∈ disk L, A (conj z) = conj (A z))
    (hz : z ∈ disk L) (hzi : 0 < z.im) : (A z).im ≠ 0 := by
  obtain ⟨hre, hcos, hnorm⟩ := fixedPoint_bounds h.fixed h.pos h.lt
  obtain ⟨n, hn, hnr, hprev⟩ := finiteOrbit h.fixed hre hcos h.pos hnorm hz
  have horbit (k : ℕ) (hk : k ≤ n) :
      0 < (exp^[k] z).im ∧ (A (exp^[k] z)).im = (A z).im := by
    induction k with
    | zero => simpa using hzi
    | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_le hk
      obtain ⟨hki, hka⟩ := ih hkn.le
      rw [Function.iterate_succ_apply']
      constructor
      · rw [Complex.exp_im]
        apply mul_pos (Real.exp_pos _)
        apply Real.sin_pos_of_pos_of_lt_pi hki
        have him := Complex.abs_im_le_norm (exp^[k] z)
        linarith [(hprev k hkn).1, le_abs_self (exp^[k] z).im, Real.pi_pos]
      · rw [h.translate _ (hprev k hkn)]
        simpa using hka
  obtain ⟨hni, hna⟩ := horbit n le_rfl
  let w := exp^[n] z
  intro hzA
  have hwA : (A w).im = 0 := hna.trans hzA
  have hc : A (conj w) = A w := by
    rw [hs w hn]
    apply Complex.ext <;> simp [hwA]
  have hEq : cylinder A (conj w) = cylinder A w := by simp only [cylinder, hc]
  have hw : conj w = w := h.single ⟨conj_mem_disk hn, by simpa using hnr⟩ ⟨hn, hnr⟩ hEq
  have hwIm := congrArg Complex.im hw
  rw [Complex.conj_im] at hwIm
  change 0 < w.im at hni
  linarith

/-- The real normalization forces the Abel coordinate to point upwards
at some real point between zero and one. -/
private theorem AbelChart.exists_im_pos_of_conj (h : AbelChart L A)
    (hs : ∀ z ∈ disk L, A (conj z) = conj (A z)) :
    ∃ z ∈ disk L, 0 < z.im ∧ 0 < (A z).im := by
  let f (t : ℝ) := (A (t : ℂ)).re
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) ∈ disk L := by
    change ‖(t : ℂ)‖ < ‖L‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans_lt h.toUpperFixed.one_lt
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (deriv A (t : ℂ)).re t :=
    (h.holo t (hmem t ht)).differentiableAt.hasDerivAt.real_of_complex
  have h0 : f 0 = -1 := by
    have hleft : (0 : ℂ) ∈ leftDomain L := ⟨by simpa using zero_lt_one.trans h.toUpperFixed.one_lt,
      by simpa using h.toUpperFixed.re_pos⟩
    have hh := congrArg Complex.re (h.translate 0 hleft)
    simp [h.normal] at hh
    simpa only [f, ofReal_zero] using (show (A 0).re = -1 by linarith)
  have h1 : f 1 = 0 := by simp [f, h.normal]
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope f zero_lt_one
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
  have hcz := hmem c ⟨hc.1.le, hc.2.le⟩
  have hcre : (deriv A (c : ℂ)).re = 1 := by
    rw [← (hf c ⟨hc.1.le, hc.2.le⟩).deriv, hcd, h0, h1]
    norm_num
  let path (t : ℂ) := (c : ℂ) + I * t
  have hpath : HasDerivAt path I (0 : ℂ) := by
    simpa [path] using ((hasDerivAt_id (0 : ℂ)).const_mul I).const_add (c : ℂ)
  have hAd : HasDerivAt A (deriv A (c : ℂ)) (path 0) := by
    simpa [path] using (h.holo c hcz).differentiableAt.hasDerivAt
  have hF : HasDerivAt (fun t => -I * A (path t)) (deriv A (c : ℂ)) (0 : ℂ) := by
    have hm : -I * (deriv A (c : ℂ) * I) = deriv A (c : ℂ) := by
      calc
        _ = -(I * I) * deriv A (c : ℂ) := by ring
        _ = _ := by simp
    simpa only [Function.comp_def, hm] using (hAd.comp 0 hpath).const_mul (-I)
  have hFr : HasDerivAt (fun t : ℝ => (A (path (t : ℂ))).im) 1 0 := by
    simpa [Complex.mul_re, hcre] using hF.real_of_complex (z := 0)
  have him0 : (A (path (0 : ℂ))).im = 0 := by
    have hh := congrArg Complex.im (hs c hcz)
    simp at hh
    simp only [path, mul_zero, add_zero]
    linarith
  have hp : Tendsto (fun t : ℝ => path (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (path 0)) := by
    simpa only [ofReal_zero] using ((show Continuous (fun t : ℝ => path (t : ℂ)) by
      unfold path
      fun_prop).continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  have hpathmem : path 0 ∈ disk L := by simpa [path] using hcz
  have hins := hp.eventually ((disk_open L).mem_nhds hpathmem)
  have hgood : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      path t ∈ disk L ∧ 0 < (path t).im ∧ 0 < (A (path t)).im := by
    filter_upwards [hins, eventually_mem_nhdsWithin, hFr.tendsto_slope_zero_right.eventually
      (Ioi_mem_nhds zero_lt_one)] with t ht (htpos : 0 < t) hpos
    have hpos' : 0 < t⁻¹ * (A (path t)).im := by
      simpa only [mem_Ioi, zero_add, ofReal_zero, him0, sub_zero, smul_eq_mul] using hpos
    exact ⟨ht, by simpa [path] using htpos, pos_of_mul_pos_right hpos' (inv_nonneg.mpr htpos.le)⟩
  obtain ⟨t, ht, hti, htA⟩ := hgood.exists
  exact ⟨path t, ht, hti, htA⟩

/-- A conjugation-symmetric Abel chart sends the upper half of its disk
to the upper half-plane. -/
theorem AbelChart.im_pos_of_conj (h : AbelChart L A)
    (hs : ∀ z ∈ disk L, A (conj z) = conj (A z))
    (hz : z ∈ disk L) (hzi : 0 < z.im) : 0 < (A z).im := by
  obtain ⟨w, hw, hwi, hwA⟩ := h.exists_im_pos_of_conj hs
  let S := disk L ∩ {x : ℂ | 0 < x.im}
  have hdisk : Convex ℝ (disk L) := by
    simpa only [disk, ← mem_ball_zero_iff] using convex_ball (0 : ℂ) ‖L‖
  have hS : IsPreconnected S := (hdisk.inter
    (convex_halfSpace_gt ⟨Complex.add_im, Complex.smul_im⟩ 0)).isPreconnected
  have hcont : ContinuousOn (fun z => (A z).im) S :=
    continuous_im.comp_continuousOn (fun x hx => (h.holo x hx.1).continuousAt.continuousWithinAt)
  by_contra! he
  obtain ⟨u, hu, huA⟩ := hS.intermediate_value (show z ∈ S from ⟨hz, hzi⟩)
    (show w ∈ S from ⟨hw, hwi⟩) hcont (show (0 : ℝ) ∈ Icc (A z).im (A w).im from ⟨he, hwA.le⟩)
  exact h.im_ne_zero_of_conj hs hu.1 hu.2 huA

private theorem cylinder_norm_formula (A : ℂ → ℂ) (z : ℂ) :
    ‖cylinder A z‖ = Real.exp (-(2 * π * (A z).im)) := by
  rw [cylinder, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem AbelChart.cylinder_le_one_of_conj (h : AbelChart L A)
    (hs : ∀ z ∈ disk L, A (conj z) = conj (A z))
    (hz : z ∈ disk L) (hzi : 0 < z.im) : ‖cylinder A z‖ ≤ 1 := by
  rw [cylinder_norm_formula, Real.exp_le_one_iff]
  have := h.im_pos_of_conj hs hz hzi
  exact neg_nonpos.mpr (by positivity)

theorem AbelChart.cylinder_bounded_upper_of_conj (h : AbelChart L A)
    (hs : ∀ z ∈ disk L, A (conj z) = conj (A z)) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[disk L] L, ‖cylinder A z‖ ≤ C := by
  refine ⟨1, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, (continuous_im.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := disk L))).eventually (Ioi_mem_nhds h.pos)]
    with z hz hzi
  exact h.cylinder_le_one_of_conj hs hz hzi

private theorem AbelChart.deriv_conj (h : AbelChart L A)
    (hs : ∀ z ∈ disk L, A (conj z) = conj (A z))
    (hz : z ∈ disk L) : deriv A (conj z) = conj (deriv A z) := by
  have hd := (h.holo z hz).differentiableAt.hasDerivAt.conj_conj
  have he : A =ᶠ[𝓝 (conj z)] conj ∘ A ∘ conj := by
    filter_upwards [(disk_open L).eventually_mem (conj_mem_disk hz)] with w hw
    simp [Function.comp_def, hs w hw]
  exact (hd.congr_of_eventuallyEq he).deriv

/-- Conjugation transfers the upper-end power bounds to the inverse
cylinder at the lower end. -/
theorem AbelChart.endBounds_of_conj (h : AbelChart L A)
    (hs : ∀ z ∈ disk L, A (conj z) = conj (A z))
    (hu : SmallEnd L A (cylinder A) L) : EndBounds L A := by
  refine ⟨hu, ?_⟩
  obtain ⟨C, hC, hu⟩ := hu
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝[disk L] (conj L)) (𝓝[disk L] L) := by
    have hcont : ContinuousWithinAt (conj : ℂ → ℂ) (disk L) (conj L) :=
      continuous_conj.continuousAt.continuousWithinAt
    simpa only [conj_conj] using hcont.tendsto_nhdsWithin (fun _ hw => conj_mem_disk hw)
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht.eventually hu, eventually_mem_nhdsWithin] with z hz hzd
  have hdist : ‖conj z - L‖ = ‖z - conj L‖ := by
    rw [← norm_conj (conj z - L)]
    simp
  have hder : ‖deriv A (conj z)‖ = ‖deriv A z‖ := by
    rw [h.deriv_conj hs hzd, norm_conj]
  have hW : ‖cylinder A (conj z)‖ = ‖(cylinder A)⁻¹ z‖ := by
    simp [cylinder_norm_formula, hs z hzd, ← Real.exp_neg]
  simpa only [hdist, hder, hW] using hz

end

end FiniteJulia
