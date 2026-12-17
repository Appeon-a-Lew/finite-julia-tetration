import FiniteJulia.Estimates.Conditional
import FiniteJulia.Kneser.Uniformization
import Mathlib.Analysis.NormedSpace.Connected

open Complex Filter Function Metric Set
open scoped Topology ComplexConjugate

namespace FiniteJulia

private def puncturedUnitDisk : Set ℂ := {w | ‖w‖ < 1 ∧ w ≠ 0}

private theorem puncturedUnitDisk_isPreconnected : IsPreconnected puncturedUnitDisk := by
  let f (p : ℝ × ℂ) := p.1 • p.2
  have hf : Continuous f := continuous_fst.smul continuous_snd
  have hRank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hConn := isConnected_Ioo (show (0 : ℝ) < 1 by norm_num)
  have hSphere := isConnected_sphere hRank (0 : ℂ) (r := 1) zero_le_one
  have he : f '' (Ioo 0 1 ×ˢ sphere 0 1) = puncturedUnitDisk := by
    ext z
    constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      have hu' := mem_sphere_zero_iff_norm.mp hu
      have hnorm : ‖f (r, u)‖ = r := by
        rw [show f (r, u) = r • u from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hu', mul_one]
      refine ⟨?_, norm_pos_iff.mp ?_⟩
      · rw [hnorm]
        exact hr.2
      · rw [hnorm]
        exact hr.1
    · rintro ⟨hz, hz₀⟩
      have hzPos := norm_pos_iff.mpr hz₀
      let u := ‖z‖⁻¹ • z
      have hu : u ∈ sphere 0 1 := by
        rw [mem_sphere_zero_iff_norm, show u = _ from rfl, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hzPos.le), inv_mul_cancel₀ hzPos.ne']
      refine ⟨(‖z‖, u), ⟨⟨hzPos, hz⟩, hu⟩, ?_⟩
      change ‖z‖ • (‖z‖⁻¹ • z) = z
      rw [smul_smul, mul_inv_cancel₀ hzPos.ne', one_smul]
  rw [← he]
  exact ((hConn.prod hSphere).image _ hf.continuousOn).isPreconnected

private def chartClosedCap (L : ℂ) : Set ℂ :=
  closedBall 0 ‖L‖ ∩ {z : ℂ | L.re ≤ z.re} ∩ {z : ℂ | 0 ≤ z.im}

private theorem chartClosedCap_isCompact (L : ℂ) : IsCompact (chartClosedCap L) :=
  ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_re)).inter_right
    (isClosed_le continuous_const continuous_im)

private theorem upperCap_subset_closedCap (L : ℂ) : upperCap L ⊆ chartClosedCap L := by
  intro z hz
  exact ⟨⟨mem_closedBall_zero_iff.mpr hz.1.1.le, hz.2⟩, (show 0 < z.im from hz.1.2).le⟩

private theorem log_re_at_outer {L z : ℂ} (h : UpperFixed L) (hz : ‖z‖ = ‖L‖) :
    (Complex.log z).re = L.re := by
  rw [Complex.log_re, hz, ← Complex.log_re L, h.log_fixed]

private theorem log_disk_of_outer_cap {L z : ℂ} (h : UpperFixed L) (hz : z ∈ chartClosedCap L)
    (hnorm : ‖z‖ = ‖L‖) (hne : z ≠ L) :
    Complex.log z ∈ disk L ∧ 0 ≤ (Complex.log z).im := by
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (hnorm ▸ zero_lt_one.trans h.one_lt)
  have hi : 0 ≤ z.im := hz.2
  have hre : L.re < z.re := by
    by_contra! hnr
    have he : z.re = L.re := le_antisymm hnr hz.1.2
    have hsq : z.im ^ 2 = L.im ^ 2 := by
      have hh := Complex.sq_norm_sub_sq_re z
      rw [hnorm, he] at hh
      linarith [Complex.sq_norm_sub_sq_re L]
    have him : z.im = L.im := (sq_eq_sq₀ hi h.pos.le).mp hsq
    exact hne (Complex.ext he him)
  have hcosL : Real.cos L.im = L.re / ‖L‖ := by
    have hr := Complex.exp_re (x := L)
    rw [h.fixed] at hr
    have hn : Real.exp L.re = ‖L‖ := (Complex.norm_exp L).symm.trans (congrArg norm h.fixed)
    rw [hn] at hr
    exact (eq_div_iff (norm_ne_zero_iff.mpr h.ne_zero')).mpr
      ((mul_comm _ _).trans hr.symm)
  have harg₀ : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hi
  have harg : z.arg < L.im := by
    by_contra! ha
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi h.pos.le (Complex.arg_le_pi z) ha
    rw [hcosL, Complex.cos_arg hz₀, hnorm] at hcos
    exact (not_le_of_gt hre) ((div_le_div_iff_of_pos_right (zero_lt_one.trans h.one_lt)).mp hcos)
  refine ⟨?_, by rwa [Complex.log_im]⟩
  change ‖Complex.log z‖ < ‖L‖
  have hs := Complex.sq_norm_sub_sq_re (Complex.log z)
  rw [Complex.log_im, log_re_at_outer h hnorm] at hs
  have ht := pow_lt_pow_left₀ harg harg₀ (by decide : 2 ≠ 0)
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith [Complex.sq_norm_sub_sq_re L])

private theorem RealAbelChart.cylinder_holo_on_disk {L : ℂ} {A : ℂ → ℂ}
    (h : RealAbelChart L A) : AnalyticOnNhd ℂ (cylinder A) (disk L) :=
  fun _ hz => h.toAbelChart.cylinder_holo hz

private theorem RealAbelChart.cylinder_norm_eq_one_of_im_zero {L z : ℂ} {A : ℂ → ℂ}
    (h : RealAbelChart L A) (hz : z ∈ disk L) (hzi : z.im = 0) :
    ‖cylinder A z‖ = 1 := by
  have he : conj z = z := Complex.ext (Complex.conj_re z) (by simp [hzi])
  have him := congrArg Complex.im (h.conj_eq z hz)
  rw [he, Complex.conj_im] at him
  have hA : (A z).im = 0 := by linarith
  have hs := log_cylinder_norm A z
  rw [hA, eq_div_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0), zero_mul] at hs
  exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr (cylinder_ne_zero A z)) (by linarith)

private theorem RealAbelChart.cylinder_bound_upper {L : ℂ} {A : ℂ → ℂ}
    (h : RealAbelChart L A) {z : ℂ} (hz : z ∈ upperDisk L) : ‖cylinder A z‖ < 1 := by
  have hP := h.toAbelChart.im_pos_of_conj h.conj_eq hz.1 hz.2
  rw [log_cylinder_norm] at hP
  apply (Real.log_neg_iff (norm_pos_iff.mpr (cylinder_ne_zero A z))).mp
  have he := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hP
  linarith

private theorem RealAbelChart.cylinder_capEmbedding {L : ℂ} {A : ℂ → ℂ}
    (h : RealAbelChart L A) : CapEmbedding L (cylinder A) := by
  refine ⟨⟨h.toUpperFixed, fun z hz => h.cylinder_holo_on_disk z hz.1,
    fun z hz => h.toAbelChart.cylinder_eq hz.1⟩, ?_⟩
  exact fun z hz w hw he => h.single ⟨hz.1.1, hz.2⟩ ⟨hw.1.1, hw.2⟩ he

private theorem RealAbelChart.cylinder_tip {L : ℂ} {A : ℂ → ℂ}
    (h : RealAbelChart L A) :
    Tendsto (cylinder A) (𝓝[upperDisk L] L) (𝓝 0) := by
  have hl := (h.toAbelChart.endBounds h.conj_eq).upper.tendsto
    (by linarith [h.toUpperFixed.beta_gt_two])
  exact hl.mono_left (nhdsWithin_mono L inter_subset_left)

private theorem RealAbelChart.cylinder_image_open {L : ℂ} {A : ℂ → ℂ}
    (h : RealAbelChart L A) : IsOpen (cylinder A '' upperDisk L) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, hz, rfl⟩
  have hnc : ¬ ∀ᶠ w in 𝓝 z, cylinder A w = cylinder A z := by
    intro he
    have hEq : (fun _ => cylinder A z) =ᶠ[𝓝 z] cylinder A := he.mono fun _ hw => hw.symm
    have hd₀ := (h.cylinder_holo_on_disk _ hz.1).differentiableAt.hasDerivAt
    have hd := (hd₀.congr_of_eventuallyEq hEq).unique (hasDerivAt_const z (cylinder A z))
    exact h.toAbelChart.cylinder_regular hz.1 hd
  have hopen := (h.cylinder_holo_on_disk z hz.1).eventually_constant_or_nhds_le_map_nhds_aux
  exact (hopen.resolve_left hnc) (image_mem_map ((upperDisk_open L).mem_nhds hz))

private theorem RealAbelChart.cylinder_closed_limit {L w : ℂ} {A : ℂ → ℂ}
    (h : RealAbelChart L A) (hw : w ∈ puncturedUnitDisk)
    (hcl : w ∈ closure (cylinder A '' upperDisk L)) : w ∈ cylinder A '' upperDisk L := by
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp hcl
  have hrep (n : ℕ) : ∃ z ∈ upperCap L, cylinder A z = v n := by
    obtain ⟨z, hz, he⟩ := hv n
    obtain ⟨u, hu, hh⟩ := h.cylinder_capEmbedding.toUpperMap.representative hz
    exact ⟨u, hu, hh.trans he⟩
  choose u hu hval using hrep
  obtain ⟨z, hz, φ, hφ, huz⟩ := (chartClosedCap_isCompact L).tendsto_subseq
    (fun n => upperCap_subset_closedCap _ (hu n))
  let q := u ∘ φ
  have hq (n : ℕ) : q n ∈ upperDisk L := (hu (φ n)).1
  have hqw : Tendsto (fun n => cylinder A (q n)) atTop (𝓝 w) :=
    (hvlim.comp hφ.tendsto_atTop).congr' (Eventually.of_forall (fun n => (hval (φ n)).symm))
  -- A nonnegative-height limit already in the open norm ball is either an
  -- upper-half point, or has cylinder norm one and cannot map to w.
  have finish {v : ℂ} (hvD : v ∈ disk L) (hvi : 0 ≤ v.im)
      (hlim : Tendsto (fun n => cylinder A (q n)) atTop (𝓝 (cylinder A v))) :
      w ∈ cylinder A '' upperDisk L := by
    have he := tendsto_nhds_unique hlim hqw
    rcases hvi.eq_or_lt with hv₀ | hvpos
    · have hn := h.cylinder_norm_eq_one_of_im_zero hvD hv₀.symm
      rw [he] at hn
      exact (((not_lt_of_ge hn.ge) hw.1)).elim
    · exact ⟨v, ⟨hvD, hvpos⟩, he⟩
  by_cases hzD : z ∈ disk L
  · exact finish hzD hz.2 ((h.cylinder_holo_on_disk _ hzD).continuousAt.tendsto.comp huz)
  by_cases ht : z = L
  · have huL : Tendsto q atTop (𝓝[upperDisk L] L) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht ▸ huz, Eventually.of_forall hq⟩
    exact (hw.2 (tendsto_nhds_unique hqw (h.cylinder_tip.comp huL))).elim
  have hnorm : ‖z‖ = ‖L‖ :=
    le_antisymm (mem_closedBall_zero_iff.mp hz.1.1) (le_of_not_gt hzD)
  obtain ⟨hlogD, hlogIm⟩ := log_disk_of_outer_cap h.toUpperFixed hz hnorm ht
  have hslit : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (h.toUpperFixed.re_pos.trans_le hz.1.2))
  have hlogLim : Tendsto (fun n => Complex.log (q n)) atTop (𝓝 (Complex.log z)) :=
    (continuousAt_clog hslit).tendsto.comp huz
  have hper : ∀ᶠ n in atTop, cylinder A (Complex.log (q n)) = cylinder A (q n) := by
    filter_upwards [hlogLim.eventually ((disk_open L).mem_nhds hlogD)] with n hn
    have hqn₀ : 0 < ‖q n‖ :=
      (abs_pos.mpr (ne_of_gt (show 0 < (q n).im from (hq n).2))).trans_le
        (Complex.abs_im_le_norm _)
    have hr : (Complex.log (q n)).re < L.re := by
      rw [Complex.log_re, ← log_re_at_outer h.toUpperFixed hnorm, Complex.log_re, hnorm]
      exact Real.log_lt_log hqn₀ (hq n).1
    have he := h.toAbelChart.cylinder_eq (show Complex.log (q n) ∈ leftDomain L from ⟨hn, hr⟩)
    rw [Complex.exp_log (norm_pos_iff.mp hqn₀)] at he
    exact he.symm
  exact finish hlogD hlogIm
    (((h.cylinder_holo_on_disk _ hlogD).continuousAt.tendsto.comp hlogLim).congr' hper)

private theorem RealAbelChart.cylinder_onto_upper {L : ℂ} {A : ℂ → ℂ}
    (h : RealAbelChart L A) :
    ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → ∃ z ∈ upperDisk L, cylinder A z = w := by
  let S : Set puncturedUnitDisk := (↑) ⁻¹' (cylinder A '' upperDisk L)
  haveI : PreconnectedSpace puncturedUnitDisk :=
    isPreconnected_iff_preconnectedSpace.mp puncturedUnitDisk_isPreconnected
  have he : S = (↑) ⁻¹' closure (cylinder A '' upperDisk L) := by
    ext w
    exact ⟨fun hw => subset_closure hw, fun hw => h.cylinder_closed_limit w.2 hw⟩
  have ho : IsOpen S := h.cylinder_image_open.preimage continuous_subtype_val
  have hc : IsClosed S := he ▸ isClosed_closure.preimage continuous_subtype_val
  have hI : I ∈ upperDisk L := ⟨by simpa only [disk, mem_setOf_eq, norm_I] using h.toUpperFixed.one_lt,
    by simp [upperPlane]⟩
  have hS : S.Nonempty := by
    refine ⟨⟨cylinder A I, h.cylinder_bound_upper hI, cylinder_ne_zero A I⟩, ?_⟩
    exact ⟨I, hI, rfl⟩
  have hf := IsClopen.eq_univ ⟨hc, ho⟩ hS
  intro w hw hw₀
  have hh : (⟨w, hw, hw₀⟩ : puncturedUnitDisk) ∈ S := by rw [hf]; trivial
  exact hh

/-- The cylinder of any normalized real Abel chart maps its upper disk onto
the punctured unit disk. -/
theorem RealAbelChart.punctured {L : ℂ} {A : ℂ → ℂ} (h : RealAbelChart L A) :
    PuncturedDiskChart L (cylinder A) :=
  ⟨h.cylinder_capEmbedding, fun _ hz => h.cylinder_bound_upper hz,
    fun z _ => cylinder_ne_zero A z, h.cylinder_onto_upper, h.cylinder_tip⟩

end FiniteJulia
