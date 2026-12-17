import FiniteJulia.Kneser.UpperMaps
import FiniteJulia.Kneser.TipLanding

/-! The norm of a punctured-disk parametrization tends to one at real
points of the original disk. -/
open Complex Filter Function Metric Set
open scoped Topology

namespace FiniteJulia

noncomputable section

variable {L : ℂ} {F : ℂ → ℂ} {x : ℝ}

private theorem eventually_upperDisk_at_real (hx : |x| < ‖L‖) :
    ∀ᶠ z in 𝓝[upperPlane] (x : ℂ), z ∈ upperDisk L := by
  have hx' : (x : ℂ) ∈ disk L := by simpa [disk, Complex.norm_real, Real.norm_eq_abs] using hx
  have hnear : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ disk L := (disk_open L).mem_nhds hx'
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with z hz hzi
  exact ⟨hz, hzi⟩

private theorem UpperFixed.eventually_chartSlice_at_real (h : UpperFixed L)
    {t : ℝ} (hx : |x| < t) (ht : t < ‖L‖) (hxr : L.re ≤ x) :
    ∀ᶠ z in 𝓝[upperPlane] (x : ℂ), z ∈ chartSlice L t := by
  have hx' : ‖(x : ℂ)‖ < t := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hr := h.exp_right (show (x : ℂ) ∈ disk L from hx'.trans ht)
    (by simpa using hxr)
  have hnear : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), ‖z‖ < t ∧ t < ‖exp z‖ ∧ L.re < (exp z).re := by
    exact (((isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const continuous_exp.norm).inter
        (isOpen_lt continuous_const (continuous_re.comp continuous_exp)))).mem_nhds
      ⟨hx', ht.trans_le hr.1, hr.2⟩)
  filter_upwards [eventually_upperDisk_at_real (hx.trans ht),
    hnear.filter_mono nhdsWithin_le_nhds] with z hz hn
  exact ⟨hz, hn⟩

private theorem CapEmbedding.no_nonzero_cluster_at_real (h : CapEmbedding L F)
    (hs : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → ∃ z ∈ upperDisk L, F z = w)
    (hx : |x| < ‖L‖) (hxr : L.re ≤ x) {w : ℂ}
    (hw : ‖w‖ < 1) (hw₀ : w ≠ 0) :
    ¬ MapClusterPt w (𝓝[upperPlane] (x : ℂ)) F := by
  intro hwcl
  obtain ⟨v, hv, hvF⟩ := hs w hw hw₀
  obtain ⟨q, hq, hqF⟩ := h.toUpperMap.representative hv
  have heq : F q = w := hqF.trans hvF
  obtain ⟨t, ht, htR⟩ := exists_between (max_lt hx (show ‖q‖ < ‖L‖ from hq.1.1))
  have hqs := h.toUpperFixed.mem_slice hq ((le_max_right _ _).trans_lt ht) htR
  let c := q.im / 2
  have hc : 0 < c := half_pos hq.1.2
  let U := chartSlice L t ∩ {z : ℂ | c < z.im}
  have hU : U ∈ 𝓝 q := ((chartSlice_open L t).inter (isOpen_lt continuous_const continuous_im)).mem_nhds
    ⟨hqs, show c < q.im from half_lt_self hq.1.2⟩
  have hmap : 𝓝 (F q) ≤ map F (𝓝 q) := (h.hol q hq.1).eventually_constant_or_nhds_le_map_nhds.resolve_left
    (fun he => h.deriv_cap hq
      ((hasDerivAt_const q (F q)).congr_of_eventuallyEq he).deriv)
  have hF : F '' U ∈ 𝓝 w := by
    rw [← heq]
    exact hmap (image_mem_map hU)
  have his := h.toUpperFixed.eventually_chartSlice_at_real ((le_max_left _ _).trans_lt ht) htR hxr
  have hil : ∀ᶠ u in 𝓝[upperPlane] (x : ℂ), u.im < c :=
    ((isOpen_lt continuous_im continuous_const).eventually_mem (by simpa using hc :
      (x : ℂ).im < c)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, ⟨v, hvU, hvu⟩, hu, hui⟩ := ((hwcl.frequently hF).and_eventually (his.and hil)).exists
  have hvim : c < v.im := hvU.2
  rw [h.inj_slice t hvU.1 hu hvu] at hvim
  exact (not_lt_of_ge hui.le) hvim

private theorem CapEmbedding.no_zero_cluster_at_real (h : CapEmbedding L F)
    (hn : ∀ z ∈ upperDisk L, F z ≠ 0)
    (hTip : ∀ V : Set ℂ, V ∈ 𝓝 L → F '' (upperCap L ∩ V) ∈ 𝓝[≠] (0 : ℂ))
    (hx : |x| < ‖L‖) (hxr : L.re ≤ x) :
    ¬ MapClusterPt 0 (𝓝[upperPlane] (x : ℂ)) F := by
  intro hwcl
  let c := L.im / 2
  have hc : 0 < c := half_pos h.pos
  let V := {z : ℂ | c < z.im}
  have hV : V ∈ 𝓝 L := (isOpen_lt continuous_const continuous_im).mem_nhds (half_lt_self h.pos)
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hTip V hV)
  have hn' : ∀ᶠ u in 𝓝[upperPlane] (x : ℂ), F u ∈ ({0} : Set ℂ)ᶜ :=
    (eventually_upperDisk_at_real hx).mono (fun _ hu => hn _ hu)
  have hF : ∃ᶠ u in 𝓝[upperPlane] (x : ℂ), F u ∈ F '' (upperCap L ∩ V) :=
    ((hwcl.frequently hU).and_eventually hn').mono fun _ hu => hsub hu
  obtain ⟨t, ht, htR⟩ := exists_between hx
  have his := h.toUpperFixed.eventually_chartSlice_at_real ht htR hxr
  have hil : ∀ᶠ u in 𝓝[upperPlane] (x : ℂ), u.im < c :=
    ((isOpen_lt continuous_im continuous_const).eventually_mem (by simpa using hc :
      (x : ℂ).im < c)).filter_mono nhdsWithin_le_nhds
  have hEil : ∀ᶠ u in 𝓝[upperPlane] (x : ℂ), (exp u).im < c :=
    ((isOpen_lt (continuous_im.comp continuous_exp) continuous_const).eventually_mem (by
      simpa [← Complex.ofReal_exp] using hc : (exp (x : ℂ)).im < c)).filter_mono nhdsWithin_le_nhds
  have hrep : ∀ᶠ u in 𝓝[upperPlane] (x : ℂ), ∃ v ∈ upperCap L, F v = F u ∧ v.im < c := by
    filter_upwards [his, hil, hEil] with u hu hui hEui
    by_cases hl : u.re < L.re
    · have hleft : u ∈ upperLeft L := ⟨⟨hu.1.1, hl⟩, hu.1.2⟩
      exact ⟨exp u, ⟨h.toUpperFixed.exp_upperDisk hleft, hu.2.2.2.le⟩, h.per u hleft, hEui⟩
    · exact ⟨u, ⟨hu.1, le_of_not_gt hl⟩, rfl, hui⟩
  obtain ⟨u, ⟨v, hv, hvF⟩, ⟨v', hv', hv'F, hv'i⟩⟩ := (hF.and_eventually hrep).exists
  have hvi : c < v.im := hv.2
  rw [h.single hv.1 hv' (hvF.trans hv'F.symm)] at hvi
  exact (not_lt_of_ge hv'i.le) hvi

private theorem CapEmbedding.tendsto_norm_real_right_of_tip_open (h : CapEmbedding L F)
    (hb : ∀ z ∈ upperDisk L, ‖F z‖ < 1) (hn : ∀ z ∈ upperDisk L, F z ≠ 0)
    (hs : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → ∃ z ∈ upperDisk L, F z = w)
    (hTip : ∀ V : Set ℂ, V ∈ 𝓝 L → F '' (upperCap L ∩ V) ∈ 𝓝[≠] (0 : ℂ))
    (hx : |x| < ‖L‖) (hxr : L.re ≤ x) :
    Tendsto (fun z => ‖F z‖) (𝓝[upperPlane] (x : ℂ)) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    by_contra he
    have hfreq : ∃ᶠ z in 𝓝[upperPlane] (x : ℂ), F z ∈ closedBall 0 r :=
      (not_eventually.mp he).mono (fun _ hu => mem_closedBall_zero_iff.mpr (le_of_not_gt hu))
    obtain ⟨w, hw, hwcl⟩ := (isCompact_closedBall (0 : ℂ) r).exists_mapClusterPt_of_frequently hfreq
    by_cases hw₀ : w = 0
    · exact h.no_zero_cluster_at_real hn hTip hx hxr (hw₀ ▸ hwcl)
    · exact h.no_nonzero_cluster_at_real hs hx hxr ((mem_closedBall_zero_iff.mp hw).trans_lt hr) hw₀ hwcl
  · intro r hr
    exact (eventually_upperDisk_at_real hx).mono fun z hz => (hb z hz).trans hr

private theorem UpperMap.tendsto_norm_real_of_exp (h : UpperMap L F)
    (hx : |x| < ‖L‖) (hxa : x < L.re)
    (he : Tendsto (fun z => ‖F z‖) (𝓝[upperPlane] ((Real.exp x : ℝ) : ℂ)) (𝓝 1)) :
    Tendsto (fun z => ‖F z‖) (𝓝[upperPlane] (x : ℂ)) (𝓝 1) := by
  have hd := eventually_upperDisk_at_real (L := L) hx
  have ht : Tendsto exp (𝓝[upperPlane] (x : ℂ)) (𝓝[upperPlane] ((Real.exp x : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hd.mono fun _ hz => h.toUpperFixed.exp_im_pos hz)
  apply (he.comp ht).congr'
  have hleft : ∀ᶠ z in 𝓝[upperPlane] (x : ℂ), z.re < L.re :=
    ((isOpen_lt continuous_re continuous_const).eventually_mem (by simpa using hxa :
      (x : ℂ).re < L.re)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hd, hleft] with z hz hzl
  exact congrArg norm (h.per z ⟨⟨hz.1, hzl⟩, hz.2⟩)

private theorem UpperFixed.exp_real_lt_norm (h : UpperFixed L)
    (hx : |x| < ‖L‖) (hxa : x < L.re) : |Real.exp x| < ‖L‖ := by
  have hz : (x : ℂ) ∈ leftDomain L := by
    simpa [leftDomain, Complex.norm_real, Real.norm_eq_abs] using And.intro hx hxa
  simpa [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs] using h.exp_norm_lt hz

/-- A cap embedding covering the punctured disk has unit boundary norm on
the real diameter if it covers every sufficiently small punctured neighborhood
from each neighborhood of the upper tip. -/
theorem CapEmbedding.tendsto_norm_real_of_tip_open (h : CapEmbedding L F)
    (hb : ∀ z ∈ upperDisk L, ‖F z‖ < 1) (hn : ∀ z ∈ upperDisk L, F z ≠ 0)
    (hs : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → ∃ z ∈ upperDisk L, F z = w)
    (hTip : ∀ V : Set ℂ, V ∈ 𝓝 L → F '' (upperCap L ∩ V) ∈ 𝓝[≠] (0 : ℂ))
    (x : ℝ) (hx : |x| < ‖L‖) :
    Tendsto (fun z => ‖F z‖) (𝓝[upperPlane] (x : ℂ)) (𝓝 1) := by
  by_cases hxr : L.re ≤ x
  · exact h.tendsto_norm_real_right_of_tip_open hb hn hs hTip hx hxr
  · have hxa := lt_of_not_ge hxr
    have hExp := h.toUpperFixed.exp_real_lt_norm hx hxa
    apply h.toUpperMap.tendsto_norm_real_of_exp hx hxa
    by_cases hEr : L.re ≤ Real.exp x
    · exact h.tendsto_norm_real_right_of_tip_open hb hn hs hTip hExp hEr
    · have hEa := lt_of_not_ge hEr
      apply h.toUpperMap.tendsto_norm_real_of_exp hExp hEa
      apply h.tendsto_norm_real_right_of_tip_open hb hn hs hTip (h.toUpperFixed.exp_real_lt_norm hExp hEa)
      exact h.toUpperFixed.re_lt_one.le.trans
        (Real.one_le_exp (Real.exp_pos x).le)

/-- The punctured-disk chart tends in norm to the unit circle along the
real diameter. -/
theorem CapEmbedding.tendsto_norm_real (h : CapEmbedding L F)
    (hb : ∀ z ∈ upperDisk L, ‖F z‖ < 1) (hn : ∀ z ∈ upperDisk L, F z ≠ 0)
    (hs : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → ∃ z ∈ upperDisk L, F z = w)
    (ht : Tendsto F (𝓝[upperDisk L] L) (𝓝 0)) (x : ℝ) (hx : |x| < ‖L‖) :
    Tendsto (fun z => ‖F z‖) (𝓝[upperPlane] (x : ℂ)) (𝓝 1) :=
  h.tendsto_norm_real_of_tip_open hb hn hs
    (fun _ hV => h.open_at_tip (fun z hz => (hb z hz).le) ht hV) x hx

end

end FiniteJulia
