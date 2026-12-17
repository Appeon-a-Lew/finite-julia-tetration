import FiniteJulia.Selection.FirstCylinder
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.MetricSpace.Thickening

/-! A plane domain parametrized by the unit disk has no compact, relatively
open nonempty subset of its complement. -/

open Bornology Complex Filter Function Metric Set Topology

namespace FiniteJulia

private theorem eq_empty_of_clopen_bounded {S : Set ℂ}
    (hS : IsClopen S) (hb : IsBounded S) : S = ∅ := by
  by_contra hne
  have hu := hS.eq_univ (nonempty_iff_ne_empty.mpr hne)
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have he : ((|C| + 1 : ℝ) : ℂ) ∈ S := by simp [hu]
  have hh := hC _ he
  rw [Complex.norm_of_nonneg (by positivity)] at hh
  linarith [le_abs_self C]

theorem no_compact_open_complement_of_disk {Ω B : Set ℂ} {J κ : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hJ : ContinuousOn J (ball (0 : ℂ) 1))
    (hκ : ContinuousOn κ Ω) (hJmap : MapsTo J (ball (0 : ℂ) 1) Ω)
    (hκmap : MapsTo κ Ω (ball (0 : ℂ) 1))
    (hleft : LeftInvOn κ J (ball (0 : ℂ) 1)) (hright : RightInvOn κ J Ω)
    (hB : IsCompact B) (hU : ∃ U : Set ℂ, IsOpen U ∧ B = Ωᶜ ∩ U) :
    B = ∅ := by
  by_contra hne
  obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨U, hoU, hBU⟩ := hU
  obtain ⟨ε, hε, hεU⟩ := hB.exists_cthickening_subset_open hoU
    (show B ⊆ U by rw [hBU]; exact inter_subset_right)
  let O := thickening ε B
  have hoO : IsOpen O := isOpen_thickening
  have hBO : B ⊆ O := self_subset_thickening hε B
  have hOcl : closure O ⊆ cthickening ε B := closure_thickening_subset_cthickening ε B
  have hObd : IsBounded O := (hB.cthickening (r := ε)).isBounded.subset (subset_closure.trans hOcl)
  have hfrontΩ : frontier O ⊆ Ω := by
    intro z hz
    by_contra hzΩ
    have hzB : z ∈ B := by rw [hBU]; exact ⟨hzΩ, hεU (hOcl (frontier_subset_closure hz))⟩
    exact ((hoO.frontier_eq ▸ hz).2 (hBO hzB))
  have hfC : IsCompact (frontier O) :=
    (hB.cthickening (r := ε)).of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans hOcl)
  have hκC : IsCompact (κ '' frontier O) := hfC.image_of_continuousOn (hκ.mono hfrontΩ)
  have hκCB : κ '' frontier O ⊆ ball (0 : ℂ) 1 :=
    image_subset_iff.mpr (fun _ hw => hκmap (hfrontΩ hw))
  obtain ⟨r, ⟨hr, hr₁⟩, hκr⟩ := exists_pos_lt_subset_ball zero_lt_one hκC.isClosed hκCB
  let P := Ω ∩ κ ⁻¹' ball (0 : ℂ) r
  have hoP : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (hΩ.mem_nhds hz.1)
      (((hκ z hz.1).continuousAt (hΩ.mem_nhds hz.1)).preimage_mem_nhds (isOpen_ball.mem_nhds hz.2))
  have hfrontP : frontier O ⊆ P := fun z hz => ⟨hfrontΩ hz, hκr (mem_image_of_mem κ hz)⟩
  let K := J '' closedBall (0 : ℂ) r
  have hKr : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr₁
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (hJ.mono hKr)
  have hPK : P ⊆ K := by
    intro z hz
    exact ⟨κ z, ball_subset_closedBall hz.2, hright hz.1⟩
  have hPbd : IsBounded P := hK.isBounded.subset hPK
  let Γ := J '' sphere (0 : ℂ) r
  have hΓP (z : ℂ) (hz : z ∈ Γ) : z ∉ P := by
    rintro ⟨hzΩ, hzr⟩
    obtain ⟨w, hw, rfl⟩ := hz
    have hw' := hKr (sphere_subset_closedBall hw)
    change κ (J w) ∈ ball (0 : ℂ) r at hzr
    rw [hleft hw'] at hzr
    exact (mem_ball_zero_iff.mp hzr).ne (mem_sphere_zero_iff_norm.mp hw)
  have hfrontΓ : frontier P ⊆ Γ := by
    intro z hz
    have hzK := closure_minimal hPK hK.isClosed (frontier_subset_closure hz)
    obtain ⟨w, hw, rfl⟩ := hzK
    have hw' := hKr hw
    have hn : ‖w‖ = r := by
      apply le_antisymm (mem_closedBall_zero_iff.mp hw)
      apply le_of_not_gt
      intro hlt
      have hmem : J w ∈ P := ⟨hJmap hw', by
        change κ (J w) ∈ ball (0 : ℂ) r
        rw [hleft hw']
        exact mem_ball_zero_iff.mpr hlt⟩
      exact (hoP.frontier_eq ▸ hz).2 hmem
    exact ⟨w, mem_sphere_zero_iff_norm.mpr hn, rfl⟩
  have hΓpre : IsPreconnected Γ := by
    have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
    exact (isPreconnected_sphere hrank 0 r).image _ (hJ.mono (sphere_subset_closedBall.trans hKr))
  have hΓsub : Γ ⊆ O ∪ (closure O)ᶜ := by
    intro z hz
    by_cases hzo : z ∈ closure O
    · exact Or.inl (by
        by_contra hnot
        exact hΓP z hz (hfrontP (hoO.frontier_eq.symm ▸ ⟨hzo, hnot⟩)))
    · exact Or.inr hzo
  have hdisj : Disjoint O (closure O)ᶜ :=
    Set.disjoint_left.mpr fun _ hz hz' => hz' (subset_closure hz)
  have hΓoutside : Γ ⊆ (closure O)ᶜ := by
    rcases IsPreconnected.subset_or_subset hoO isClosed_closure.isOpen_compl hdisj hΓsub hΓpre with hΓO | hΓO
    · exfalso
      have hc : IsClosed (O ∪ P) := by
        apply frontier_subset_iff_isClosed.mp
        intro z hz
        rcases frontier_union_subset O P hz with hz | hz
        · exact Or.inr (hfrontP hz.1)
        · exact Or.inl (hΓO (hfrontΓ hz.2))
      have he := eq_empty_of_clopen_bounded ⟨hc, hoO.union hoP⟩ (hObd.union hPbd)
      have hb' : b ∈ O ∪ P := Or.inl (hBO hb)
      exact notMem_empty b (he ▸ hb')
    · exact hΓO
  have he : frontier (O ∩ Pᶜ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    rcases frontier_inter_subset O Pᶜ hz with hz | hz
    · exact (hoP.isClosed_compl.closure_eq ▸ hz.2) (hfrontP hz.1)
    · exact (hΓoutside (hfrontΓ ((frontier_compl P) ▸ hz.2))) hz.1
  have hempty := eq_empty_of_clopen_bounded (isClopen_iff_frontier_eq_empty.mpr he)
    (hObd.subset inter_subset_left)
  have hbP : b ∉ P := fun hbP => (hBU ▸ hb).1 hbP.1
  have hb' : b ∈ O ∩ Pᶜ := ⟨hBO hb, hbP⟩
  exact notMem_empty b (hempty ▸ hb')

theorem AngularLift.no_compact_open_complement {L : ℂ} {χ g : ℂ → ℂ}
    (h : AngularLift L χ g) (hg : AnalyticOnNhd ℂ g upperPlane) {B : Set ℂ}
    (hB : IsCompact B)
    (hOpen : ∃ U : Set ℂ, IsOpen U ∧ B = (firstCylinderDomain L g)ᶜ ∩ U) :
    B = ∅ := by
  obtain ⟨J, hJ0, hJhol, hJ, hJe⟩ := h.firstCylinder_uniformization hg
  obtain ⟨κ, hΩ, hκ, hκhol, _, hκ0, hκe⟩ := h.firstCylinder_transition hg
  have hL : L = upperFixedPoint := h.toUpperFixed.eq_upperFixedPoint
  have hLeft : LeftInvOn κ J (ball (0 : ℂ) 1) := by
    intro w hw
    by_cases hw0 : w = 0
    · simp only [hw0, hJ0, hκ0]
    obtain ⟨z, hz, he⟩ := kneser_chart.punctured.onto w (mem_ball_zero_iff.mp hw) hw0
    rw [← he]
    have hz' : z ∈ upperDisk L := hL.symm ▸ hz
    rw [hJe z hz', hκe z hz']
  have hRight : RightInvOn κ J (firstCylinderDomain L g) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hJ.surjOn hw
    rw [hLeft hz]
  exact no_compact_open_complement_of_disk hΩ hJhol.continuousOn hκhol.continuousOn
    hJ.mapsTo hκ.mapsTo hLeft hRight hB hOpen

end FiniteJulia
