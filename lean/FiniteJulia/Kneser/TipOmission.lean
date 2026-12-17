import FiniteJulia.Kneser.TipLanding
import FiniteJulia.Kneser.GlobalLift

/-! A regular cap image cannot contain the limit value at the upper tip. -/
open Complex Filter Set
open scoped Topology

namespace FiniteJulia

/-- The tip limit is omitted throughout the original upper half-disk. -/
theorem CapEmbedding.tip_omitted {L c : ℂ} {F : ℂ → ℂ} (h : CapEmbedding L F)
    (ht : Tendsto F (𝓝[upperDisk L] L) (𝓝 c)) : ∀ z ∈ upperDisk L, F z ≠ c := by
  intro z hz he
  obtain ⟨q, hq, hqF⟩ := h.toUpperMap.representative hz
  have hqc : F q = c := hqF.trans he
  have hqL : q ≠ L := fun hEq => (show ‖q‖ < ‖L‖ from hq.1.1).ne (congrArg norm hEq)
  have hEqL : exp q ≠ L := by
    intro hEq
    apply hqL
    have heLog := congrArg log hEq
    rwa [h.toUpperFixed.log_exp_disk hq.1.1, h.toUpperFixed.log_fixed] at heLog
  let δ := min ‖q - L‖ ‖exp q - L‖ / 2
  have hdq : 0 < ‖q - L‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqL)
  have hdEq : 0 < ‖exp q - L‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEqL)
  have hmin := lt_min hdq hdEq
  have hδ : 0 < δ := half_pos hmin
  have hδq : δ < ‖q - L‖ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hδEq : δ < ‖exp q - L‖ := (half_lt_self hmin).trans_le (min_le_right _ _)
  let U : Set ℂ := {w | w ∈ upperDisk L ∧ δ < ‖w - L‖ ∧
    δ < ‖exp w - L‖ ∧ L.re < (exp w).re}
  have hU : U ∈ 𝓝 q := by
    apply IsOpen.mem_nhds
    · exact (upperDisk_open L).inter
        ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
          ((isOpen_lt continuous_const (continuous_exp.sub continuous_const).norm).inter
            (isOpen_lt continuous_const (continuous_re.comp continuous_exp))))
    · exact ⟨hq.1, hδq, hδEq, (h.toUpperFixed.exp_right hq.1.1 hq.2).2⟩
  have himg : F '' U ∈ 𝓝 c := by
    rw [← hqc]
    exact map_nhds_of_analytic_regular (h.hol q hq.1) (h.deriv_cap hq) (image_mem_map hU)
  haveI : NeBot (𝓝[upperCap L] L) := h.toUpperFixed.nhdsWithin_rightUpper_neBot
  have htc := ht.mono_left (nhdsWithin_mono L (fun _ (hu : _ ∈ upperCap L) => hu.1))
  have hu : ∀ᶠ u in 𝓝[upperCap L] L, u ∈ upperCap L ∧ ‖u - L‖ < δ ∧ F u ∈ F '' U := by
    filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds L hδ), htc.eventually himg] with u hu hur huF
    exact ⟨hu, by simpa [dist_eq_norm] using hur, huF⟩
  obtain ⟨u, hu, huδ, w, hw, hwu⟩ := hu.exists
  by_cases hl : w.re < L.re
  · have hleft : w ∈ upperLeft L := ⟨⟨hw.1.1, hl⟩, hw.1.2⟩
    have hcap : exp w ∈ upperCap L := ⟨h.toUpperFixed.exp_upperDisk hleft, hw.2.2.2.le⟩
    have heq := h.single hcap hu ((h.per w hleft).trans hwu)
    have hdist : δ < ‖exp w - L‖ := hw.2.2.1
    rw [heq] at hdist
    exact (not_lt_of_ge huδ.le) hdist
  · have heq := h.single ⟨hw.1, le_of_not_gt hl⟩ hu hwu
    have hdist : δ < ‖w - L‖ := hw.2.1
    rw [heq] at hdist
    exact (not_lt_of_ge huδ.le) hdist

end FiniteJulia
