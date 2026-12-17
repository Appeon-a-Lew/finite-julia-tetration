import FiniteJulia.Kneser.Uniformization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Schwarz

/-! The transition between two punctured-disk charts extends across the
puncture and fixes its center. -/
open Complex Filter Function Metric Set
open scoped Topology

namespace FiniteJulia

noncomputable section

variable {L z : ℂ} {F G : ℂ → ℂ}

private theorem UpperMap.common_representative (h : UpperMap L F) (j : UpperMap L G)
    (hz : z ∈ upperDisk L) :
    ∃ q ∈ upperCap L, F q = F z ∧ G q = G z := by
  obtain ⟨n, hn, hr, hpath⟩ := finiteOrbit h.fixed h.toUpperFixed.re_pos
    (fixedPoint_bounds h.fixed h.pos h.lt).2.1 h.pos h.toUpperFixed.radius_lt hz.1
  have step (k : ℕ) (hk : k ≤ n) :
      exp^[k] z ∈ upperPlane ∧ F (exp^[k] z) = F z ∧ G (exp^[k] z) = G z := by
    induction k with
    | zero => exact ⟨hz.2, rfl, rfl⟩
    | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_le hk
      obtain ⟨hu, hF, hG⟩ := ih hkn.le
      have hw : exp^[k] z ∈ upperLeft L := ⟨hpath k hkn, hu⟩
      rw [iterate_succ_apply']
      exact ⟨(h.toUpperFixed.exp_upperDisk hw).2, (h.per _ hw).trans hF, (j.per _ hw).trans hG⟩
  obtain ⟨hu, hF, hG⟩ := step n le_rfl
  exact ⟨_, ⟨⟨hn, hu⟩, hr⟩, hF, hG⟩

/-- A chart transition is holomorphic on the full unit disk after filling
in the puncture, and Schwarz's lemma bounds its norm. -/
theorem PuncturedDiskChart.norm_le (h : PuncturedDiskChart L F) (j : PuncturedDiskChart L G)
    (hz : z ∈ upperDisk L) : ‖G z‖ ≤ ‖F z‖ := by
  classical
  have hcap (w : ℂ) (hw : ‖w‖ < 1 ∧ w ≠ 0) : ∃ q ∈ upperCap L, F q = w := by
    obtain ⟨v, hv, hvF⟩ := h.onto w hw.1 hw.2
    obtain ⟨q, hq, hqF⟩ := h.toUpperMap.representative hv
    exact ⟨q, hq, hqF.trans hvF⟩
  let T (w : ℂ) := if hw : ‖w‖ < 1 ∧ w ≠ 0 then G (hcap w hw).choose else 0
  have hT_zero : T 0 = 0 := by simp [T]
  have hT_bound (w : ℂ) (hw : ‖w‖ < 1 ∧ w ≠ 0) : ‖T w‖ < 1 := by
    dsimp only [T]
    rw [dif_pos hw]
    exact j.bound _ (hcap w hw).choose_spec.1.1
  have hT_cap (q : ℂ) (hq : q ∈ upperCap L) : T (F q) = G q := by
    have hw : ‖F q‖ < 1 ∧ F q ≠ 0 := ⟨h.bound q hq.1, h.nonzero q hq.1⟩
    dsimp only [T]
    rw [dif_pos hw]
    have hq' := (hcap (F q) hw).choose_spec
    exact congrArg G (h.single hq'.1 hq hq'.2)
  have hT_eq (v : ℂ) (hv : v ∈ upperDisk L) : T (F v) = G v := by
    obtain ⟨q, hq, hqF, hqG⟩ := h.toUpperMap.common_representative j.toUpperMap hv
    rw [← hqF, hT_cap q hq, hqG]
  have hT_diff (w : ℂ) (hw : ‖w‖ < 1 ∧ w ≠ 0) : DifferentiableAt ℂ T w := by
    obtain ⟨q, hq, rfl⟩ := hcap w hw
    have hd : deriv F q ≠ 0 := h.deriv_cap hq
    have hs : HasStrictDerivAt F (deriv F q) q := by
      obtain ⟨p, hp⟩ := h.hol q hq.1
      rw [hp.deriv]
      exact hp.hasStrictDerivAt
    let Q := hs.localInverse F (deriv F q) q hd
    have hQ : Q (F q) = q := (hs.hasStrictFDerivAt_equiv hd).localInverse_apply_image
    have hQ_diff : DifferentiableAt ℂ Q (F q) := (hs.to_localInverse hd).differentiableAt
    have hQ_mem : Q (F q) ∈ upperDisk L := by
      rw [hQ]
      exact hq.1
    have hQ_in : ∀ᶠ u in 𝓝 (F q), Q u ∈ upperDisk L :=
      hQ_diff.continuousAt.eventually_mem ((upperDisk_open L).mem_nhds hQ_mem)
    have hQ_inv : ∀ᶠ u in 𝓝 (F q), F (Q u) = u :=
      (hs.hasStrictFDerivAt_equiv hd).eventually_right_inverse
    have hcomp : DifferentiableAt ℂ (G ∘ Q) (F q) :=
      (j.hol (Q (F q)) hQ_mem).differentiableAt.comp (F q) hQ_diff
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hQ_in, hQ_inv] with u hu he
    change T u = G (Q u)
    exact (congrArg T he.symm).trans (hT_eq _ hu)
  have hp : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖w‖ < 1 ∧ w ≠ 0 := by
    have hnear : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < 1 :=
      (isOpen_lt continuous_norm continuous_const).eventually_mem (by simp)
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
      with w hw hne
    exact ⟨hw, hne⟩
  have hdiff := hp.mono hT_diff
  have hbounded : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) (fun w => ‖T w - T 0‖) := by
    refine ⟨1, eventually_map.mpr ?_⟩
    filter_upwards [hp] with w hw
    simpa [hT_zero] using (hT_bound w hw).le
  have ht := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    hdiff hbounded
  have hF_punctured : Tendsto F (𝓝[upperDisk L] L) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within F h.tip
      (eventually_mem_nhdsWithin.mono fun v hv => h.nonzero v hv)
  have hcomp := (ht.comp hF_punctured).congr' (eventually_mem_nhdsWithin.mono hT_eq)
  haveI : NeBot (𝓝[upperDisk L] L) := h.toUpperFixed.nhdsWithin_upperDisk_neBot
  have hlim : limUnder (𝓝[≠] (0 : ℂ)) T = 0 := tendsto_nhds_unique hcomp j.tip
  have hcont : ContinuousAt T 0 := by
    apply continuousAt_iff_punctured_nhds.mpr
    simpa only [hlim, hT_zero] using ht
  have hA₀ := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff hcont
  have hdiffOn : DifferentiableOn ℂ T (ball 0 1) := by
    intro w hw
    by_cases he : w = 0
    · subst w
      exact hA₀.differentiableAt.differentiableWithinAt
    · exact (hT_diff w ⟨mem_ball_zero_iff.mp hw, he⟩).differentiableWithinAt
  have hmap : MapsTo T (ball 0 1) (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff]
    by_cases he : w = 0
    · simp [he, hT_zero]
    · exact hT_bound w ⟨mem_ball_zero_iff.mp hw, he⟩
  simpa only [hT_eq z hz] using
    Complex.norm_le_norm_of_mapsTo_ball_self hdiffOn hmap hT_zero (h.bound z hz)

/-- Two punctured-disk charts for the same fixed point agree in norm. -/
theorem PuncturedDiskChart.norm_eq (h : PuncturedDiskChart L F) (j : PuncturedDiskChart L G)
    (hz : z ∈ upperDisk L) : ‖F z‖ = ‖G z‖ :=
  le_antisymm (j.norm_le h hz) (h.norm_le j hz)

end

end FiniteJulia
