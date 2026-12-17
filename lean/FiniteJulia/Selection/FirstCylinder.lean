import FiniteJulia.Kneser.GlobalLift
import FiniteJulia.Kneser.ChartOnto
import FiniteJulia.Kneser.Kneser
import FiniteJulia.Estimates.TipLog
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Transition from the first cylinder to the Kneser disk, including the
filled upper tip. -/

open Complex Filter Function Metric Set Topology

namespace FiniteJulia

def firstCylinderDomain (L : ℂ) (g : ℂ → ℂ) : Set ℂ :=
  insert 0 (firstCylinder L g '' upperDisk L)

theorem firstCylinder_ne_zero (L : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    firstCylinder L g z ≠ 0 := exp_ne_zero _

theorem UpperFixed.firstCylinder_tip {L : ℂ} {g : ℂ → ℂ} (hL : UpperFixed L)
    (hg : AnalyticOnNhd ℂ g upperPlane) :
    Tendsto (firstCylinder L g) (𝓝[upperDisk L] L) (𝓝 0) := by
  have hid (z : ℂ) : dslope (id : ℂ → ℂ) L z = 1 := by
    by_cases hz : z = L
    · simp [hz]
    have he := sub_smul_dslope (id : ℂ → ℂ) L z
    change (z - L) * dslope id L z = z - L at he
    exact mul_left_cancel₀ (sub_ne_zero.mpr hz) (he.trans (mul_one _).symm)
  have hlog := tipLog_stripExp_tendsto (χ := id) hL analyticAt_id (by simp)
  have hsub : 𝓝[upperDisk L] L ≤ 𝓝[disk L] L :=
    nhdsWithin_mono L inter_subset_left
  have hlog' : Tendsto (fun z => stripExp L (displacementLog L z)) (𝓝[upperDisk L] L) (𝓝 0) := by
    simpa only [tipLog, displacementLog, hid, log_one, add_zero] using hlog.mono_left hsub
  have hg' : Tendsto (fun z => stripExp L (g z)) (𝓝[upperDisk L] L) (𝓝 (stripExp L (g L))) := by
    exact ((hg L hL.pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul
      (stripFrequency L) |>.cexp
  have hh := hg'.mul hlog'
  change Tendsto (fun z => exp (stripFrequency L * (g z + displacementLog L z)))
    (𝓝[upperDisk L] L) (𝓝 0)
  simpa only [stripExp, mul_add, exp_add, mul_zero] using hh

private theorem common_cap_point {L : ℂ} {F G : ℂ → ℂ}
    (h : UpperMap L F) (j : UpperMap L G) {z : ℂ} (hz : z ∈ upperDisk L) :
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

/-- The unit disk maps conformally onto the first cylinder with its tip
filled. The equality on the Kneser cylinder fixes the transition. -/
theorem AngularLift.firstCylinder_uniformization {L : ℂ} {χ g : ℂ → ℂ}
    (h : AngularLift L χ g) (hg : AnalyticOnNhd ℂ g upperPlane) :
    ∃ J : ℂ → ℂ, J 0 = 0 ∧ AnalyticOnNhd ℂ J (ball 0 1) ∧
      BijOn J (ball 0 1) (firstCylinderDomain L g) ∧
      ∀ z ∈ upperDisk L, J (cylinder kneser z) = firstCylinder L g z := by
  classical
  have hL := h.toUpperFixed.eq_upperFixedPoint
  subst L
  let L := upperFixedPoint
  let F := cylinder kneser
  let G := firstCylinder L g
  have hF : PuncturedDiskChart L F := kneser_chart.punctured
  have hG : CapEmbedding L G := h.embedding hg
  have hGtip := h.toUpperFixed.firstCylinder_tip hg
  have hG0 (z : ℂ) : G z ≠ 0 := firstCylinder_ne_zero L g z
  have hCap (w : ℂ) (hw : ‖w‖ < 1 ∧ w ≠ 0) :
      ∃ q ∈ upperCap L, F q = w := by
    obtain ⟨z, hz, hFz⟩ := hF.onto w hw.1 hw.2
    obtain ⟨q, hq, hFq⟩ := hF.toUpperMap.representative hz
    exact ⟨q, hq, hFq.trans hFz⟩
  let J (w : ℂ) := if hw : ‖w‖ < 1 ∧ w ≠ 0 then G (hCap w hw).choose else 0
  have hJ0 : J 0 = 0 := by simp [J]
  have hJcap (q : ℂ) (hq : q ∈ upperCap L) : J (F q) = G q := by
    have hw : ‖F q‖ < 1 ∧ F q ≠ 0 := ⟨hF.bound q hq.1, hF.nonzero q hq.1⟩
    dsimp only [J]
    rw [dif_pos hw]
    have hq' := (hCap (F q) hw).choose_spec
    exact congrArg G (hF.single hq'.1 hq hq'.2)
  have hJeq (z : ℂ) (hz : z ∈ upperDisk L) : J (F z) = G z := by
    obtain ⟨q, hq, hqF, hqG⟩ := common_cap_point hF.toUpperMap hG.toUpperMap hz
    rw [← hqF, hJcap q hq, hqG]
  have hJdiff (w : ℂ) (hw : ‖w‖ < 1 ∧ w ≠ 0) : DifferentiableAt ℂ J w := by
    obtain ⟨q, hq, rfl⟩ := hCap w hw
    have hd := hF.deriv_cap hq
    have hs : HasStrictDerivAt F (deriv F q) q := by
      obtain ⟨p, hp⟩ := hF.hol q hq.1
      rw [hp.deriv]
      exact hp.hasStrictDerivAt
    let Q := hs.localInverse F (deriv F q) q hd
    have hQ : Q (F q) = q := (hs.hasStrictFDerivAt_equiv hd).localInverse_apply_image
    have hQd : DifferentiableAt ℂ Q (F q) := (hs.to_localInverse hd).differentiableAt
    have hQmem : Q (F q) ∈ upperDisk L := hQ.symm ▸ hq.1
    have hQnear := hQd.continuousAt.eventually_mem ((upperDisk_open L).mem_nhds hQmem)
    have hQinv : ∀ᶠ u in 𝓝 (F q), F (Q u) = u :=
      (hs.hasStrictFDerivAt_equiv hd).eventually_right_inverse
    apply ((hG.hol _ hQmem).differentiableAt.comp (F q) hQd).congr_of_eventuallyEq
    filter_upwards [hQnear, hQinv] with u hu he
    exact (congrArg J he.symm).trans (hJeq _ hu)
  have hJlim : Tendsto J (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let V := {z : ℂ | z ∈ upperDisk L → dist (G z) 0 < ε}
    have hV : V ∈ 𝓝 L := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hGtip ε hε)
    have he := hF.toCapEmbedding.open_at_tip (fun z hz => (hF.bound z hz).le) hF.tip hV
    filter_upwards [he] with w hw
    obtain ⟨q, hq, rfl⟩ := hw
    rw [hJcap q hq.1]
    exact hq.2 hq.1.1
  have hJanalytic : AnalyticOnNhd ℂ J (ball 0 1) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro w hw
    by_cases hw0 : w = 0
    · subst w
      have hcont : ContinuousAt J 0 := continuousAt_iff_punctured_nhds.mpr (hJ0.symm ▸ hJlim)
      have hdiff : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ J z := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) zero_lt_one),
          eventually_mem_nhdsWithin] with z hz hz0
        exact hJdiff z ⟨mem_ball_zero_iff.mp hz, hz0⟩
      exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        hdiff hcont).differentiableAt.differentiableWithinAt
    · exact (hJdiff w ⟨mem_ball_zero_iff.mp hw, hw0⟩).differentiableWithinAt
  have hJmap : MapsTo J (ball 0 1) (firstCylinderDomain L g) := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0, hJ0, firstCylinderDomain]
    obtain ⟨q, hq, rfl⟩ := hCap w ⟨mem_ball_zero_iff.mp hw, hw0⟩
    rw [hJcap q hq]
    exact mem_insert_of_mem 0 ⟨q, hq.1, rfl⟩
  have hJinj : InjOn J (ball 0 1) := by
    intro u hu v hv he
    rcases eq_or_ne u 0 with rfl | hu0
    · rcases eq_or_ne v 0 with rfl | hv0
      · rfl
      obtain ⟨q, hq, rfl⟩ := hCap v ⟨mem_ball_zero_iff.mp hv, hv0⟩
      rw [hJ0, hJcap q hq] at he
      exact (hG0 q he.symm).elim
    · rcases eq_or_ne v 0 with rfl | hv0
      · obtain ⟨q, hq, rfl⟩ := hCap u ⟨mem_ball_zero_iff.mp hu, hu0⟩
        rw [hJ0, hJcap q hq] at he
        exact (hG0 q he).elim
      obtain ⟨q, hq, rfl⟩ := hCap u ⟨mem_ball_zero_iff.mp hu, hu0⟩
      obtain ⟨r, hr, rfl⟩ := hCap v ⟨mem_ball_zero_iff.mp hv, hv0⟩
      rw [hJcap q hq, hJcap r hr] at he
      exact congrArg F (hG.single hq hr he)
  have hJsurj : SurjOn J (ball 0 1) (firstCylinderDomain L g) := by
    intro w hw
    rcases mem_insert_iff.mp hw with rfl | ⟨z, hz, rfl⟩
    · exact ⟨0, mem_ball_self zero_lt_one, hJ0⟩
    · exact ⟨F z, mem_ball_zero_iff.mpr (hF.bound z hz), hJeq z hz⟩
  exact ⟨J, hJ0, hJanalytic, ⟨hJmap, hJinj, hJsurj⟩, hJeq⟩

/-- The analytic coordinate on the filled first cylinder. -/
theorem AngularLift.firstCylinder_transition {L : ℂ} {χ g : ℂ → ℂ}
    (h : AngularLift L χ g) (hg : AnalyticOnNhd ℂ g upperPlane) :
    ∃ κ : ℂ → ℂ, IsOpen (firstCylinderDomain L g) ∧
      BijOn κ (firstCylinderDomain L g) (ball 0 1) ∧
      AnalyticOnNhd ℂ κ (firstCylinderDomain L g) ∧
      (∀ w ∈ firstCylinderDomain L g, deriv κ w ≠ 0) ∧ κ 0 = 0 ∧
      ∀ z ∈ upperDisk L, κ (firstCylinder L g z) = cylinder kneser z := by
  obtain ⟨J, hJ0, hJh, hJ, hJeq⟩ := h.firstCylinder_uniformization hg
  let Ω := firstCylinderDomain L g
  let κ := invFunOn J (ball (0 : ℂ) 1)
  have hinv := hJ.invOn_invFunOn
  have hκmap : MapsTo κ Ω (ball 0 1) := hJ.surjOn.mapsTo_invFunOn
  have hκinj : InjOn κ Ω := hinv.2.injOn
  have hκsurj : SurjOn κ Ω (ball 0 1) :=
    fun z hz => ⟨J z, hJ.mapsTo hz, hinv.1 hz⟩
  have hJd (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : deriv J z ≠ 0 :=
    deriv_ne_zero_of_analyticAt_injOn_nhds (hJh z hz) (isOpen_ball.mem_nhds hz) hJ.injOn
  have hΩ : IsOpen Ω := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hJ.surjOn hw
    exact map_nhds_of_analytic_regular (hJh z hz) (hJd z hz)
      ((Filter.image_mem_map (isOpen_ball.mem_nhds hz)) |> fun he =>
        Filter.mem_of_superset he (image_subset_iff.mpr hJ.mapsTo))
  have hκh : AnalyticOnNhd ℂ κ Ω := by
    apply DifferentiableOn.analyticOnNhd _ hΩ
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hJ.surjOn hw
    have hd := hJd z hz
    have hs : HasStrictDerivAt J (deriv J z) z := by
      obtain ⟨p, hp⟩ := hJh z hz
      rw [hp.deriv]
      exact hp.hasStrictDerivAt
    let Q := hs.localInverse J (deriv J z) z hd
    have hQ : Q (J z) = z := (hs.hasStrictFDerivAt_equiv hd).localInverse_apply_image
    have hQd : DifferentiableAt ℂ Q (J z) := (hs.to_localInverse hd).differentiableAt
    have hQnear : ∀ᶠ u in 𝓝 (J z), Q u ∈ ball (0 : ℂ) 1 :=
      hQd.continuousAt.eventually_mem (isOpen_ball.mem_nhds (hQ.symm ▸ hz))
    have hQinv : ∀ᶠ u in 𝓝 (J z), J (Q u) = u :=
      (hs.hasStrictFDerivAt_equiv hd).eventually_right_inverse
    apply DifferentiableAt.differentiableWithinAt
    apply hQd.congr_of_eventuallyEq
    filter_upwards [hQnear, hQinv] with u hu he
    exact (congrArg κ he.symm).trans (hinv.1 hu)
  refine ⟨κ, hΩ, ⟨hκmap, hκinj, hκsurj⟩, hκh, ?_, ?_, ?_⟩
  · exact fun w hw => deriv_ne_zero_of_analyticAt_injOn_nhds (hκh w hw) (hΩ.mem_nhds hw) hκinj
  · simpa only [hJ0] using hinv.1 (mem_ball_self (x := (0 : ℂ)) (zero_lt_one : (0 : ℝ) < 1))
  · intro z hz
    rw [← hJeq z hz]
    have hL : L = upperFixedPoint := h.toUpperFixed.eq_upperFixedPoint
    exact hinv.1 (mem_ball_zero_iff.mpr (kneser_chart.punctured.bound z (by rwa [← hL])))

end FiniteJulia
