import FiniteJulia.Kneser.Extremal
import FiniteJulia.Kneser.TipLanding

/-! The extremal embedding omits at most the value at the puncture.
A holomorphic logarithm of a nonvanishing periodic function with
nonzero tip limit is periodic, so the square-root variation is allowed. -/
open Complex Set Filter Topology Metric
open scoped Real
namespace FiniteJulia
noncomputable section

variable {L c a p : ℂ} {F H : ℂ → ℂ}

lemma UpperMap.periodic_log (h : UpperMap L F)
    (ht : Tendsto F (𝓝[upperDisk L] L) (𝓝 c)) (hc : c ≠ 0)
    (ha : AnalyticOnNhd ℂ H (upperDisk L)) (he : ∀ z ∈ upperDisk L, exp (H z) = F z) :
    UpperMap L H := by
  have hL := h.toUpperFixed
  have hu : Tendsto (fun z => F z / c) (𝓝[upperDisk L] L) (𝓝 1) := by
    simpa only [div_self hc] using ht.div_const c
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhdsWithin_iff.mp
    (hu.eventually (isOpen_slitPlane.eventually_mem one_mem_slitPlane))
  let U := ball L r ∩ upperDisk L
  have ho : IsOpen U := isOpen_ball.inter (upperDisk_open _)
  have hco : IsPreconnected U := ((convex_ball L r).inter (upperDisk_convex _)).isPreconnected
  have hexp : Tendsto exp (𝓝 L) (𝓝 L) := by
    simpa only [h.fixed] using continuous_exp.continuousAt.tendsto (x := L)
  haveI : NeBot (𝓝[upperLeft L] L) := hL.nhdsWithin_leftUpper_neBot
  have hh₁ : ∀ᶠ z in 𝓝[upperLeft L] L, z ∈ ball L r :=
    nhdsWithin_le_nhds (ball_mem_nhds L hr)
  have hh₂ : ∀ᶠ z in 𝓝[upperLeft L] L, exp z ∈ ball L r :=
    (hexp.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds L hr)
  obtain ⟨x,hx,hb,hb'⟩ := (eventually_mem_nhdsWithin.and (hh₁.and hh₂)).exists
  have hxU : x ∈ U := ⟨hb,upperLeft_subset L hx⟩
  have hxU' : exp x ∈ U := ⟨hb',hL.exp_upperDisk hx⟩
  let T := fun z => log (F z / c) + (H x - log (F x / c))
  have hT : AnalyticOnNhd ℂ T U := fun z hz =>
    (((h.hol z hz.2).fun_div analyticAt_const hc).clog (hrb hz)).add analyticAt_const
  have hg : EqOn H T U := by
    apply eqOn_of_exp_eq ho hco (fun z hz => ha z hz.2) hT hxU
    · unfold T
      ring
    intro z hz
    have hxne : F x ≠ 0 := (he _ hxU.2).symm ▸ exp_ne_zero _
    have hne : F z / c ≠ 0 := slitPlane_ne_zero (hrb hz)
    unfold T
    rw [exp_add,exp_sub,exp_log hne,exp_log (div_ne_zero hxne hc),he z hz.2,he x hxU.2]
    field_simp
  have hh : H (exp x) = H x := by
    rw [hg hxU',hg hxU]
    unfold T
    rw [h.per x hx]
  have ha' : AnalyticOnNhd ℂ (fun z => H (exp z)) (upperLeft L) :=
    fun z hz => (ha _ (hL.exp_upperDisk hz)).comp' analyticAt_cexp
  refine ⟨hL,ha,fun z hz => eqOn_of_exp_eq (upperLeft_open L)
    (upperLeft_convex L).isPreconnected ha' (fun w hw => ha w (upperLeft_subset L hw))
    hx hh ?_ hz⟩
  intro z hz
  exact (he _ (hL.exp_upperDisk hz)).trans ((h.per z hz).trans (he _ (upperLeft_subset L hz)).symm)

theorem CapEmbedding.square_root (h : CapEmbedding L F)
    (hb : ∀ z ∈ upperDisk L, ‖F z‖ < 1) (hn : ∀ z ∈ upperDisk L, F z ≠ 0)
    (ht : Tendsto F (𝓝[upperDisk L] L) (𝓝 c)) (hc : c ≠ 0) :
    ∃ G : ℂ → ℂ, CapEmbedding L G ∧ (∀ z ∈ upperDisk L, ‖G z‖ < 1) ∧
      ∀ z ∈ upperDisk L, G z ^ 2 = F z := by
  obtain ⟨g,hg,he⟩ := h.toUpperFixed.exists_analytic_log_upperDisk h.hol hn
  have hp := h.toUpperMap.periodic_log ht hc hg he
  let G := fun z => exp (g z / 2)
  have hsq (z : ℂ) (hz : z ∈ upperDisk L) : G z ^ 2 = F z := by
    unfold G
    rw [sq,← exp_add,add_halves,he z hz]
  refine ⟨G,⟨⟨h.toUpperFixed,?_,?_⟩,?_⟩,?_,hsq⟩
  · exact fun z hz => ((hg z hz).fun_div analyticAt_const two_ne_zero).cexp
  · intro z hz
    unfold G
    rw [hp.per _ hz]
  · intro z hz w hw hzw
    apply h.single hz hw
    rw [← hsq z hz.1,← hsq w hw.1,hzw]
  · intro z hz
    have ht' := hb z hz
    rw [← hsq z hz,norm_pow] at ht'
    nlinarith [norm_nonneg (G z)]

theorem NormalizedEmbedding.tip_limit (h : NormalizedEmbedding L p F) :
    ∃ c : ℂ, ‖c‖ < 1 ∧ Tendsto F (𝓝[upperDisk L] L) (𝓝 c) := by
  have hL := h.toUpperFixed
  haveI := hL.nhdsWithin_upperDisk_neBot
  have hb := fun z hz => (h.bound z hz).le
  obtain ⟨c,ht⟩ := hL.upper_limit h.hol (fun z hz hu => h.per z ⟨hz,hu⟩) hb
  have hc : ‖c‖ ≤ 1 := le_of_tendsto ht.norm (eventually_mem_nhdsWithin.mono hb)
  have hn : closedBall (0 : ℂ) 1 ∈ 𝓝 c := by
    have hi := h.toCapEmbedding.open_at_tip hb ht (univ_mem : Set.univ ∈ 𝓝 L)
    filter_upwards [mem_nhdsWithin_iff_eventually.mp hi] with y hy
    rw [mem_closedBall_zero_iff]
    by_cases he : y = c
    · exact he ▸ hc
    obtain ⟨z,hz,rfl⟩ := hy he
    exact hb z hz.1.1
  rw [← mem_interior_iff_mem_nhds,interior_closedBall _ one_ne_zero,mem_ball_zero_iff] at hn
  exact ⟨c,hn,ht⟩

/-- The classical square-root improvement excludes every other omitted value. -/
theorem Extremal.surjective_off_tip (h : Extremal L p F)
    (hc : ‖c‖ < 1) (ht : Tendsto F (𝓝[upperDisk L] L) (𝓝 c))
    (ha : ‖a‖ < 1) (hne : a ≠ c) : ∃ z ∈ upperDisk L, F z = a := by
  by_contra! hn
  have hi := diskShift_injOn ha
  have hnz {z : ℂ} (hz : ‖z‖ < 1) (hne : z ≠ a) : diskShift a z ≠ 0 := by
    rw [← diskShift_self a]
    exact fun he => hne (hi (mem_ball_zero_iff.mpr hz) (mem_ball_zero_iff.mpr ha) he)
  have hS := h.toCapEmbedding.shift h.bound ha
  obtain ⟨G,hG,hb,hsq⟩ := hS.square_root
    (fun z hz => diskShift_norm_lt_one ha (h.bound z hz))
    (fun z hz => hnz (h.bound z hz) (hn z hz))
    ((diskShift_analyticAt ha hc.le).continuousAt.tendsto.comp ht) (hnz hc hne.symm)
  have hp := h.center.1
  have hgp := hb p hp
  have hT : NormalizedEmbedding L p (fun z => diskShift (G p) (G z)) :=
    ⟨hG.shift hb hgp,h.center,diskShift_self _, fun z hz => diskShift_norm_lt_one hgp (hb z hz)⟩
  have hsq' : ∀ᶠ z in 𝓝 p, G z ^ 2 = diskShift a (F z) :=
    ((upperDisk_open L).eventually_mem hp).mono fun z hz => hsq z hz
  exact (not_lt_of_ge (h.optimal _ hT))
    (norm_deriv_improves h.zero (h.toCapEmbedding.deriv_cap h.center) (h.hol p hp) (hG.hol p hp)
      ha hsq')

end
end FiniteJulia
