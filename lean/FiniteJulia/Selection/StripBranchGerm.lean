import FiniteJulia.Selection.StripBranchSeam

/-! Analytic local representatives of the logarithm on the upper band. -/

namespace FiniteJulia

open Complex Filter Metric Set Topology
noncomputable section

namespace StripMap

variable {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F) (hL : UpperFixed L)
include h hL

theorem representative_log_near {u : ℂ} (hu : u ∈ halfStrip L) (n : ℕ) :
    ∀ᶠ z in 𝓝 u, (F z).re ≤ 0 → stripLiftLog L F (turnPoint F n z - stripShift L F) = turnLog L n z := by
  have hself : ∀ᶠ z in 𝓝 u, 0 ≤ z.im → (F z).re ≤ 0 →
      stripLiftLog L F (turnPoint F n z - stripShift L F) = turnLog L n z := by
    filter_upwards [h.near_edge_left (halfStrip_subset _ hu),
      continuous_im.continuousAt.eventually (gt_mem_nhds hu.2.2)] with z hz hy
    exact fun h0 hr => h.lift_turn_log hL ⟨hz h0 hy.le hr,h0,hy⟩ (by rw [sub_add_cancel])
  rcases hu.2.1.eq_or_lt with hu0|hupos
  · have hex : ∃ x ≤ 0, seamT L.im x = u.re := by
      rcases hu.1.lt_or_eq with hx|hx
      · obtain ⟨x,hx',ht⟩ := seamT_onto_negative hL hx
        exact ⟨x,hx'.le,ht⟩
      · exact ⟨0,le_rfl,(seamT_zero _).trans hx.symm⟩
    obtain ⟨x,hx,ht⟩ := hex
    have hxe : seamC L.im (x:ℂ) = u := by
      rw [hL.seamC_ofReal,ht]
      exact Complex.ext rfl hu0
    obtain ⟨r,hr⟩ := hL.seamPatch x hx
    have hd := slitPlane_ne_zero (hr.der _ (mem_ball_self hr.pos))
    obtain ⟨ψ,hψ,hψ₀,_,hψR⟩ := analytic_local_inverse_of_deriv_ne (hL.seamC_analyticAt x) hd
    rw [hxe] at hψ hψ₀ hψR
    have hp : Tendsto ψ (𝓝 u) (𝓝 (x:ℂ)) := by simpa only [hψ₀] using hψ.continuousAt.tendsto
    let d := (stripWidth L : ℂ)*I
    have htop : (x:ℂ) + d ∈ closedStrip L := by
      simp [closedStrip,d,hx,hL.stripWidth_pos.le]
    have htp : Tendsto (fun z => ψ z + d) (𝓝 u) (𝓝 ((x:ℂ)+d)) := hp.add_const _
    filter_upwards [hself, hψR,hp.eventually (h.seam x hx),hp.eventually (hL.turnLog_seam hx n),
      hp.eventually_mem (ball_mem_nhds _ hr.pos),htp.eventually (h.near_edge_left htop)]
      with z hz hzψ hseam he hb hleft
    intro hzr
    rcases le_or_gt 0 z.im with hy|hy
    · exact hz hy hzr
    have him : (ψ z).im < 0 := (hr.im_neg _ hb).mp (by rwa [hzψ])
    have hsmall := (abs_lt.mp (hr.small _ hb).1).1
    rw [hzψ] at he hseam
    have hsz : F (ψ z + d) = F z + fullTurn := hseam
    have hy₀ : 0 ≤ (ψ z + d).im := by
      simp only [d,add_im,mul_I_im,ofReal_re]; linarith [hL.stripWidth_pos]
    have hy₁ : (ψ z + d).im < stripWidth L := by simp [d,him]
    have hloc : ψ z + d ∈ halfStrip L :=
      ⟨hleft hy₀ hy₁.le (by simpa only [hsz,add_re,fullTurn_re,add_zero] using hzr),hy₀,hy₁⟩
    have hq : turnPoint F n z = turnPoint F (n+1) (ψ z + d) := by
      rw [turnPoint_succ,hsz,turnPoint]
    rw [hq, h.lift_turn_log hL hloc (by rw [sub_add_cancel])]
    exact he
  · filter_upwards [hself,continuous_im.continuousAt.eventually (lt_mem_nhds hupos)] with z hz hy
    exact hz hy.le

theorem lift_log_germ {q : ℂ} (hq : q ∈ leftBand) (hy : 0 ≤ q.im) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f q ∧ ∀ᶠ p in 𝓝 q, p.re ≤ 0 → stripLiftLog L F p = f p := by
  obtain ⟨n, u, hu, he⟩ := h.exists_turn hL (shift_into_band hq L F)
  let T (v : ℂ) := turnPoint F n v - stripShift L F
  have ha := h.hol _ (halfStrip_subset _ hu)
  have ht : AnalyticAt ℂ T u := ((ha.fun_add analyticAt_const).fun_sub analyticAt_const).fun_sub analyticAt_const
  have hd : HasDerivAt T (deriv F u) u :=
    ((ha.differentiableAt.hasDerivAt.add_const _).sub_const _).sub_const _
  have hd₀ : deriv T u ≠ 0 := by
    rw [hd.deriv]
    exact fun hn => (h.pos _ (halfStrip_subset _ hu)).ne (by simp [hn])
  have heq : T u = q := by dsimp only [T]; rw [he, add_sub_cancel_right]
  obtain ⟨g, hg, hgu, _, hTg⟩ := analytic_local_inverse_of_deriv_ne ht hd₀
  rw [heq] at hg hgu hTg
  have htG : Tendsto g (𝓝 q) (𝓝 u) := by simpa only [hgu] using hg.continuousAt.tendsto
  refine ⟨turnLog L n ∘ g, (h.turnLog_regular hL hu hq hy he).1.comp_of_eq hg hgu, ?_⟩
  filter_upwards [hTg, htG.eventually (h.representative_log_near hL hu n)] with p hp hh
  intro hpr
  have hp' : turnPoint F n (g p) = p + stripShift L F := sub_eq_iff_eq_add.mp hp
  have hre : (F (g p)).re = p.re := by simpa using congrArg Complex.re hp'
  rw [hp', add_sub_cancel_right] at hh
  exact hh (hre.trans_le hpr)

theorem lift_log_exp {q : ℂ} (hq : q ∈ leftBand) (hy : 0 ≤ q.im) :
    exp (stripLiftLog L F q) = stripLift L F q - L := by
  obtain ⟨n, u, hu, he⟩ := h.exists_turn hL (shift_into_band hq L F)
  rw [h.lift_turn_log hL hu he, stripLift, ← he, h.lift_turn hL n hu]
  exact (h.turnLog_regular hL hu hq hy he).2

end StripMap
end
end FiniteJulia
