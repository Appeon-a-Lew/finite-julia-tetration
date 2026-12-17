import FiniteJulia.Welding.StripRepresentatives
import FiniteJulia.Strip.StripExtension

/-! A change of strip representative leaves the lifted value unchanged.
The comparison is local in the complex plane, including the corners. -/

namespace FiniteJulia
open Complex Filter Set Metric Topology
open scoped ComplexConjugate
noncomputable section

variable {L : ℂ} {F : ℂ → ℂ}

theorem stripBase_top (L z : ℂ) :
    stripBase L (z + (stripWidth L : ℂ)*I) = stripPoint L (z + (Real.pi : ℂ)*I) := by
  unfold stripBase stripWidth
  push_cast
  congr 1
  ring

theorem stripBase_top_real (L : ℂ) (x : ℝ) :
    stripBase L (atHeight x (stripWidth L)) =
      (L + conj L * ↑(Real.exp x)) / ↑(1 + Real.exp x : ℝ) := by
  rw [atHeight,stripBase_top,stripPoint,exp_add,exp_pi_mul_I,← ofReal_exp]
  simp

theorem UpperFixed.top_im_small (hL : UpperFixed L) {x : ℝ} (hx : x ≤ 0) :
    (stripBase L (atHeight x (stripWidth L))).im ∈ Ioo (-Real.pi) Real.pi := by
  rw [stripBase_top_real, Complex.div_ofReal_im, add_im, Complex.mul_im, ofReal_im, ofReal_re, conj_im, mul_zero, zero_add]
  have hi := Real.exp_le_one_iff.mpr hx
  have hp := Real.exp_pos x
  have hd : 0 < 1 + Real.exp x := by positivity
  rw [mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> nlinarith [hL.pos, hL.lt, Real.pi_pos]

theorem UpperFixed.turnValue_seam (hL : UpperFixed L) {x : ℝ} (hx : x ≤ 0) (n : ℕ) :
    ∀ᶠ z in 𝓝 (x:ℂ), turnValue L (n+1) (z + (stripWidth L : ℂ)*I) =
      turnValue L n (seamC L.im z) := by
  have hmatch : ∀ᶠ z in 𝓝 (x:ℂ), exp (stripBase L (z + (stripWidth L : ℂ)*I)) =
      stripBase L (seamC L.im z) := by
    filter_upwards [hL.stripPoint_exp_seam x] with z hz
    rw [stripBase_top]
    exact hz
  cases n with
  | succ n =>
    filter_upwards [hmatch] with z hz
    rw [turnValue, Function.iterate_succ_apply, hz, turnValue]
  | zero =>
    have hm : atHeight x (stripWidth L) ∈ closedStrip L := by
      simp [closedStrip,hx,hL.stripWidth_pos.le]
    have hne : stripBaseExp L (atHeight x (stripWidth L)) ≠ 1 := by
      rw [ne_eq,hL.stripBaseExp_eq_one_iff hm]
      intro he
      have hi := congrArg Complex.im he
      simp only [atHeight_im,stripWidth] at hi
      linarith [Real.pi_pos]
    have hc : ContinuousAt (fun z : ℂ => (stripBase L (z + (stripWidth L : ℂ)*I)).im) (x:ℂ) :=
      continuous_im.continuousAt.comp
        ((stripBase_analyticAt hne).continuousAt.comp
          (f := fun z : ℂ => z + (stripWidth L : ℂ)*I) (continuousAt_id.add continuousAt_const))
    filter_upwards [hmatch,hc.eventually (isOpen_Ioo.eventually_mem (hL.top_im_small hx))] with z he hi
    rw [turnValue, turnValue, ← he, log_exp hi.1 hi.2.le, Function.iterate_zero_apply]

namespace StripMap

variable (h : StripMap L F)
include h

/-- Near any point of the closed strip the sign of the mapped real
coordinate determines which side of the vertical boundary one is on. -/
theorem near_edge_left {u : ℂ} (hu : u ∈ closedStrip L) :
    ∀ᶠ z in 𝓝 u, 0 ≤ z.im → z.im ≤ stripWidth L → (F z).re ≤ 0 → z.re ≤ 0 := by
  rcases hu.1.lt_or_eq with hl|he
  · filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds hl)] with z hz
    exact fun _ _ _ => hz.le
  have ha := h.hol u hu
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and
    ((continuous_re.continuousAt.comp ha.deriv.continuousAt).eventually (lt_mem_nhds (h.pos u hu))))
  have ht : Tendsto (fun z : ℂ => atHeight 0 z.im) (𝓝 u) (𝓝 u) := by
    have hc : Continuous (fun z : ℂ => atHeight 0 z.im) :=
      continuous_const.add ((continuous_ofReal.comp continuous_im).mul continuous_const)
    have he' : atHeight 0 u.im = u := by rw [← he,atHeight_re_im]
    simpa only [he'] using hc.continuousAt.tendsto (x := u)
  filter_upwards [ball_mem_nhds u hr, ht.eventually_mem (ball_mem_nhds u hr)] with z hz hz₀
  intro hy hy' hle
  by_contra! hgt
  have hs := re_dslope_pos_of_convex (convex_ball u r)
    (fun w hw => (hb hw).1.differentiableAt) (fun w hw => (hb hw).2) hz₀ hz
  have hid := congrArg Complex.re (sub_smul_dslope F (atHeight 0 z.im) z)
  have hre : (F (atHeight 0 z.im)).re = 0 :=
    h.edge _ (by simp [closedStrip,hy,hy']) (atHeight_re _ _)
  simp only [smul_eq_mul,mul_re,sub_re,sub_im,atHeight_re,atHeight_im,
    sub_self,zero_mul,sub_zero,hre] at hid
  exact hle.not_gt (hid ▸ mul_pos hgt hs)

variable (hL : UpperFixed L)
include hL

theorem representative_near {u : ℂ} (hu : u ∈ halfStrip L) (n : ℕ) :
    ∀ᶠ z in 𝓝 u, (F z).re ≤ 0 → liftedValue L F (turnPoint F n z) = turnValue L n z := by
  have hself : ∀ᶠ z in 𝓝 u, 0 ≤ z.im → (F z).re ≤ 0 →
      liftedValue L F (turnPoint F n z) = turnValue L n z := by
    filter_upwards [h.near_edge_left (halfStrip_subset _ hu),
      continuous_im.continuousAt.eventually (gt_mem_nhds hu.2.2)] with z hz hy
    exact fun h0 hr => h.lift_turn hL n ⟨hz h0 hy.le hr,h0,hy⟩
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
    filter_upwards [hself, hψR,hp.eventually (h.seam x hx),hp.eventually (hL.turnValue_seam hx n),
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
    rw [hq,h.lift_turn hL _ hloc]
    exact he
  · filter_upwards [hself,continuous_im.continuousAt.eventually (lt_mem_nhds hupos)] with z hz hy
    exact hz hy.le

end StripMap
end
end FiniteJulia
