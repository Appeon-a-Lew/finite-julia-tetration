import FiniteJulia.Welding.StripAuxiliary
import FiniteJulia.Welding.StripLiftGerm
import FiniteJulia.Selection.StripCapLog
import FiniteJulia.Welding.WeldingTrace

/-! At the real ends of the welding arcs, the second value lies in the
interior image of the real diameter or its exponential. -/

namespace FiniteJulia

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace StripMap

variable {L : ℂ} {F : ℂ → ℂ}

private theorem real_stripBase_norm_ge (hL : UpperFixed L) {y : ℝ}
    (hy : y ∈ Icc 0 (stripWidth L)) (hyπ : y ≤ Real.pi) (hne : y ≠ Real.pi - L.im) :
    ‖L‖ ≤ ‖stripBase L (atHeight 0 y)‖ := by
  have hu : atHeight 0 y ∈ closedStrip L := by
    simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im, le_refl, true_and] using hy
  have hξ : stripBaseExp L (atHeight 0 y) ≠ 1 := by
    rw [ne_eq, hL.stripBaseExp_eq_one_iff hu]
    exact fun h => hne (by simpa only [atHeight_im] using congrArg Complex.im h)
  refine le_of_not_gt fun hlt => hyπ.not_gt ?_
  simpa only [atHeight_im] using (hL.stripBase_norm_lt_iff hu.2.1 hu.2.2 hξ).mp hlt

theorem lift_real_endpoint_comparison (h : StripMap L F) (hL : UpperFixed L) :
    (stripLift L F 0).re ≤ -‖L‖ ∧ L.re ≤ (stripLift L F ((Real.pi : ℂ) * I)).re := by
  obtain ⟨y, ⟨hy, hF⟩, _⟩ := h.stripMid_right hL
  obtain ⟨t, ⟨ht, hT⟩, _⟩ := h.stripMid_left hL
  have hy₀ : Real.pi - L.im < y := by linarith only [hy.1]
  have ht₀ : t < Real.pi - L.im := by linarith only [ht.2, hL.lt, Real.pi_gt_three]
  have hπW : Real.pi < stripWidth L := by unfold stripWidth; linarith only [hL.lt, Real.pi_pos]
  have hyv : atHeight 0 y ∈ halfStrip L := by
    simp only [halfStrip, mem_setOf_eq, atHeight_re, atHeight_im, le_refl, true_and]
    exact ⟨by linarith only [hy₀, hL.lt, Real.pi_pos], hy.2.trans_lt hπW⟩
  have htv : atHeight 0 t ∈ halfStrip L := by
    simp only [halfStrip, mem_setOf_eq, atHeight_re, atHeight_im, le_refl, true_and]
    exact ⟨ht.1.le, by linarith only [ht₀, hL.pos, hπW]⟩
  have hyξ : stripBaseExp L (atHeight 0 y) ≠ 1 := by
    rw [ne_eq, hL.stripBaseExp_eq_one_iff (halfStrip_subset L hyv)]
    exact fun he => hy₀.ne' (by simpa only [atHeight_im] using congrArg Complex.im he)
  have htξ : stripBaseExp L (atHeight 0 t) ≠ 1 := by
    rw [ne_eq, hL.stripBaseExp_eq_one_iff (halfStrip_subset L htv)]
    exact fun he => ht₀.ne (by simpa only [atHeight_im] using congrArg Complex.im he)
  have hlow := h.lift_base hL hyv
  have hlo₀ : F (atHeight 0 y) = stripShift L F :=
    Complex.ext (by rw [stripShift_re, h.edge _ (halfStrip_subset L hyv) (atHeight_re _ _)])
      (by rwa [stripShift_im])
  rw [hlo₀, sub_self] at hlow
  have hturn : turnPoint F 0 (atHeight 0 t) = (Real.pi : ℂ) * I + stripShift L F := by
    apply Complex.ext
    · rw [turnPoint_re, add_re, mul_I_re, ofReal_im, neg_zero, stripShift_re, add_zero]
      exact h.edge _ (halfStrip_subset L htv) (atHeight_re _ _)
    · rw [turnPoint_zero, add_im, fullTurn_im, add_im, mul_I_im, ofReal_re, stripShift_im]
      linarith only [hT]
  have hhigh : stripLift L F ((Real.pi : ℂ) * I) = log (stripBase L (atHeight 0 t)) := by
    rw [stripLift, ← hturn, h.lift_turn hL _ htv, turnValue]
  have hnormY := real_stripBase_norm_ge hL (y := y)
    (by simpa only [atHeight_im] using (halfStrip_subset L hyv).2) hy.2 hy₀.ne'
  have hnormT := real_stripBase_norm_ge hL (y := t)
    (by simpa only [atHeight_im] using (halfStrip_subset L htv).2)
    (by linarith only [ht₀, hL.pos]) ht₀.ne
  have hre := (hL.stripBase_re_lt_iff hyv.2.1 hyv.2.2.le hyξ).mpr
    ⟨by simpa only [atHeight_im] using hy₀, hyv.2.2⟩
  rw [← abs_re_eq_norm.mpr (hL.stripBase_im_eq_zero (atHeight_re 0 y) hyξ)] at hnormY
  have hYneg : (stripBase L (atHeight 0 y)).re < 0 := by
    by_contra! hY
    rw [abs_of_nonneg hY] at hnormY
    exact hre.not_ge ((Complex.re_le_norm L).trans hnormY)
  rw [abs_of_neg hYneg] at hnormY
  rw [hlow, hhigh, log_re]
  refine ⟨by linarith only [hnormY], ?_⟩
  have hlog := Real.log_le_log (zero_lt_one.trans hL.one_lt) hnormT
  rwa [← congrArg norm hL.fixed, norm_exp, Real.log_exp] at hlog

end StripMap

namespace LiftedCharts

variable {δ : ℝ} {Z X Y : ℂ → ℂ}

theorem endpoint_values (hc : LiftedCharts δ Z X Y) :
    X (-1) = Z 0 ∧ X 1 = Z ((Real.pi : ℂ) * I) := by
  have hδ := Real.sin_pos_of_pos_of_lt_pi hc.lift.pos hc.lift.lt
  have hm (w : ℂ) (hw : w.im = 0) : w - conj (weldingUnit δ) ≠ 0 := by
    intro he
    have him := congrArg Complex.im (sub_eq_zero.mp he)
    rw [hw, conj_im, weldingUnit_im] at him
    linarith only [him, hδ]
  have hminus : weldingMobius δ (-1) = 1 := by
    rw [weldingMobius, div_eq_iff (hm (-1) (by simp))]
    ring
  have hplus : weldingMobius δ 1 = -1 := by
    rw [weldingMobius, div_eq_iff (hm 1 (by simp))]
    ring
  have value {p q : ℂ} (hp : p.im = 0) (hn : ‖p‖ = 1)
      (hq : q.im ∈ Icc 0 Real.pi) (hJ : weldingMobius δ p = exp q) : X p = Z q := by
    have hp₀ : p ≠ weldingUnit δ := by
      intro he
      rw [he, weldingUnit_im] at hp
      exact hδ.ne' hp
    have hlog := (weldingMobius_logs hc.lift.pos hc.lift.lt hp.ge hp₀).2.2.self_of_nhds
    obtain ⟨hlo, hhi⟩ := hlog.2.2.1 hn.le
    have he : weldingLogUpper δ p p = q := by
      have h := hlog.1.trans hJ
      rw [← log_exp (by linarith only [hlo, Real.pi_pos]) hhi,
        ← log_exp (by linarith only [hq.1, Real.pi_pos]) hq.2, h]
    rw [hc.xu p hp.ge hn.le, liftUpper, if_neg hp₀, he]
  refine ⟨value (by simp) (by simp) (by simp [Real.pi_pos.le]) (by simpa using hminus),
    value (by simp) (by simp) (by simp [Real.pi_pos.le]) (by simpa using hplus)⟩

theorem real_interval_in_inside (hc : LiftedCharts δ Z X Y) {t : ℝ}
    (ht₀ : (Z 0).re < t) (ht₁ : t < (Z ((Real.pi : ℂ) * I)).re) :
    ∃ v : ℝ, v ∈ Ioo (-1) 1 ∧ X (v : ℂ) = (t : ℂ) := by
  have hin (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : (x : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0), mem_closedBall_zero_iff,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hx
  have hcont : ContinuousOn (fun x : ℝ => (X (x : ℂ)).re) (Icc (-1 : ℝ) 1) :=
    continuous_re.comp_continuousOn (hc.inside.continuousOn.comp continuous_ofReal.continuousOn hin)
  have ht : t ∈ Icc (X (-1)).re (X 1).re := by
    rw [hc.endpoint_values.1, hc.endpoint_values.2]
    exact ⟨ht₀.le, ht₁.le⟩
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont
    (by simpa using ht)
  have hx₀ : -1 < x := by
    refine hx.1.lt_of_ne ?_
    rintro rfl
    simp only [ofReal_neg, ofReal_one, hc.endpoint_values.1] at hxe
    exact ht₀.ne hxe
  have hx₁ : x < 1 := by
    refine hx.2.lt_of_ne ?_
    rintro rfl
    simp only [ofReal_one, hc.endpoint_values.2] at hxe
    exact ht₁.ne hxe.symm
  have hball : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨hx₀, hx₁⟩
  have hnorm := (mem_ball_zero_iff.mp hball).le
  refine ⟨x, ⟨hx₀, hx₁⟩, Complex.ext (by simpa using hxe) ?_⟩
  rw [hc.xu _ (by simp) hnorm, ofReal_im]
  exact hc.lift.upper_real (by simp) hnorm

theorem real_companion_contact_diameter {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y) :
    (Real.exp (X (-1)).re < (X 1).re) ∧
      (∃ v : ℝ, v ∈ Ioo (-1) 1 ∧ X (v : ℂ) = exp (X (-1))) ∧
      (∃ v : ℝ, v ∈ Ioo (-1) 1 ∧ exp (X (v : ℂ)) = X 1) := by
  let Z := stripLift upperFixedPoint F
  let a := (Z 0).re
  let b := (Z ((Real.pi : ℂ) * I)).re
  obtain ⟨ha, hb⟩ := h.lift_real_endpoint_comparison upperFixedPoint_spec
  change a ≤ -‖upperFixedPoint‖ at ha
  change upperFixedPoint.re ≤ b at hb
  have ha₀ : a < 0 := by linarith only [ha, upperFixedPoint_spec.one_lt]
  have hb₀ : 0 < b := upperFixedPoint_spec.re_pos.trans_le hb
  have hab : Real.exp a < b := (Real.exp_le_exp.mpr ha).trans_lt
    (upperFixedPoint_spec.exp_neg_norm_lt_re.trans_le hb)
  have hZa : Z 0 = (a : ℂ) := Complex.ext rfl
    (by rw [ofReal_im]; exact h.lift_real upperFixedPoint_spec (by simp [leftBand, Real.pi_pos.le]) (by simp))
  have hZb : Z ((Real.pi : ℂ) * I) = (b : ℂ) := Complex.ext rfl (by
    rw [ofReal_im]
    apply h.lift_real upperFixedPoint_spec
    · simp [leftBand, _root_.neg_le_self Real.pi_pos.le]
    · simp)
  rw [hc.endpoint_values.1, hc.endpoint_values.2]
  change Real.exp a < b ∧ (∃ v : ℝ, v ∈ Ioo (-1) 1 ∧ X (v : ℂ) = exp (Z 0)) ∧
    (∃ v : ℝ, v ∈ Ioo (-1) 1 ∧ exp (X (v : ℂ)) = Z ((Real.pi : ℂ) * I))
  refine ⟨hab, ?_, ?_⟩
  · rw [hZa, ← ofReal_exp]
    exact hc.real_interval_in_inside (ha₀.trans (Real.exp_pos _)) hab
  · obtain ⟨w, hw, he⟩ := hc.real_interval_in_inside
      ((Real.lt_log_iff_exp_lt hb₀).mpr hab) ((Real.log_le_sub_one_of_pos hb₀).trans_lt (by linarith))
    exact ⟨w, hw, by rw [he, ← ofReal_exp, Real.exp_log hb₀, hZb]⟩

theorem real_companion_contact {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y) :
    exp (stripLift upperFixedPoint F 0) ∈ X '' ball 0 1 ∧
      stripLift upperFixedPoint F ((Real.pi : ℂ) * I) ∈ (exp ∘ X) '' ball 0 1 := by
  have hball (x : ℝ) (hx : x ∈ Ioo (-1) 1) : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hx
  obtain ⟨_, ⟨v, hv, he⟩, v', hv', he'⟩ := hc.real_companion_contact_diameter h
  rw [hc.endpoint_values.1] at he
  rw [hc.endpoint_values.2] at he'
  exact ⟨⟨(v : ℂ), hball v hv, he⟩, ⟨(v' : ℂ), hball v' hv', he'⟩⟩

theorem real_upper_endpoint_norm_lt {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y) :
    ‖X 1‖ < ‖upperFixedPoint‖ := by
  let L := upperFixedPoint
  have hL : UpperFixed L := upperFixedPoint_spec
  obtain ⟨t, ⟨ht, hT⟩, _⟩ := h.stripMid_left hL
  have htv : atHeight 0 t ∈ halfStrip L := by
    simp only [halfStrip, mem_setOf_eq, atHeight_re, atHeight_im, le_refl, true_and]
    refine ⟨ht.1.le, ?_⟩
    unfold stripWidth
    linarith only [ht.2, hL.lt, Real.pi_gt_three]
  have hturn : turnPoint F 0 (atHeight 0 t) = (Real.pi : ℂ) * I + stripShift L F := by
    apply Complex.ext
    · rw [turnPoint_re, add_re, mul_I_re, ofReal_im, neg_zero, stripShift_re, add_zero]
      exact h.edge _ (halfStrip_subset L htv) (atHeight_re _ _)
    · rw [turnPoint_zero, add_im, fullTurn_im, add_im, mul_I_im, ofReal_re, stripShift_im]
      linarith only [hT]
  rw [hc.endpoint_values.2, stripLift, ← hturn, h.lift_turn hL _ htv, turnValue]
  exact hL.stripBase_log_norm_lt htv.1 htv.2.1 (by simpa only [atHeight_im] using ht.2.le)

theorem companion_contact_near_real {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y) :
    ∀ᶠ x : ℝ in 𝓝[≤] 0,
      exp (stripLift upperFixedPoint F (x : ℂ)) ∈ X '' ball 0 1 ∧
      stripLift upperFixedPoint F ((x : ℂ) + Real.pi * I) ∈ (exp ∘ X) '' ball 0 1 := by
  let Z := stripLift upperFixedPoint F
  obtain ⟨h₀, hπ⟩ := real_companion_contact h hc
  have hX : IsOpen (X '' ball (0 : ℂ) 1) := by
    rcases (hc.inside.differentiableOn.analyticOnNhd isOpen_ball).is_constant_or_isOpen
        (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | hopen
    · obtain ⟨v, hv, he⟩ := h₀
      have ho := (hw _ hv).trans (hw 0 (mem_ball_self zero_lt_one)).symm
      have hw₀ := he.symm.trans (ho.trans hc.zero)
      exact (exp_ne_zero _ hw₀).elim
    · exact hopen _ subset_rfl isOpen_ball
  have hEX : IsOpen ((exp ∘ X) '' ball (0 : ℂ) 1) := by
    rw [image_comp]
    exact Complex.isOpenMap_exp _ hX
  have hs (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ Real.pi) :
      Tendsto (fun x : ℝ => Z (atHeight x y)) (𝓝[≤] 0) (𝓝 (Z (atHeight 0 y))) := by
    let q := atHeight 0 y
    have hq : q ∈ leftBand := by
      simp only [q, leftBand, mem_setOf_eq, atHeight_re, atHeight_im, le_refl, true_and]
      exact ⟨by linarith only [hy, Real.pi_pos], hy'⟩
    have hne : q ≠ liftPole (stripLiftAngle upperFixedPoint F) := by
      intro he
      have hi := congrArg Complex.im he
      simp only [q, atHeight_im, liftPole, mul_I_im, neg_re, ofReal_re] at hi
      linarith only [hi, hy, hc.lift.pos]
    obtain ⟨g, hg, he⟩ := h.lift_hol upperFixedPoint_spec q hq hne
    have hqE : Z q = g q := he.self_of_nhds (by simp [q])
    have ht : Tendsto (fun x : ℝ => atHeight x y) (𝓝[≤] 0) (𝓝 q) :=
      (continuous_ofReal.add continuous_const).continuousAt.continuousWithinAt
    rw [show Z (atHeight 0 y) = g q from hqE]
    apply (hg.continuousAt.tendsto.comp ht).congr'
    filter_upwards [ht.eventually he, self_mem_nhdsWithin] with x hx hx₀
    exact (hx (by simpa only [atHeight_re] using (show x ≤ 0 from hx₀))).symm
  have hlow := continuous_exp.continuousAt.tendsto.comp (hs 0 le_rfl Real.pi_pos.le)
  have hhigh := hs Real.pi Real.pi_pos.le le_rfl
  have hlown := hlow.eventually (hX.mem_nhds
    (show exp (Z (atHeight 0 0)) ∈ X '' ball 0 1 by simpa [atHeight, Z] using h₀))
  have hhighn := hhigh.eventually (hEX.mem_nhds
    (show Z (atHeight 0 Real.pi) ∈ (exp ∘ X) '' ball 0 1 by simpa [atHeight, Z] using hπ))
  filter_upwards [hlown, hhighn] with x hl hh
  exact ⟨by simpa [atHeight, Z] using hl, hh⟩

end LiftedCharts
end FiniteJulia
