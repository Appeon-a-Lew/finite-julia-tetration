import FiniteJulia.Tip.BandDescent
import FiniteJulia.Tip.LiftKoenigs
import Mathlib.Analysis.Complex.RemovableSingularity

/-! The lift at the upper fixed point is a fractional power times an
analytic unit in the normalized Koenigs coordinate. -/

namespace FiniteJulia
open Complex Filter Set Metric Topology
noncomputable section

/-- The exponent of the lifted tip, expressed in terms of the fixed point. -/
theorem stripGamma_inv (L : ℂ) : (stripGamma L)⁻¹ = 1 - L / fullTurn := by
  rw [stripGamma, inv_div, ← fullTurn, stripPeriod_eq, ← fullTurn, sub_div,
    div_self (show fullTurn ≠ 0 from two_pi_I_ne_zero)]

theorem stripGamma_inv_re (L : ℂ) :
    ((stripGamma L)⁻¹).re = 1 - L.im / (2 * Real.pi) := by
  rw [stripGamma_inv, sub_re, one_re, div_re, fullTurn_re, fullTurn_im, mul_zero, zero_div, zero_add,
    normSq_apply, fullTurn_re, fullTurn_im, zero_mul, zero_add]
  have hπ : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  field_simp

private theorem exp_stripGamma_inv_turn {L : ℂ} (hL : UpperFixed L) :
    exp ((stripGamma L)⁻¹ * fullTurn) = L⁻¹ := by
  rw [stripGamma_inv, sub_mul, one_mul, div_mul_cancel₀ _ (show fullTurn ≠ 0 from two_pi_I_ne_zero),
    exp_sub, show exp fullTurn = 1 from exp_two_pi_mul_I, hL.fixed, one_div]

private theorem log_re_atBot : Tendsto (fun w : ℂ => (log w).re) (𝓝[≠] 0) atBot := by
  simpa only [log_re, Function.comp_def] using
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero

private theorem log_mem_leftBand {a : ℝ} (ha : a ≤ 0) {w : ℂ} (hw : (log w).re < a) :
    log w ∈ leftBand :=
  ⟨hw.le.trans ha, by simpa only [log_im] using (neg_pi_lt_arg w).le,
    by simpa only [log_im] using arg_le_pi w⟩

private theorem re_mul_bound {q κ : ℂ} (hq : q ∈ leftBand) :
    (κ * q).re ≤ κ.re * q.re + |κ.im| * Real.pi := by
  rw [mul_re, sub_eq_add_neg]
  apply add_le_add_left
  have h := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hq.2.1, hq.2.2⟩) (abs_nonneg κ.im)
  exact (neg_le_abs _).trans (by rwa [abs_mul] )

private theorem analytic_remove_product {G : ℂ → ℂ}
    (ha : ∀ᶠ w in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ G w)
    (ht : Tendsto (fun w => w * G w) (𝓝[≠] 0) (𝓝 0)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ w : ℂ, w ≠ 0 → g w = G w := by
  let H (w : ℂ) := w * G w
  have hH₀ : H 0 = 0 := zero_mul _
  have hH : AnalyticAt ℂ H 0 :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (ha.mono fun w hw => (analyticAt_id.fun_mul hw).differentiableAt)
      (continuousWithinAt_compl_self.mp (by simpa only [ContinuousWithinAt, hH₀] using ht))
  refine ⟨dslope H 0, analyticAt_dslope hH 0, fun w hw => ?_⟩
  rw [dslope_of_ne H hw, slope_def_field, hH₀, sub_zero, sub_zero, show H w = w * G w from rfl]
  exact mul_div_cancel_left₀ _ hw

namespace StripMap
variable {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F) (hL : UpperFixed L)
include h hL

/-- The upper tip of the lifted strip has a Koenigs inverse applied to
a fractional power of the punctured-disk coordinate times an analytic unit. -/
theorem stripLift_normal_form :
    ∃ (ψ g : ℂ → ℂ) (A : ℝ), AnalyticAt ℂ ψ 0 ∧ ψ 0 = L ∧ deriv ψ 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), exp (ψ z) = ψ (L * z)) ∧ AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ q ∈ leftBand, q.re < A →
        stripLift L F q = ψ (exp ((stripGamma L)⁻¹ * q) * g (exp q)) := by
  let κ := (stripGamma L)⁻¹
  have hκpos : 0 < κ.re := by
    rw [show κ.re = _ from stripGamma_inv_re L]
    have hb : L.im / (2 * Real.pi) < 1 := (div_lt_one Real.two_pi_pos).mpr (by
      linarith [hL.lt, Real.pi_pos])
    linarith
  have hκlt : κ.re < 1 := by
    rw [show κ.re = _ from stripGamma_inv_re L]
    linarith [div_pos hL.pos Real.two_pi_pos]
  obtain ⟨χ,hχ,hχ₀,hχ₁,hS⟩ := exists_koenigs hL.fixed hL.one_lt hL.pos hL.lt
  obtain ⟨ψ,hψ,hψ₀,hψd,hψL,hψR,hψE⟩ := hL.koenigs_inverse hχ hχ₀ hχ₁ hS
  obtain ⟨c,B,hc,hlower⟩ := h.koenigs_lift_lower hL hχ hχ₀ hχ₁ hψL hψR hψE
  have hχsmall : ∀ᶠ z in 𝓝 L, ‖χ z‖ < 1 :=
    hχ.continuousAt.norm.eventually (gt_mem_nhds (by simp [hχ₀]))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (hχ.eventually_analyticAt.and (hS.and (hψL.and hχsmall)))
  obtain ⟨a₀,ha₀⟩ := h.lift_tip hL ε hε
  let a := min a₀ (-1)
  have ha : a < 0 := (min_le_right _ _).trans_lt (by norm_num)
  have htip (q : ℂ) (hq : q ∈ leftBand) (hqa : q.re < a) :
      AnalyticAt ℂ χ (stripLift L F q) ∧
        χ (exp (stripLift L F q)) = L * χ (stripLift L F q) ∧
        ψ (χ (stripLift L F q)) = stripLift L F q ∧ ‖χ (stripLift L F q)‖ < 1 := by
    apply hball
    rw [mem_ball, dist_eq_norm]
    exact ha₀ q hq (hqa.trans_le (min_le_left _ _))
  let J (q : ℂ) := exp (-(κ * q)) * χ (stripLift L F q)
  have hJa (q : ℂ) (hq : q ∈ leftBand) (hqa : q.re < a) :
      ∃ P : ℂ → ℂ, AnalyticAt ℂ P q ∧ ∀ᶠ z in 𝓝 q, z ∈ leftBand → J z = P z := by
    obtain ⟨P,hP,hPe⟩ := h.lift_hol hL q hq (fun he => by
      have hh : q.re = 0 := by simp [he, liftPole]
      linarith [hqa.trans ha])
    have hPq : P q = stripLift L F q := (hPe.self_of_nhds hq.1).symm
    have hχP : AnalyticAt ℂ (fun z => χ (P z)) q :=
      (htip q hq hqa).1.comp_of_eq hP hPq
    have hterm : AnalyticAt ℂ (fun z => exp (-(κ * z))) q := by fun_prop
    refine ⟨_, hterm.fun_mul hχP, ?_⟩
    filter_upwards [hPe] with z hz hzB
    simp only [J, hz hzB.1]
  have hJs (x : ℝ) (hx : x < a) :
      J (atHeight x (-Real.pi)) = J (atHeight x Real.pi) := by
    have hx₀ : x ≤ 0 := hx.le.trans ha.le
    have hqp : atHeight x Real.pi ∈ leftBand := by
      simp [leftBand, hx₀, neg_le_self Real.pi_pos.le]
    have hSx := (htip (atHeight x Real.pi) hqp (by simpa using hx)).2.1
    have hs := h.lift_seam hL x hx₀
    have hm : atHeight x (-Real.pi) = atHeight x Real.pi - fullTurn := by
      simp [atHeight, fullTurn]
      ring
    change exp (-(κ * atHeight x (-Real.pi))) * χ (stripLift L F (atHeight x (-Real.pi))) = _
    rw [show stripLift L F (atHeight x (-Real.pi)) =
        exp (stripLift L F (atHeight x Real.pi)) by simpa [atHeight, sub_eq_add_neg] using hs,
      hSx, hm, mul_sub, neg_sub, sub_eq_add_neg, add_comm, exp_add]
    simp only [J]
    rw [show exp (κ * fullTurn) = L⁻¹ from exp_stripGamma_inv_turn hL]
    have hLne : L ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hL.one_lt)
    calc
      _ = exp (-(κ * atHeight x Real.pi)) * (L⁻¹ * L) *
          χ (stripLift L F (atHeight x Real.pi)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hLne, mul_one]
  obtain ⟨hGa,hGe⟩ := analytic_exp_band_descent ha.le hJa hJs
  let G (w : ℂ) := J (log w)
  have hnz : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 := self_mem_nhdsWithin
  have hnear : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 ∧ (log w).re < a :=
    hnz.and ((tendsto_atBot.mp log_re_atBot (a - 1)).mono fun _ hw => by linarith)
  have hGan : ∀ᶠ w in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ G w := by
    filter_upwards [hnear] with w hw
    apply hGa w hw.1
    rw [← exp_log hw.1, norm_exp]
    exact Real.exp_lt_exp.mpr hw.2
  have hK : Tendsto (fun w : ℂ => w * G w) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hbound : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        ‖w * G w‖ ≤ Real.exp ((1 - κ.re) * (log w).re + |κ.im| * Real.pi) := by
      filter_upwards [hnear] with w hw
      have hq := log_mem_leftBand ha.le hw.2
      have hb := (htip (log w) hq hw.2).2.2.2
      have he : w * G w = exp ((1 - κ) * log w) * χ (stripLift L F (log w)) := by
        rw [show G w = exp (-(κ * log w)) * χ (stripLift L F (log w)) from rfl, ← mul_assoc]
        nth_rw 1 [← exp_log hw.1]
        rw [← exp_add]
        congr 2
        ring
      rw [he, norm_mul, norm_exp]
      apply (mul_le_mul_of_nonneg_left hb.le (Real.exp_pos _).le).trans
      rw [mul_one]
      apply Real.exp_le_exp.mpr
      simpa only [sub_im, one_im, zero_sub, abs_neg, sub_re, one_re] using
        (re_mul_bound (κ := 1 - κ) hq)
    have hs : Tendsto (fun w => (1 - κ.re) * (log w).re + |κ.im| * Real.pi)
        (𝓝[≠] 0) atBot := by
      apply tendsto_atBot.mpr
      intro t
      filter_upwards [tendsto_atBot.mp (log_re_atBot.const_mul_atBot (sub_pos.mpr hκlt))
        (t - |κ.im| * Real.pi)] with w hw
      linarith
    have hdec := Real.tendsto_exp_atBot.comp hs
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hdec
  obtain ⟨g,hg,hgG⟩ := analytic_remove_product hGan hK
  have hratio (q : ℂ) (hq : q ∈ leftBand) (hqa : q.re < a) :
      χ (stripLift L F q) = exp (κ * q) * g (exp q) := by
    rw [hgG _ (exp_ne_zero _), show G (exp q) = J (log (exp q)) from rfl, hGe q hq hqa]
    simp only [J]
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hg₀ : g 0 ≠ 0 := by
    intro hzero
    let D (w : ℂ) := dslope g 0 w
    have hD : AnalyticAt ℂ D 0 := analyticAt_dslope hg 0
    have hDt : ∀ᶠ w in 𝓝 (0 : ℂ), ‖D w‖ < ‖D 0‖ + 1 :=
      hD.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
    have hex : Tendsto (fun x : ℝ => exp (x : ℂ)) atBot (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [norm_exp, ofReal_re] using Real.tendsto_exp_atBot
    have hl : ∀ᶠ x : ℝ in atBot, c ≤ Real.exp (κ.re * x) * (‖D 0‖ + 1) := by
      filter_upwards [hex.eventually hDt, eventually_lt_atBot a, eventually_lt_atBot B] with x hDx hxa hxB
      have hq : (x : ℂ) ∈ leftBand := by simp [leftBand, hxa.le.trans ha.le, Real.pi_pos.le]
      have hlo := hlower (x : ℂ) hq (by simpa using hxB)
      have he := hratio (x : ℂ) hq (by simpa using hxa)
      have hge (w : ℂ) : g w = w * D w := by
        simpa [D, smul_eq_mul, hzero] using (sub_smul_dslope g 0 w).symm
      rw [he, hge, norm_mul, norm_mul, norm_exp, norm_exp, re_mul_ofReal, ofReal_re] at hlo
      apply le_of_mul_le_mul_right _ (Real.exp_pos x)
      calc
        c * Real.exp x ≤ _ := hlo
        _ ≤ Real.exp (κ.re * x) * (Real.exp x * (‖D 0‖ + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hDx.le (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = _ := by ring
    have ht := (Real.tendsto_exp_atBot.comp
      ((tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot).const_mul_atBot hκpos)).mul_const
        (‖D 0‖ + 1)
    have hc' := ge_of_tendsto ht hl
    simp only [zero_mul] at hc'
    exact hc.not_ge hc'
  refine ⟨ψ,g,a,hψ,hψ₀,hψd,hψE,hg,hg₀,fun q hq hqa => ?_⟩
  rw [← hratio q hq hqa]
  exact (htip q hq hqa).2.2.1.symm

end StripMap
end
end FiniteJulia
