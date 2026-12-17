import FiniteJulia.Tip.TwistedStrip
import FiniteJulia.Tip.TipSymbol
import FiniteJulia.Welding.StripRepresentatives

/-! The two multipliers from the fixed-point tip give nontrivial twists. -/

namespace FiniteJulia
open Complex
noncomputable section

private theorem UpperFixed.log_norm_eq_re {L : ℂ} (h : UpperFixed L) :
    Real.log ‖L‖ = L.re := by
  nth_rw 1 [← h.fixed]
  rw [norm_exp, Real.log_exp]

/-- The multiplier from the difference of the straightened and full
periods has positive height and nontrivial normalized argument. -/
theorem UpperFixed.difference_period_twist {L : ℂ} (h : UpperFixed L) :
    let D := fullTurn * stripGamma L - fullTurn
    0 < D.im ∧ exp (stripTwist D L * D) * L ≠ 1 := by
  let K := fullTurn * stripGamma L
  let D := K - fullTurn
  have hK := h.tip_symbol_parameters
  change (0.51 ≤ K.re ∧ K.re ≤ 0.513) ∧ (7.94 ≤ K.im ∧ K.im ≤ 7.96) at hK
  have hc : 0 < D.re ∧ D.re < 0.6 := by
    dsimp only [D]
    rw [sub_re, fullTurn_re, sub_zero]
    constructor <;> linarith [hK.1.1, hK.1.2]
  have hd : 1 < D.im ∧ D.im < 2 := by
    dsimp only [D]
    rw [sub_im, fullTurn_im]
    constructor <;> linarith [hK.2.1, hK.2.2, Real.pi_gt_d20, Real.pi_lt_d20]
  have hd₀ : 0 < D.im := zero_lt_one.trans hd.1
  let κ := stripTwist D L
  have hκ₁ : κ.re = 1 / 2 := stripTwist_re D L
  have hκ₂ : 0 < κ.im ∧ κ.im < 1 := by
    dsimp only [κ]
    rw [stripTwist_im, h.log_norm_eq_re]
    refine ⟨div_pos (by linarith [hc.1,h.re_pos]) hd₀, (div_lt_one hd₀).mpr ?_⟩
    linarith [hc.2, hd.1, h.precise_bounds.2.1]
  have hθ₀ : 0 < (κ * D + L).im := by
    rw [add_im, mul_im, hκ₁]
    have hm := mul_pos hκ₂.1 hc.1
    linarith [h.pos]
  have hθ₁ : (κ * D + L).im < Real.pi := by
    rw [add_im, mul_im, hκ₁]
    have hm := mul_lt_mul_of_pos_right hκ₂.2 hc.1
    linarith [hc.2, hd.2, h.precise_bounds.2.2.2, Real.pi_gt_three]
  refine ⟨hd₀, ?_⟩
  change exp (κ * D) * L ≠ 1
  rw [← h.fixed, ← exp_add]
  intro he
  have hi : 0 < (exp (κ * D + L)).im := by
    rw [exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hθ₀ hθ₁)
  rw [he, one_im] at hi
  exact hi.false

/-- The negative inverse fixed-point multiplier also gives a nontrivial
normalized twist for the full turn. -/
theorem UpperFixed.full_turn_twist {L : ℂ} (h : UpperFixed L) :
    0 < fullTurn.im ∧ exp (stripTwist fullTurn (-L⁻¹) * fullTurn) * (-L⁻¹) ≠ 1 := by
  let m := -L⁻¹
  let κ := stripTwist fullTurn m
  have hn : Real.log ‖m‖ = -L.re := by
    simp only [m, norm_neg, norm_inv, Real.log_inv, h.log_norm_eq_re]
  have hκ₀ : κ.re = 1 / 2 := stripTwist_re _ _
  have hκ₁ : κ.im = -L.re / (2 * Real.pi) := by
    rw [show κ.im = _ from stripTwist_im _ _, fullTurn_im, fullTurn_re, hn, zero_div, add_zero]
  have hprod : κ * fullTurn = (L.re : ℂ) + (Real.pi : ℂ) * I := by
    apply Complex.ext
    · rw [mul_re, fullTurn_re, fullTurn_im, mul_zero, zero_sub, hκ₁,
        div_mul_cancel₀ _ Real.two_pi_pos.ne', neg_neg, add_re, ofReal_re, mul_I_re, ofReal_im,
        neg_zero, add_zero]
    · rw [mul_im, fullTurn_im, fullTurn_re, mul_zero, add_zero, hκ₀, add_im, ofReal_im,
        mul_I_im, ofReal_re, zero_add]
      ring
  have hex : exp (κ * fullTurn) * m = exp ((L.re : ℂ) - L) := by
    rw [hprod, exp_add, exp_pi_mul_I, exp_sub, h.fixed]
    simp only [m, div_eq_mul_inv]
    ring
  refine ⟨by simpa only [fullTurn_im] using Real.two_pi_pos, ?_⟩
  change exp (κ * fullTurn) * m ≠ 1
  rw [hex]
  intro he
  have hi : (exp ((L.re : ℂ) - L)).im < 0 := by
    rw [exp_im, sub_im, ofReal_im, zero_sub, Real.sin_neg]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi h.pos (by linarith [h.lt, Real.pi_pos])))
  rw [he, one_im] at hi
  exact hi.false

end
end FiniteJulia
