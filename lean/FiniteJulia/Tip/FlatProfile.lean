import FiniteJulia.Tip.TipForm
import FiniteJulia.Tip.TipCoercivity

/-! A periodic flat profile becomes a decaying tip profile after
multiplication by the exponential weight. -/

namespace FiniteJulia
open Complex Filter Set Topology
open scoped ComplexConjugate
noncomputable section

private theorem bandDecay_of_two_bounds {F : ℂ → ℂ} {a b A r s : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hs : 0 < s)
    (hl : ∀ z : ℂ, z.im ∈ Icc a b → z.re ≤ 0 → ‖F z‖ ≤ A * Real.exp (r * z.re))
    (hh : ∀ z : ℂ, z.im ∈ Icc a b → 0 ≤ z.re → ‖F z‖ ≤ A * Real.exp (-s * z.re)) :
    bandDecay F a b := by
  refine ⟨A,min r s,hA,lt_min hr hs,fun y hy x => ?_⟩
  let z := (x : ℂ) + (y : ℂ) * I
  have hzi : z.im ∈ Icc a b := by simpa [z]
  have hzr : z.re = x := by simp [z]
  change ‖F z‖ ≤ _
  rcases le_total x 0 with hx | hx
  · have hb := hl z hzi (by rwa [hzr])
    rw [hzr] at hb
    apply hb.trans
    rw [abs_of_nonpos hx]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonpos_right (min_le_left r s) hx])) hA.le
  · have hb := hh z hzi (by rwa [hzr])
    rw [hzr] at hb
    apply hb.trans
    rw [abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right r s)) hx)) hA.le

/-- The flat periodic profile vanishes when both boundary bands and the
reflected jump obey the tip bounds. -/
theorem flatProfile_zero {Q : ℂ → ℂ} {C : ℝ} (hC : 0 < C) (hol : Differentiable ℂ Q)
    (per : ∀ z : ℂ, Q (z + tipPeriod) = Q z)
    (left : ∃ B : ℝ, ∀ z : ℂ, z.re ≤ 0 → z.im ∈ Icc (-2 * Real.pi) Real.pi → ‖Q z‖ ≤ B)
    (band : ∀ z : ℂ, z.im ∈ Icc 0 Real.pi →
      ‖Q z‖ ≤ C * Real.exp (-z.re / 2) ∧ ‖Q (z - fullTurn)‖ ≤ C * Real.exp (-z.re / 2))
    (jump : ∀ z : ℂ, z.im ∈ Icc 0 Real.pi →
      ‖Q z - upperFixedPoint⁻¹ * Q (z - fullTurn)‖ * ‖Q (conj z)‖ ≤
        (C * Real.exp (-z.re / 2)) ^ 2) (z : ℂ) : Q z = 0 := by
  let κ : ℂ := 1 - tipLambda
  let r := κ.re
  let F (z : ℂ) := exp (κ * z) * Q z
  have hr : 0 < r := by
    change 0 < (1 - tipLambda).re
    rw [sub_re,one_re]
    linarith [tipLambda_re.2]
  have hs : 0 < 1 / 2 - r := by
    change 0 < 1 / 2 - (1 - tipLambda).re
    rw [sub_re,one_re]
    linarith [tipLambda_re.1]
  obtain ⟨B,hB⟩ := left
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp) (by simp [Real.pi_pos.le]))
  let M := Real.exp (|κ.im| * (2 * Real.pi))
  have hM : 0 < M := Real.exp_pos _
  let A := M * (B + C)
  have hA : 0 < A := mul_pos hM (by linarith)
  have hF (w : ℂ) (hw : w.im ∈ Icc (-2 * Real.pi) Real.pi) :
      ‖F w‖ ≤ M * Real.exp (r * w.re) * ‖Q w‖ := by
    have hwi : |w.im| ≤ 2 * Real.pi := abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2, Real.pi_pos]⟩
    change ‖exp (κ * w) * Q w‖ ≤ _
    dsimp only [M]
    rw [norm_mul,norm_exp,← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hwi (abs_nonneg κ.im)
    rw [← abs_mul] at hh
    change κ.re * w.re - κ.im * w.im ≤ _
    linarith [neg_le_abs (κ.im * w.im)]
  have hFl (w : ℂ) (hw : w.im ∈ Icc (-2 * Real.pi) Real.pi) (hwr : w.re ≤ 0) :
      ‖F w‖ ≤ A * Real.exp (r * w.re) := by
    apply (hF w hw).trans
    dsimp only [A]
    rw [mul_right_comm M]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hB w hwr hw).trans (by linarith)) hM.le) (Real.exp_pos _).le
  have hFr (w : ℂ) (hw : w.im ∈ Icc (-2 * Real.pi) Real.pi)
      (hQw : ‖Q w‖ ≤ C * Real.exp (-w.re / 2)) :
      ‖F w‖ ≤ A * Real.exp (-(1 / 2 - r) * w.re) := calc
    _ ≤ M * Real.exp (r * w.re) * (C * Real.exp (-w.re / 2)) :=
      (hF w hw).trans (mul_le_mul_of_nonneg_left hQw (by positivity))
    _ = (M * C) * (Real.exp (r * w.re) * Real.exp (-w.re / 2)) := by ring
    _ = (M * C) * Real.exp (-(1 / 2 - r) * w.re) := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hM.le)
      (Real.exp_pos _).le
  have hpos : bandDecay F 0 Real.pi :=
    bandDecay_of_two_bounds hA hr hs
      (fun w hw hw₀ => hFl w ⟨by linarith [hw.1,Real.pi_pos], hw.2⟩ hw₀)
      (fun w hw _ => hFr w ⟨by linarith [hw.1,Real.pi_pos], hw.2⟩ (band w hw).1)
  have hneg : bandDecay F (-2 * Real.pi) (-Real.pi) :=
    bandDecay_of_two_bounds hA hr hs
      (fun w hw hw₀ => hFl w ⟨hw.1, by linarith [hw.2, Real.pi_pos]⟩ hw₀)
      (fun w hw _ => by
        have hwi : (w + fullTurn).im ∈ Icc 0 Real.pi := by
          rw [add_im, fullTurn_im]
          exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have hb := (band (w + fullTurn) hwi).2
        rw [add_sub_cancel_right,add_re,fullTurn_re,add_zero] at hb
        exact hFr w ⟨hw.1, by linarith [hw.2, Real.pi_pos]⟩ hb)
  have hκturn : κ * fullTurn = upperFixedPoint := by
    dsimp only [κ]
    rw [sub_mul, one_mul, tipLambda_turn, sub_sub_cancel]
  have hκperiod : exp (κ * tipPeriod) = exp tipPeriod := by
    dsimp only [κ]
    rw [sub_mul, one_mul, tipLambda_period, exp_sub, exp_fullTurn, div_one]
  have hJ (w : ℂ) :
      ‖reflectedJump F w‖ = Real.exp (2 * r * w.re) *
        (‖Q w - upperFixedPoint⁻¹ * Q (w - fullTurn)‖ * ‖Q (conj w)‖) := by
    have he : F w - F (w - fullTurn) =
        exp (κ * w) * (Q w - upperFixedPoint⁻¹ * Q (w - fullTurn)) := by
      simp only [F, mul_sub, hκturn, exp_sub, upperFixedPoint_spec.fixed, div_eq_mul_inv, mul_assoc]
    have hJ' : reflectedJump F w = (F w - F (w - fullTurn)) * conj (F (conj w)) := by
      rfl
    rw [hJ', he, norm_mul, norm_mul, norm_conj]
    change ‖exp (κ * w)‖ * ‖Q w - upperFixedPoint⁻¹ * Q (w - fullTurn)‖ *
      ‖exp (κ * conj w) * Q (conj w)‖ = _
    rw [norm_exp,norm_mul,norm_exp]
    have hh : Real.exp ((κ * w).re) * Real.exp ((κ * conj w).re) = Real.exp (2 * r * w.re) := by
      rw [← Real.exp_add, mul_re, mul_re, conj_re, conj_im]
      congr 1
      dsimp only [r]
      ring
    rw [← hh]
    ring
  let D := (1 + ‖upperFixedPoint⁻¹‖) * B ^ 2 + C ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hdecay : bandDecay (reflectedJump F) 0 Real.pi := by
    apply bandDecay_of_two_bounds hD (show 0 < 2 * r by positivity)
      (show 0 < 2 * (1 / 2 - r) by positivity)
    · intro w hw hwr
      have hw₁ : w.im ∈ Icc (-2 * Real.pi) Real.pi :=
        ⟨by linarith [hw.1,Real.pi_pos], hw.2⟩
      have hw₂ : (w - fullTurn).im ∈ Icc (-2 * Real.pi) Real.pi := by
        rw [sub_im,fullTurn_im]
        exact ⟨by linarith [hw.1], by linarith [hw.2,Real.pi_pos]⟩
      have hw₃ : (conj w).im ∈ Icc (-2 * Real.pi) Real.pi := by
        rw [conj_im]
        exact ⟨by linarith [hw.2,Real.pi_pos], by linarith [hw.1,Real.pi_pos]⟩
      have h₁ := hB w hwr hw₁
      have h₂ := hB (w - fullTurn) (by simpa only [sub_re,fullTurn_re,sub_zero] using hwr) hw₂
      have h₃ := hB (conj w) (by simpa only [conj_re] using hwr) hw₃
      have hdiff : ‖Q w - upperFixedPoint⁻¹ * Q (w - fullTurn)‖ ≤
          (1 + ‖upperFixedPoint⁻¹‖) * B := by
        apply (norm_sub_le _ _).trans
        rw [norm_mul,add_mul,one_mul]
        exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
      have hb := mul_le_mul hdiff h₃ (norm_nonneg _) (by positivity)
      rw [hJ, mul_comm D]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply hb.trans
      dsimp only [D]
      rw [mul_assoc,← pow_two]
      exact le_add_of_nonneg_right (sq_nonneg C)
    · intro w hw _
      rw [hJ]
      calc
        _ ≤ Real.exp (2 * r * w.re) * (C * Real.exp (-w.re / 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (jump w hw) (Real.exp_pos _).le
        _ = C ^ 2 * Real.exp (-(2 * (1 / 2 - r)) * w.re) := by
          rw [mul_pow,← Real.exp_nat_mul]
          push_cast
          rw [← mul_assoc,mul_comm (Real.exp (2 * r * w.re)),mul_assoc,← Real.exp_add]
          congr 2
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity : 0 ≤ (1 + ‖upperFixedPoint⁻¹‖) * B ^ 2))
          (Real.exp_pos _).le
  have hp : TipProfile tipPeriod F := by
    refine ⟨?_, ?_, hpos, hneg, hdecay⟩
    · have he : Differentiable ℂ (fun w => exp (κ * w)) := by fun_prop
      exact he.mul hol
    · intro w
      simp only [F, mul_add, exp_add, hκperiod, per]
      ring
  have he := hp.zero tipPeriod_bounds.1 tipPeriod_bounds.2 z
  exact (mul_eq_zero.mp he).resolve_left (exp_ne_zero _)

end
end FiniteJulia
