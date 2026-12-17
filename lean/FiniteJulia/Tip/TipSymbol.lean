import FiniteJulia.Strip.StripSlope
import FiniteJulia.Constants.PreciseFixed

/-! Positivity of the scalar symbol arising at the upper fixed point. -/

namespace FiniteJulia

private theorem symbol_positive_of_product {B D θ : ℝ}
    (h : 0 < (1 - Real.exp (-D)) * (1 - Real.exp (D - 2 * B))) :
    0 < (1 - Real.exp (-D) * Real.cos θ) +
      Real.exp (-2 * B) * (1 - Real.exp D * Real.cos θ) := by
  have hcos₁ := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (Real.exp_nonneg (-D))
  have hcos₂ := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (Real.exp_nonneg (D - 2 * B))
  have h₁ : Real.exp (-D) * Real.exp (D - 2 * B) = Real.exp (-2 * B) := by
    rw [← Real.exp_add, show -D + (D - 2 * B) = -2 * B by ring]
  have h₂ : Real.exp (-2 * B) * Real.exp D = Real.exp (D - 2 * B) := by
    rw [← Real.exp_add, show -2 * B + D = D - 2 * B by ring]
  rw [mul_sub, mul_one, ← mul_assoc, h₂]
  nlinarith only [h, h₁, hcos₁, hcos₂]

/-- The scalar symbol, including the interior-strip regularization, is
strictly positive at every real frequency. -/
theorem tip_symbol_positive {σ τ ε : ℝ}
    (hσ : 0.51 ≤ σ ∧ σ ≤ 0.513) (hτ : 7.94 ≤ τ ∧ τ ≤ 7.96)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (k : ℝ) :
    let B := σ + k * (τ - Real.pi - ε)
    let D := σ + k * (τ - 2 * Real.pi)
    let θ := τ - k * σ
    0 < (1 - Real.exp (-D) * Real.cos θ) +
      Real.exp (-2 * B) * (1 - Real.exp D * Real.cos θ) := by
  intro B D θ
  have hσ₀ : 0 < σ := by linarith [hσ.1]
  have hτ₀ : 1.65 ≤ τ - 2 * Real.pi := by linarith [hτ.1, Real.pi_lt_d20]
  have hτ₁ : 5.94 ≤ τ - 2 * ε := by linarith [hτ.1, hε.2]
  have he : D - 2 * B = -σ - k * (τ - 2 * ε) := by dsimp [B, D]; ring
  by_cases hk : 0 ≤ k
  · have hD : 0 < D := hσ₀.trans_le (le_add_of_nonneg_right (mul_nonneg hk (by linarith)))
    have hE : D - 2 * B < 0 := by
      rw [he]
      exact (sub_le_self _ (mul_nonneg hk (by linarith))).trans_lt (neg_lt_zero.mpr hσ₀)
    exact symbol_positive_of_product
      (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hD)))
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr hE)))
  by_cases hk₁ : k ≤ -0.4
  · have hD : D < 0 := by
      have he := mul_le_mul hτ₀ (neg_le_neg hk₁) (by norm_num : (0 : ℝ) ≤ -(-0.4)) (by linarith)
      dsimp only [D]
      nlinarith only [he, hσ.2]
    have hE : 0 < D - 2 * B := by
      rw [he]
      have hf := mul_le_mul hτ₁ (neg_le_neg hk₁) (by norm_num : (0 : ℝ) ≤ -(-0.4)) (by linarith)
      nlinarith only [hf, hσ.2]
    exact symbol_positive_of_product
      (mul_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hD)))
        (sub_neg.mpr (Real.one_lt_exp_iff.mpr hE)))
  · have hθ₀ : τ ≤ θ := by
      simpa only [sub_zero] using
        sub_le_sub_left (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hk) hσ₀.le) τ
    have hθ₁ : θ ≤ τ + 0.4 * 0.513 := by
      have hm := mul_le_mul hσ.2 (neg_le_neg (le_of_not_ge hk₁))
        (neg_nonneg.mpr (le_of_not_ge hk)) (by norm_num : (0 : ℝ) ≤ 0.513)
      dsimp only [θ]
      nlinarith only [hm]
    have hcos : Real.cos θ ≤ 0 := by
      rw [← Real.cos_sub_two_pi θ]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le
        (by linarith [hτ.1, Real.pi_lt_d20]) (by linarith [hτ.2, Real.pi_gt_d20])
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (-D)) hcos
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg D) hcos
    exact add_pos (by linarith only [h₁])
      (mul_pos (Real.exp_pos _) (by linarith only [h₂]))

/-- Bounds for the real and imaginary parts of the normalized strip period multiplier. -/
theorem UpperFixed.tip_symbol_parameters {L : ℂ} (hL : UpperFixed L) :
    let p := 2 * (Real.pi : ℂ) * Complex.I * stripGamma L
    (0.51 ≤ p.re ∧ p.re ≤ 0.513) ∧ (7.94 ≤ p.im ∧ p.im ≤ 7.96) := by
  let b := 2 * Real.pi
  let W := stripWidth L
  let Q := L.re ^ 2 + W ^ 2
  have ha₀ : 0.31813 ≤ L.re := by linarith [hL.precise_bounds.1]
  have ha₁ : L.re ≤ 0.31814 := by linarith [hL.precise_bounds.2.1]
  have hW₀ : 4.94594 ≤ W := by
    dsimp [W, stripWidth]
    linarith [Real.pi_gt_d20, hL.precise_bounds.2.2.2]
  have hW₁ : W ≤ 4.94596 := by
    dsimp [W, stripWidth]
    linarith [Real.pi_lt_d20, hL.precise_bounds.2.2.1]
  have hb₀ : 6.28318 ≤ b := by dsimp [b]; linarith [Real.pi_gt_d20]
  have hb₁ : b ≤ 6.28319 := by dsimp [b]; linarith [Real.pi_lt_d20]
  have hQ₀ : 24.56 ≤ Q := by
    have ha := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.31813) ha₀ 2
    have hw := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4.94594) hW₀ 2
    dsimp [Q]
    linarith
  have hQ₁ : Q ≤ 24.57 := by
    have ha := pow_le_pow_left₀ hL.re_pos.le ha₁ 2
    have hw := pow_le_pow_left₀ hL.stripWidth_pos.le hW₁ 2
    dsimp [Q]
    linarith
  have hQ : 0 < Q := by linarith
  have hb := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6.28318) hb₀ 2
  have hb' := pow_le_pow_left₀ (by positivity : 0 ≤ b) hb₁ 2
  have hr₀ : 12.55 ≤ b ^ 2 * L.re := by
    apply le_trans _ (mul_le_mul hb ha₀ (by norm_num) (sq_nonneg _))
    norm_num
  have hr₁ : b ^ 2 * L.re ≤ 12.57 := by
    apply (mul_le_mul hb' ha₁ hL.re_pos.le (by positivity)).trans
    norm_num
  have hi₀ : 195.25 ≤ b ^ 2 * W := by
    apply le_trans _ (mul_le_mul hb hW₀ (by norm_num) (sq_nonneg _))
    norm_num
  have hi₁ : b ^ 2 * W ≤ 195.27 := by
    apply (mul_le_mul hb' hW₁ hL.stripWidth_pos.le (by positivity)).trans
    norm_num
  have hRe : (stripGamma L).re = b * W / Q := by
    rw [stripGamma, Complex.div_re]
    simp [stripPeriod, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, b, W, Q, pow_two]
  have hIm : (stripGamma L).im = -(b * L.re) / Q := by
    rw [stripGamma, Complex.div_im]
    simp [stripPeriod, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, b, W, Q, pow_two]
  intro p
  have hp₀ : (2 * (Real.pi : ℂ) * Complex.I).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  have hp₁ : (2 * (Real.pi : ℂ) * Complex.I).im = b := by
    simp [Complex.mul_re, Complex.mul_im, b]
  have hpr : p.re = b ^ 2 * L.re / Q := by
    dsimp only [p]
    rw [Complex.mul_re, hp₀, hp₁, hIm, zero_mul, zero_sub]
    ring
  have hpi : p.im = b ^ 2 * W / Q := by
    dsimp only [p]
    rw [Complex.mul_im, hp₀, hp₁, hRe, zero_mul, zero_add]
    ring
  rw [hpr, hpi, le_div_iff₀ hQ, div_le_iff₀ hQ, le_div_iff₀ hQ, div_le_iff₀ hQ]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [hQ₀, hQ₁, hr₀, hr₁, hi₀, hi₁]

end FiniteJulia
