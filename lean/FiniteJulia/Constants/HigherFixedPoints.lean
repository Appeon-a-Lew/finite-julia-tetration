import FiniteJulia.Constants.Parameters

/-! Higher fixed points of the exponential and limits of the associated parameters. -/

open Complex Filter Set Topology

namespace FiniteJulia

private noncomputable def highOffset (k : ℕ) : ℝ := 2 * ((k + 1 : ℕ) : ℝ) * Real.pi

private theorem highOffset_pos (k : ℕ) : 0 < highOffset k := by
  unfold highOffset
  positivity

private theorem highOffset_ge (k : ℕ) : (k : ℝ) + 1 ≤ highOffset k := by
  have hn : 0 ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hp := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * Real.pi by
    linarith [Real.pi_gt_three]) hn
  push_cast at hp
  dsimp [highOffset]
  push_cast
  nlinarith only [hp]

/-- The exponential has a fixed point in the first-quadrant offset of
each positive logarithm branch. -/
theorem exists_highFixed (k : ℕ) : ∃ L : ℂ, exp L = L ∧
    2 * ((k + 1 : ℕ) : ℝ) * Real.pi < L.im ∧
    L.im < 2 * ((k + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
  let B := highOffset k
  let a (t : ℝ) := (B + t) * Real.cos t / Real.sin t
  let b (t : ℝ) := (B + t) / Real.sin t
  let f (t : ℝ) := b t - Real.exp (a t)
  let p := Real.pi / 4
  let q := Real.pi / 2
  have hB : 0 < B := highOffset_pos k
  have hB1 : 1 ≤ B := (le_add_of_nonneg_left (Nat.cast_nonneg k)).trans (highOffset_ge k)
  have hp : 0 < p := by dsimp [p]; positivity
  have hpq : p < q := by dsimp [p, q]; linarith [Real.pi_pos]
  have hqπ : q < Real.pi := half_lt_self Real.pi_pos
  have hsin (t : ℝ) (ht : t ∈ Icc p q) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (hp.trans_le ht.1) (ht.2.trans_lt hqπ)
  have hcont : ContinuousOn f (Icc p q) := by
    have hnum : Continuous (fun t : ℝ => B + t) := continuous_const.add continuous_id
    have hD {g : ℝ → ℝ} (hg : Continuous g) : ContinuousOn (fun t => g t / Real.sin t) (Icc p q) :=
      hg.continuousOn.div Real.continuous_sin.continuousOn (fun t ht => (hsin t ht).ne')
    exact (hD hnum).sub (Real.continuous_exp.comp_continuousOn (hD (hnum.mul Real.continuous_cos)))
  have hpsin : 0 < Real.sin p := hsin p ⟨le_rfl, hpq.le⟩
  have hsinLower : (1 / 2 : ℝ) < Real.sin p := by
    rw [show p = Real.pi / 4 from rfl, Real.sin_pi_div_four]
    have hs : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hpa : a p = B + p := by
    dsimp [a, p]
    rw [Real.cos_pi_div_four, ← Real.sin_pi_div_four, mul_div_cancel_right₀ _ hpsin.ne']
  have hfneg : f p < 0 := by
    change b p - Real.exp (a p) < 0
    rw [hpa]
    apply sub_neg.mpr
    have hbp : 0 < B + p := add_pos hB hp
    have hsmall : b p < 2 * (B + p) := (div_lt_iff₀ hpsin).mpr (by
      nlinarith only [mul_pos hbp (sub_pos.mpr hsinLower)])
    have hexp : 2 * (B + p) ≤ Real.exp (B + p) := by
      calc
        _ ≤ (1 + (B + p) / 2) ^ 2 := by nlinarith only [sq_nonneg ((B + p) / 2 - 1)]
        _ ≤ Real.exp ((B + p) / 2) ^ 2 := by
          rw [add_comm 1]
          exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ((B + p) / 2)) _
        _ = _ := by rw [pow_two, ← Real.exp_add]; congr 1; ring
    exact hsmall.trans_le hexp
  have hfpos : 0 < f q := by
    simp only [f, b, a, q, Real.sin_pi_div_two, Real.cos_pi_div_two, div_one, mul_zero, Real.exp_zero]
    linarith [Real.pi_pos]
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hpq.le hcont
    (show (0 : ℝ) ∈ Icc (f p) (f q) from ⟨hfneg.le, hfpos.le⟩)
  have htp : 0 < t := hp.trans_le ht.1
  have htq : t < q := ht.2.lt_of_ne (fun he => hfpos.ne' (he ▸ ht0))
  have hExpo : Real.exp (a t) = b t := (sub_eq_zero.mp ht0).symm
  have hcos : Real.cos (B + t) = Real.cos t := by
    rw [add_comm, show B = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by dsimp [B, highOffset]; ring,
      Real.cos_add_nat_mul_two_pi]
  have hsin' : Real.sin (B + t) = Real.sin t := by
    rw [add_comm, show B = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by dsimp [B, highOffset]; ring,
      Real.sin_add_nat_mul_two_pi]
  refine ⟨⟨a t, B + t⟩, ?_, ?_, ?_⟩
  · apply Complex.ext
    · rw [Complex.exp_re]
      change Real.exp (a t) * Real.cos (B + t) = a t
      rw [hExpo, hcos]
      dsimp [b, a]
      ring
    · rw [Complex.exp_im]
      change Real.exp (a t) * Real.sin (B + t) = B + t
      rw [hExpo, hsin']
      exact div_mul_cancel₀ _ (hsin t ht).ne'
  · exact lt_add_of_pos_right B htp
  · exact add_lt_add_left htq B

/-- One exponential fixed point in each higher branch. -/
noncomputable def highFixed (k : ℕ) : ℂ := (exists_highFixed k).choose

theorem highFixed_spec (k : ℕ) : exp (highFixed k) = highFixed k ∧
    2 * ((k + 1 : ℕ) : ℝ) * Real.pi < (highFixed k).im ∧
    (highFixed k).im < 2 * ((k + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 :=
  (exists_highFixed k).choose_spec

theorem highFixed_im_tendsto : Tendsto (fun k => (highFixed k).im) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro k
  exact ((le_add_of_nonneg_right zero_le_one).trans (highOffset_ge k)).trans (highFixed_spec k).2.1.le

theorem highFixed_norm_tendsto : Tendsto (fun k => ‖highFixed k‖) atTop atTop :=
  tendsto_atTop_mono (fun k => im_le_norm (highFixed k)) highFixed_im_tendsto

theorem highFixed_re_tendsto : Tendsto (fun k => (highFixed k).re) atTop atTop := by
  apply (Real.tendsto_log_atTop.comp highFixed_norm_tendsto).congr
  intro k
  have hnorm := (congrArg norm (highFixed_spec k).1).symm.trans (norm_exp (highFixed k))
  simp only [Function.comp_apply, hnorm, Real.log_exp]

/-- The principal logarithm removes the full turns from each higher fixed point. -/
theorem highFixed_log (k : ℕ) : log (highFixed k) =
    highFixed k - ((k + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
  let v := ((k + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * I)
  let w := highFixed k - v
  have hv : v.im = highOffset k := by simp [v, highOffset, Complex.mul_im]; ring
  have hw : exp w = highFixed k := by
    simp only [w, v, exp_sub, exp_nat_mul_two_pi_mul_I, (highFixed_spec k).1, div_one]
  have hwim : w.im = (highFixed k).im - highOffset k := by simp only [w, sub_im, hv]
  have hwin : 0 < w.im ∧ w.im < Real.pi / 2 := by
    rw [hwim]
    exact ⟨sub_pos.mpr (highFixed_spec k).2.1, sub_lt_iff_lt_add'.mpr (highFixed_spec k).2.2⟩
  calc
    log (highFixed k) = log (exp w) := congrArg log hw.symm
    _ = w := log_exp (by linarith [Real.pi_pos, hwin.1]) (by linarith [Real.pi_pos, hwin.2])
    _ = _ := rfl

theorem highFixed_log_ne (k : ℕ) : log (highFixed k) ≠ highFixed k := by
  intro h
  have hi := congrArg Complex.im ((highFixed_log k).symm.trans h)
  simp [Complex.mul_im] at hi
  have hp := highOffset_pos k
  unfold highOffset at hp
  nlinarith only [hi, hp]

private theorem norm_ratio_le {z : ℂ} {v C : ℝ} (hz : 0 < ‖z‖) (hv : |v| ≤ ‖z‖) (hC : 0 ≤ C) :
    ‖C * v / ‖z‖ ^ 2‖ ≤ C * ‖z‖⁻¹ := by
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hC, abs_pow, abs_of_nonneg hz.le]
  calc
    _ ≤ C * ‖z‖ / ‖z‖ ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hC) (by positivity)
    _ = _ := by field_simp

private theorem highFixed_norm_pos (k : ℕ) : 0 < ‖highFixed k‖ :=
  ((highOffset_pos k).trans (highFixed_spec k).2.1).trans_le (im_le_norm _)

theorem highFixed_beta_tendsto : Tendsto (fun k => beta (highFixed k)) atTop (𝓝 0) := by
  have hinv := (tendsto_inv_atTop_zero.comp highFixed_norm_tendsto).const_mul (2 * Real.pi)
  rw [mul_zero] at hinv
  exact squeeze_zero_norm' (Eventually.of_forall fun k =>
    norm_ratio_le (highFixed_norm_pos k) (abs_im_le_norm _) (by positivity)) hinv

theorem highFixed_real_ratio_tendsto :
    Tendsto (fun k => 4 * Real.pi * (highFixed k).re / ‖highFixed k‖ ^ 2) atTop (𝓝 0) := by
  have hinv := (tendsto_inv_atTop_zero.comp highFixed_norm_tendsto).const_mul (4 * Real.pi)
  rw [mul_zero] at hinv
  exact squeeze_zero_norm' (Eventually.of_forall fun k =>
    norm_ratio_le (highFixed_norm_pos k) (abs_re_le_norm _) (by positivity)) hinv

end FiniteJulia
