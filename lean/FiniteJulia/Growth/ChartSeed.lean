import FiniteJulia.Growth.ExponentialNormalization

/-! Vanishing of the exponentially normalized residual near a chart tip. -/

open Filter Metric Set Topology

namespace FiniteJulia

/-- Near a chart boundary point over the upper fixed point, the residual
still tends to zero after division by the peak scale and the chart power. -/
theorem SlowOn.chart_seed {v : ℕ → ℕ} (h : SlowOn v (juliaEval ∘ v) (closedBall 0 R))
    {X : ℂ → ℂ}
    (hx : DiffContOnCl ℂ X (ball 0 1)) {p : ℂ} (hp : ‖p‖ = 1)
    (htip : X p = upperFixedPoint) (hv : StrictMono v) {s : ℝ} (hs : 1 < s)
    {M : ℕ → ℝ} (hM : ∀ k, s ^ v k ≤ M k) :
    ∀ᶠ w in 𝓝 p, ‖w‖ < 1 → Tendsto (fun k =>
      residual (juliaEval (v k)) (X w) / ((M k : ℂ) * w ^ v k)) atTop (𝓝 0) := by
  let t := (1 + s) / 2
  have ht : 1 < t := by dsimp [t]; linarith
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hts : t < s := by dsimp [t]; linarith
  have hs0 : 0 < s := zero_lt_one.trans hs
  obtain ⟨r, C, hRr, hC, hCr⟩ := h.enlargement ht
  have hcont : ContinuousWithinAt X (closedBall 0 1) p := by
    rw [← closure_ball _ one_ne_zero]
    apply hx.continuousOn p
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr hp.le
  have hcontExp : ContinuousWithinAt (fun w => Complex.exp (X w)) (closedBall 0 1) p :=
    Complex.continuous_exp.continuousAt.comp_continuousWithinAt hcont
  have hX : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] p, X w ∈ ball (0 : ℂ) r :=
    hcont.tendsto.eventually (isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff, htip]))
  have hE : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] p, Complex.exp (X w) ∈ ball (0 : ℂ) r :=
    hcontExp.tendsto.eventually (isOpen_ball.mem_nhds (by
      rwa [mem_ball_zero_iff, htip, upperFixedPoint_spec.fixed]))
  have hpNear : ∀ᶠ w in 𝓝 p, t / s < ‖w‖ := continuous_norm.continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds (by rw [hp]; exact (div_lt_one hs0).mpr hts))
  filter_upwards [eventually_nhdsWithin_iff.mp hX, eventually_nhdsWithin_iff.mp hE, hpNear]
    with w hwX hwE hwNear hw
  have hwcl : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hw.le
  have hw0 : 0 < ‖w‖ := (div_pos ht0 hs0).trans hwNear
  have hwX' := ball_subset_closedBall (hwX hwcl)
  have hwE' := ball_subset_closedBall (hwE hwcl)
  let A := ‖Complex.exp (-X w)‖
  let B := (A + 1) * C
  have hres (k : ℕ) : ‖residual (juliaEval (v k)) (X w)‖ ≤ B * t ^ v k := by
    calc
      ‖residual (juliaEval (v k)) (X w)‖ ≤
          A * ‖juliaEval (v k) (Complex.exp (X w))‖ + ‖juliaEval (v k) (X w)‖ := by
        simpa [residual, A, norm_mul] using norm_sub_le
          (Complex.exp (-X w) * juliaEval (v k) (Complex.exp (X w))) (juliaEval (v k) (X w))
      _ ≤ A * (C * t ^ v k) + C * t ^ v k :=
        add_le_add (mul_le_mul_of_nonneg_left (hCr k _ hwE') (norm_nonneg _))
          (hCr k _ hwX')
      _ = _ := by dsimp [B]; ring
  have hMpos (k : ℕ) : 0 < M k := (pow_pos hs0 _).trans_le (hM k)
  have hnorm (k : ℕ) : ‖residual (juliaEval (v k)) (X w) / ((M k : ℂ) * w ^ v k)‖ ≤
      B * (t / (s * ‖w‖)) ^ v k := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hMpos k)]
    calc
      _ ≤ (B * t ^ v k) / (M k * ‖w‖ ^ v k) :=
        div_le_div_of_nonneg_right (hres k) (mul_nonneg (hMpos k).le (by positivity))
      _ ≤ (B * t ^ v k) / (s ^ v k * ‖w‖ ^ v k) :=
        div_le_div_of_nonneg_left (by dsimp [B, A]; positivity) (by positivity)
          (mul_le_mul_of_nonneg_right (hM k) (by positivity))
      _ = _ := by
        conv_rhs => rw [div_pow, mul_pow s ‖w‖]
        rw [mul_div_assoc]
  have hratio : t / (s * ‖w‖) < 1 := (div_lt_one (mul_pos hs0 hw0)).mpr
    (by rw [mul_comm s]; exact (div_lt_iff₀ hs0).mp hwNear)
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio).comp
    hv.tendsto_atTop).const_mul B
  rw [mul_zero] at hlim
  exact squeeze_zero_norm' (Eventually.of_forall hnorm) hlim

theorem JuliaLimit.chart_seed (h : JuliaLimit upperFixedPoint kneser) {X : ℂ → ℂ}
    (hx : DiffContOnCl ℂ X (ball 0 1)) {p : ℂ} (hp : ‖p‖ = 1)
    (htip : X p = upperFixedPoint) {v : ℕ → ℕ} (hv : StrictMono v) {s : ℝ} (hs : 1 < s)
    {M : ℕ → ℝ} (hM : ∀ k, s ^ v k ≤ M k) :
    ∀ᶠ w in 𝓝 p, ‖w‖ < 1 → Tendsto (fun k =>
      residual (juliaEval (v k)) (X w) / ((M k : ℂ) * w ^ v k)) atTop (𝓝 0) := by
  have hh : SlowOn id (juliaEval ∘ id) (closedBall 0 R) := subexponential_closed_disk_of_limit h
  exact (hh.subsequence v).chart_seed hx hp htip hv hs hM

end FiniteJulia
