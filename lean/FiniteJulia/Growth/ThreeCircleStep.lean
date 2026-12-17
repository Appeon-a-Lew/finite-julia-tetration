import Mathlib.Analysis.Complex.Hadamard

open Complex HadamardThreeLines Metric Set

namespace FiniteJulia

/-- Hadamard interpolation at the geometric midpoint of two concentric
circles, extended to the closed intermediate disk by maximum modulus. -/
theorem three_circle_step {L : ℂ} {f : ℂ → ℂ} {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a)
    (hf : AnalyticOnNhd ℂ f (closedBall L (4 * r)))
    (hinner : ∀ z ∈ closedBall L r, ‖f z‖ ≤ a)
    (houter : ∀ z ∈ closedBall L (4 * r), ‖f z‖ ≤ b)
    {z : ℂ} (hz : z ∈ closedBall L (2 * r)) : ‖f z‖ ≤ Real.sqrt (a * b) := by
  let l := Real.log r
  let u := Real.log (4 * r)
  let g (w : ℂ) := f (L + exp w)
  have hlu : l < u := Real.log_lt_log hr (by linarith)
  have hmid : (Real.log (2 * r) - l) / (u - l) = 1 / 2 := by
    have he : (2 * r) ^ 2 = r * (4 * r) := by ring
    have he' := congrArg Real.log he
    rw [Real.log_pow, Real.log_mul hr.ne' (by positivity : 4 * r ≠ 0), Nat.cast_ofNat] at he'
    apply (div_eq_iff (sub_ne_zero.mpr hlu.ne')).mpr
    dsimp [l, u]
    linarith
  have hdist (w : ℂ) : dist (L + exp w) L = Real.exp w.re := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_exp]
  have hmap (w : ℂ) (hw : w ∈ verticalClosedStrip l u) :
      L + exp w ∈ closedBall L (4 * r) := by
    rw [mem_closedBall, hdist, ← Real.le_log_iff_exp_le (by positivity : 0 < 4 * r)]
    exact hw.2
  have hexp (w : ℂ) : AnalyticAt ℂ (fun v : ℂ => L + exp v) w :=
    analyticAt_const.fun_add analyticAt_cexp
  have hg : AnalyticOnNhd ℂ g (verticalClosedStrip l u) :=
    fun w hw => (hf _ (hmap w hw)).comp' (f := fun v : ℂ => L + exp v) (hexp w)
  have hsub : verticalStrip l u ⊆ verticalClosedStrip l u :=
    preimage_mono Ioo_subset_Icc_self
  have hclosed : IsClosed (verticalClosedStrip l u) :=
    isClosed_Icc.preimage continuous_re
  have hgd : DiffContOnCl ℂ g (verticalStrip l u) :=
    (hg.mono (closure_minimal hsub hclosed)).differentiableOn.diffContOnCl
  have hgB : BddAbove ((norm ∘ g) '' verticalClosedStrip l u) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact houter _ (hmap w hw)
  have hga (w : ℂ) (hw : w ∈ re ⁻¹' {l}) : ‖g w‖ ≤ a := by
    have hw' : w.re = l := hw
    exact hinner _ (by rw [mem_closedBall, hdist, hw', show l = Real.log r from rfl,
      Real.exp_log hr])
  have hgb (w : ℂ) (hw : w ∈ re ⁻¹' {u}) : ‖g w‖ ≤ b :=
    houter _ (hmap w ⟨hlu.le.trans (le_of_eq (mem_singleton_iff.mp hw).symm),
      le_of_eq (mem_singleton_iff.mp hw)⟩)
  have hboundary (v : ℂ) (hv : v ∈ frontier (ball L (2 * r))) :
      ‖f v‖ ≤ Real.sqrt (a * b) := by
    have hv' : ‖v - L‖ = 2 * r := by
      rw [← dist_eq_norm]
      exact mem_sphere.mp (frontier_ball_subset_sphere hv)
    have hv₀ : v - L ≠ 0 := norm_pos_iff.mp (by rw [hv']; positivity)
    let w := Complex.log (v - L)
    have hw : w.re = Real.log (2 * r) := by rw [show w = Complex.log (v - L) from rfl, log_re, hv']
    have hwstrip : w ∈ verticalClosedStrip l u := by
      change l ≤ w.re ∧ w.re ≤ u
      rw [hw]
      exact ⟨Real.log_le_log hr (by linarith), Real.log_le_log (by positivity) (by linarith)⟩
    have hinterp := norm_le_interp_of_mem_verticalClosedStrip' hlu hwstrip hgd hgB hga hgb
    have hgw : g w = f v := by
      rw [show g w = f (L + exp (Complex.log (v - L))) from rfl, Complex.exp_log hv₀]
      congr 1
      abel
    rw [hgw, hw, hmid, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul ha] at hinterp
    exact hinterp
  exact norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hf.differentiableOn.diffContOnCl_ball (closedBall_subset_closedBall (by linarith)))
    hboundary (by rwa [closure_ball _ (by positivity : 2 * r ≠ 0)])

/-- One three-circle step propagates a geometric bound when the product of the
inner and outer rates is less than one. -/
theorem three_circle_geometric_step {L : ℂ} {f : ℕ → ℂ → ℂ} {r C B q s : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hB : 0 ≤ B) (hq : 0 ≤ q) (hs : 0 ≤ s) (hqs : q * s < 1)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (closedBall L (4 * r)))
    (hinner : ∀ n, ∀ z ∈ closedBall L r, ‖f n z‖ ≤ C * q^n)
    (houter : ∀ n, ∀ z ∈ closedBall L (4 * r), ‖f n z‖ ≤ B * s^n) :
    ∃ D t : ℝ, 0 ≤ D ∧ 0 ≤ t ∧ t < 1 ∧
      ∀ n, ∀ z ∈ closedBall L (2 * r), ‖f n z‖ ≤ D * t^n := by
  have hbase : 0 ≤ q * s := mul_nonneg hq hs
  refine ⟨Real.sqrt (C * B), Real.sqrt (q * s), Real.sqrt_nonneg _, Real.sqrt_nonneg _,
    by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hbase hqs, ?_⟩
  intro n z hz
  have hp : Real.sqrt ((q * s)^n) = (Real.sqrt (q * s))^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg hbase _), ih, pow_succ]
  have h := three_circle_step hr (mul_nonneg hC (pow_nonneg hq n))
    (hf n) (hinner n) (houter n) hz
  rw [mul_mul_mul_comm C (q ^ n) B (s ^ n), ← mul_pow,
    Real.sqrt_mul (mul_nonneg hC hB)] at h
  simpa only [hp] using h

end FiniteJulia
