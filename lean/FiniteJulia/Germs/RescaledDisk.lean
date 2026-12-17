import FiniteJulia.Coefficients.ExponentialEnvelope

open Filter Finset Metric Topology
open scoped BigOperators Real

namespace FiniteJulia

private theorem juliaEval_sub_one_eq {n : ℕ} (hn : 0 < n) (z : ℂ) :
    juliaEval n z - 1 =
      (juliaPoly n).coeff 1 * z +
        ∑ k ∈ range (n - 1), (juliaPoly n).coeff (k + 2) * z ^ (k + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [juliaEval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system _).1),
    Finset.sum_range_succ', Finset.sum_range_succ', Polynomial.coeff_zero_eq_eval_zero,
    (juliaPoly_system _).2.1]
  simp only [pow_zero, mul_one, zero_add, pow_one, Nat.succ_sub_one]
  ring

private theorem norm_juliaEval_sub_one_le {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hz : 2 * (n : ℝ) * ‖z‖ ≤ 1 / 2) :
    ‖juliaEval n z - 1‖ ≤ ‖(juliaPoly n).coeff 1‖ * ‖z‖ + 2 * (2 * (n : ℝ) * ‖z‖) ^ 2 := by
  let u := 2 * (n : ℝ) * ‖z‖
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hterm (k : ℕ) :
      ‖(juliaPoly n).coeff (k + 2) * z ^ (k + 2)‖ ≤ u ^ (k + 2) := by
    rw [norm_mul, norm_pow]
    have hc : (n.choose (k + 2) : ℝ) ≤ (n : ℝ) ^ (k + 2) := by
      exact_mod_cast Nat.choose_le_pow n (k + 2)
    calc
      _ ≤ ((2 : ℝ) ^ (k + 2) * (n.choose (k + 2) : ℝ)) * ‖z‖ ^ (k + 2) :=
        mul_le_mul_of_nonneg_right (julia_coeff_cramer_bound n (k + 2) (by omega))
          (by positivity)
      _ ≤ ((2 : ℝ) ^ (k + 2) * (n : ℝ) ^ (k + 2)) * ‖z‖ ^ (k + 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
      _ = u ^ (k + 2) := by simp [u, mul_pow]
  rw [juliaEval_sub_one_eq hn]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply add_le_add_left
  calc
    _ ≤ ∑ k ∈ range (n - 1), ‖(juliaPoly n).coeff (k + 2) * z ^ (k + 2)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (n - 1), u ^ (k + 2) := Finset.sum_le_sum fun k _ => hterm k
    _ = (∑ k ∈ range (n - 1), u ^ k) * u ^ 2 := by simp_rw [pow_add, Finset.sum_mul]
    _ ≤ 2 * u ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg u)
      apply (Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ hu₀ hz k)).trans
      exact sum_geometric_two_le _

/-- The rescaled Julia polynomials converge to one on each fixed disk when their
linear coefficients are little-o of the rescaling factor. -/
theorem tendsto_rescaled_of_linear {r : ℝ} (hr : 1 < r)
    (h : Tendsto (fun n : ℕ => ‖(juliaPoly n).coeff 1‖ / (n : ℝ) ^ r) atTop (𝓝 0))
    (B : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) => juliaEval n (z / ((n : ℝ) ^ r : ℝ)))
      (fun _ => 1) atTop (Metric.closedBall 0 B) := by
  let C := max B 0
  let u (n : ℕ) := 2 * C * (n : ℝ) ^ (1 - r)
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - r)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (show 0 < r - 1 by linarith)).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, show -(r - 1) = 1 - r by ring] using ht
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul (2 * C)
  have hsum : Tendsto (fun n : ℕ => ‖(juliaPoly n).coeff 1‖ / (n : ℝ) ^ r * C +
      2 * (u n) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using
      (h.mul_const C).add ((hu.pow 2).const_mul 2)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, hu.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hsum.eventually (gt_mem_nhds hε)] with n hn hun hsmall z hz
  let w : ℂ := z / ((n : ℝ) ^ r : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnr : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos hnR _
  have hw : ‖w‖ ≤ C / (n : ℝ) ^ r := by
    dsimp [w]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnr]
    exact div_le_div_of_nonneg_right ((mem_closedBall_zero_iff.mp hz).trans (le_max_left _ _)) hnr.le
  have hu' : 2 * (n : ℝ) * ‖w‖ ≤ u n := by
    apply (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq
    have heq : (n : ℝ) / (n : ℝ) ^ r = (n : ℝ) ^ (1 - r) := by
      rw [Real.rpow_sub hnR, Real.rpow_one]
    unfold u
    rw [← heq]
    ring
  have hlinear : ‖(juliaPoly n).coeff 1‖ * ‖w‖ ≤ ‖(juliaPoly n).coeff 1‖ / (n : ℝ) ^ r * C :=
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_eq (by ring)
  have hquad : 2 * (2 * (n : ℝ) * ‖w‖) ^ 2 ≤ 2 * (u n) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu' _) (by norm_num)
  rw [dist_comm, dist_eq_norm]
  exact (norm_juliaEval_sub_one_le hn (hu'.trans hun)).trans_lt
    ((add_le_add hlinear hquad).trans_lt hsmall)

end FiniteJulia
