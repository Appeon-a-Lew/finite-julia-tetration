import FiniteJulia.Growth.ShellTransfer

open Finset Metric Polynomial Set
open scoped BigOperators

namespace FiniteJulia

/-- Outside a disk, a polynomial of degree at most `n` grows by at most the
`n`th power of the radius ratio. -/
theorem polynomial_growth_exterior {p : Polynomial ℂ} {n : ℕ} (hp : p.natDegree ≤ n)
    {C r : ℝ} (hr : 0 < r) (hb : ∀ z : ℂ, ‖z‖ ≤ r → ‖p.eval z‖ ≤ C)
    {z : ℂ} (hz : r ≤ ‖z‖) :
    ‖p.eval z‖ ≤ (‖z‖ / r) ^ n * C := by
  let F (w : ℂ) : ℂ := ∑ k ∈ range (n + 1), p.coeff k * w ^ (n - k)
  have hF : Differentiable ℂ F := by
    unfold F
    fun_prop
  have hFeq {w : ℂ} (hw : w ≠ 0) : F w = w ^ n * p.eval w⁻¹ := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
    unfold F
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hpow : w ^ n * w⁻¹ ^ k = w ^ (n - k) := by
      calc
        _ = (w ^ (n - k) * w ^ k) * w⁻¹ ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
        _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]
    rw [mul_left_comm, hpow]
  have hr' : 0 < r⁻¹ := inv_pos.mpr hr
  have hmax {w : ℂ} (hw : ‖w‖ ≤ r⁻¹) : ‖F w‖ ≤ (r⁻¹) ^ n * C := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hF.diffContOnCl
    · rw [frontier_ball _ hr'.ne']
      intro v hv
      have hvnorm := mem_sphere_zero_iff_norm.mp hv
      have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (hvnorm.trans_ne hr'.ne')
      have hvinv : ‖v⁻¹‖ ≤ r := by rw [norm_inv, hvnorm, inv_inv]
      rw [hFeq hv₀, norm_mul, norm_pow, hvnorm]
      exact mul_le_mul_of_nonneg_left (hb _ hvinv) (pow_nonneg hr'.le _)
    · rw [closure_ball _ hr'.ne']
      exact mem_closedBall_zero_iff.mpr hw
  have hzpos := hr.trans_le hz
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp hzpos.ne'
  have hz' : ‖z⁻¹‖ ≤ r⁻¹ := by rw [norm_inv]; exact inv_anti₀ hr hz
  have h := hmax hz'
  rw [hFeq (inv_ne_zero hz₀), inv_inv, norm_mul, norm_pow, norm_inv, inv_pow] at h
  calc
    ‖p.eval z‖ = ‖z‖ ^ n * ((‖z‖ ^ n)⁻¹ * ‖p.eval z‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hzpos _).ne', one_mul]
    _ ≤ ‖z‖ ^ n * ((r⁻¹) ^ n * C) := mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg _) _)
    _ = _ := by rw [← mul_assoc, ← mul_pow, ← div_eq_mul_inv]

private theorem exp_two_lt_eight : Real.exp 2 < 8 := by
  have he := Real.exp_bound' (x := (1 / 2 : ℝ)) (n := 4) (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hh : Real.exp (1 / 2) ≤ (5 / 3 : ℝ) := by linarith
  calc
    Real.exp 2 = Real.exp ((4 : ℕ) * (1 / 2 : ℝ)) := by norm_num
    _ = Real.exp (1 / 2) ^ 4 := Real.exp_nat_mul _ _
    _ ≤ (5 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_nonneg _) hh _
    _ < _ := by norm_num

/-- In low degrees the exterior polynomial estimate gives the dyadic transfer
without an additive error. -/
theorem julia_short_shell {k n : ℕ} (hk : 0 < k) (hn : n ≤ 4 * (2 ^ k - 1))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z ∈ dyadicDiskCover k, ‖juliaEval n z‖ ≤ B) :
    ∀ z ∈ dyadicDiskCover (k + 1), ‖juliaEval n z‖ ≤ 8 * B := by
  intro z hz
  let b : ℝ := (2 : ℝ) ^ k
  let r := R - R / b
  have hR : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  have hb₂ : 2 ≤ b := by
    rw [show (2 : ℝ) = 2 ^ (1 : ℕ) by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hk
  have hbpos : 0 < b := by linarith
  have hb₁ : 0 < b - 1 := by linarith
  have hr : 0 < r := by
    apply sub_pos.mpr (div_lt_iff₀ hbpos |>.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb₂ hR.le]
  have hball (w : ℂ) (hw : ‖w‖ ≤ r) : ‖juliaEval n w‖ ≤ B := by
    apply hb w
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    change R / b ≤ R - ‖w‖
    exact le_sub_comm.mp hw
  have houter : ‖z‖ ≤ R - R / (b * 2) := by
    change R / ((2 : ℝ) ^ (k + 1)) ≤ R - ‖z‖ at hz
    rw [pow_succ] at hz
    exact le_sub_comm.mp hz
  by_cases hz' : ‖z‖ ≤ r
  · exact (hball z hz').trans (by linarith)
  have hbern := polynomial_growth_exterior (p := juliaPoly n) (juliaPoly_system n).1 hr hball
    (le_of_not_ge hz')
  let a := 1 / (2 * (b - 1))
  have ha : 0 ≤ a := div_nonneg zero_le_one (mul_nonneg (by norm_num) hb₁.le)
  have hquot : ‖z‖ / r ≤ 1 + a := by
    apply (div_le_div_of_nonneg_right houter hr.le).trans_eq
    have hR₀ := hR.ne'
    have hb₀ := hbpos.ne'
    have hr₀ := hr.ne'
    dsimp [r, a] at *
    field_simp
    ring
  have hnR : (n : ℝ) ≤ 4 * (b - 1) := by
    have hbN : (1 : ℕ) ≤ 2 ^ k := one_le_pow₀ (by decide)
    have hn'' : (n : ℝ) ≤ ((4 * (2 ^ k - 1) : ℕ) : ℝ) := by exact_mod_cast hn
    push_cast [Nat.cast_sub hbN] at hn''
    exact hn''
  have hna : (n : ℝ) * a ≤ 2 := by
    apply (mul_le_mul_of_nonneg_right hnR ha).trans_eq
    dsimp [a]
    field_simp
    ring
  calc
    ‖juliaEval n z‖ ≤ (‖z‖ / r) ^ n * B := hbern
    _ ≤ (1 + a) ^ n * B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hquot _) hB
    _ ≤ Real.exp a ^ n * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) _
    _ ≤ Real.exp 2 * B := by
      rw [← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hna) hB
    _ ≤ 8 * B := mul_le_mul_of_nonneg_right exp_two_lt_eight.le hB

/-- Only the initial transfer and the higher-degree transfers need to be
supplied for convergence on the dyadic cover. -/
theorem julia_limit_of_long_shell_transfer {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ (k n : ℕ) (B : ℝ), (k = 0 ∨ 4 * (2 ^ k - 1) < n) → 0 ≤ B →
      (∀ w ∈ dyadicDiskCover k, ‖juliaEval n w‖ ≤ B) →
      ∀ z ∈ dyadicDiskCover (k + 1), ‖juliaEval n z‖ ≤ A + 8 * B) :
    JuliaLimit upperFixedPoint kneser := by
  apply julia_limit_of_dyadic_shell_transfer hA
  intro k n B hB hb z hz
  by_cases hk : k = 0
  · exact hstep k n B (Or.inl hk) hB hb z hz
  by_cases hn : n ≤ 4 * (2 ^ k - 1)
  · exact (julia_short_shell (Nat.pos_of_ne_zero hk) hn hB hb z hz).trans (le_add_of_nonneg_left hA)
  · exact hstep k n B (Or.inr (lt_of_not_ge hn)) hB hb z hz

end FiniteJulia
