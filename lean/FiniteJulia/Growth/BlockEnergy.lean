import FiniteJulia.Estimates.Main

open Finset Polynomial
open scoped BigOperators

namespace FiniteJulia

private theorem dyadic_block_le_previous {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    {C r : ℝ} (hC : 0 ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (m : ℕ)
    (hblock : (∑ j ∈ Ico (2 * m) (2 * (2 * m)), a j) ≤ C * (2 * (m : ℝ)) ^ 3) :
    (∑ j ∈ Ico (2 * m) (2 * (2 * m)), a j * r ^ j) ≤
      8 * C * ∑ j ∈ Ico m (2 * m), ((j : ℝ) + 1) ^ 2 * r ^ j := by
  have hprev : (m : ℝ) ^ 3 * r ^ (2 * m) ≤
      ∑ j ∈ Ico m (2 * m), ((j : ℝ) + 1) ^ 2 * r ^ j := by
    calc
      _ = ∑ _j ∈ Ico m (2 * m), (m : ℝ) ^ 2 * r ^ (2 * m) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * m - m = m by omega]
        ring
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
        have hlo' : (m : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (show m ≤ j + 1 by omega)
        exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hlo' _)
          (pow_le_pow_of_le_one hr₀ hr₁ hhi.le) (pow_nonneg hr₀ _) (by positivity)
  calc
    _ ≤ ∑ j ∈ Ico (2 * m) (2 * (2 * m)), a j * r ^ (2 * m) :=
      Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr₀ hr₁ (Finset.mem_Ico.mp hj).1) (ha j)
    _ = (∑ j ∈ Ico (2 * m) (2 * (2 * m)), a j) * r ^ (2 * m) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (C * (2 * (m : ℝ)) ^ 3) * r ^ (2 * m) :=
      mul_le_mul_of_nonneg_right hblock (pow_nonneg hr₀ _)
    _ = (8 * C) * ((m : ℝ) ^ 3 * r ^ (2 * m)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprev (by positivity)

private theorem dyadic_sum_le_quadratic {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    {C r : ℝ} (hC : 0 ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (h : ∀ k : ℕ, (∑ j ∈ Ico (2 ^ k) (2 ^ (k + 1)), a j) ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 3)
    (N : ℕ) :
    (∑ j ∈ Ico 1 (2 ^ (N + 1)), a j * r ^ j) ≤
      8 * C * ∑ j ∈ range (2 ^ N), ((j : ℝ) + 1) ^ 2 * r ^ j := by
  induction N with
  | zero =>
    have hI : Ico (1 : ℕ) 2 = {1} := by decide
    have h₁ := h 0
    norm_num [hI] at h₁ ⊢
    exact (mul_le_of_le_one_right (ha 1) hr₁).trans (by linarith)
  | succ N ih =>
    have h₁ : 1 ≤ (2 : ℕ) ^ (N + 1) := one_le_pow₀ (by decide)
    have h₂ : (2 : ℕ) ^ N ≤ 2 ^ (N + 1) := pow_le_pow_right₀ (by decide) (by omega)
    have h₃ : (2 : ℕ) ^ (N + 1) ≤ 2 ^ (N + 1 + 1) := pow_le_pow_right₀ (by decide) (by omega)
    rw [← Finset.sum_Ico_consecutive (fun j => a j * r ^ j) h₁ h₃,
      ← Finset.sum_range_add_sum_Ico (fun j => ((j : ℝ) + 1) ^ 2 * r ^ j) h₂, mul_add]
    apply add_le_add ih
    have hblock := h (N + 1)
    rw [pow_succ' (2 : ℕ) (N + 1), pow_succ' (2 : ℕ) N, Nat.cast_mul, Nat.cast_ofNat] at hblock
    have hb := dyadic_block_le_previous ha hC hr₀ hr₁ (2 ^ N) hblock
    simpa only [pow_succ' (2 : ℕ) (N + 1), pow_succ' (2 : ℕ) N] using hb

private theorem weighted_dyadic_sum_le {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    {C r : ℝ} (hC : 0 ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (h : ∀ k : ℕ, (∑ j ∈ Ico (2 ^ k) (2 ^ (k + 1)), a j) ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 3)
    (N : ℕ) :
    (∑ j ∈ range N, a j * r ^ j) ≤ (a 0 + 16 * C) / (1 - r) ^ 3 := by
  have hN : N ≤ 2 ^ (N + 1) :=
    (show N < 2 ^ N from Nat.lt_two_pow_self).le.trans (pow_le_pow_right₀ (by decide) (by omega))
  have hcut : 1 ≤ (2 : ℕ) ^ (N + 1) := one_le_pow₀ (by decide)
  have hδ : 0 < (1 - r) ^ 3 := pow_pos (sub_pos.mpr hr₁) _
  have hδ' : (1 - r) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  calc
    _ ≤ ∑ j ∈ range (2 ^ (N + 1)), a j * r ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
        (fun j _ _ => mul_nonneg (ha j) (pow_nonneg hr₀ _))
    _ = a 0 + ∑ j ∈ Ico 1 (2 ^ (N + 1)), a j * r ^ j := by
      rw [← Finset.sum_range_add_sum_Ico _ hcut, Finset.sum_range_one, pow_zero, mul_one]
    _ ≤ a 0 + 8 * C * ∑ j ∈ range (2 ^ N), ((j : ℝ) + 1) ^ 2 * r ^ j :=
      add_le_add_left (dyadic_sum_le_quadratic ha hC hr₀ hr₁.le h N) _
    _ ≤ a 0 + 8 * C * (2 / (1 - r) ^ 3) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (sum_range_sq_mul_pow_le hr₀ hr₁ _) (by positivity)) _
    _ ≤ _ := by
      rw [show 8 * C * (2 / (1 - r) ^ 3) = (16 * C) / (1 - r) ^ 3 by ring, add_div]
      exact add_le_add_right ((le_div_iff₀ hδ).mpr (mul_le_of_le_one_right (ha 0) hδ')) _

/-- A cubic bound on the sum of radius-weighted coefficients in each dyadic
block gives a cubic radial envelope. -/
theorem norm_eval_le_of_dyadic_blocks {p : ℂ[X]} {R C : ℝ} {z : ℂ}
    (hR : 0 < R) (hC : 0 ≤ C) (hz : ‖z‖ < R)
    (h : ∀ k : ℕ, (∑ j ∈ Ico (2 ^ k) (2 ^ (k + 1)), ‖p.coeff j‖ * R ^ j) ≤
      C * ((2 ^ k : ℕ) : ℝ) ^ 3) :
    ‖p.eval z‖ ≤ (‖p.coeff 0‖ + 16 * C) * R ^ 3 / (R - ‖z‖) ^ 3 := by
  let a (j : ℕ) := ‖p.coeff j‖ * R ^ j
  let r := ‖z‖ / R
  have ha (j : ℕ) : 0 ≤ a j := mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)
  have hr₀ : 0 ≤ r := div_nonneg (norm_nonneg _) hR.le
  have hr₁ : r < 1 := (div_lt_one hR).mpr hz
  have he : ‖z‖ = R * r := by dsimp [r]; rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']
  rw [Polynomial.eval_eq_sum_range]
  calc
    _ ≤ ∑ j ∈ range (p.natDegree + 1), ‖p.coeff j‖ * ‖z‖ ^ j := by
      simpa only [norm_mul, norm_pow] using
        norm_sum_le (range (p.natDegree + 1)) (fun j => p.coeff j * z ^ j)
    _ = ∑ j ∈ range (p.natDegree + 1), a j * r ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he, mul_pow, mul_assoc]
    _ ≤ (a 0 + 16 * C) / (1 - r) ^ 3 :=
      weighted_dyadic_sum_le ha hC hr₀ hr₁ h _
    _ = _ := by
      have hgap : 1 - r = (R - ‖z‖) / R := by
        dsimp [r]
        rw [sub_div, div_self hR.ne']
      rw [hgap, div_pow, div_div_eq_mul_div]
      simp [a]

/-- Uniform cubic bounds on the radius-weighted sums over dyadic blocks
suffice for convergence of the normalized Julia polynomials throughout the disk. -/
theorem convergence_of_dyadic_blocks {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n k : ℕ, (∑ j ∈ Ico (2 ^ k) (2 ^ (k + 1)), ‖(juliaPoly n).coeff j‖ * R ^ j) ≤
      C * ((2 ^ k : ℕ) : ℝ) ^ 3) :
    JuliaLimit upperFixedPoint kneser := by
  have hR : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  have hrad : RadialBound upperFixedPoint 3 (fun _ => (1 + 16 * C) * R ^ 3) := by
    refine ⟨by norm_num, fun _ => by positivity, ?_⟩
    intro n _ z hz
    have hbound := norm_eval_le_of_dyadic_blocks hR hC hz (h n)
    rw [Polynomial.coeff_zero_eq_eval_zero, (juliaPoly_system n).2.1, norm_one] at hbound
    simpa only [juliaEval, Real.rpow_ofNat] using hbound
  exact (kneser_chart.constant_radial hrad (by linarith [upperFixedPoint_spec.beta_gt_four])).1

end FiniteJulia
