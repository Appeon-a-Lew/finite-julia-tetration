import FiniteJulia.Estimates.DiskEstimate

/-! Bounds from quadratic growth of the coefficients on the fixed-point circle. -/
open Complex Polynomial

namespace FiniteJulia

noncomputable section

/-- Three finite differences bound the quadratic geometric sum uniformly
in the number of terms. -/
theorem sum_range_sq_mul_pow_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ 2 * r ^ j ≤ 2 / (1 - r) ^ 3 := by
  let s₀ (m : ℕ) := ∑ j ∈ Finset.range m, r ^ j
  let s₁ (m : ℕ) := ∑ j ∈ Finset.range m, ((j : ℝ) + 1) * r ^ j
  let s₂ (m : ℕ) := ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ 2 * r ^ j
  have d₀ (m : ℕ) : (1 - r) * s₀ m + r ^ m = 1 := by
    induction m with
    | zero => simp [s₀]
    | succ m ih =>
      dsimp only [s₀] at ih ⊢
      rw [Finset.sum_range_succ, pow_succ]
      linear_combination ih
  have d₁ (m : ℕ) : (1 - r) * s₁ m + (m : ℝ) * r ^ m = s₀ m := by
    induction m with
    | zero => simp [s₀, s₁]
    | succ m ih =>
      dsimp only [s₀, s₁] at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ, Nat.cast_succ]
      linear_combination ih
  have d₂ (m : ℕ) : (1 - r) * s₂ m + (m : ℝ) ^ 2 * r ^ m = 2 * s₁ m - s₀ m := by
    induction m with
    | zero => simp [s₀, s₁, s₂]
    | succ m ih =>
      dsimp only [s₀, s₁, s₂] at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, pow_succ, Nat.cast_succ]
      linear_combination ih
  have hp := sub_pos.mpr hr₁
  have hs₀ : 0 ≤ s₀ m := Finset.sum_nonneg fun j _ => pow_nonneg hr₀ _
  have h₀ : s₀ m ≤ 1 / (1 - r) := by
    apply (le_div_iff₀ hp).mpr
    have htail := pow_nonneg hr₀ m
    nlinarith only [d₀ m, htail]
  have h₁ : s₁ m ≤ 1 / (1 - r) ^ 2 := by
    rw [pow_two, ← div_div]
    apply (le_div_iff₀ hp).mpr
    have htail : 0 ≤ (m : ℝ) * r ^ m := by positivity
    nlinarith only [d₁ m, h₀, htail]
  apply (le_div_iff₀ (pow_pos hp _)).mpr
  have h₂ : s₂ m * (1 - r) ≤ 2 * s₁ m := by
    have htail : 0 ≤ (m : ℝ) ^ 2 * r ^ m := by positivity
    nlinarith only [d₂ m, hs₀, htail]
  calc
    _ = (s₂ m * (1 - r)) * (1 - r) ^ 2 := by
      change s₂ m * (1 - r) ^ 3 = _
      ring
    _ ≤ (2 * s₁ m) * (1 - r) ^ 2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ ≤ 2 := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ (sq_pos_of_pos hp)).mp h₁)
        (by norm_num)).trans_eq (by norm_num)

/-- A quadratic bound for the radius-weighted coefficients gives a cubic
inverse-gap bound on the open disk. -/
theorem norm_eval_le_of_quadratic_coeff_bound {p : Polynomial ℂ} {R C : ℝ} {z : ℂ}
    (hR : 0 < R) (hC : 0 ≤ C) (hz : ‖z‖ < R)
    (h : ∀ j : ℕ, ‖p.coeff j‖ * R ^ j ≤ C * ((j : ℝ) + 1) ^ 2) :
    ‖p.eval z‖ ≤ 2 * C * R ^ 3 / (R - ‖z‖) ^ 3 := by
  let r := ‖z‖ / R
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := (div_lt_one hR).mpr hz
  rw [eval_eq_sum_range]
  calc
    _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖ * ‖z‖ ^ j := by
      simpa only [norm_mul, norm_pow] using
        norm_sum_le (Finset.range (p.natDegree + 1)) (fun j => p.coeff j * z ^ j)
    _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1), C * (((j : ℝ) + 1) ^ 2 * r ^ j) := by
      apply Finset.sum_le_sum
      intro j _
      have he : ‖z‖ = R * r := by
        dsimp only [r]
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']
      calc
        ‖p.coeff j‖ * ‖z‖ ^ j = (‖p.coeff j‖ * R ^ j) * r ^ j := by
          rw [he, mul_pow, mul_assoc]
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (h j) (pow_nonneg hr₀ _)
    _ ≤ C * (2 / (1 - r) ^ 3) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_range_sq_mul_pow_le hr₀ hr₁ _) hC
    _ = _ := by
      have hr : 1 - r = (R - ‖z‖) / R := by
        dsimp only [r]
        rw [sub_div, div_self hR.ne']
      rw [hr, div_pow, div_div_eq_mul_div]
      ring

theorem boundaryMax_le_of_quadratic_coeff_bound {L : ℂ} {C : ℝ} {n : ℕ}
    (hC : 0 < C) (h : ∀ n j : ℕ, ‖(juliaPoly n).coeff j‖ * ‖L‖ ^ j ≤ C * ((j : ℝ) + 1) ^ 2)
    (hn : 1 ≤ n) : boundaryMax L n ≤ (8 * C) * (n : ℝ) ^ 3 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    boundaryMax L n ≤ ∑ j ∈ Finset.range (n + 1), ‖(juliaPoly n).coeff j‖ * ‖L‖ ^ j :=
      circleMax_le_weighted_coeff_sum (juliaPoly_system n).1 (norm_nonneg L)
    _ ≤ ∑ _j ∈ Finset.range (n + 1), C * ((n : ℝ) + 1) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      apply (h n j).trans
      gcongr
    _ = C * ((n : ℝ) + 1) ^ 3 := by simp; ring
    _ ≤ (8 * C) * (n : ℝ) ^ 3 := by
      have htwo : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      have hpow := pow_le_pow_left₀ (by positivity) htwo 3
      convert mul_le_mul_of_nonneg_left hpow hC.le using 1
      ring

/-- If both evaluation points stay inside the fixed-point circle with a
linear gap, the seam residual has a uniform cubic inverse-gap bound. -/
theorem residual_seam_le_of_quadratic_coeff_bound_of_gap {L : ℂ} {ε C c : ℝ}
    (hL : UpperFixed L) (hC : 0 < C)
    (h : ∀ n j : ℕ, ‖(juliaPoly n).coeff j‖ * ‖L‖ ^ j ≤ C * ((j : ℝ) + 1) ^ 2)
    (hc : 0 < c)
    (hgap : ∀ t : ℝ, |t| < L.im →
      c * (L.im - |t|) ≤ ‖L‖ - ‖seam L ε t‖ ∧
      c * (L.im - |t|) ≤ ‖L‖ - ‖exp (seam L ε t)‖) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (t : ℝ), |t| < L.im →
      ‖residual (juliaEval n) (seam L ε t)‖ ≤ D / (L.im - |t|) ^ 3 := by
  let K := 2 * C * ‖L‖ ^ 3 / c ^ 3
  have hR : 0 < ‖L‖ := zero_lt_one.trans hL.one_lt
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨(1 + Real.exp ‖L‖) * K, by positivity, ?_⟩
  intro n t ht
  let δ := L.im - |t|
  have hδ : 0 < δ := sub_pos.mpr ht
  have hδc := mul_pos hc hδ
  have hb (z : ℂ) (hz : c * δ ≤ ‖L‖ - ‖z‖) :
      ‖juliaEval n z‖ ≤ K / δ ^ 3 := by
    calc
      _ ≤ 2 * C * ‖L‖ ^ 3 / (‖L‖ - ‖z‖) ^ 3 :=
        norm_eval_le_of_quadratic_coeff_bound hR hC.le (sub_pos.mp (hδc.trans_le hz)) (h n)
      _ ≤ 2 * C * ‖L‖ ^ 3 / (c * δ) ^ 3 := by gcongr
      _ = _ := by dsimp only [K]; rw [mul_pow, div_div]
  obtain ⟨hz, hez⟩ := hgap t ht
  have hnorm : ‖seam L ε t‖ ≤ ‖L‖ := (sub_pos.mp (hδc.trans_le hz)).le
  have hmul : ‖exp (-seam L ε t)‖ ≤ Real.exp ‖L‖ := by
    rw [Complex.norm_exp]
    have hre : (-seam L ε t).re ≤ ‖seam L ε t‖ := by
      simpa only [norm_neg] using Complex.re_le_norm (-seam L ε t)
    exact Real.exp_le_exp.mpr (hre.trans hnorm)
  unfold residual
  calc
    _ ≤ ‖exp (-seam L ε t) * juliaEval n (exp (seam L ε t))‖ + ‖juliaEval n (seam L ε t)‖ :=
      norm_sub_le _ _
    _ ≤ Real.exp ‖L‖ * (K / δ ^ 3) + K / δ ^ 3 := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul hmul (hb _ hez) (norm_nonneg _) (Real.exp_nonneg _)) (hb _ hz)
    _ = _ := by change _ = (1 + Real.exp ‖L‖) * K / δ ^ 3; ring

theorem residual_seam_le_of_quadratic_coeff_bound {L : ℂ} {ε C : ℝ}
    (hL : UpperFixed L) (he : GoodCut L ε) (hεa : ε < L.re) (hC : 0 < C)
    (h : ∀ n j : ℕ, ‖(juliaPoly n).coeff j‖ * ‖L‖ ^ j ≤ C * ((j : ℝ) + 1) ^ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (t : ℝ), |t| < L.im →
      ‖residual (juliaEval n) (seam L ε t)‖ ≤ D / (L.im - |t|) ^ 3 := by
  obtain ⟨c, hc, hgap⟩ := seam_boundary_gap hL.fixed hL.pos he.pos hεa
  exact residual_seam_le_of_quadratic_coeff_bound_of_gap hL hC h hc (fun t ht => hgap t ht.le)

end

end FiniteJulia
