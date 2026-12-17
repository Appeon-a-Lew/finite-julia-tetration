import FiniteJulia.Estimates.Main
import FiniteJulia.Germs.IntervalLimit

open Metric Set

namespace FiniteJulia

private theorem julia_radial_bound_of_shell_transfer (U : ℕ → Set ℂ)
    (hbase : U 0 ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) 1)
    (hcover : ∀ z ∈ ball (0 : ℂ) R, ∃ k : ℕ, z ∈ U k ∧
      (R - ‖z‖) * (2 : ℝ) ^ k ≤ 2 * R)
    {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ (k n : ℕ) (B : ℝ), 0 ≤ B →
      (∀ w ∈ U k, ‖juliaEval n w‖ ≤ B) →
      ∀ z ∈ U (k + 1), ‖juliaEval n z‖ ≤ A + 8 * B) :
    ∃ D : ℝ, RadialBound upperFixedPoint 3 (fun _ => D) := by
  obtain ⟨B₀, hB₀⟩ := julia_interval_bounded
  let C := max B₀ 0 + A / 7
  let B (k : ℕ) := C * (8 : ℝ) ^ k - A / 7
  let D := C * (2 * R) ^ 3
  have hbase₀ : 0 ≤ max B₀ 0 := le_max_right _ _
  have hC : 0 ≤ C := add_nonneg hbase₀ (div_nonneg hA (by norm_num))
  have hC' : A / 7 ≤ C := le_add_of_nonneg_left hbase₀
  have hB (k : ℕ) : 0 ≤ B k :=
    sub_nonneg.mpr (hC'.trans (le_mul_of_one_le_right hC (one_le_pow₀ (by norm_num))))
  have hrec (k : ℕ) : A + 8 * B k = B (k + 1) := by
    unfold B
    rw [pow_succ]
    ring
  have hshell (k : ℕ) (n : ℕ) (z : ℂ) (hz : z ∈ U k) : ‖juliaEval n z‖ ≤ B k := by
    induction k generalizing z with
    | zero =>
      obtain ⟨x, hx, rfl⟩ := hbase hz
      have hb := hB₀ n x hx.1 hx.2
      dsimp [B, C]
      rw [pow_zero, mul_one, add_sub_cancel_right]
      exact hb.trans (le_max_left _ _)
    | succ k ih =>
      exact (hstep k n (B k) (hB k) ih z hz).trans_eq (hrec k)
  have hR : 0 ≤ R := norm_nonneg _
  have hD : 0 ≤ D := mul_nonneg hC (pow_nonneg (mul_nonneg (by norm_num) hR) _)
  refine ⟨D, ⟨by norm_num, fun _ => hD, ?_⟩⟩
  intro n _ z hz
  have hgap : 0 < R - ‖z‖ := sub_pos.mpr hz
  obtain ⟨k, hk, hcoverk⟩ := hcover z (mem_ball_zero_iff.mpr hz)
  have hpow : (8 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hcube : (R - ‖z‖) ^ 3 * (8 : ℝ) ^ k ≤ (2 * R) ^ 3 := by
    rw [hpow, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hgap.le (by positivity)) hcoverk _
  change ‖juliaEval n z‖ ≤ D / (R - ‖z‖) ^ (3 : ℝ)
  rw [Real.rpow_ofNat]
  apply (le_div_iff₀ (pow_pos hgap _)).mpr
  have hbound : ‖juliaEval n z‖ ≤ C * (8 : ℝ) ^ k :=
    (hshell k n z hk).trans (sub_le_self _ (div_nonneg hA (by norm_num)))
  calc
    _ ≤ (C * (8 : ℝ) ^ k) * (R - ‖z‖) ^ 3 := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = C * ((R - ‖z‖) ^ 3 * (8 : ℝ) ^ k) := by ring
    _ ≤ D := mul_le_mul_of_nonneg_left hcube hC

/-- A uniform shell transfer with factor eight gives compact convergence throughout the disk. -/
theorem julia_limit_of_shell_transfer (U : ℕ → Set ℂ)
    (hbase : U 0 ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) 1)
    (hcover : ∀ z ∈ ball (0 : ℂ) R, ∃ k : ℕ, z ∈ U k ∧
      (R - ‖z‖) * (2 : ℝ) ^ k ≤ 2 * R)
    {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ (k n : ℕ) (B : ℝ), 0 ≤ B →
      (∀ w ∈ U k, ‖juliaEval n w‖ ≤ B) →
      ∀ z ∈ U (k + 1), ‖juliaEval n z‖ ≤ A + 8 * B) :
    JuliaLimit upperFixedPoint kneser := by
  obtain ⟨D, hD⟩ := julia_radial_bound_of_shell_transfer U hbase hcover hA hstep
  exact (kneser_chart.constant_radial hD (by linarith [upperFixedPoint_spec.beta_gt_four])).1

/-- The initial level is the real unit interval. Positive levels require a dyadic
lower bound on the distance to the fixed-point circle. -/
def dyadicDiskCover : ℕ → Set ℂ
  | 0 => Complex.ofReal '' Set.Icc (0 : ℝ) 1
  | k + 1 => {z | R / (2 : ℝ) ^ (k + 1) ≤ R - ‖z‖}

/-- Each point of the disk admits a positive dyadic level with a matching
upper bound on the radial gap. -/
theorem dyadicDiskCover_covers (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
    ∃ k : ℕ, 0 < k ∧ z ∈ dyadicDiskCover k ∧ (R - ‖z‖) * (2 : ℝ) ^ k ≤ 2 * R := by
  have hgap := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hratio : 1 ≤ R / (R - ‖z‖) :=
    (one_le_div hgap).mpr (by linarith [norm_nonneg z])
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
  refine ⟨k + 1, Nat.succ_pos _, ?_, ?_⟩
  · change R / (2 : ℝ) ^ (k + 1) ≤ R - ‖z‖
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using ((div_lt_iff₀ hgap).mp hhi).le
  · have hlow := (le_div_iff₀ hgap).mp hlo
    rw [pow_succ]
    linarith

/-- For the explicit dyadic cover, the one-step estimate alone suffices. -/
theorem julia_limit_of_dyadic_shell_transfer {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ (k n : ℕ) (B : ℝ), 0 ≤ B →
      (∀ w ∈ dyadicDiskCover k, ‖juliaEval n w‖ ≤ B) →
      ∀ z ∈ dyadicDiskCover (k + 1), ‖juliaEval n z‖ ≤ A + 8 * B) :
    JuliaLimit upperFixedPoint kneser :=
  julia_limit_of_shell_transfer dyadicDiskCover (Set.Subset.rfl) (fun z hz => by
    obtain ⟨k, _, hk, hgap⟩ := dyadicDiskCover_covers z hz
    exact ⟨k, hk, hgap⟩) hA hstep

end FiniteJulia
