import FiniteJulia.Growth.CriticalGrowth
import FiniteJulia.Germs.UniformEnvelope
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exponential growth on the critical disk requires large coefficients at
indices proportional to the degree. -/

open Filter Finset Topology
open scoped BigOperators Real

namespace FiniteJulia

private theorem eventually_nat_pow_lt_geometric {a : ℝ} (ha : 1 < a) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k < a ^ n := by
  have ha₀ := zero_lt_one.trans ha
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one k (inv_nonneg.mpr ha₀.le)
    ((inv_lt_one₀ ha₀).mpr ha)
  filter_upwards [ht.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with n hn
  change (n : ℝ) ^ k * a⁻¹ ^ n < 1 at hn
  rw [inv_pow, ← div_eq_mul_inv] at hn
  exact (div_lt_one (pow_pos ha₀ _)).mp hn

private theorem eventually_degree_times_geometric_lt {s S : ℝ} (hs : 0 < s) (hS : s < S) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * s ^ n < S ^ n := by
  have hratio : 1 < S / s := (lt_div_iff₀ hs).mpr (by simpa using hS)
  filter_upwards [eventually_nat_pow_lt_geometric hratio 2,
    eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  have hn₂' : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hnn : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hpow := mul_lt_mul_of_pos_right (hnn.trans_lt hn) (pow_pos hs n)
  rwa [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')] at hpow

/-- Eventually some coefficient of index at least a fixed positive fraction
of the degree is exponentially large after weighting at the critical radius. -/
theorem julia_high_coeff_exponential :
    ∃ c s : ℝ, 0 < c ∧ 1 < s ∧ ∀ᶠ n : ℕ in atTop,
      ∃ j ≤ n, c * (n : ℝ) ≤ (j : ℝ) ∧
        s ^ n < ‖(juliaPoly n).coeff j‖ * R ^ j := by
  obtain ⟨S, hS, hsum⟩ := julia_weighted_critical_exponential
  obtain ⟨C, hC, hcoeff⟩ := julia_coeff_uniform
  let s := (1 + S) / 2
  have hs : 1 < s := by dsimp [s]; linarith
  have hsS : s < S := by dsimp [s]; linarith
  have hR₀ : 0 ≤ R := norm_nonneg _
  obtain ⟨k, hk, hCk⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt hs).eventually_ge_atTop (C * R))).exists
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  refine ⟨(k : ℝ)⁻¹, s, inv_pos.mpr hk₀, hs, ?_⟩
  filter_upwards [hsum, eventually_degree_times_geometric_lt (zero_lt_one.trans hs) hsS]
    with n hn hgeom
  have hex : ∃ j ≤ n, s ^ n < ‖(juliaPoly n).coeff j‖ * R ^ j := by
    by_contra! hall
    have hh : (∑ j ∈ range (n + 1), ‖(juliaPoly n).coeff j‖ * R ^ j) ≤
        ((n : ℝ) + 1) * s ^ n := by
      calc
        _ ≤ ∑ _j ∈ range (n + 1), s ^ n := sum_le_sum fun j hj =>
          hall j (Nat.lt_succ_iff.mp (mem_range.mp hj))
        _ = _ := by simp [nsmul_eq_mul]
    exact (hn.trans_le (hh.trans hgeom.le)).false
  obtain ⟨j, hj, hjlarge⟩ := hex
  refine ⟨j, hj, le_of_not_gt ?_, hjlarge⟩
  intro hjlow
  have hjk : k * j ≤ n := by
    have hreal : (k : ℝ) * (j : ℝ) < (n : ℝ) := by
      rw [← div_eq_inv_mul] at hjlow
      simpa only [mul_comm] using (lt_div_iff₀ hk₀).mp hjlow
    exact_mod_cast hreal.le
  have hjpow : (C * R) ^ j ≤ s ^ n := calc
    _ ≤ (s ^ k) ^ j :=
      pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hC) hR₀) hCk j
    _ = s ^ (k * j) := (pow_mul s k j).symm
    _ ≤ s ^ n := pow_le_pow_right₀ hs.le hjk
  have hle : ‖(juliaPoly n).coeff j‖ * R ^ j ≤ (C * R) ^ j := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hcoeff n j) (pow_nonneg hR₀ j)
  exact (hjlarge.trans_le (hle.trans hjpow)).false

end FiniteJulia
