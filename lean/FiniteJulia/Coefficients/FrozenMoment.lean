import FiniteJulia.Coefficients.FrozenAverage
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Power bounds for frozen determinant averages and their asymptotic consequence. -/

open Filter Topology
open scoped BigOperators

namespace FiniteJulia

/-- Jensen's inequality for the normalized frozen determinant weights. -/
theorem frozenAverage_pow_le (n : ℕ) (f : Finset (Fin n) → ℝ)
    (hf : ∀ s, 0 ≤ f s) (k : ℕ) :
    (frozenAverage n f) ^ k ≤ frozenAverage n (fun s => f s ^ k) := by
  let U := (Finset.univ : Finset (Fin n)).powerset
  let w (s : Finset (Fin n)) := (frozen s).det / (realMatrix n).det
  have hnonneg (s : Finset (Fin n)) (_ : s ∈ U) : 0 ≤ w s :=
    div_nonneg (frozen_det_nonneg s) (realMatrix_det_pos n).le
  have hsum : ∑ s ∈ U, w s = 1 := by
    simp only [w, ← Finset.sum_div, U, ← realMatrix_det_sum,
      div_self (realMatrix_det_pos n).ne']
  have heval (g : Finset (Fin n) → ℝ) :
      (∑ s ∈ U, w s * g s) = frozenAverage n g := by
    unfold frozenAverage
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by dsimp [w]; ring
  have h := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (p := f) hnonneg hsum (fun s _ => hf s)
  simpa only [smul_eq_mul, heval] using h

/-- A uniform bound on the rescaled thirty-second moment suffices for decay at
any exponent greater than 1.97. -/
theorem tendsto_of_moment {a x : ℕ → ℝ} {C r : ℝ} (hr : 1.97 < r)
    (ha : ∀ n, 0 ≤ a n) (hm : ∀ n : ℕ, ((n : ℝ) + 1) * (a n) ^ 32 ≤ C)
    (hx0 : ∀ n, 0 ≤ x n)
    (hx : ∀ᶠ n : ℕ in atTop, x n ≤ 1 + (n : ℝ) ^ 2 * a n) :
    Tendsto (fun n : ℕ => x n / (n : ℝ) ^ r) atTop (𝓝 0) := by
  let D := C ^ (1 / 32 : ℝ)
  let e := r - (2 - 1 / 32)
  have hC : 0 ≤ C := (mul_nonneg (by positivity) (pow_nonneg (ha 0) _)).trans (hm 0)
  have hD : 0 ≤ D := Real.rpow_nonneg hC _
  have h32 (t : ℝ) (ht : 0 ≤ t) : (t ^ (1 / 32 : ℝ)) ^ (32 : ℕ) = t := by
    rw [← Real.rpow_mul_natCast ht]
    norm_num
  have hab (n : ℕ) : (n : ℝ) ^ (1 / 32 : ℝ) * a n ≤ D := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) (ha n)) hD
      (by decide : (32 : ℕ) ≠ 0)).mp
    rw [mul_pow, h32 _ (Nat.cast_nonneg _), show D ^ (32 : ℕ) = C from h32 C hC]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg (ha n) _)).trans (hm n)
  have hr0 : 0 < r := by linarith
  have he : 0 < e := by dsimp [e]; linarith
  have htop : Tendsto (fun n : ℕ => (n : ℝ) ^ (-r) + D * (n : ℝ) ^ (-e)) atTop (𝓝 0) := by
    have hr' := (tendsto_rpow_neg_atTop hr0).comp tendsto_natCast_atTop_atTop
    have he' := ((tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop).const_mul D
    simpa only [Function.comp_apply, mul_zero, zero_add] using hr'.add he'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (hx0 n) (by positivity)
  · filter_upwards [hx, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpow : (n : ℝ) ^ (-e) * (n : ℝ) ^ (1 / 32 : ℝ) =
        (n : ℝ) ^ (2 : ℕ) / (n : ℝ) ^ r := by
      rw [← Real.rpow_add hnpos, ← Real.rpow_natCast, ← Real.rpow_sub hnpos]
      congr 1
      dsimp [e]
      norm_num
      ring
    calc
      _ ≤ (1 + (n : ℝ) ^ 2 * a n) / (n : ℝ) ^ r :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ = (n : ℝ) ^ (-r) + ((n : ℝ) ^ (1 / 32 : ℝ) * a n) * (n : ℝ) ^ (-e) := by
        rw [add_div, Real.rpow_neg hnpos.le, mul_div_right_comm, ← hpow]
        ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right (hab n) (by positivity)) _

end FiniteJulia
