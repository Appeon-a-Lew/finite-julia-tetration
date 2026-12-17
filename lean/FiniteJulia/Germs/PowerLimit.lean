import FiniteJulia.Coefficients.ShiftFactor
import FiniteJulia.Sparse.SparseCardinal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter Finset Polynomial Set Topology
open scoped BigOperators Real

namespace FiniteJulia

private theorem power_limit_factor {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ((k : ℝ) + 1) * |(k : ℝ) ^ (33 / 32 : ℝ) - t ^ 33| ≤
      (if k = 1 then 4 else 1) * (k : ℝ) ^ (33 / 32 : ℝ) * (shiftFactor k)⁻¹ *
        |t ^ 32 - (k : ℝ)| := by
  have hk₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht₃₂ : t ^ 32 < 1 := pow_lt_one₀ ht.le ht' (by decide)
  have ht₃₃ : t ^ 33 < 1 := pow_lt_one₀ ht.le ht' (by decide)
  have hkpow : (1 : ℝ) ≤ (k : ℝ) ^ (33 / 32 : ℝ) :=
    Real.one_le_rpow hk₁ (by norm_num)
  rw [abs_of_nonneg (sub_nonneg.mpr (ht₃₃.le.trans hkpow)),
    abs_of_nonpos (sub_nonpos.mpr (ht₃₂.le.trans hk₁)), neg_sub]
  by_cases h : k = 1
  · subst k
    norm_num [shiftFactor]
    have ht₃₂' : t ^ 32 ≤ t := pow_le_of_le_one ht.le ht'.le (by decide)
    rw [show (33 : ℕ) = 32 + 1 by decide, pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht₃₂.le) (sub_nonneg.mpr ht'.le)]
  · have hk₂ : 2 ≤ k := by omega
    have hk₂R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₂
    have hd : 0 < (k : ℝ) - 1 := by linarith
    rw [if_neg h, one_mul, shiftFactor, if_neg (Nat.not_lt.mpr hk₂), inv_div]
    have ha : ((k : ℝ) + 1) ≤ (((k : ℝ) + 1) / ((k : ℝ) - 1)) * ((k : ℝ) - t ^ 32) := by
      calc
        _ = (((k : ℝ) + 1) / ((k : ℝ) - 1)) * ((k : ℝ) - 1) := by
          rw [div_mul_cancel₀ _ hd.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc
      _ ≤ ((k : ℝ) + 1) * (k : ℝ) ^ (33 / 32 : ℝ) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ ((((k : ℝ) + 1) / ((k : ℝ) - 1)) * ((k : ℝ) - t ^ 32)) *
          (k : ℝ) ^ (33 / 32 : ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _ := by ring

private theorem power_limit_product {Y : Finset ℕ} {j : ℕ} (hj : 0 < j) (hjY : j ∉ Y)
    (hY : ∀ k ∈ Y, 0 < k) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (∏ k ∈ Y, ((k : ℝ) + 1)) *
      (∏ k ∈ Y, |(k : ℝ) ^ (33 / 32 : ℝ) - t ^ 33| /
        |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|) ≤
      4 * (∏ k ∈ Y, (k : ℝ) ^ (33 / 32 : ℝ) /
        |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|) *
      (∏ k ∈ Y, (shiftFactor k)⁻¹) * (∏ k ∈ Y, |t ^ 32 - (k : ℝ)|) := by
  let c (k : ℕ) : ℝ := if k = 1 then 4 else 1
  let d (k : ℕ) : ℝ := |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|
  let p (k : ℕ) := (k : ℝ) ^ (33 / 32 : ℝ) / d k
  let a (k : ℕ) := |(k : ℝ) ^ (33 / 32 : ℝ) - t ^ 33| / d k
  have hc : (∏ k ∈ Y, c k) ≤ 4 := by
    rw [show (∏ k ∈ Y, c k) = ∏ k ∈ Y, (if k = 1 then (4 : ℝ) else 1) from rfl,
      Finset.prod_ite_eq']
    split <;> norm_num
  have hd (k : ℕ) (hk : k ∈ Y) : 0 < d k := by
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    apply abs_pos.mpr
    rw [sub_ne_zero]
    intro he
    have hkj := (Real.rpow_left_inj (Nat.cast_nonneg _) hjR.le
      (by norm_num : (33 / 32 : ℝ) ≠ 0)).mp he
    exact hjY ((show k = j by exact_mod_cast hkj) ▸ hk)
  change (∏ k ∈ Y, ((k : ℝ) + 1)) * (∏ k ∈ Y, a k) ≤
    4 * (∏ k ∈ Y, p k) * (∏ k ∈ Y, (shiftFactor k)⁻¹) * (∏ k ∈ Y, |t ^ 32 - (k : ℝ)|)
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ k ∈ Y, c k * p k * (shiftFactor k)⁻¹ * |t ^ 32 - (k : ℝ)| := by
      apply Finset.prod_le_prod (fun k _ => by dsimp [a, d]; positivity)
      intro k hk
      have hh := div_le_div_of_nonneg_right (power_limit_factor (hY k hk) ht ht') (hd k hk).le
      dsimp [a, c, p, d] at *
      convert hh using 1 <;> ring
    _ = (∏ k ∈ Y, c k) * (∏ k ∈ Y, p k) * (∏ k ∈ Y, (shiftFactor k)⁻¹) *
        (∏ k ∈ Y, |t ^ 32 - (k : ℝ)|) := by simp only [Finset.prod_mul_distrib]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (Finset.prod_nonneg (fun k _ => by dsimp [p, d]; positivity)))
          (Finset.prod_nonneg (fun k _ => inv_nonneg.mpr (shiftFactor_nonneg k))))
        (Finset.prod_nonneg (fun k _ => abs_nonneg _))

/-- A bound on the power-deformed evaluations controls the difference at zero and minus one. -/
theorem power_limit_bound {q : ℝ[X]} {j : ℕ} {Y : Finset ℕ} {B : ℕ} {D : ℝ}
    (hj : 2 ≤ j) (hnot : j ∉ Y) (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : q.support.card + (if 0 ∈ Y then 1 else 0) ≤ Y.card + 1) (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 < t → t < 1 → t ^ B * |q.eval (t ^ 32)| ≤
      D * ∏ k ∈ Y.erase 0, |(k : ℝ) ^ (33 / 32 : ℝ) - t ^ 33| /
        |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|) :
    |q.eval 0 - q.eval (-1)| ≤
      8 * D * (∏ k ∈ Y.erase 0, (k : ℝ) ^ (33 / 32 : ℝ) /
        |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|) *
      ∏ k ∈ Y, (shiftFactor k)⁻¹ := by
  obtain ⟨s, hfactor, hmono⟩ := sparse_factor_at_nodes hr hs
  let A := ∏ k ∈ Y, ((k : ℝ) + 1)
  let P := ∏ k ∈ Y.erase 0, (k : ℝ) ^ (33 / 32 : ℝ) /
    |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|
  let S := ∏ k ∈ Y, (shiftFactor k)⁻¹
  let F (t : ℝ) := ∏ k ∈ Y.erase 0, |t ^ 32 - (k : ℝ)|
  have hA₀ : 0 ≤ A := Finset.prod_nonneg (fun k _ => by positivity)
  have hA : (∏ k ∈ Y.erase 0, ((k : ℝ) + 1)) = A :=
    Finset.prod_erase Y (a := 0) (by norm_num)
  have hS : (∏ k ∈ Y.erase 0, (shiftFactor k)⁻¹) = S :=
    Finset.prod_erase Y (a := 0) (by simp [shiftFactor])
  have heval (x : ℝ) : |q.eval x| = |s.eval x| * ∏ k ∈ Y, |x - (k : ℝ)| := by
    rw [hfactor, Polynomial.eval_mul, abs_mul, Polynomial.eval_prod, Finset.abs_prod]
    simp
  have hpoint {x : ℝ} (hx : |x| ≤ 1) : |q.eval x| ≤ |s.eval 1| * A := by
    rw [heval]
    refine mul_le_mul (hmono hx) (Finset.prod_le_prod (fun k _ => abs_nonneg _) ?_)
      (Finset.prod_nonneg (fun k _ => abs_nonneg _)) (abs_nonneg _)
    intro k _
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
      linarith)
  have hscaled {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
      t ^ (B + 32) * |s.eval (t ^ 32)| * A ≤ 4 * D * P * S := by
    have ht₃₂ : t ^ 32 < 1 := pow_lt_one₀ ht.le ht' (by decide)
    have hF : 0 < F t := by
      refine Finset.prod_pos (fun k hk => abs_pos.mpr (sub_ne_zero.mpr ?_))
      have hk₁ : (1 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
      exact (ht₃₂.trans_le hk₁).ne
    have hzero : t ^ 32 * F t ≤ ∏ k ∈ Y, |t ^ 32 - (k : ℝ)| := by
      by_cases h0 : 0 ∈ Y
      · rw [← Finset.prod_erase_mul _ _ h0, Nat.cast_zero, sub_zero,
          abs_of_nonneg (pow_nonneg ht.le _)]
        exact (mul_comm _ _).le
      · rw [← Finset.erase_eq_of_notMem h0]
        exact mul_le_of_le_one_left hF.le ht₃₂.le
    have hprod := power_limit_product (Y := Y.erase 0) (by omega : 0 < j)
      (fun hjY => hnot (Finset.mem_erase.mp hjY).2)
      (fun k hk => Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1) ht ht'
    rw [hA, hS] at hprod
    apply (mul_le_mul_iff_of_pos_right hF).mp
    calc
      _ = (t ^ B * |s.eval (t ^ 32)|) * (t ^ 32 * F t) * A := by rw [pow_add]; ring
      _ ≤ t ^ B * |q.eval (t ^ 32)| * A := by
        rw [heval]
        calc
          _ ≤ (t ^ B * |s.eval (t ^ 32)|) * (∏ k ∈ Y, |t ^ 32 - (k : ℝ)|) * A :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hzero (by positivity)) hA₀
          _ = _ := by ring
      _ ≤ (D * ∏ k ∈ Y.erase 0, |(k : ℝ) ^ (33 / 32 : ℝ) - t ^ 33| /
          |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|) * A :=
        mul_le_mul_of_nonneg_right (h t ht ht') hA₀
      _ = D * (A * ∏ k ∈ Y.erase 0, |(k : ℝ) ^ (33 / 32 : ℝ) - t ^ 33| /
          |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|) := by ring
      _ ≤ D * (4 * P * S * F t) := mul_le_mul_of_nonneg_left hprod hD
      _ = _ := by ring
  have hlim : |s.eval 1| * A ≤ 4 * D * P * S := by
    have hc : Continuous (fun t : ℝ => t ^ (B + 32) * |s.eval (t ^ 32)| * A) :=
      ((continuous_id.pow _).mul ((s.continuous.comp (continuous_id.pow 32)).abs)).mul
        continuous_const
    have hcont : Tendsto (fun t : ℝ => t ^ (B + 32) * |s.eval (t ^ 32)| * A)
        (𝓝[<] (1 : ℝ)) (𝓝 (|s.eval 1| * A)) := by
      simpa only [ContinuousWithinAt, one_pow, one_mul] using (hc.continuousWithinAt
        (s := Set.Iio (1 : ℝ)) (x := (1 : ℝ)))
    apply le_of_tendsto hcont
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hscaled ht.1 ht.2
  change _ ≤ 8 * D * P * S
  calc
    _ ≤ |q.eval 0| + |q.eval (-1)| := abs_sub _ _
    _ ≤ 2 * (|s.eval 1| * A) := by
      linarith [hpoint (x := 0) (by norm_num), hpoint (x := -1) (by norm_num)]
    _ ≤ 2 * (4 * D * P * S) := mul_le_mul_of_nonneg_left hlim (by norm_num)
    _ = _ := by ring

end FiniteJulia
