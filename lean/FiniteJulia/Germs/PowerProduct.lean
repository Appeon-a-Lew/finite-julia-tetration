import FiniteJulia.Coefficients.CardinalProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp

open Finset Set
open scoped BigOperators Real

namespace FiniteJulia

private noncomputable abbrev powerExponent : ℝ := 33 / 32

private noncomputable def powerFactor (j k : ℕ) : ℝ :=
  (k : ℝ) ^ powerExponent / |(k : ℝ) ^ powerExponent - (j : ℝ) ^ powerExponent|

private theorem powerFactor_nonneg (j k : ℕ) : 0 ≤ powerFactor j k := by
  unfold powerFactor
  positivity

private theorem ratio_eq_inv_abs {a b : ℝ} (ha : 0 < a) :
    a / |a - b| = |1 - b / a|⁻¹ := by
  rw [show 1 - b / a = (a - b) / a by field_simp, abs_div, abs_of_pos ha, inv_div]

private theorem powerFactor_eq_inv_abs {j k : ℕ} (hk : 0 < k) :
    powerFactor j k = |1 - ((j : ℝ) / (k : ℝ)) ^ powerExponent|⁻¹ := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  unfold powerFactor
  rw [ratio_eq_inv_abs (Real.rpow_pos_of_pos hkR _),
    Real.div_rpow (Nat.cast_nonneg _) hkR.le]

private theorem powerFactor_le_ordinary {j k : ℕ} (hk : 0 < k) (hkj : k ≠ j) :
    powerFactor j k ≤ (k : ℝ) / |(k : ℝ) - (j : ℝ)| := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [powerFactor_eq_inv_abs hk, ratio_eq_inv_abs hkR]
  let x := (j : ℝ) / (k : ℝ)
  have hx₀ : 0 ≤ x := by dsimp [x]; positivity
  have hxne : 1 ≠ x := by
    intro h
    have h' : (1 : ℝ) * (k : ℝ) = j := (eq_div_iff hkR.ne').mp h
    rw [one_mul] at h'
    exact hkj (by exact_mod_cast h')
  change |1 - x ^ powerExponent|⁻¹ ≤ |1 - x|⁻¹
  apply inv_anti₀ (abs_pos.mpr (sub_ne_zero.mpr hxne))
  by_cases hx : x ≤ 1
  · have hxpow : x ^ powerExponent ≤ x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' hx₀ hx (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num [powerExponent] : (1 : ℝ) ≤ powerExponent)
    rw [abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr (hxpow.trans hx))]
    linarith
  · have hx' : 1 ≤ x := le_of_lt (lt_of_not_ge hx)
    have hxpow : x ≤ x ^ powerExponent := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx' (by norm_num [powerExponent] : (1 : ℝ) ≤ powerExponent)
    rw [abs_of_nonpos (sub_nonpos.mpr hx'), abs_of_nonpos (sub_nonpos.mpr (hx'.trans hxpow))]
    linarith

private theorem powerProduct_near_bound {j : ℕ} {Y : Finset ℕ} (hj : 0 < j) (hnot : j ∉ Y)
    (hpos : ∀ k ∈ Y, 0 < k) (hnear : ∀ k ∈ Y, k ≤ 2 * j) :
    (∏ k ∈ Y, powerFactor j k) ≤ (16 : ℝ) ^ j := by
  have hp := cardinal_product_bound (n := 2 * j + 1) (by omega) hnot
    (fun k hk => Nat.lt_succ_of_le (hnear k hk))
  have hchoose : ((2 * j + 1).choose (j + 1) : ℝ) ≤ (2 : ℝ) ^ (2 * j + 1) := by
    exact_mod_cast Nat.choose_le_two_pow (2 * j + 1) (j + 1)
  calc
    _ ≤ ∏ k ∈ Y, (((k : ℝ) + 1) / |(k : ℝ) - (j : ℝ)|) := by
      apply Finset.prod_le_prod (fun k _ => powerFactor_nonneg j k)
      intro k hk
      have hkj : k ≠ j := fun h => hnot (h ▸ hk)
      exact (powerFactor_le_ordinary (hpos k hk) hkj).trans
        (div_le_div_of_nonneg_right (by linarith) (abs_nonneg _))
    _ ≤ (2 : ℝ) ^ j * ((2 * j + 1).choose (j + 1) : ℝ) := hp
    _ ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ (2 * j + 1) :=
      mul_le_mul_of_nonneg_left hchoose (by positivity)
    _ ≤ (16 : ℝ) ^ j := by
      rw [← pow_add, show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem power_tail_step {x : ℝ} (hx : 0 < x) :
    (x + 1) ^ (-powerExponent) ≤
      32 * (x ^ (-(1 / 32 : ℝ)) - (x + 1) ^ (-(1 / 32 : ℝ))) := by
  let f (y : ℝ) := y ^ (-(1 / 32 : ℝ))
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt f (-(1 / 32 : ℝ) * y ^ (-powerExponent)) y := by
    rw [show -powerExponent = -(1 / 32 : ℝ) - 1 by norm_num [powerExponent]]
    exact Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f
    (fun y => -(1 / 32 : ℝ) * y ^ (-powerExponent)) (lt_add_one x)
    (fun y hy => (hd y (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hd y (hx.trans hy.1))
  rw [show x + 1 - x = 1 by ring, div_one] at he
  dsimp [f] at he
  have hc' := Real.rpow_le_rpow_of_exponent_nonpos (hx.trans hc.1) hc.2.le
    (by norm_num [powerExponent] : -powerExponent ≤ 0)
  linarith

private theorem power_tail_range {j : ℕ} (hj : 0 < j) (n : ℕ) :
    (∑ k ∈ range n, ((j + k + 1 : ℕ) : ℝ) ^ (-powerExponent)) ≤
      32 * ((j : ℝ) ^ (-(1 / 32 : ℝ)) - ((j + n : ℕ) : ℝ) ^ (-(1 / 32 : ℝ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    have hstep := power_tail_step (show 0 < (j : ℝ) + (n : ℝ) by positivity)
    push_cast at ih ⊢
    rw [← add_assoc]
    linarith

private theorem power_tail_sum {j : ℕ} {Y : Finset ℕ} (hj : 0 < j)
    (hfar : ∀ k ∈ Y, j < k) :
    (∑ k ∈ Y, ((j : ℝ) / (k : ℝ)) ^ powerExponent) ≤ 32 * (j : ℝ) := by
  let n := Y.sup id
  have hs : Y ⊆ Ico (j + 1) (j + 1 + n) := by
    intro k hk
    have hkn : k ≤ n := Finset.le_sup (f := id) hk
    exact Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt (hfar k hk), by omega⟩
  have hsum : (∑ k ∈ Y, (k : ℝ) ^ (-powerExponent)) ≤ 32 * (j : ℝ) ^ (-(1 / 32 : ℝ)) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => by positivity)).trans
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    calc
      _ = ∑ k ∈ range n, ((j + k + 1 : ℕ) : ℝ) ^ (-powerExponent) := by
        exact Finset.sum_congr rfl (fun k _ => by rw [Nat.add_right_comm j 1 k])
      _ ≤ 32 * ((j : ℝ) ^ (-(1 / 32 : ℝ)) - ((j + n : ℕ) : ℝ) ^ (-(1 / 32 : ℝ))) :=
        power_tail_range hj n
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  calc
    _ = (j : ℝ) ^ powerExponent * ∑ k ∈ Y, (k : ℝ) ^ (-powerExponent) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.div_rpow hjR.le (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    _ ≤ (j : ℝ) ^ powerExponent * (32 * (j : ℝ) ^ (-(1 / 32 : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hjR, show powerExponent + -(1 / 32 : ℝ) = 1 by
        norm_num [powerExponent], Real.rpow_one]

private theorem powerFactor_le_exp {j k : ℕ} (hk : 2 * j < k) :
    powerFactor j k ≤ Real.exp (2 * ((j : ℝ) / (k : ℝ)) ^ powerExponent) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let x := (j : ℝ) / (k : ℝ)
  have hx₀ : 0 ≤ x := by dsimp [x]; positivity
  have hx : x ≤ 1 / 2 := by
    apply (div_le_iff₀ hkR).mpr
    have h : (2 : ℝ) * j < k := by exact_mod_cast hk
    linarith
  let u := x ^ powerExponent
  have hu₀ : 0 ≤ u := Real.rpow_nonneg hx₀ _
  have hu : u ≤ 1 / 2 := by
    apply le_trans _ hx
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hx₀ (by linarith) (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num [powerExponent] : (1 : ℝ) ≤ powerExponent)
  rw [powerFactor_eq_inv_abs (by omega)]
  change |1 - u|⁻¹ ≤ Real.exp (2 * u)
  have hu' : 0 < 1 - u := by linarith
  rw [abs_of_pos hu', ← one_div]
  apply le_trans _ (Real.add_one_le_exp (2 * u))
  apply (div_le_iff₀ hu').mpr
  nlinarith [mul_nonneg hu₀ (show 0 ≤ 1 - 2 * u by linarith)]

private theorem powerProduct_far_bound {j : ℕ} {Y : Finset ℕ} (hj : 0 < j)
    (hfar : ∀ k ∈ Y, 2 * j < k) :
    (∏ k ∈ Y, powerFactor j k) ≤ Real.exp 64 ^ j := by
  calc
    _ ≤ ∏ k ∈ Y, Real.exp (2 * ((j : ℝ) / (k : ℝ)) ^ powerExponent) :=
      Finset.prod_le_prod (fun k _ => powerFactor_nonneg j k)
        (fun k hk => powerFactor_le_exp (hfar k hk))
    _ = Real.exp (2 * ∑ k ∈ Y, ((j : ℝ) / (k : ℝ)) ^ powerExponent) := by
      rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp (64 * (j : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h := power_tail_sum hj (fun k hk => show j < k by have := hfar k hk; omega)
      linarith
    _ = _ := by rw [mul_comm, Real.exp_nat_mul]

/-- Products of the cardinal factors of the power-spaced nodes admit a uniform exponential bound. -/
theorem power_product_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (j : ℕ) (Y : Finset ℕ),
      0 < j → j ∉ Y → (∀ k ∈ Y, 0 < k) →
        (∏ k ∈ Y, ((k : ℝ) ^ (33 / 32 : ℝ) /
          |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|)) ≤ C ^ j := by
  refine ⟨16 * Real.exp 64, ?_, ?_⟩
  · have he : 1 ≤ Real.exp 64 := Real.one_le_exp (by norm_num)
    linarith
  intro j Y hj hnot hpos
  change (∏ k ∈ Y, powerFactor j k) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not Y (fun k => k ≤ 2 * j) (powerFactor j), mul_pow]
  refine mul_le_mul (powerProduct_near_bound hj ?_ ?_ ?_) (powerProduct_far_bound hj ?_)
    (Finset.prod_nonneg fun k _ => powerFactor_nonneg j k) (by positivity)
  · exact fun h => hnot (Finset.mem_filter.mp h).1
  · exact fun k hk => hpos k (Finset.mem_filter.mp hk).1
  · exact fun k hk => (Finset.mem_filter.mp hk).2
  · exact fun k hk => Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2

end FiniteJulia
