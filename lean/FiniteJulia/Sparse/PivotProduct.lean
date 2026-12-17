import FiniteJulia.Sparse.BelowProduct

open Finset Set
open scoped BigOperators Real

namespace FiniteJulia

noncomputable section

/-- The cutoff separating the sparse prefix from the power-decaying tail. -/
def pivotWindow : ℕ := 2 ^ 1025

private abbrev pivotExponent : ℝ := 33 / 32

private def pivotFactor (j k : ℕ) : ℝ :=
  ((k : ℝ) ^ pivotExponent + (j : ℝ) ^ pivotExponent) /
    |(k : ℝ) ^ pivotExponent - (j : ℝ) ^ pivotExponent|

private theorem pivotFactor_nonneg (j k : ℕ) : 0 ≤ pivotFactor j k := by
  unfold pivotFactor
  positivity

private theorem pivotFactor_eq_ratio {j k : ℕ} (hjk : j < k) :
    pivotFactor j k =
      (1 + ((j : ℝ) / (k : ℝ)) ^ pivotExponent) /
        (1 - ((j : ℝ) / (k : ℝ)) ^ pivotExponent) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
  have hp := Real.rpow_pos_of_pos hk pivotExponent
  have hgap := Real.rpow_lt_rpow (Nat.cast_nonneg (α := ℝ) j) hjk'
    (by norm_num [pivotExponent] : 0 < pivotExponent)
  unfold pivotFactor
  rw [abs_of_pos (sub_pos.mpr hgap), Real.div_rpow (Nat.cast_nonneg _) hk.le,
    ← div_self hp.ne', ← add_div, ← sub_div, div_div_div_cancel_right₀ hp.ne']

private theorem pivotFactor_le_ordered {j k : ℕ} (hjk : j < k) :
    pivotFactor j k ≤ 1 + 2 * (j : ℝ) / ((k : ℝ) - j) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
  let a := (j : ℝ) / (k : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a < 1 := (div_lt_one₀ hk).mpr hjk'
  have hpow : a ^ pivotExponent ≤ a := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' ha ha'.le (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num [pivotExponent] : (1 : ℝ) ≤ pivotExponent)
  rw [pivotFactor_eq_ratio hjk]
  change (1 + a ^ pivotExponent) / (1 - a ^ pivotExponent) ≤ _
  calc
    _ ≤ (1 + a) / (1 - a) := by
      apply (div_le_div_iff₀ (sub_pos.mpr (hpow.trans_lt ha')) (sub_pos.mpr ha')).mpr
      nlinarith
    _ = _ := by
      dsimp [a]
      have hd : (k : ℝ) - j ≠ 0 := (sub_pos.mpr hjk').ne'
      have ha₀ : 1 - (j : ℝ) / (k : ℝ) ≠ 0 := (sub_pos.mpr ha').ne'
      field_simp
      ring

private theorem pivotFactor_le_distance {j k : ℕ} (hne : k ≠ j) :
    pivotFactor j k ≤ 1 + 2 * (j : ℝ) / |(j : ℝ) - (k : ℝ)| := by
  rcases lt_or_gt_of_ne hne with hkj | hjk
  · have hkjR : (k : ℝ) < j := by exact_mod_cast hkj
    have he : pivotFactor j k = pivotFactor k j := by simp [pivotFactor, add_comm, abs_sub_comm]
    rw [he, abs_of_pos (sub_pos.mpr hkjR)]
    apply (pivotFactor_le_ordered hkj).trans
    exact add_le_add_left
      (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hkjR.le)) _
  · have hjkR : (j : ℝ) < k := by exact_mod_cast hjk
    rw [abs_of_neg (sub_neg.mpr hjkR), neg_sub]
    exact pivotFactor_le_ordered hjk

private theorem pivot_near_bound {j : ℕ} {Y : Finset ℕ}
    (hj : 0 < j) (hnot : j ∉ Y) (hcard : 4096 * Y.card ≤ j) :
    (∏ k ∈ Y, pivotFactor j k) ≤ Real.exp ((j : ℝ) / 8) := by
  let d (k : ℕ) := |(j : ℝ) - (k : ℝ)|
  let A := Y.filter fun k => d k ≤ (j : ℝ)
  let B := Y.filter fun k => ¬ d k ≤ (j : ℝ)
  have hd (k : ℕ) (hk : k ∈ Y) : 0 < d k := by
    apply abs_pos.mpr
    rw [sub_ne_zero]
    exact_mod_cast (show j ≠ k from fun h => hnot (h ▸ hk))
  have hA : (∏ k ∈ A, pivotFactor j k) ≤ (256 : ℝ) ^ A.card * Real.exp (6 * (j : ℝ) / 256) := by
    calc
      _ ≤ ∏ k ∈ A, ((3 * j : ℕ) : ℝ) / d k := by
        apply Finset.prod_le_prod (fun k _ => pivotFactor_nonneg j k)
        intro k hk
        obtain ⟨hkY, hkj⟩ := Finset.mem_filter.mp hk
        have hne : k ≠ j := fun h => hnot (h ▸ hkY)
        apply (pivotFactor_le_distance hne).trans
        change 1 + 2 * (j : ℝ) / d k ≤ _
        rw [← div_self (hd k hkY).ne', ← add_div]
        apply div_le_div_of_nonneg_right _ (hd k hkY).le
        push_cast
        linarith
      _ ≤ (2 * ((3 * j : ℕ) : ℝ)) ^ A.card / (A.card.factorial : ℝ) :=
        small_node_product (3 * j) j A hj fun h => hnot (Finset.mem_filter.mp h).1
      _ = (256 : ℝ) ^ A.card * ((6 * (j : ℝ) / 256) ^ A.card / (A.card.factorial : ℝ)) := by
        push_cast
        rw [← mul_div_assoc, ← mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) _)
        (by positivity)
  have hB : (∏ k ∈ B, pivotFactor j k) ≤ (256 : ℝ) ^ B.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun k _ => pivotFactor_nonneg j k)
    intro k hk
    obtain ⟨hkY, hkj⟩ := Finset.mem_filter.mp hk
    have hne : k ≠ j := fun h => hnot (h ▸ hkY)
    have hquot : 2 * (j : ℝ) / d k ≤ 2 := (div_le_iff₀ (hd k hkY)).mpr (by linarith)
    exact (pivotFactor_le_distance hne).trans (by change 1 + 2 * (j : ℝ) / d k ≤ _; linarith)
  have htotal : (∏ k ∈ Y, pivotFactor j k) ≤ (256 : ℝ) ^ Y.card * Real.exp (6 * (j : ℝ) / 256) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Y (fun k => d k ≤ (j : ℝ)) (pivotFactor j)]
    apply (mul_le_mul hA hB (Finset.prod_nonneg (fun k _ => pivotFactor_nonneg j k))
      (by positivity)).trans_eq
    change (256 : ℝ) ^ A.card * Real.exp (6 * (j : ℝ) / 256) * (256 : ℝ) ^ B.card = _
    rw [mul_right_comm, ← pow_add, Finset.filter_card_add_filter_neg_card_eq_card]
  apply htotal.trans
  have hce : (256 : ℝ) ≤ Real.exp 256 := by linarith [Real.add_one_le_exp (256 : ℝ)]
  have hcR : (4096 : ℝ) * Y.card ≤ j := by exact_mod_cast hcard
  calc
    _ ≤ Real.exp 256 ^ Y.card * Real.exp (6 * (j : ℝ) / 256) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hce _) (Real.exp_nonneg _)
    _ = Real.exp ((Y.card : ℝ) * 256 + 6 * (j : ℝ) / 256) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

private abbrev pivotTailExponent : ℝ := 65 / 64

private theorem pivot_tail_step {x : ℝ} (hx : 0 < x) :
    (x + 1) ^ (-pivotTailExponent) ≤
      64 * (x ^ (-(1 / 64 : ℝ)) - (x + 1) ^ (-(1 / 64 : ℝ))) := by
  let f (y : ℝ) := y ^ (-(1 / 64 : ℝ))
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt f (-(1 / 64 : ℝ) * y ^ (-pivotTailExponent)) y := by
    rw [show -pivotTailExponent = -(1 / 64 : ℝ) - 1 by norm_num [pivotTailExponent]]
    exact Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f
    (fun y => -(1 / 64 : ℝ) * y ^ (-pivotTailExponent)) (lt_add_one x)
    (fun y hy => (hd y (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hd y (hx.trans hy.1))
  rw [show x + 1 - x = 1 by ring, div_one] at he
  dsimp [f] at he
  have hc' := Real.rpow_le_rpow_of_exponent_nonpos (hx.trans hc.1) hc.2.le
    (by norm_num [pivotTailExponent] : -pivotTailExponent ≤ 0)
  linarith

private theorem pivot_tail_range {j : ℕ} (hj : 0 < j) (n : ℕ) :
    (∑ k ∈ range n, ((j + k + 1 : ℕ) : ℝ) ^ (-pivotTailExponent)) ≤
      64 * ((j : ℝ) ^ (-(1 / 64 : ℝ)) - ((j + n : ℕ) : ℝ) ^ (-(1 / 64 : ℝ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    have hstep := pivot_tail_step (show 0 < (j : ℝ) + (n : ℝ) by positivity)
    push_cast at ih ⊢
    rw [← add_assoc]
    linarith

private theorem pivot_tail_sum {j : ℕ} {Y : Finset ℕ} (hj : 0 < j)
    (hfar : ∀ k ∈ Y, j < k) :
    (∑ k ∈ Y, ((j : ℝ) / (k : ℝ)) ^ pivotTailExponent) ≤ 64 * (j : ℝ) := by
  let n := Y.sup id
  have hs : Y ⊆ Ico (j + 1) (j + 1 + n) := by
    intro k hk
    have hkn : k ≤ n := Finset.le_sup (f := id) hk
    exact Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt (hfar k hk), by omega⟩
  have hsum : (∑ k ∈ Y, (k : ℝ) ^ (-pivotTailExponent)) ≤ 64 * (j : ℝ) ^ (-(1 / 64 : ℝ)) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => by positivity)).trans
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    calc
      _ = ∑ k ∈ range n, ((j + k + 1 : ℕ) : ℝ) ^ (-pivotTailExponent) := by
        exact Finset.sum_congr rfl (fun k _ => by rw [Nat.add_right_comm j 1 k])
      _ ≤ 64 * ((j : ℝ) ^ (-(1 / 64 : ℝ)) - ((j + n : ℕ) : ℝ) ^ (-(1 / 64 : ℝ))) :=
        pivot_tail_range hj n
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  calc
    _ = (j : ℝ) ^ pivotTailExponent * ∑ k ∈ Y, (k : ℝ) ^ (-pivotTailExponent) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.div_rpow hjR.le (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    _ ≤ (j : ℝ) ^ pivotTailExponent * (64 * (j : ℝ) ^ (-(1 / 64 : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hjR, show pivotTailExponent + -(1 / 64 : ℝ) = 1 by
        norm_num [pivotTailExponent], Real.rpow_one]

private theorem pivotFactor_le_exp {j k : ℕ} (hk : 2 * j < k) :
    pivotFactor j k ≤ Real.exp (4 * ((j : ℝ) / (k : ℝ)) ^ pivotExponent) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let x := (j : ℝ) / (k : ℝ)
  have hx₀ : 0 ≤ x := by dsimp [x]; positivity
  have hx : x ≤ 1 / 2 := by
    apply (div_le_iff₀ hkR).mpr
    have h : (2 : ℝ) * j < k := by exact_mod_cast hk
    linarith
  let u := x ^ pivotExponent
  have hu₀ : 0 ≤ u := Real.rpow_nonneg hx₀ _
  have hu : u ≤ 1 / 2 := by
    apply le_trans _ hx
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hx₀ (by linarith) (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num [pivotExponent] : (1 : ℝ) ≤ pivotExponent)
  rw [pivotFactor_eq_ratio (by omega)]
  change (1 + u) / (1 - u) ≤ Real.exp (4 * u)
  apply le_trans _ (Real.add_one_le_exp (4 * u))
  apply (div_le_iff₀ (show 0 < 1 - u by linarith)).mpr
  nlinarith [mul_nonneg hu₀ (show 0 ≤ 1 - 2 * u by linarith)]

private theorem pivot_far_scale {m j k : ℕ} (hm : 0 < m) (hj' : j ≤ 2 * m)
    (hk : pivotWindow * m ≤ k) :
    ((j : ℝ) / (k : ℝ)) ^ (1 / 64 : ℝ) ≤ 1 / 65536 := by
  have hW : (pivotWindow : ℝ) = (2 : ℝ) ^ (1025 : ℕ) := by
    unfold pivotWindow
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hWpos : 0 < pivotWindow := by unfold pivotWindow; positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos hWpos hm) hk)
  have hkR' : (pivotWindow : ℝ) * (m : ℝ) ≤ k := by exact_mod_cast hk
  have hjR : (j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hj'
  have hmul : (2 : ℝ) ^ (-(1024 : ℝ)) * (pivotWindow : ℝ) = 2 := by
    rw [hW, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hr : (j : ℝ) / (k : ℝ) ≤ (2 : ℝ) ^ (-(1024 : ℝ)) := by
    apply (div_le_iff₀ hkR).mpr
    calc
      _ ≤ 2 * (m : ℝ) := hjR
      _ = (2 : ℝ) ^ (-(1024 : ℝ)) * ((pivotWindow : ℝ) * (m : ℝ)) := by
        rw [← mul_assoc, hmul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hkR' (by positivity)
  calc
    _ ≤ ((2 : ℝ) ^ (-(1024 : ℝ))) ^ (1 / 64 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hr (by norm_num)
    _ = (2 : ℝ) ^ (-(16 : ℝ)) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ = _ := by
      rw [show (-(16 : ℝ)) = -((16 : ℕ) : ℝ) by norm_num, Real.rpow_neg_natCast]
      norm_num

private theorem pivot_far_bound {m j : ℕ} {Y : Finset ℕ} (hm : 0 < m) (hj : m ≤ j)
    (hj' : j ≤ 2 * m) (hpos : ∀ k ∈ Y, 0 < k) (hfar : ∀ k ∈ Y, pivotWindow * m ≤ k) :
    (∏ k ∈ Y, pivotFactor j k) ≤ Real.exp ((j : ℝ) / 8) := by
  have hW : 4 < pivotWindow := by
    unfold pivotWindow
    exact (show (4 : ℕ) < 2 ^ 3 by decide).trans_le (pow_le_pow_right₀ (by decide) (by decide))
  have hlarge (k : ℕ) (hk : k ∈ Y) : 2 * j < k := by
    have hcost := Nat.mul_lt_mul_of_pos_right hW hm
    have hfar' := hfar k hk
    omega
  have hsmall (k : ℕ) (hk : k ∈ Y) :
      ((j : ℝ) / (k : ℝ)) ^ pivotExponent ≤
        (1 / 65536 : ℝ) * ((j : ℝ) / (k : ℝ)) ^ pivotTailExponent := by
    have hratio : 0 < (j : ℝ) / (k : ℝ) :=
      div_pos (by exact_mod_cast hm.trans_le hj) (by exact_mod_cast hpos k hk)
    rw [show pivotExponent = 1 / 64 + pivotTailExponent by norm_num [pivotExponent, pivotTailExponent],
      Real.rpow_add hratio]
    exact mul_le_mul_of_nonneg_right (pivot_far_scale hm hj' (hfar k hk))
      (Real.rpow_nonneg hratio.le _)
  calc
    _ ≤ ∏ k ∈ Y, Real.exp (4 * ((j : ℝ) / (k : ℝ)) ^ pivotExponent) :=
      Finset.prod_le_prod (fun k _ => pivotFactor_nonneg j k)
        (fun k hk => pivotFactor_le_exp (hlarge k hk))
    _ = Real.exp (4 * ∑ k ∈ Y, ((j : ℝ) / (k : ℝ)) ^ pivotExponent) := by
      rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp (4 * ((1 / 65536 : ℝ) * (64 * (j : ℝ)))) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      calc
        _ ≤ ∑ k ∈ Y, (1 / 65536 : ℝ) * ((j : ℝ) / (k : ℝ)) ^ pivotTailExponent :=
          Finset.sum_le_sum hsmall
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (pivot_tail_sum (hm.trans_le hj) (fun k hk => by have := hlarge k hk; omega)) (by norm_num)
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])

/-- A sparse prefix keeps the full product of power-spaced pivot factors below `exp (j / 4)`. -/
theorem sparse_pivot_product {m j : ℕ} {Y : Finset ℕ} (hm : 0 < m) (hj : m ≤ j)
    (hj' : j ≤ 2 * m) (hnot : j ∉ Y) (hy : ∀ k ∈ Y, 0 < k)
    (hs : 4096 * (Y.filter (· < pivotWindow * m)).card ≤ m) :
    (∏ k ∈ Y, (((k : ℝ) ^ (33 / 32 : ℝ) + (j : ℝ) ^ (33 / 32 : ℝ)) /
      |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|)) ≤
        Real.exp ((j : ℝ) / 4) := by
  change (∏ k ∈ Y, pivotFactor j k) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not Y (fun k => k < pivotWindow * m) (pivotFactor j)]
  calc
    _ ≤ Real.exp ((j : ℝ) / 8) * Real.exp ((j : ℝ) / 8) := by
      refine mul_le_mul (pivot_near_bound (hm.trans_le hj) ?_ (hs.trans hj))
        (pivot_far_bound hm hj hj' ?_ ?_) (Finset.prod_nonneg (fun k _ => pivotFactor_nonneg j k))
        (Real.exp_nonneg _)
      · exact fun h => hnot (Finset.mem_filter.mp h).1
      · exact fun k hk => hy k (Finset.mem_filter.mp hk).1
      · exact fun k hk => Nat.le_of_not_gt (Finset.mem_filter.mp hk).2
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
end FiniteJulia
