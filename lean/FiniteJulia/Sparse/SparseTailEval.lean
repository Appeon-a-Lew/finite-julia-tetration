import FiniteJulia.Sparse.SparseCardinal
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Order.Interval.Finset.Nat

open Finset Polynomial
open scoped BigOperators

namespace FiniteJulia

private theorem eval_abs_scaled_of_nonneg {q : ℝ[X]} {u v : ℝ} {d : ℕ}
    (hu : 0 < u) (huv : u ≤ v) (hc : ∀ k, 0 ≤ q.coeff k) (hd : q.natDegree ≤ d) :
    |q.eval v| ≤ (v / u) ^ d * |q.eval u| := by
  have hv := hu.trans_le huv
  have hratio : 1 ≤ v / u := (one_le_div hu).mpr huv
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  change |∑ k ∈ q.support, q.coeff k * v ^ k| ≤
    (v / u) ^ d * |∑ k ∈ q.support, q.coeff k * u ^ k|
  rw [abs_of_nonneg (Finset.sum_nonneg (fun k _ => mul_nonneg (hc k) (pow_nonneg hv.le _))),
    abs_of_nonneg (Finset.sum_nonneg (fun k _ => mul_nonneg (hc k) (pow_nonneg hu.le _))),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  calc
    q.coeff k * v ^ k = q.coeff k * ((v / u) * u) ^ k := by rw [div_mul_cancel₀ _ hu.ne']
    _ = (v / u) ^ k * (q.coeff k * u ^ k) := by rw [mul_pow]; ring
    _ ≤ (v / u) ^ d * (q.coeff k * u ^ k) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hratio ((Polynomial.le_natDegree_of_mem_supp k hk).trans hd))
        (mul_nonneg (hc k) (pow_nonneg hu.le _))

theorem eval_abs_scaled_of_coeff_sign {q : ℝ[X]} {u v : ℝ} {d : ℕ}
    (hu : 0 < u) (huv : u ≤ v) (hc : ∀ k, 0 ≤ q.coeff k * q.leadingCoeff)
    (hd : q.natDegree ≤ d) :
    |q.eval v| ≤ (v / u) ^ d * |q.eval u| := by
  rcases lt_trichotomy q.leadingCoeff 0 with hneg | hz | hpos
  · have hn (k : ℕ) : 0 ≤ (-q).coeff k := by
      rw [Polynomial.coeff_neg, neg_nonneg]
      exact nonpos_of_mul_nonneg_left (hc k) hneg
    have hd' : (-q).natDegree ≤ d := by simpa using hd
    simpa only [Polynomial.eval_neg, abs_neg] using eval_abs_scaled_of_nonneg hu huv hn hd'
  · simp [Polynomial.leadingCoeff_eq_zero.mp hz]
  · exact eval_abs_scaled_of_nonneg hu huv
      (fun k => nonneg_of_mul_nonneg_left (hc k) hpos) hd

/-- An exterior value of a sparse polynomial is bounded by the root factors and the remaining degree. -/
theorem sparse_tail_eval {q : ℝ[X]} {Y : Finset ℕ} {j x : ℕ} (hj : 0 < j) (hjx : j < x)
    (hnot : j ∉ Y) (hy : ∀ k ∈ Y, 0 < k ∧ k < x)
    (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0) (hs : q.support.card ≤ Y.card + 1)
    (hd : q.natDegree ≤ x) :
    |q.eval (x : ℝ)| ≤ |q.eval (j : ℝ)| * ((x : ℝ) / (j : ℝ)) ^ (x - Y.card) *
      ∏ k ∈ Y, ((x : ℝ) / |(j : ℝ) - (k : ℝ)|) := by
  by_cases hq : q = 0
  · simp [hq]
  have hzero : 0 ∉ Y := fun h => (hy 0 h).1.false
  have hs' : q.support.card + (if 0 ∈ Y then 1 else 0) ≤ Y.card + 1 := by
    simpa [hzero] using hs
  obtain ⟨s, hfactor, hsign⟩ := sparse_factor_at_nodes_coeff_sign hr hs'
  have hsne : s ≠ 0 := fun h => hq (by simp [hfactor, h])
  have hrootne : (∏ k ∈ Y, (X - C (k : ℝ))) ≠ 0 := fun h => hq (by rw [hfactor, h, mul_zero])
  have hsdeg : s.natDegree ≤ x - Y.card := by
    rw [hfactor, Polynomial.natDegree_mul hsne hrootne,
      Polynomial.natDegree_finset_prod_X_sub_C_eq_card] at hd
    omega
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hjxR : (j : ℝ) ≤ x := by exact_mod_cast hjx.le
  have hscaled := eval_abs_scaled_of_coeff_sign hjR hjxR hsign hsdeg
  have heval (z : ℝ) : |q.eval z| = |s.eval z| * ∏ k ∈ Y, |z - (k : ℝ)| := by
    rw [hfactor, Polynomial.eval_mul, abs_mul, Polynomial.eval_prod, Finset.abs_prod]
    simp
  have hden : (∏ k ∈ Y, |(j : ℝ) - (k : ℝ)|) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k hk => abs_ne_zero.mpr (sub_ne_zero.mpr ?_)
    exact_mod_cast (show j ≠ k from fun h => hnot (h ▸ hk))
  calc
    |q.eval (x : ℝ)| = |s.eval (x : ℝ)| * ∏ k ∈ Y, |(x : ℝ) - (k : ℝ)| := heval _
    _ ≤ (((x : ℝ) / (j : ℝ)) ^ (x - Y.card) * |s.eval (j : ℝ)|) * ∏ _k ∈ Y, (x : ℝ) := by
      refine mul_le_mul hscaled (Finset.prod_le_prod (fun k _ => abs_nonneg _) ?_)
        (Finset.prod_nonneg (fun k _ => abs_nonneg _)) (by positivity)
      intro k hk
      have hxk : (k : ℝ) ≤ x := by exact_mod_cast (hy k hk).2.le
      rw [abs_of_nonneg (sub_nonneg.mpr hxk)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    _ = _ := by
      rw [heval, Finset.prod_div_distrib]
      field_simp

theorem factorial_le_prod_positive (T : Finset ℕ) (h0 : 0 ∉ T) :
    T.card.factorial ≤ ∏ k ∈ T, k := by
  induction T using Finset.induction_on_max with
  | h0 => simp
  | step a T hmax ih =>
    have ha : a ∉ T := fun h => (hmax a h).false
    have hT₀ : 0 ∉ T := fun h => h0 (Finset.mem_insert_of_mem h)
    have ha₀ : 0 < a := Nat.pos_of_ne_zero fun h => h0 (h ▸ Finset.mem_insert_self a T)
    have hsub : insert a T ⊆ Icc 1 a := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Finset.mem_Icc.mpr ⟨ha₀, le_rfl⟩
      · exact Finset.mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero fun h => hT₀ (h ▸ hk), (hmax k hk).le⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ha, Nat.card_Icc, Nat.add_sub_cancel] at hcard
    rw [Finset.card_insert_of_notMem ha, Nat.factorial_succ, Finset.prod_insert ha]
    exact Nat.mul_le_mul hcard (ih hT₀)

private theorem ratios_le_exp {T : Finset ℕ} {f : ℕ → ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hpos : ∀ k ∈ T, 0 < f k) (hi : Set.InjOn f T) :
    (∏ k ∈ T, a / (f k : ℝ)) ≤ Real.exp a := by
  have hzero : 0 ∉ T.image f := by
    intro h
    obtain ⟨k, hk, hf⟩ := Finset.mem_image.mp h
    exact (hpos k hk).ne' hf
  have hd : (T.card.factorial : ℝ) ≤ ∏ k ∈ T, (f k : ℝ) := by
    rw [← Nat.cast_prod]
    have h := factorial_le_prod_positive (T.image f) hzero
    rw [Finset.card_image_of_injOn hi, Finset.prod_image hi] at h
    exact_mod_cast h
  rw [Finset.prod_div_distrib, Finset.prod_const]
  exact (div_le_div_of_nonneg_left (pow_nonneg ha _) (by positivity) hd).trans
    (Real.pow_div_factorial_le_exp a ha _)

private theorem distance_ratios_le_exp {j : ℕ} {Y : Finset ℕ} (hnot : j ∉ Y) :
    (∏ k ∈ Y, (j : ℝ) / |(j : ℝ) - (k : ℝ)|) ≤ Real.exp (2 * (j : ℝ)) := by
  let A := Y.filter (fun k => k < j)
  let B := Y.filter (fun k => ¬ k < j)
  have hA : (∏ k ∈ A, (j : ℝ) / |(j : ℝ) - (k : ℝ)|) ≤ Real.exp (j : ℝ) := by
    calc
      _ = ∏ k ∈ A, (j : ℝ) / ((j - k : ℕ) : ℝ) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkj := (Finset.mem_filter.mp hk).2
        rw [Nat.cast_sub hkj.le, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hkj.le))]
      _ ≤ _ := by
        apply ratios_le_exp (Nat.cast_nonneg _)
        · exact fun k hk => Nat.sub_pos_of_lt (Finset.mem_filter.mp hk).2
        · intro k hk l hl he
          have hkj := (Finset.mem_filter.mp hk).2
          have hlj := (Finset.mem_filter.mp hl).2
          change j - k = j - l at he
          omega
  have hBpos (k : ℕ) (hk : k ∈ B) : j < k := by
    have hmem := Finset.mem_filter.mp hk
    have hne : j ≠ k := fun h => hnot (h ▸ hmem.1)
    omega
  have hB : (∏ k ∈ B, (j : ℝ) / |(j : ℝ) - (k : ℝ)|) ≤ Real.exp (j : ℝ) := by
    calc
      _ = ∏ k ∈ B, (j : ℝ) / ((k - j : ℕ) : ℝ) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hjk := (hBpos k hk).le
        rw [Nat.cast_sub hjk, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hjk)), neg_sub]
      _ ≤ _ := by
        apply ratios_le_exp (Nat.cast_nonneg _)
        · exact fun k hk => Nat.sub_pos_of_lt (hBpos k hk)
        · intro k hk l hl he
          have hkj := hBpos k hk
          have hlj := hBpos l hl
          change k - j = l - j at he
          omega
  rw [← Finset.prod_filter_mul_prod_filter_not Y (fun k => k < j)
    (fun k => (j : ℝ) / |(j : ℝ) - (k : ℝ)|)]
  calc
    _ ≤ Real.exp (j : ℝ) * Real.exp (j : ℝ) :=
      mul_le_mul hA hB (Finset.prod_nonneg (fun k _ => by positivity)) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, two_mul]

/-- The exterior-value bound with the distances absorbed into an exponential factor. -/
theorem sparse_tail_eval_exp {q : ℝ[X]} {Y : Finset ℕ} {j x : ℕ} (hj : 0 < j)
    (hjx : j < x) (hnot : j ∉ Y) (hy : ∀ k ∈ Y, 0 < k ∧ k < x)
    (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0) (hs : q.support.card ≤ Y.card + 1)
    (hd : q.natDegree ≤ x) :
    |q.eval (x : ℝ)| ≤ |q.eval (j : ℝ)| * ((x : ℝ) / (j : ℝ)) ^ x * Real.exp (2 * (j : ℝ)) := by
  have hcard : Y.card ≤ x := by
    simpa using (Finset.card_le_card (show Y ⊆ range x from fun k hk => mem_range.mpr (hy k hk).2))
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have heq : (∏ k ∈ Y, ((x : ℝ) / |(j : ℝ) - (k : ℝ)|)) =
      ((x : ℝ) / (j : ℝ)) ^ Y.card * ∏ k ∈ Y, ((j : ℝ) / |(j : ℝ) - (k : ℝ)|) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← mul_div_assoc, div_mul_cancel₀ _ hjR.ne']
  apply (sparse_tail_eval hj hjx hnot hy hr hs hd).trans
  rw [heq, ← mul_assoc, mul_assoc |q.eval (j : ℝ)|, ← pow_add, Nat.sub_add_cancel hcard]
  exact mul_le_mul_of_nonneg_left (distance_ratios_le_exp hnot) (by positivity)

end FiniteJulia
