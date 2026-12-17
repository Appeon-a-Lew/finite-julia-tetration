import FiniteJulia.Sparse.PrefixMass
import FiniteJulia.Sparse.ThinBelow
import FiniteJulia.Sparse.TinyMass

/-! Summing all the positive coefficients in rows that have few preceding free nodes. -/

open Finset Polynomial
namespace FiniteJulia
noncomputable section
variable {n : ℕ}

private theorem row_expand_except_linear {q : ℝ[X]} (hn : q.natDegree ≤ n)
    (h : 1 ≤ n) (x : ℝ) :
    q.eval x = q.eval 0 + q.coeff 1 * x + ∑ k ∈ Ico 1 n, q.coeff (k+1) * x^(k+1) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn),sum_range_succ',pow_zero,mul_one,
    coeff_zero_eq_eval_zero,← sum_range_add_sum_Ico _ h,sum_range_one,zero_add,pow_one]
  ring

private theorem row_expand_tail_le {q : ℝ[X]} (hn : q.natDegree ≤ n) (h : 1 ≤ n)
    {x : ℝ} (hx : |x| = 1) :
    |q.eval x - q.eval 0 - q.coeff 1 * x| ≤ ∑ k ∈ Ico 1 n, |q.coeff (k+1)| := by
  rw [row_expand_except_linear hn h,add_assoc,add_sub_cancel_left,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  simp [abs_mul,abs_pow,hx]

/-- The first positive coefficient is controlled by the value at one and the remaining row. -/
theorem cardinal_linear_le (j : Fin n) {s : Finset (Fin n)} (hj : j ∉ s) :
    |(cardinalNumerator s j).coeff 1| ≤
    (if j.val = 0 then (frozen s).det else 0) + |(cardinalNumerator s j).eval 1| +
      ∑ k ∈ Ico 1 n, |(cardinalNumerator s j).coeff (k+1)| := by
  let q := cardinalNumerator s j
  have hn : q.natDegree ≤ n := by
    by_cases hz : q = 0
    · simp [hz]
    exact (cardinalNumerator_support_lt (natDegree_mem_support_of_nonzero hz)).le
  have h : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le j.val |>.trans_lt j.isLt)
  have hr := row_expand_tail_le hn h (x := 1) (by norm_num)
  rw [mul_one] at hr
  let u := ∑ k ∈ Ico 1 n, |q.coeff (k+1)|
  have hu : 0 ≤ u := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : |q.coeff 1| ≤ (if j.val = 0 then (frozen s).det else 0) + |q.eval 1| + u := by
    by_cases hzero : (⟨0, h⟩ : Fin n) ∈ s
    · by_cases hlt : 1 < n
      · have he : q.coeff 1 = 0 := omitted_coefficient hj hzero hlt
        rw [he,abs_zero]
        exact add_nonneg (add_nonneg (by split; exact frozen_det_nonneg _; exact le_rfl)
          (abs_nonneg _)) hu
      · have he : q.coeff 1 = 0 :=
          notMem_support_iff.mp (fun h₁ => hlt (cardinalNumerator_support_lt h₁))
        rw [he,abs_zero]
        exact add_nonneg (add_nonneg (by split; exact frozen_det_nonneg _; exact le_rfl)
          (abs_nonneg _)) hu
    · have hq : q.eval 0 = if j.val = 0 then (frozen s).det else 0 := by
        simpa [q, ← Fin.val_inj,eq_comm] using cardinalNumerator_node j ⟨0,h⟩ hzero
      have h0 : 0 ≤ q.eval 0 := by rw [hq]; split; exact frozen_det_nonneg _; exact le_rfl
      rw [← hq]
      apply abs_le.mpr
      obtain ⟨hleft,hright⟩ := abs_le.mp hr
      change -u ≤ _ at hleft
      change _ ≤ u at hright
      constructor <;> linarith [le_abs_self (q.eval 1),neg_le_abs (q.eval 1)]
  exact h1

private theorem row_sum_le (j : Fin n) (hj : 0 < j.val) (m : ℕ) :
    ∑ k ∈ range n, prefixCoeff j m (k+1) ≤
      prefixEval j m 1 + 2 * ∑ k ∈ Ico 1 n, prefixCoeff j m (k+1) := by
  let T := (univ.erase j).powerset
  let F (k : ℕ) (s : Finset (Fin n)) := if (freeNodes s j.val).card ≤ m+1 then
      |(cardinalNumerator s j).coeff (k+1)| else 0
  let G (s : Finset (Fin n)) := if (freeNodes s j.val).card ≤ m+1 then
      |(cardinalNumerator s j).eval (1:ℝ)| else 0
  have hl (s : Finset (Fin n)) (hs : s ∈ T) :
      F 0 s ≤ G s + ∑ k ∈ Ico 1 n, F k s := by
    by_cases h : (freeNodes s j.val).card ≤ m+1
    · have hjs : j ∉ s := fun hh => (mem_erase.mp (mem_powerset.mp hs hh)).1 rfl
      simpa only [F,G,if_pos h,if_neg hj.ne',zero_add] using cardinal_linear_le j hjs
    · simp [F,G,h]
  have h := sum_le_sum hl
  rw [sum_add_distrib,sum_comm (t := Ico 1 n)] at h
  have h' : prefixCoeff j m 1 ≤ prefixEval j m 1 + ∑ k ∈ Ico 1 n, prefixCoeff j m (k+1) := by
    have hh := div_le_div_of_nonneg_right h (realMatrix_det_pos n).le
    rw [add_div, sum_div (s := Ico 1 n)] at hh
    simpa only [prefixCoeff,prefixEval,Nat.cast_one,F,G,T, Nat.zero_add] using hh
  rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ n),sum_range_one]
  simpa only [two_mul,← add_assoc] using add_le_add_right h' (∑ k ∈ Ico 1 n, prefixCoeff j m (k+1))

private theorem factorial_half (k : ℕ) :
    1 / ((k+1).factorial:ℝ) ≤ (1 / 2:ℝ)^k := by
  have hf : 2^k ≤ (k+1).factorial := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ',Nat.factorial_succ (k+1)]
      exact Nat.mul_le_mul (by omega) ih
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hf)

private theorem half_split {j k : ℕ} (h : j ≤ k) :
    (1/2:ℝ)^k ≤ (3/4:ℝ)^j * (3/4:ℝ)^k := by
  apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 3/4*(3/4)) k).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by positivity)

/-- Absolute row sums after keeping the first m+2 free nodes have a geometric tail in j. -/
theorem prefix_rows :
    ∃ C A : ℝ, 0 ≤ C ∧ 1 ≤ A ∧ ∀ (n m : ℕ) (j : Fin n), 0 < j.val →
      ∑ k ∈ range n, prefixCoeff j m (k+1) ≤ C * A^m * (3/4:ℝ)^j.val := by
  obtain ⟨C,A,hC,hA,hbelow⟩ := thin_below_general
  obtain ⟨K,hK,hK'⟩ := free_nodes_moment
  have hA0 := zero_lt_one.trans_le hA
  let W := 1 + C + K
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨C+8*W,A,by positivity,hA,fun n m j hj => ?_⟩
  let r : ℝ := 3/4
  have hr : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hr2 : (1/2:ℝ) ≤ r := by norm_num [r]
  have hb (x : ℕ) (hx : 0 < x) (hxj : x ≤ j.val) :
      prefixEval j m x ≤ C * A^m * r^j.val :=
    (hbelow n m j x hx hxj).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr2 _) (by positivity))
  have ha := one_le_pow₀ hA (n := m)
  have hterm (k : ℕ) (hk : k ∈ Ico 1 n) :
      prefixCoeff j m (k+1) ≤ W*A^m*r^j.val*r^k := by
    have hkn := (mem_Ico.mp hk).2
    apply (prefixCoeff_bound j m hkn).trans
    by_cases hkj : k ≤ j.val
    · rw [add_div]
      have hdiag : (if k = j.val then (1:ℝ) else 0) / ((k+1).factorial:ℝ) ≤
          1*A^m*r^j.val*r^k := by
        split_ifs with he
        · subst k
          rw [one_mul, mul_assoc]
          exact ((factorial_half _).trans (half_split le_rfl)).trans
            (le_mul_of_one_le_left (by positivity) ha)
        · rw [zero_div]; positivity
      have hrest : prefixEval j m k / ((k+1).factorial:ℝ) ≤ C*A^m*r^j.val*r^k := by
        rw [← mul_one_div]
        exact mul_le_mul (hb k (mem_Ico.mp hk).1 hkj)
          ((factorial_half _).trans (pow_le_pow_left₀ (by norm_num) hr2 _))
          (by positivity) (by positivity)
      apply (add_le_add hdiag hrest).trans
      rw [← add_mul,← add_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (by positivity))
          (by positivity)) (by positivity)
    · rw [if_neg (by omega),zero_add]
      have hgt : j.val < k := by omega
      apply (div_le_div_of_nonneg_right (prefixEval_le j m k)
        (by positivity : 0 ≤ ((k+1).factorial:ℝ))).trans
      apply (mass_above_tiny j hgt).trans
      let f := frozenAverage n (fun s => 1 / (((freeNodes s k).card - 2).factorial : ℝ))
      have h6 : (6:ℝ)^k * f = (12^k * f) * (1/2:ℝ)^k := by
        rw [mul_right_comm,← mul_pow]; norm_num
      rw [h6, mul_assoc (W * A^m)]
      have hkw : K ≤ W := le_add_of_nonneg_left (by positivity)
      exact mul_le_mul ((hK' n k hkn).trans (hkw.trans (le_mul_of_one_le_right hW ha)))
        (half_split hgt.le) (by positivity) (by positivity)
  have hs : (∑ k ∈ Ico 1 n, W*A^m*r^j.val*r^k) ≤ W*A^m*r^j.val*4 := by
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply ((summable_geometric_of_lt_one hr hr1).sum_le_tsum (Ico 1 n)
      (fun k _ => by positivity)).trans
    rw [tsum_geometric_of_lt_one hr hr1]
    norm_num [r]
  apply (row_sum_le j hj m).trans
  apply (add_le_add (hb 1 (by decide) hj)
    (mul_le_mul_of_nonneg_left ((sum_le_sum hterm).trans hs) (by norm_num : (0:ℝ) ≤ 2))).trans_eq
  unfold r
  ring

end
end FiniteJulia
