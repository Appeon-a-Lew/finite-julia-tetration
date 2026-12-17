import FiniteJulia.Sparse.CardinalMass

/-! Bound the Julia weights by positive-node evaluations. The possible
large constant and linear coefficients of a single numerator do not have
to be estimated separately. -/

open Polynomial Finset
namespace FiniteJulia
noncomputable section
variable {n : ℕ}

private theorem expand_except_linear {q : ℝ[X]} (hn : q.natDegree ≤ n)
    (h : 1 ≤ n) (x : ℝ) :
    q.eval x = q.eval 0 + q.coeff 1 * x + ∑ k ∈ Ico 1 n, q.coeff (k+1) * x^(k+1) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn),sum_range_succ',pow_zero,mul_one,
    coeff_zero_eq_eval_zero,← sum_range_add_sum_Ico _ h,sum_range_one,zero_add,pow_one]
  ring

private theorem expand_tail_le {q : ℝ[X]} (hn : q.natDegree ≤ n) (h : 1 ≤ n)
    {x : ℝ} (hx : |x| = 1) :
    |q.eval x - q.eval 0 - q.coeff 1 * x| ≤ ∑ k ∈ Ico 1 n, |q.coeff (k+1)| := by
  rw [expand_except_linear hn h,add_assoc,add_sub_cancel_left,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  simp [abs_mul,abs_pow,hx]

theorem cardinalNumerator_forcing_le (j : Fin n) {s : Finset (Fin n)} (hj : j ∉ s) :
    |(cardinalNumerator s j).eval 0 - (cardinalNumerator s j).eval (-1)| ≤
    (if j.val = 0 then (frozen s).det else 0) + |(cardinalNumerator s j).eval 1| +
      2 * ∑ k ∈ Ico 1 n, |(cardinalNumerator s j).coeff (k+1)| := by
  let q := cardinalNumerator s j
  have hn : q.natDegree ≤ n := by
    by_cases hz : q = 0
    · simp [hz]
    exact (cardinalNumerator_support_lt (natDegree_mem_support_of_nonzero hz)).le
  have h : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le j.val |>.trans_lt j.isLt)
  have hl := expand_tail_le hn h (x := -1) (by norm_num)
  have hr := expand_tail_le hn h (x := 1) (by norm_num)
  rw [mul_neg_one] at hl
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
  let v := (if j.val = 0 then (frozen s).det else 0) + |q.eval 1|
  change |q.eval 0 - q.eval (-1)| ≤ v + 2 * u
  change |q.coeff 1| ≤ v + u at h1
  change |_ - _ - -_| ≤ u at hl
  obtain ⟨h₁,h₂⟩ := abs_le.mp h1
  obtain ⟨h₃,h₄⟩ := abs_le.mp hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Reduction to a finite factorially weighted row of nonnegative
interpolation values. -/
theorem julia_weight_le_mass (j : Fin n) :
    |(weights n j : ℝ)| ≤
      (if j.val = 0 then 1 else 0) + cardinalMass j 1 +
        2 * ∑ k ∈ Ico 1 n,
          ((if k = j.val then 1 else 0) + cardinalMass j k) / ((k+1).factorial:ℝ) := by
  let S := (univ.erase j).powerset
  let D := (realMatrix n).det
  have hD : 0 < D := realMatrix_det_pos n
  have h : |(weights n j : ℝ)| * D ≤
      ∑ s ∈ S, ((if j.val = 0 then (frozen s).det else 0) +
        |(cardinalNumerator s j).eval 1| +
        2 * ∑ k ∈ Ico 1 n, |(cardinalNumerator s j).coeff (k+1)|) := by
    unfold D
    rw [← abs_of_pos (realMatrix_det_pos n),← abs_mul,← real_cramer,det_replace_expand]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro s hs
    rw [cardinalNumerator_forcing]
    exact cardinalNumerator_forcing_le j (fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl)
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum, sum_comm (s := S) (t := Ico 1 n)] at h
  apply (le_div_iff₀ hD).mpr h |>.trans
  rw [add_div,add_div,mul_div_assoc]
  refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · by_cases hj : j.val = 0
    · simp only [if_pos hj]
      rw [div_le_iff₀ hD,one_mul]
      exact det_expand_le j
    · simp [hj]
  · simp only [cardinalMass, Nat.cast_one, S,D, le_refl]
  · rw [sum_div]
    exact sum_le_sum fun k hk => coeffMass_bound j (mem_Ico.mp hk).2

end
end FiniteJulia
