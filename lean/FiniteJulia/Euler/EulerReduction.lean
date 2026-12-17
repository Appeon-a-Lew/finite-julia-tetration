import FiniteJulia.Euler.PrefixRows

/-! Switch the order of summation in Cramer's expansion. Summing the free
nodes before taking absolute values allows the Euler moment cancellations. -/

open Finset Polynomial
namespace FiniteJulia
noncomputable section
variable {n : ℕ}

theorem free_sum_comm (f : Finset (Fin n) → Fin n → ℝ) :
    (∑ j ∈ univ.filter (fun j : Fin n => 0 < j.val),
      ∑ s ∈ (univ.erase j).powerset, f s j) =
    ∑ s ∈ (univ : Finset (Fin n)).powerset,
      ∑ j ∈ (univ \ s).filter (fun j => 0 < j.val), f s j := by
  have hS (j : Fin n) :
      (univ.erase j).powerset = (univ : Finset (Fin n)).powerset.filter (fun s => j ∉ s) := by
    ext s
    simp only [mem_powerset,mem_filter,subset_univ,true_and]
    exact ⟨fun h hs => (mem_erase.mp (h hs)).1 rfl,
      fun h k hk => mem_erase.mpr ⟨fun e => h (e ▸ hk),mem_univ _⟩⟩
  have hJ (s : Finset (Fin n)) : (univ \ s).filter (fun j => 0 < j.val) =
      (univ.filter (fun j : Fin n => 0 < j.val)).filter (fun j => j ∉ s) := by
    ext j
    simp [and_comm]
  simp_rw [hS,hJ]
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  by_cases hi : 0 < s.val <;> simp [hi]

private theorem forcing_expand (s : Finset (Fin n)) (j : Fin n) :
    ((frozen s).updateCol j (fun i => (forcing n i : ℝ))).det =
      ∑ k ∈ range n, (-1:ℝ)^k * (cardinalNumerator s j).coeff (k+1) := by
  let q := cardinalNumerator s j
  have hn : q.natDegree < n+1 := by
    by_cases hz : q = 0
    · simp [hz]
    exact Nat.lt_succ_of_lt (cardinalNumerator_support_lt (natDegree_mem_support_of_nonzero hz))
  rw [cardinalNumerator_forcing]
  change q.eval 0 - q.eval (-1) = _
  rw [eval_eq_sum_range' hn (-1),sum_range_succ',pow_zero,mul_one,coeff_zero_eq_eval_zero,
    sub_add_cancel_right,← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  dsimp [q]
  rw [pow_succ]
  ring

theorem weights_expand (j : Fin n) :
    (weights n j : ℝ) * (realMatrix n).det =
      ∑ s ∈ (univ.erase j).powerset, ∑ k ∈ range n,
        (-1:ℝ)^k * (cardinalNumerator s j).coeff (k+1) := by
  rw [← real_cramer,det_replace_expand]
  exact sum_congr rfl fun s _ => forcing_expand s j

theorem euler_reduction (m : ℕ) {x : ℝ}
    (h : ∀ (s : Finset (Fin n)) (e : ℕ),
      |∑ j ∈ (univ \ s).filter (fun j : Fin n => 0 < j.val),
        (cardinalNumerator s j).coeff e * (j.val:ℝ)^m * x^j.val| ≤
      ∑ j ∈ (univ \ s).filter (fun j : Fin n => 0 < j.val),
        (if (freeNodes s j.val).card ≤ m+1 then |(cardinalNumerator s j).coeff e| else 0) *
          (j.val:ℝ)^m) :
    |∑ j ∈ univ.filter (fun j : Fin n => 0 < j.val),
        (weights n j:ℝ) * (j.val:ℝ)^m * x^j.val| ≤
      ∑ j ∈ univ.filter (fun j : Fin n => 0 < j.val),
        (∑ k ∈ range n, prefixCoeff j m (k+1)) * (j.val:ℝ)^m := by
  let F (s : Finset (Fin n)) (k : ℕ) (j : Fin n) :=
    (cardinalNumerator s j).coeff (k+1) * (j.val:ℝ)^m * x^j.val
  let G (s : Finset (Fin n)) (k : ℕ) (j : Fin n) :=
    (if (freeNodes s j.val).card ≤ m+1 then |(cardinalNumerator s j).coeff (k+1)| else 0) *
          (j.val:ℝ)^m
  let J := univ.filter (fun j : Fin n => 0 < j.val)
  let U (s : Finset (Fin n)) := (univ \ s).filter (fun j => 0 < j.val)
  let T := (univ : Finset (Fin n)).powerset
  let D := (realMatrix n).det
  have hp : 0 < D := realMatrix_det_pos n
  have heq : (∑ j ∈ J, (weights n j:ℝ) * (j.val:ℝ)^m * x^j.val) * D =
      ∑ s ∈ T, ∑ k ∈ range n, (-1:ℝ)^k * ∑ j ∈ U s, F s k j := by
    calc
      _ = ∑ j ∈ J, ∑ s ∈ (univ.erase j).powerset, ∑ k ∈ range n, (-1:ℝ)^k * F s k j := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        rw [mul_right_comm _ (x^j.val),mul_right_comm _ ((j.val:ℝ)^m) D]
        unfold D
        rw [weights_expand]
        simp only [F,sum_mul,mul_assoc]
      _ = _ := by
        rw [free_sum_comm (fun s j => ∑ k ∈ range n, (-1:ℝ)^k * F s k j)]
        apply sum_congr rfl
        intro s _
        simp_rw [mul_sum]
        rw [sum_comm]
  have heq' : (∑ j ∈ J, (∑ k ∈ range n, prefixCoeff j m (k+1)) * (j.val:ℝ)^m) * D =
      ∑ s ∈ T, ∑ k ∈ range n, ∑ j ∈ U s, G s k j := by
    calc
      _ = ∑ j ∈ J, ∑ s ∈ (univ.erase j).powerset, ∑ k ∈ range n, G s k j := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        rw [mul_right_comm,sum_mul]
        simp only [prefixCoeff,D,div_mul_cancel₀ _ (realMatrix_det_pos n).ne',sum_mul,G]
        rw [sum_comm]
      _ = _ := by
        rw [free_sum_comm (fun s j => ∑ k ∈ range n, G s k j)]
        exact sum_congr rfl fun s _ => sum_comm
  apply le_of_mul_le_mul_right _ hp
  rw [heq', ← abs_of_pos hp, ← abs_mul, heq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro s _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact h s (k+1)

end
end FiniteJulia
