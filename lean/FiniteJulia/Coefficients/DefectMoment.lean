import FiniteJulia.Coefficients.TiltedMoment

/-! Control the additional factorial cost of translating the interpolation exponents.
The Gaussian probability of the last deficient cutoff absorbs this cost uniformly in n. -/

open Finset Filter Topology
open scoped Classical
namespace FiniteJulia
noncomputable section

private def defectMassBound (m : ℕ) : ℝ :=
  if m < 64 then 1 else 1 / (2:ℝ)^(m + m^2/128)

private theorem defectMassBound_nonneg (m : ℕ) : 0 ≤ defectMassBound m := by
  unfold defectMassBound
  split <;> positivity

private theorem average_rare_sum (n : ℕ) (w : ℕ → ℝ) :
    frozenAverage n (fun s => ∑ m ∈ range n, if rarePrefix s m then w m else 0) =
      ∑ m ∈ range n, w m * rareMass n m := by
  have h (s : Finset (Fin n)) (m : ℕ) :
      (if rarePrefix s m then w m else 0) =
        w m * (if rarePrefix s m then 1 else 0) := by split <;> simp
  simp only [h, rareMass, frozenAverage, sum_mul, ← mul_div_assoc]
  simp only [mul_assoc, mul_sum, ← sum_div]
  rw [sum_comm]

private theorem defect_expectation (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m)
    (hs : Summable (fun m => w m * defectMassBound m)) (n : ℕ) :
    frozenAverage n (fun s => w (prefixDefect s)) ≤
      w 0 + ∑' m, w m * defectMassBound m := by
  have h (s : Finset (Fin n)) : w (prefixDefect s) ≤
      w 0 + ∑ m ∈ range n, if rarePrefix s m then w m else 0 := by
    have hn (m : ℕ) (_ : m ∈ range n) : 0 ≤ (if rarePrefix s m then w m else 0) :=
      by split; exact hw _; exact le_rfl
    rcases prefixDefect_cases s with he | ⟨hm,hr⟩
    · rw [he]; exact le_add_of_nonneg_right (sum_nonneg hn)
    · apply le_add_of_nonneg_of_le (hw 0)
      simpa only [if_pos hr] using single_le_sum hn (mem_range.mpr hm)
  apply (frozenAverage_mono h).trans
  rw [frozenAverage_add, frozenAverage_const, average_rare_sum]
  refine add_le_add le_rfl (le_trans ?_ (hs.sum_le_tsum (range n)
    fun m _ => mul_nonneg (hw m) (defectMassBound_nonneg m)))
  refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (hw m)
  unfold defectMassBound
  split_ifs with hm'
  · exact rareMass_le_one n m
  · exact rareMass_gaussian (le_of_not_gt hm') (mem_range.mp hm)

private theorem factorial_cost :
    ∀ᶠ m : ℕ in atTop, (m.factorial : ℝ)^32 ≤ (2:ℝ)^(m^2/128) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 8192 (by norm_num : (1:ℝ) < 2)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_ge_atTop (256 : ℕ)] with m hm hm'
  have hbound : (m:ℝ)^8192 ≤ 2^m := by
    simpa only [one_mul] using ((div_lt_iff₀ (by positivity : 0 < (2:ℝ)^m)).mp hm).le
  have hbase : (m:ℝ)^32 ≤ 2^(m/128) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (256:ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul]
    exact hbound.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hf : (m.factorial : ℝ) ≤ m^m := by exact_mod_cast Nat.factorial_le_pow m
  apply (pow_le_pow_left₀ (by positivity) hf 32).trans
  rw [← pow_mul, mul_comm, pow_mul]
  apply (pow_le_pow_left₀ (by positivity) hbase m).trans
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr
  rw [mul_right_comm, sq]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

private def defectCost (m : ℕ) : ℝ := (m.factorial : ℝ)^32 * (66 + (m:ℝ))

private theorem defectCost_summable :
    Summable (fun m => defectCost m * defectMassBound m) := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num : (1:ℝ) / 2 < 1)
  have hg' := summable_pow_mul_geometric_of_norm_lt_one 1
    (by norm_num : ‖(1:ℝ) / 2‖ < 1)
  apply Summable.of_norm_bounded_eventually ((hg.mul_left 66).add hg')
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [factorial_cost, eventually_ge_atTop (64:ℕ)] with m hm hk
  rw [Real.norm_of_nonneg (mul_nonneg (by unfold defectCost; positivity)
    (defectMassBound_nonneg m)), defectMassBound, if_neg (by omega), defectCost, pow_one]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity :
    0 ≤ 66 + (m:ℝ))) (by positivity : 0 ≤ 1 / (2:ℝ)^(m + m^2/128))).trans
  rw [pow_add, div_pow, one_pow]
  field_simp
  ring_nf
  exact le_rfl

/-- Exceptional prefix lengths have a uniformly bounded factorial moment. -/
theorem prefix_factorial_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
      frozenAverage n (fun s => ((prefixDefect s).factorial : ℝ)) ≤ C := by
  let C := defectCost 0 + ∑' m, defectCost m * defectMassBound m
  refine ⟨max 1 C,le_max_left _ _,fun n => ?_⟩
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (defect_expectation defectCost (fun m => by unfold defectCost; positivity)
    defectCost_summable n)
  apply frozenAverage_mono
  intro s
  let m := prefixDefect s
  have hm : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  apply (le_self_pow₀ hm (by decide : (32:ℕ) ≠ 0)).trans
  exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m] :
    1 ≤ 66 + (m:ℝ))

/-- Exceptional prefix lengths also have a uniformly bounded square factorial moment. -/
theorem prefix_factorial_sq_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      frozenAverage n (fun s => ((prefixDefect s).factorial : ℝ) ^ 2) ≤ C := by
  let C := defectCost 0 + ∑' m, defectCost m * defectMassBound m
  refine ⟨max 0 C, le_max_left _ _, fun n => ?_⟩
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (defect_expectation defectCost (fun m => by unfold defectCost; positivity)
    defectCost_summable n)
  apply frozenAverage_mono
  intro s
  let m := prefixDefect s
  have hm : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  apply (pow_le_pow_right₀ hm (by decide : (2 : ℕ) ≤ 32)).trans
  exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m] :
    1 ≤ 66 + (m : ℝ))

/-- The determinant average after allowing one factorial for an exceptional prefix. -/
def defectAverage (n : ℕ) : ℝ :=
  frozenAverage n (fun s => ((prefixDefect s).factorial : ℝ) *
    ∏ k ∈ s, shiftFactor k.val)

theorem defectAverage_nonneg (n : ℕ) : 0 ≤ defectAverage n :=
  frozenAverage_nonneg fun _ => mul_nonneg (by positivity)
    (prod_nonneg fun _ _ => shiftFactor_nonneg _)

theorem defectAverage_moment :
    ∃ C : ℝ, ∀ n : ℕ, ((n:ℝ)+1) * (defectAverage n)^32 ≤ C := by
  refine ⟨defectCost 0 + ∑' m, defectCost m * defectMassBound m, fun n => ?_⟩
  let f (s : Finset (Fin n)) := ((prefixDefect s).factorial : ℝ) *
    ∏ k ∈ s, shiftFactor k.val
  have hf (s : Finset (Fin n)) : 0 ≤ f s :=
    mul_nonneg (by positivity) (prod_nonneg fun _ _ => shiftFactor_nonneg _)
  apply (mul_le_mul_of_nonneg_left (frozenAverage_pow_le n f hf 32)
    (by positivity : 0 ≤ (n:ℝ)+1)).trans
  rw [← frozenAverage_mul]
  apply le_trans _ (defect_expectation defectCost (fun m => by unfold defectCost; positivity)
    defectCost_summable n)
  apply frozenAverage_mono
  intro s
  dsimp only [f, defectCost]
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (prefix_prod_pow_le_defect s) (by positivity)

end
end FiniteJulia
