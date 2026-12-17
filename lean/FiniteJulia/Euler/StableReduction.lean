import FiniteJulia.Euler.EulerReduction
import FiniteJulia.Euler.StableRows

open Finset Polynomial
open scoped BigOperators Classical

namespace FiniteJulia

/-- A bound on each frozen coefficient sum by its stable prefix gives a bound
on the weighted sum that is uniform in the matrix size. -/
theorem stable_reduction :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {B : ℝ} (f : ℝ → ℝ), 0 ≤ B →
      (∀ (s : Finset (Fin n)) (e : ℕ),
        |∑ j ∈ (univ \ s).filter (fun j : Fin n => 0 < j.val),
          (cardinalNumerator s j).coeff e * f j.val| ≤
        B * ∑ j ∈ (univ \ s).filter (fun j : Fin n => 0 < j.val),
          if (freeNodes s j.val).card ≤ stableDefect s + 2 then
            |(cardinalNumerator s j).coeff e| else 0) →
      |∑ j ∈ univ.filter (fun j : Fin n => 0 < j.val), (weights n j : ℝ) * f j.val| ≤ C * B := by
  obtain ⟨C, hC, hrows⟩ := stable_rows
  refine ⟨4 * C, by positivity, ?_⟩
  intro n B f hB hf
  let J := univ.filter (fun j : Fin n => 0 < j.val)
  let U (s : Finset (Fin n)) := (univ \ s).filter (fun j => 0 < j.val)
  let T := (univ : Finset (Fin n)).powerset
  let D := (realMatrix n).det
  let F (s : Finset (Fin n)) (k : ℕ) (j : Fin n) :=
    (cardinalNumerator s j).coeff (k + 1) * f j.val
  let G (s : Finset (Fin n)) (k : ℕ) (j : Fin n) :=
    if (freeNodes s j.val).card ≤ stableDefect s + 2 then
      |(cardinalNumerator s j).coeff (k + 1)| else 0
  let Q (j : Fin n) : ℝ :=
    ∑ k ∈ range n, (∑ s ∈ (univ.erase j).powerset, G s k j) / D
  have hp : 0 < D := realMatrix_det_pos n
  have heq : (∑ j ∈ J, (weights n j : ℝ) * f j.val) * D =
      ∑ s ∈ T, ∑ k ∈ range n, (-1 : ℝ)^k * ∑ j ∈ U s, F s k j := by
    calc
      _ = ∑ j ∈ J, ∑ s ∈ (univ.erase j).powerset,
          ∑ k ∈ range n, (-1 : ℝ)^k * F s k j := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        rw [mul_right_comm _ (f j.val), show D = (realMatrix n).det from rfl, weights_expand]
        simp only [F, sum_mul, mul_assoc]
      _ = _ := by
        rw [free_sum_comm (fun s j => ∑ k ∈ range n, (-1 : ℝ)^k * F s k j)]
        apply sum_congr rfl
        intro s _
        simp_rw [mul_sum]
        rw [sum_comm]
  have heq' : (∑ j ∈ J, Q j) * D = ∑ s ∈ T, ∑ k ∈ range n, ∑ j ∈ U s, G s k j := by
    calc
      _ = ∑ j ∈ J, ∑ s ∈ (univ.erase j).powerset, ∑ k ∈ range n, G s k j := by
        simp only [Q, sum_mul, div_mul_cancel₀ _ hp.ne']
        exact sum_congr rfl fun j _ => sum_comm
      _ = _ := by
        rw [free_sum_comm (fun s j => ∑ k ∈ range n, G s k j)]
        exact sum_congr rfl fun s _ => sum_comm
  have habs : |∑ j ∈ J, (weights n j : ℝ) * f j.val| ≤ B * ∑ j ∈ J, Q j := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, heq', ← abs_of_pos hp, ← abs_mul, heq, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro s _
    rw [mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hf s (k + 1)
  let r : ℝ := 3 / 4
  have hr : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hgeom : (∑ j ∈ J, r ^ j.val) ≤ 4 := by
    calc
      _ = ∑ k ∈ J.image Fin.val, r ^ k :=
        (sum_image (fun _ _ _ _ he => Fin.ext he)).symm
      _ ≤ ∑' k : ℕ, r ^ k := (summable_geometric_of_lt_one hr hr1).sum_le_tsum _
        (fun k _ => pow_nonneg hr k)
      _ = _ := by rw [tsum_geometric_of_lt_one hr hr1]; norm_num [r]
  apply habs.trans
  calc
    _ ≤ B * ∑ j ∈ J, C * r ^ j.val := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact sum_le_sum fun j hj => hrows n j (mem_filter.mp hj).2
    _ = (B * C) * ∑ j ∈ J, r ^ j.val := by rw [← mul_sum, mul_assoc]
    _ ≤ (B * C) * 4 := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hB hC)
    _ = _ := by ring

end FiniteJulia
