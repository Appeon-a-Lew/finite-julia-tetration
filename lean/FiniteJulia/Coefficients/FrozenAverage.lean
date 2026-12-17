import FiniteJulia.Coefficients.CramerEstimate

/-! Normalize the expansion by the original determinant. The resulting
nonnegative weights sum to one. -/
open Matrix Finset
namespace FiniteJulia
noncomputable section
variable {n : ℕ}

theorem shifted_det_expansion (t : Fin n → ℝ) :
    (shiftedVandermonde t).det =
      ∑ s ∈ (univ : Finset (Fin n)).powerset, (∏ k ∈ s, t k) * (frozen s).det := by
  simp only [det_apply',mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n)).powerset)]
  apply sum_congr rfl
  intro σ _
  let v (k : Fin n) : ℝ := (k.val : ℝ) ^ (σ k).val / ((σ k).val.factorial : ℝ)
  let u (k : Fin n) : ℝ := if (σ k).val = k.val + 1 then -1 else 0
  have hsum (k : Fin n) : shiftedVandermonde t (σ k) k = t k * u k + v k := by
    by_cases h : (σ k).val = k.val + 1 <;> simp [shiftedVandermonde,u,v,h]
    ring
  simp_rw [hsum]
  rw [prod_add,mul_sum]
  apply sum_congr rfl
  intro s hs
  have hs' := mem_powerset.mp hs
  have hp : (∏ k : Fin n, frozen s (σ k) k) =
      (∏ k ∈ s, u k) * ∏ k ∈ univ \ s, v k := by
    rw [← prod_sdiff hs' (f := fun k => frozen s (σ k) k),mul_comm]
    congr 1
    · exact prod_congr rfl fun k hk => by simp [frozen,hk,u]
    · exact prod_congr rfl fun k hk => by simp [frozen,(mem_sdiff.mp hk).2,v]
  rw [hp,prod_mul_distrib]
  ring

theorem realMatrix_det_pos (n : ℕ) : 0 < (realMatrix n).det := by
  rw [realMatrix_eq]
  exact shiftedVandermonde_det_pos _ (fun _ => zero_le_one)

theorem realMatrix_det_sum (n : ℕ) :
    (realMatrix n).det = ∑ s ∈ (univ : Finset (Fin n)).powerset, (frozen s).det := by
  rw [realMatrix_eq,shifted_det_expansion]
  simp

def frozenAverage (n : ℕ) (f : Finset (Fin n) → ℝ) : ℝ :=
  (∑ s ∈ (univ : Finset (Fin n)).powerset, f s * (frozen s).det) / (realMatrix n).det

@[simp] theorem frozenAverage_const (n : ℕ) (c : ℝ) :
    frozenAverage n (fun _ => c) = c := by
  rw [frozenAverage,← mul_sum,← realMatrix_det_sum,mul_div_cancel_right₀ _ (realMatrix_det_pos n).ne']

theorem frozenAverage_mono {f g : Finset (Fin n) → ℝ} (h : ∀ s, f s ≤ g s) :
    frozenAverage n f ≤ frozenAverage n g := by
  apply div_le_div_of_nonneg_right _ (realMatrix_det_pos n).le
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h s) (frozen_det_nonneg _)

theorem frozenAverage_add (f g : Finset (Fin n) → ℝ) :
    frozenAverage n (fun s => f s + g s) = frozenAverage n f + frozenAverage n g := by
  simp only [frozenAverage, add_mul, sum_add_distrib, add_div]

theorem frozenAverage_mul (c : ℝ) (f : Finset (Fin n) → ℝ) :
    frozenAverage n (fun s => c * f s) = c * frozenAverage n f := by
  simp only [frozenAverage, mul_assoc, ← mul_sum, mul_div_assoc]

theorem frozenAverage_nonneg {f : Finset (Fin n) → ℝ} (hf : ∀ s, 0 ≤ f s) :
    0 ≤ frozenAverage n f := by
  simpa only [frozenAverage_const] using
    (frozenAverage_mono (f := fun _ => 0) hf)

theorem frozenAverage_prod (t : Fin n → ℝ) :
    frozenAverage n (fun s => ∏ k ∈ s, t k) =
      (shiftedVandermonde t).det / (realMatrix n).det := by
  rw [shifted_det_expansion]
  rfl

theorem julia_weight_le_average (j : Fin n) (B : Finset (Fin n) → ℝ)
    (hB : ∀ s, 0 ≤ B s)
    (hbound : ∀ s : Finset (Fin n), j ∉ s → (∀ k ∈ s, k.val + 1 < n) →
      |(cardinalNumerator s j).eval 0 - (cardinalNumerator s j).eval (-1)| ≤
        B s * (frozen s).det) :
    |(weights n j : ℝ)| ≤ frozenAverage n B := by
  apply (le_div_iff₀ (realMatrix_det_pos n)).mpr
  apply (julia_weight_le_frozen_sum j B hB hbound).trans
  exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset _ _))
    (fun s _ _ => mul_nonneg (hB s) (frozen_det_nonneg s))

end
end FiniteJulia
