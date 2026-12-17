import FiniteJulia.Coefficients.FrozenCompression
import FiniteJulia.Coefficients.PrefixCost
import FiniteJulia.Coefficients.PrefixProduct

/-! Prefixes with few shifts have exponentially small total determinant
weight, uniformly in the size of the remaining system. -/

open Finset
open scoped Classical
namespace FiniteJulia
noncomputable section

private theorem prefix_exponents {m c : ℕ} (hm : 64 ≤ m) (hc : 32*c < m) :
    3*m + m^2/128 + 6*m*c ≤ (m-1)^2 / 4 := by
  have h₁ := Nat.mul_le_mul_left m hm
  have h₂ := Nat.mul_le_mul_left m hc.le
  have h₃ : m-1+1 = m := by omega
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  have h₄ := Nat.div_mul_le_self (m^2) 128
  nlinarith [congrArg (fun x : ℕ => x^2) h₃]

private theorem rare_prefix_gain {m n : ℕ} (hm : 64 ≤ m) (h : m < n)
    {u : Finset (Fin m)} (hu : (2:ℝ)^((m-1)^2/4) ≤ (2:ℝ)^m * (frozen u).det)
    (s : Finset (Fin n)) (hs : rarePrefix s m) :
    (2:ℝ)^(2*m + m^2/128) * (frozen s).det ≤ (frozen (s ∪ u.map (Fin.castLEEmb h.le))).det := by
  let c := prefixCount s m
  have hc := prefix_exponents hm hs.1
  have hcost := prefix_cost h s u hs.2
  let v := u.map (Fin.castLEEmb h.le)
  change (frozen u).det * (frozen s).det ≤ 64^(m*c) * (frozen (s ∪ v)).det at hcost
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(m + 6*m*c))
  calc
    _ = 2^(3*m + m^2/128 + 6*m*c) * (frozen s).det := by
      rw [← mul_assoc,← pow_add,show m + 6*m*c + (2*m + m^2/128) = 3*m + m^2/128 + 6*m*c by omega]
    _ ≤ (2^m * (frozen u).det) * (frozen s).det :=
      mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc).trans hu) (frozen_det_nonneg _)
    _ ≤ 2^m * (64^(m*c) * (frozen (s ∪ v)).det) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = _ := by
      rw [show (64:ℝ) = 2^6 by norm_num,← pow_mul,← mul_assoc,← pow_add,Nat.mul_assoc]

def rareMass (n m : ℕ) : ℝ :=
  frozenAverage n (fun s => if rarePrefix s m then 1 else 0)

theorem rareMass_le_one (n m : ℕ) : rareMass n m ≤ 1 := by
  refine (frozenAverage_mono (g := fun _ => 1) ?_).trans_eq (frozenAverage_const n 1)
  intro s
  split <;> norm_num

/-- A quantitative lower density result for the shifts. The last prefix
index is required to be unshifted, but the suffix is arbitrary. -/
theorem rareMass_gaussian {m n : ℕ} (hm : 64 ≤ m) (h : m < n) :
    rareMass n m ≤ 1 / (2:ℝ)^(m + m^2/128) := by
  obtain ⟨u, hu⟩ := frozen_exists_large m
  let v := u.map (Fin.castLEEmb h.le)
  let A := (univ : Finset (Fin n)).powerset
  let w (s : Finset (Fin n)) : ℝ := (if rarePrefix s m then 1 else 0) * (frozen s).det
  have hsum : (2:ℝ)^(2*m + m^2/128) * (∑ s ∈ A, w s) ≤ 2^m * (realMatrix n).det := by
    rw [mul_sum]
    have hv : v.card ≤ m := by simpa [v] using card_le_univ u
    apply le_trans _ ((frozen_sum_union_le v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hv) (realMatrix_det_pos n).le))
    apply sum_le_sum
    intro s _
    by_cases hs : rarePrefix s m
    · simpa only [w, if_pos hs, one_mul] using rare_prefix_gain hm h hu s hs
    · simp only [w, if_neg hs, zero_mul,mul_zero]
      exact frozen_det_nonneg _
  change ((∑ s ∈ A, w s) / (realMatrix n).det) ≤ _
  rw [div_le_div_iff₀ (realMatrix_det_pos n) (by positivity),one_mul,mul_comm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^m)
  rwa [← mul_assoc,← pow_add,← add_assoc,← two_mul]

theorem rareMass_le {m n : ℕ} (hm : 64 ≤ m) (h : m < n) :
    rareMass n m ≤ 1 / (2:ℝ)^m := by
  exact (rareMass_gaussian hm h).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)))

end
end FiniteJulia
