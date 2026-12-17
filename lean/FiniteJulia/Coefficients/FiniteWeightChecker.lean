import FiniteJulia.Systems.JuliaPolynomials

/-!
# Exact certificates for weighted Julia-coefficient bounds

A certificate supplies a common positive denominator and integer numerators.
Multiplying row `i` of the linear system by `i!` checks the solution using
integer arithmetic. Multiplying the weighted inequality by the denominator
and `8^n` likewise keeps its check over the integers.
-/

open Matrix
open scoped BigOperators

namespace FiniteJulia

/-- The rational sum of absolute Julia coefficients weighted at radius `11/8`. -/
noncomputable def weightedJuliaCoeffSum (n : ℕ) : ℚ :=
  1 + ∑ j : Fin n, |weights n j| * (11 / 8 : ℚ) ^ (j.val + 1)

namespace FiniteCertificate

private def entry (i j : ℕ) : ℤ :=
  (j : ℤ)^i - if i = j + 1 then (i.factorial : ℤ) else 0

private def right (i : ℕ) : ℤ := (if i = 0 then 1 else 0) - (-1 : ℤ)^i

private def weightedTerm (n j : ℕ) (c : ℤ) : ℤ :=
  |c| * 11 ^ (j + 1) * 8 ^ (n - (j + 1))

private def weightedTail (n : ℕ) (c : List ℤ) : ℤ :=
  (List.ofFn fun j : Fin n => weightedTerm n j.val (c[j.val]?.getD 0)).sum

/-- The value read from the integer witness, with a single rational division. -/
def certifiedSum (n : ℕ) (d : ℤ) (c : List ℤ) : ℚ :=
  1 + (weightedTail n c : ℚ) / ((d : ℚ) * 8 ^ n)

/-- Verify the factorial-scaled rows for a candidate rational solution. -/
def checkRows (n : ℕ) (d : ℤ) (c : List ℤ) : Bool :=
  (List.finRange n).all fun i =>
    (List.ofFn fun j : Fin n => entry i.val j.val * c[j.val]?.getD 0).sum ==
      right i.val * d

/-- Verify the denominator is positive and the cross-multiplied bound holds. -/
def checkBound (n : ℕ) (d : ℤ) (c : List ℤ) : Bool :=
  decide (0 < d) && decide (weightedTail n c < 3 * d * 8 ^ n)

/-- A verified integer solution gives the exact weighted coefficient sum. -/
theorem sum_eq {n : ℕ} {d : ℤ} {c : List ℤ}
    (hrow : checkRows n d c = true) (hd : 0 < d) :
    weightedJuliaCoeffSum n = certifiedSum n d c := by
  rw [checkRows, List.all_eq_true] at hrow
  let c' (j : Fin n) := c[j.val]?.getD 0
  let a (j : Fin n) : ℚ := (c' j : ℚ) / d
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have he (i j : Fin n) :
      (entry i.val j.val : ℚ) = (i.val.factorial : ℚ) * linearSystem n i j := by
    have hf : (i.val.factorial : ℚ) ≠ 0 := by positivity
    by_cases hij : i.val = j.val + 1 <;> simp [entry, linearSystem, hij] <;>
      field_simp
  have hr (i : Fin n) :
      (right i.val : ℚ) = (i.val.factorial : ℚ) * forcing n i := by
    have hf : (i.val.factorial : ℚ) ≠ 0 := by positivity
    by_cases hi : i.val = 0 <;> simp [right, forcing, hi]
    field_simp
  have hsystem : linearSystem n *ᵥ a = forcing n := by
    funext i
    have hh := hrow i (List.mem_finRange i)
    simp only [beq_iff_eq, List.sum_ofFn] at hh
    have hhq := congrArg (fun z : ℤ => (z : ℚ)) hh
    push_cast at hhq
    simp_rw [he, hr] at hhq
    have hf : (0 : ℚ) < (i.val.factorial : ℚ) := by positivity
    have hhq' : (i.val.factorial : ℚ) * (∑ j : Fin n, linearSystem n i j * (c' j : ℚ)) =
        (i.val.factorial : ℚ) * (forcing n i * d) := by
      rw [Finset.mul_sum]
      simpa only [mul_assoc] using hhq
    change (∑ j : Fin n, linearSystem n i j * ((c' j : ℚ) / d)) = forcing n i
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, mul_left_cancel₀ hf.ne' hhq']
    exact mul_div_cancel_right₀ _ hdq.ne'
  have hweights : weights n = a := by
    rw [weights, ← hsystem, mulVec_mulVec,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (linearSystem_det_ne_zero n)), one_mulVec]
  rw [weightedJuliaCoeffSum, hweights, certifiedSum]
  congr 1
  have hpos : 0 < (d : ℚ) * 8^n := by positivity
  have hterm (j : Fin n) : |a j| * (11/8 : ℚ)^(j.val+1) * ((d : ℚ) * 8^n) =
      (weightedTerm n j.val (c' j) : ℚ) := by
    have hp : (8 : ℚ)^n = 8^(j.val+1) * 8^(n-(j.val+1)) := by
      rw [← pow_add]
      congr 1
      have := j.isLt
      omega
    rw [show a j = (c' j : ℚ) / d from rfl, abs_div, abs_of_pos hdq, div_pow, hp]
    simp only [weightedTerm, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_abs]
    field_simp
  apply (eq_div_iff hpos.ne').mpr
  simp only [Finset.sum_mul, weightedTail, List.sum_ofFn, Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => hterm j

/-- Acceptance of the two integer checks certifies the weighted rational bound. -/
theorem sound {n : ℕ} {d : ℤ} {c : List ℤ}
    (hrow : checkRows n d c = true) (hbound : checkBound n d c = true) :
    1 + ∑ j : Fin n, |weights n j| * (11/8 : ℚ)^(j.val+1) < 4 := by
  simp only [checkBound, Bool.and_eq_true, decide_eq_true_eq] at hbound
  obtain ⟨hd, hbound⟩ := hbound
  change weightedJuliaCoeffSum n < 4
  rw [sum_eq hrow hd, certifiedSum]
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hpos : 0 < (d : ℚ) * 8 ^ n := by positivity
  have hcast := (Int.cast_lt (R := ℚ)).mpr hbound
  push_cast at hcast
  have hdiv : (weightedTail n c : ℚ) / ((d : ℚ) * 8 ^ n) < 3 :=
    (div_lt_iff₀ hpos).mpr (by simpa only [mul_assoc] using hcast)
  linarith

/-- Transfer the rational tail bound to the full sum of complex coefficient norms. -/
theorem coeff_norm_sum {n : ℕ}
    (h : 1 + ∑ j : Fin n, |weights n j| * (11/8 : ℚ)^(j.val+1) < 4) :
    ∑ j ∈ Finset.range (n + 1), ‖(juliaPoly n).coeff j‖ * (11/8 : ℝ)^j < 4 := by
  have hr := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at hr
  rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range, add_comm]
  have hzero : (juliaPoly n).coeff 0 = 1 := by
    simp [Polynomial.coeff_zero_eq_eval_zero, juliaPoly]
  simp only [hzero, norm_one, pow_zero, mul_one]
  have htail (j : Fin n) : (juliaPoly n).coeff (j.val + 1) = (weights n j : ℂ) :=
    fromTail_coeff _ j
  simp_rw [htail, Complex.norm_ratCast]
  exact hr

end FiniteCertificate

end FiniteJulia
