import FiniteJulia.Systems.PositiveMatrix

/-! Nonnegative individual summands of the finite Julia determinant. -/

open Matrix
namespace FiniteJulia
noncomputable section
variable {n : ℕ}

/-- Choose pure shifted columns on s and pure Vandermonde columns elsewhere. -/
def frozen (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ∈ s then (if i.val = j.val + 1 then -1 else 0)
    else (j.val : ℝ) ^ i.val / (i.val.factorial : ℝ)

private def partialFreeze (s : Finset (Fin n)) (t : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if j ∈ s then (if i.val = j.val + 1 then -1 else 0) else shiftedVandermonde t i j

private lemma partial_det_update {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s)
    (t : Fin n → ℝ) (x : ℝ) :
    (partialFreeze s (Function.update t j x)).det =
      (partialFreeze s (Function.update t j 0)).det + x * (partialFreeze (insert j s) t).det := by
  let M := partialFreeze s (Function.update t j 0)
  let v (i : Fin n) : ℝ := if i.val = j.val + 1 then -1 else 0
  have h : partialFreeze s (Function.update t j x) =
      M.updateCol j ((fun i => M i j) + x • v) := by
    ext i k
    by_cases hk : k = j
    · subst k
      by_cases hi : i.val = j.val + 1 <;>
        simp [M,partialFreeze,shiftedVandermonde,v,hj,hi,sub_eq_add_neg]
    · simp [M,partialFreeze,shiftedVandermonde,hk]
  have hv : M.updateCol j v = partialFreeze (insert j s) t := by
    ext i k
    by_cases hk : k = j <;> simp [M,v,partialFreeze,shiftedVandermonde,hk]
  rw [h,det_updateCol_add,det_updateCol_smul,hv]
  have hM : M.updateCol j (fun i => M i j) = M := by
    ext i k
    by_cases hk : k = j <;> simp [hk]
  rw [hM]

private lemma partial_det_nonneg (s : Finset (Fin n)) (t : Fin n → ℝ)
    (ht : ∀ j, 0 ≤ t j) : 0 ≤ (partialFreeze s t).det := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have h : partialFreeze ∅ t = shiftedVandermonde t := by ext; simp [partialFreeze]
    rw [h]
    exact (shiftedVandermonde_det_pos t ht).le
  | @insert j s hj ih =>
    let a := (partialFreeze s (Function.update t j 0)).det
    let b := (partialFreeze (insert j s) t).det
    have hx (x : ℝ) (h : 0 ≤ x) : 0 ≤ a + x * b := by
      rw [show a + x * b = _ from (partial_det_update hj t x).symm]
      apply ih
      intro i
      by_cases hi : i = j
      · subst i; simpa using h
      · simpa [Function.update_of_ne hi] using ht i
    have ha : 0 ≤ a := by simpa using hx 0 le_rfl
    change 0 ≤ b
    by_contra! hb
    have hc := hx ((a + 1) / -b) (div_nonneg (by linarith) (by linarith))
    rw [div_neg,neg_mul,div_mul_cancel₀ _ hb.ne] at hc
    linarith

theorem frozen_det_nonneg (s : Finset (Fin n)) : 0 ≤ (frozen s).det := by
  have h : frozen s = partialFreeze s 0 := by
    ext i j
    by_cases h : i.val = j.val + 1 <;> simp [frozen,partialFreeze,shiftedVandermonde,h]
  rw [h]
  exact partial_det_nonneg s _ (fun _ => le_rfl)

private lemma partial_det_le (s : Finset (Fin n)) (t : Fin n → ℝ)
    (ht : ∀ j, 0 ≤ t j) (hu : ∀ j, t j ≤ 1) :
    (partialFreeze s t).det ≤ (shiftedVandermonde (fun _ : Fin n => 1)).det := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have h : partialFreeze ∅ t = shiftedVandermonde t := by ext; simp [partialFreeze]
    rw [h]
    exact shiftedVandermonde_det_mono ht hu
  | @insert j s hj ih =>
    refine le_trans ?_ (ih (Function.update t j 1) ?_ ?_)
    · rw [partial_det_update hj,one_mul]
      apply le_add_of_nonneg_left
      apply partial_det_nonneg
      intro i
      by_cases hi : i = j
      · subst i; simp
      · rw [Function.update_of_ne hi]; exact ht i
    · intro i
      by_cases hi : i = j
      · subst i; simp
      · rw [Function.update_of_ne hi]; exact ht i
    · intro i
      by_cases hi : i = j
      · subst i; simp
      · rw [Function.update_of_ne hi]; exact hu i

theorem frozen_det_le (s : Finset (Fin n)) : (frozen s).det ≤ ((linearSystem n).det : ℝ) := by
  have h : frozen s = partialFreeze s 0 := by
    ext i j
    by_cases h : i.val = j.val + 1 <;> simp [frozen,partialFreeze,shiftedVandermonde,h]
  have hm : shiftedVandermonde (fun _ : Fin n => 1) =
      (Rat.castHom ℝ).mapMatrix (linearSystem n) := by
    ext i j
    by_cases hij : i.val = j.val + 1 <;> simp [shiftedVandermonde, linearSystem, hij]
  rw [h]
  have hd := partial_det_le s 0 (fun _ => le_rfl) (fun _ => zero_le_one)
  rw [hm, ← RingHom.map_det] at hd
  exact hd

end
end FiniteJulia
