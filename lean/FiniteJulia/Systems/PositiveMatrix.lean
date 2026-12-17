import FiniteJulia.Systems.LinearSystem
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Finset.Piecewise

open scoped BigOperators Matrix
open Set

namespace FiniteJulia

noncomputable section

/-- The factorial-scaled Vandermonde matrix with a weighted subdiagonal subtraction. -/
def shiftedVandermonde {n : ℕ} (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (j.val : ℝ) ^ i.val / (i.val.factorial : ℝ) -
    if i.val = j.val + 1 then t j else 0

private theorem prod_Iio_sub_eq_factorial {n : ℕ} (j : Fin n) :
    ∏ i ∈ Finset.Iio j, ((j.val : ℝ) - i.val) = (j.val.factorial : ℝ) := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  refine Finset.prod_bij' (fun i _ => j.val - i.val - 1)
    (fun k hk => ⟨j.val - k - 1, by have := j.isLt; omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_Iio.mp hi
    apply Finset.mem_range.mpr
    change j.val - i.val - 1 < j.val
    omega
  · intro k hk
    apply Finset.mem_Iio.mpr
    change j.val - k - 1 < j.val
    have := Finset.mem_range.mp hk
    omega
  · intro i hi
    apply Fin.ext
    have := Finset.mem_Iio.mp hi
    change j.val - (j.val - i.val - 1) - 1 = i.val
    omega
  · intro k hk
    have := Finset.mem_range.mp hk
    change j.val - (j.val - k - 1) - 1 = k
    omega
  · intro i hi
    have hlt : i.val < j.val := show i < j from Finset.mem_Iio.mp hi
    have hsub : j.val - i.val - 1 + 1 = j.val - i.val := by omega
    change (j.val : ℝ) - i.val = ↑(j.val - i.val - 1 + 1)
    rw [hsub, Nat.cast_sub hlt.le]

/-- The unshifted factorial-scaled Vandermonde determinant equals one. -/
theorem shiftedVandermonde_det_zero (n : ℕ) :
    (shiftedVandermonde (0 : Fin n → ℝ)).det = 1 := by
  let v : Fin n → ℝ := fun i => i.val
  let d : Fin n → ℝ := fun i => (i.val.factorial : ℝ)
  have hprod : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) = ∏ j : Fin n, d j := by
    rw [Finset.prod_comm' (s' := Finset.Iio) (t' := Finset.univ) (by simp)]
    exact Finset.prod_congr rfl fun j _ => prod_Iio_sub_eq_factorial j
  let M := shiftedVandermonde (0 : Fin n → ℝ)
  have hmatrix : Matrix.diagonal d * M = (Matrix.vandermonde v).transpose := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.vandermonde_apply]
    simp only [M, d, v, shiftedVandermonde, Pi.zero_apply, ite_self, sub_zero]
    have hn : ((i.val.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hdet := congrArg Matrix.det hmatrix
  rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
    Matrix.det_vandermonde, hprod] at hdet
  have hd : (∏ j : Fin n, d j) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun j _ => by dsimp [d]; positivity)
  exact mul_left_cancel₀ hd (hdet.trans (mul_one _).symm)

private theorem continuous_shiftedVandermonde_det {n : ℕ} :
    Continuous (fun t : Fin n → ℝ => (shiftedVandermonde t).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  by_cases hij : i.val = j.val + 1
  · simpa [shiftedVandermonde, hij] using
      (continuous_const.sub (continuous_apply j) :
        Continuous fun t : Fin n → ℝ => (j.val : ℝ) ^ i.val / (i.val.factorial : ℝ) - t j)
  · simp [shiftedVandermonde, hij, continuous_const]

private theorem shiftedVandermonde_det_pos_of_pos {n : ℕ} (t : Fin n → ℝ)
    (ht : ∀ j, 0 < t j) : 0 < (shiftedVandermonde t).det := by
  let f : ℝ → ℝ := fun s => (shiftedVandermonde fun j => s * t j).det
  have hcont : Continuous f := continuous_shiftedVandermonde_det.comp
    (continuous_pi fun j => continuous_id.mul (continuous_const (y := t j)))
  have hf₀ : f 0 = 1 := by simpa [f, zero_mul, ← Pi.zero_def] using
    shiftedVandermonde_det_zero n
  have hf₁ : f 1 = (shiftedVandermonde t).det := by simp [f]
  by_contra! h
  have hzero : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hf₁.symm ▸ h, by rw [hf₀]; norm_num⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn hzero
  have hspos : 0 < s := hs.1.lt_of_ne (fun he => by rw [← he, hf₀] at hs0; norm_num at hs0)
  exact det_ne_zero_of_pos_shift _ _ (fun j => mul_pos hspos (ht j)) (fun _ _ => rfl) hs0

private theorem shiftedVandermonde_det_nonneg {n : ℕ} (t : Fin n → ℝ)
    (ht : ∀ j, 0 ≤ t j) : 0 ≤ (shiftedVandermonde t).det := by
  let f : ℝ → ℝ := fun s => (shiftedVandermonde fun j => t j + s).det
  have hcont : Continuous f := continuous_shiftedVandermonde_det.comp
    (continuous_pi fun j => continuous_const.add continuous_id)
  have hclosed : IsClosed (f ⁻¹' Set.Ici 0) := isClosed_Ici.preimage hcont
  have hsub : Set.Ioi (0 : ℝ) ⊆ f ⁻¹' Set.Ici 0 := fun s hs =>
    (shiftedVandermonde_det_pos_of_pos _ (fun j => add_pos_of_nonneg_of_pos (ht j) hs)).le
  have hmem : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr le_rfl
  have hz : 0 ≤ f 0 := hclosed.closure_subset_iff.mpr hsub hmem
  simpa [f] using hz

private theorem shiftedVandermonde_det_update {n : ℕ} (t : Fin n → ℝ) (j : Fin n) :
    ∃ a b : ℝ, ∀ s : ℝ,
      (shiftedVandermonde (Function.update t j s)).det = a + s * b := by
  let M := shiftedVandermonde (Function.update t j 0)
  let d : Fin n → ℝ := fun i => if i.val = j.val + 1 then -1 else 0
  refine ⟨M.det, (M.updateCol j d).det, fun s => ?_⟩
  have hmatrix : shiftedVandermonde (Function.update t j s) =
      M.updateCol j ((fun i => M i j) + s • d) := by
    ext i k
    by_cases hkj : k = j
    · subst k
      by_cases hij : i.val = j.val + 1 <;>
        simp [Matrix.updateCol_self, shiftedVandermonde, M, d, hij, sub_eq_add_neg]
    · simp [shiftedVandermonde, M, hkj]
  rw [hmatrix, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  congr 1
  congr 1
  ext i k
  by_cases hk : k = j <;> simp [hk]

private theorem shiftedVandermonde_det_le_update {n : ℕ} (t : Fin n → ℝ)
    (ht : ∀ j, 0 ≤ t j) (j : Fin n) (s : ℝ) (hs : t j ≤ s) :
    (shiftedVandermonde t).det ≤ (shiftedVandermonde (Function.update t j s)).det := by
  obtain ⟨a, b, hb⟩ := shiftedVandermonde_det_update t j
  have hnonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ a + r * b := by
    rw [← hb]
    exact shiftedVandermonde_det_nonneg _ (fun k => by
      by_cases hk : k = j
      · subst k
        simpa using hr
      · simpa [Function.update_of_ne hk] using ht k)
  have ha : 0 ≤ a := by simpa using hnonneg 0 le_rfl
  have hb' : 0 ≤ b := by
    by_contra! h
    have hr : 0 ≤ (a + 1) / -b := div_nonneg (by linarith) (by linarith)
    have hmul : (a + 1) / -b * b = -(a + 1) := by
      field_simp [h.ne]
    have hh := hnonneg _ hr
    rw [hmul] at hh
    linarith
  calc
    (shiftedVandermonde t).det = a + t j * b := by simpa using hb (t j)
    _ ≤ a + s * b := add_le_add_left (mul_le_mul_of_nonneg_right hs hb') a
    _ = _ := (hb s).symm

/-- The determinant is monotone in the nonnegative subdiagonal weights. -/
theorem shiftedVandermonde_det_mono {n : ℕ} {u v : Fin n → ℝ}
    (hu : ∀ j, 0 ≤ u j) (h : u ≤ v) :
    (shiftedVandermonde u).det ≤ (shiftedVandermonde v).det := by
  have hv (j : Fin n) : 0 ≤ v j := (hu j).trans (h j)
  have hpiece (s : Finset (Fin n)) :
      (shiftedVandermonde u).det ≤ (shiftedVandermonde (s.piecewise v u)).det := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih =>
      rw [Finset.piecewise_insert]
      apply ih.trans
      exact shiftedVandermonde_det_le_update _ (fun k =>
        by
          by_cases hk : k ∈ s
          · simpa [Finset.piecewise, hk] using hv k
          · simpa [Finset.piecewise, hk] using hu k) j (v j)
        (by simpa [Finset.piecewise, hjs] using h j)
  simpa using hpiece Finset.univ

/-- Every nonnegative subdiagonal weight vector gives a positive determinant. -/
theorem shiftedVandermonde_det_pos {n : ℕ} (t : Fin n → ℝ) (ht : ∀ j, 0 ≤ t j) :
    0 < (shiftedVandermonde t).det := by
  have h := shiftedVandermonde_det_mono (u := 0) (fun _ => le_rfl) ht
  rw [shiftedVandermonde_det_zero] at h
  exact zero_lt_one.trans_le h

/-- The rational truncated Julia matrix has determinant at least one. -/
theorem one_le_linearSystem_det (n : ℕ) : 1 ≤ (linearSystem n).det := by
  have h := shiftedVandermonde_det_mono (n := n) (u := 0) (v := fun _ => 1)
    (fun _ => le_rfl) (fun _ => zero_le_one)
  rw [shiftedVandermonde_det_zero] at h
  have hmatrix : shiftedVandermonde (fun _ : Fin n => 1) =
      (Rat.castHom ℝ).mapMatrix (linearSystem n) := by
    ext i j
    by_cases hij : i.val = j.val + 1 <;> simp [shiftedVandermonde, linearSystem, hij]
  rw [hmatrix, ← RingHom.map_det] at h
  change (1 : ℝ) ≤ ((linearSystem n).det : ℝ) at h
  exact_mod_cast h

end

end FiniteJulia
