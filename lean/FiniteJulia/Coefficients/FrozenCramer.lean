import FiniteJulia.Coefficients.Frozen
import FiniteJulia.Systems.JuliaPolynomials

/-! Exact expansion of Cramer's numerator and denominator over the same
column choices. A selected shift deletes one possible exponent from the
interpolation polynomial of the corresponding cofactor. -/

open Matrix Finset Polynomial
namespace FiniteJulia
noncomputable section
variable {n : ℕ}

abbrev realMatrix (n : ℕ) := (Rat.castHom ℝ).mapMatrix (linearSystem n)

theorem realMatrix_eq (n : ℕ) :
    realMatrix n = shiftedVandermonde (fun _ : Fin n => 1) := by
  ext i j
  by_cases h : i.val = j.val + 1 <;> simp [realMatrix, linearSystem, shiftedVandermonde,h]

/-- Expand all columns except the replaced one. -/
theorem det_replace_expand (j : Fin n) (b : Fin n → ℝ) :
    ((realMatrix n).updateCol j b).det =
      ∑ s ∈ (univ.erase j).powerset, ((frozen s).updateCol j b).det := by
  rw [realMatrix_eq]
  simp only [det_apply']
  rw [sum_comm (s := (univ.erase j).powerset)]
  apply sum_congr rfl
  intro σ _
  rw [← mul_sum]
  congr 1
  let v (k : Fin n) : ℝ := (k.val : ℝ) ^ (σ k).val / ((σ k).val.factorial : ℝ)
  let u (k : Fin n) : ℝ := if (σ k).val = k.val + 1 then -1 else 0
  have hprod (A : Matrix (Fin n) (Fin n) ℝ) :
      (∏ k : Fin n, (A.updateCol j b) (σ k) k) =
        b (σ j) * ∏ k ∈ univ.erase j, A (σ k) k := by
    rw [← mul_prod_erase _ _ (mem_univ j),updateCol_self]
    congr 1
    exact prod_congr rfl fun k hk => updateCol_ne (mem_erase.mp hk).1
  simp only [hprod,← mul_sum]
  congr 1
  have hsum (k : Fin n) :
      shiftedVandermonde (fun _ : Fin n => 1) (σ k) k = u k + v k := by
    by_cases h : (σ k).val = k.val + 1 <;> simp [shiftedVandermonde,u,v,h]
    ring
  simp_rw [hsum]
  rw [prod_add]
  apply sum_congr rfl
  intro s hs
  have hs' := mem_powerset.mp hs
  rw [← prod_sdiff hs' (f := fun k => frozen s (σ k) k),mul_comm]
  congr 1
  · exact prod_congr rfl fun k hk => by simp [frozen,(mem_sdiff.mp hk).2,v]
  · exact prod_congr rfl fun k hk => by simp [frozen,hk,u]

theorem det_expand_le (j : Fin n) :
    (∑ s ∈ (univ.erase j).powerset, (frozen s).det) ≤ (realMatrix n).det := by
  let b (i : Fin n) : ℝ := (j.val : ℝ) ^ i.val / (i.val.factorial : ℝ)
  let t (k : Fin n) : ℝ := if k = j then 0 else 1
  have he : (realMatrix n).updateCol j b = shiftedVandermonde t := by
    rw [realMatrix_eq]
    ext i k
    by_cases h : k = j
    · subst k; simp [shiftedVandermonde,b,t]
    · simp [shiftedVandermonde,t,h]
  have hf : ∀ s ∈ (univ.erase j).powerset, ((frozen s).updateCol j b).det =
      (frozen s).det := by
    intro s hs
    have hj : j ∉ s := fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl
    congr 1
    ext i k
    by_cases h : k = j <;> simp [frozen,b,h,hj]
  rw [← sum_congr rfl hf, ← det_replace_expand,he,realMatrix_eq]
  exact shiftedVandermonde_det_mono (by intro k; by_cases h : k = j <;> simp [t,h])
    (by intro k; by_cases h : k = j <;> simp [t,h])

/-- The determinant obtained by putting the node x at column j. -/
def cardinalNumerator (s : Finset (Fin n)) (j : Fin n) : ℝ[X] :=
  ∑ i : Fin n, monomial i.val ((frozen s).adjugate j i / (i.val.factorial : ℝ))

theorem cardinalNumerator_eval (s : Finset (Fin n)) (j : Fin n) (x : ℝ) :
    (cardinalNumerator s j).eval x =
      ((frozen s).updateCol j (fun i => x ^ i.val / (i.val.factorial : ℝ))).det := by
  rw [← cramer_apply,cramer_eq_adjugate_mulVec]
  simp only [cardinalNumerator,eval_finset_sum,eval_monomial,mulVec,dotProduct]
  exact sum_congr rfl fun _ _ => by ring

theorem cardinalNumerator_node {s : Finset (Fin n)} (j k : Fin n) (hk : k ∉ s) :
    (cardinalNumerator s j).eval (k.val : ℝ) =
      if k = j then (frozen s).det else 0 := by
  rw [cardinalNumerator_eval,← cramer_apply]
  rw [cramer_row_self _ _ k (by intro; simp [frozen,hk]),Pi.single_apply]
  simp only [eq_comm]

theorem cardinalNumerator_forcing (s : Finset (Fin n)) (j : Fin n) :
    ((frozen s).updateCol j (fun i => (forcing n i : ℝ))).det =
      (cardinalNumerator s j).eval 0 - (cardinalNumerator s j).eval (-1) := by
  rw [cardinalNumerator_eval,cardinalNumerator_eval,← cramer_apply,← cramer_apply,
    ← cramer_apply,← Pi.sub_apply,← map_sub]
  apply congrArg (fun v : Fin n → ℝ => (frozen s).cramer v j)
  funext i
  simp only [Pi.sub_apply,forcing]
  push_cast
  by_cases h : i.val = 0
  · simp [h]
  · simp [h,zero_pow h]

theorem omitted_coefficient {s : Finset (Fin n)} {j k : Fin n}
    (hj : j ∉ s) (hk : k ∈ s) (ht : k.val + 1 < n) :
    (cardinalNumerator s j).coeff (k.val + 1) = 0 := by
  let l : Fin n := ⟨k.val + 1,ht⟩
  have hjk : j ≠ k := by rintro rfl; exact hj hk
  have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A j k) (adjugate_mul (frozen s))
  change ((frozen s).adjugate * frozen s) j k = _ at he
  rw [Matrix.mul_apply] at he
  have hu (i : Fin n) : frozen s i k = if i = l then -1 else 0 := by
    simp [frozen,hk,← Fin.val_inj,l]
  simp only [hu,mul_ite,mul_neg,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,
    Matrix.smul_apply, Matrix.one_apply_ne hjk,smul_zero,neg_eq_zero] at he
  change (cardinalNumerator s j).coeff l.val = 0
  simp [cardinalNumerator,finset_sum_coeff,coeff_monomial, Fin.val_inj, he]

/-- The roots contributed by the other pure node columns. -/
def otherNodes (s : Finset (Fin n)) (j : Fin n) : Finset ℕ :=
  ((univ \ s).erase j).image Fin.val

theorem not_mem_otherNodes (s : Finset (Fin n)) (j : Fin n) : j.val ∉ otherNodes s j := by
  simp [otherNodes, Fin.val_inj]

theorem otherNodes_lt (s : Finset (Fin n)) (j : Fin n) :
    ∀ k ∈ otherNodes s j, k < n := by
  intro k hk
  obtain ⟨i,_,rfl⟩ := mem_image.mp hk
  exact i.isLt

theorem cardinalNumerator_zero (s : Finset (Fin n)) (j : Fin n) :
    ∀ k ∈ otherNodes s j, (cardinalNumerator s j).eval (k : ℝ) = 0 := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  obtain ⟨hne,his⟩ := mem_erase.mp hi
  rw [cardinalNumerator_node j i (mem_sdiff.mp his).2, if_neg hne]

/-- The support budget also covers any prescribed row indices not
consumed by the selected shift columns. -/
theorem cardinalNumerator_support_union {s : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ s) (ht : ∀ k ∈ s, k.val + 1 < n) {u : Finset ℕ}
    (hu : u ⊆ range n) (hfree : ∀ k ∈ s, k.val + 1 ∉ u) :
    ((cardinalNumerator s j).support ∪ u).card ≤ (otherNodes s j).card + 1 := by
  let q := cardinalNumerator s j
  let T := s.image (fun k => k.val + 1)
  have hd : Disjoint q.support T := by
    apply disjoint_left.mpr
    intro m hm ht'
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht'
    exact mem_support_iff.mp hm (omitted_coefficient hj hk (ht k hk))
  have he : T.card = s.card := by
    exact card_image_of_injective _ (fun i l hil => Fin.ext (Nat.succ.inj hil))
  have hsub : q.support ∪ T ⊆ range n := by
    intro m hm
    rcases mem_union.mp hm with hq|hT
    · apply mem_range.mpr
      by_contra! h
      apply mem_support_iff.mp hq
      unfold q cardinalNumerator
      rw [finset_sum_coeff]
      apply sum_eq_zero
      intro i _
      rw [coeff_monomial,if_neg (by have := i.isLt; omega)]
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hT
      exact mem_range.mpr (ht k hk)
  have hj' : j ∈ univ \ s := mem_sdiff.mpr ⟨mem_univ _,hj⟩
  have hY : (otherNodes s j).card = (n - s.card) - 1 := by
    rw [otherNodes,card_image_of_injective _ Fin.val_injective,card_erase_of_mem hj',
      card_sdiff_of_subset (subset_univ _), card_univ,Fintype.card_fin]
  have hdu : Disjoint u T := by
    apply disjoint_left.mpr
    intro m hm ht'
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht'
    exact hfree k hk hm
  have hsub' : (q.support ∪ u) ∪ T ⊆ range n :=
    union_subset (union_subset ((Finset.subset_union_left).trans hsub) hu)
      ((Finset.subset_union_right).trans hsub)
  have hle := card_le_card hsub'
  rw [card_range,card_union_of_disjoint (disjoint_union_left.mpr ⟨hd,hdu⟩),he] at hle
  change (q.support ∪ u).card ≤ _
  rw [hY]
  omega

theorem cardinalNumerator_sparse {s : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ s) (ht : ∀ k ∈ s, k.val + 1 < n) :
    (cardinalNumerator s j).support.card + (if 0 ∈ otherNodes s j then 1 else 0)
      ≤ (otherNodes s j).card + 1 := by
  split_ifs with h
  · have hz : 0 ∉ (cardinalNumerator s j).support := by
      rw [mem_support_iff,coeff_zero_eq_eval_zero]
      simpa using cardinalNumerator_zero s j 0 h
    have he := cardinalNumerator_support_union hj ht (u := {0})
      (singleton_subset_iff.mpr (mem_range.mpr (by have := j.isLt; omega)))
      (by simp)
    rwa [union_singleton,card_insert_of_notMem hz] at he
  · simpa using cardinalNumerator_support_union hj ht (u := ∅) (empty_subset _) (by simp)

end
end FiniteJulia
