import FiniteJulia.Coefficients.FrozenBorder
import FiniteJulia.Sparse.SparseCardinal

/-! A lower bound for adjoining a terminal node to a frozen determinant. -/

open Matrix Finset Polynomial
open scoped BigOperators

namespace FiniteJulia

noncomputable section

variable {m : ℕ}

private def borderNumerator (s : Finset (Fin m)) : ℝ[X] :=
  cardinalNumerator (s.map Fin.castSuccEmb) (Fin.last m)

private theorem borderNumerator_natDegree (s : Finset (Fin m)) :
    (borderNumerator s).natDegree ≤ m := by
  unfold borderNumerator cardinalNumerator
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

private theorem borderNumerator_coeff (s : Finset (Fin m)) :
    (borderNumerator s).coeff m = (frozen s).det / (m.factorial : ℝ) := by
  let F := frozen (s.map Fin.castSuccEmb)
  have he (i : Fin (m + 1)) : i.val = m ↔ i = Fin.last m :=
    show i.val = (Fin.last m).val ↔ i = Fin.last m from Fin.val_inj
  have hmatrix : F.submatrix Fin.castSucc Fin.castSucc = frozen s := by
    ext i j
    simp [F, frozen, Finset.mem_map]
  simp only [borderNumerator, cardinalNumerator, finset_sum_coeff, coeff_monomial, he,
    sum_ite_eq', mem_univ, if_true, Fin.val_last]
  change F.adjugate (Fin.last m) (Fin.last m) / (m.factorial : ℝ) = _
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, hmatrix, Fin.val_last,
    ← two_mul, pow_mul]
  norm_num

private theorem border_otherNodes (s : Finset (Fin m)) :
    otherNodes (s.map Fin.castSuccEmb) (Fin.last m) = (univ \ s).image Fin.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    revert hi
    refine Fin.lastCases ?_ (fun j hj => ?_) i
    · simp
    · have hjs := (mem_sdiff.mp (mem_erase.mp hj).2).2
      have hj' : j ∉ s := fun h => hjs (mem_map_of_mem _ h)
      exact mem_image.mpr ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj'⟩, rfl⟩
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hi' : i ∉ s := (mem_sdiff.mp hi).2
    exact mem_image.mpr ⟨i.castSucc, mem_erase.mpr
      ⟨Fin.castSucc_ne_last _, mem_sdiff.mpr ⟨mem_univ _, by simpa using hi'⟩⟩, rfl⟩

private theorem border_factor (s : Finset (Fin m)) :
    ∃ p : ℝ[X], p.natDegree ≤ s.card ∧ (∀ k, 0 ≤ p.coeff k) ∧
      p.coeff s.card = (frozen s).det / (m.factorial : ℝ) ∧
      ∀ t : ℕ, (frozenBorder s t).det =
        p.eval (t : ℝ) * ∏ i ∈ univ \ s, ((t : ℝ) - i.val) := by
  let S := s.map Fin.castSuccEmb
  let Y := otherNodes S (Fin.last m)
  let q := borderNumerator s
  have hlast : Fin.last m ∉ S := by simp [S, Finset.mem_map, Fin.castSucc_ne_last]
  have hproper (k : Fin (m + 1)) (hk : k ∈ S) : k.val + 1 < m + 1 := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hk
    change i.val + 1 < m + 1
    omega
  obtain ⟨p, hp, hsign⟩ := sparse_factor_at_nodes_coeff_sign
    (cardinalNumerator_zero S (Fin.last m)) (cardinalNumerator_sparse hlast hproper)
  change q = p * ∏ k ∈ Y, (X - C (k : ℝ)) at hp
  let P : ℝ[X] := ∏ k ∈ Y, (X - C (k : ℝ))
  have hPm : P.Monic := monic_prod_X_sub_C _ _
  have hPd : P.natDegree = Y.card := natDegree_finset_prod_X_sub_C_eq_card _ _
  have hY : Y.card = m - s.card := by
    dsimp [Y, S]
    rw [border_otherNodes, card_image_of_injective _ Fin.val_injective,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hsc : s.card + Y.card = m := by
    have h := card_le_univ s
    rw [Fintype.card_fin] at h
    omega
  have hqpos : 0 < q.eval (m : ℝ) := by
    change 0 < (cardinalNumerator S (Fin.last m)).eval ((Fin.last m).val : ℝ)
    rw [cardinalNumerator_node (Fin.last m) (Fin.last m) hlast, if_pos rfl]
    exact frozen_det_pos hproper
  have hqne : q ≠ 0 := fun hql => by simp [hql] at hqpos
  have hpne : p ≠ 0 := fun h => hqne (by simp [hp, h])
  have hpd : p.natDegree ≤ s.card := by
    have hd := borderNumerator_natDegree s
    change q.natDegree ≤ m at hd
    rw [show q = p * P from hp, natDegree_mul hpne hPm.ne_zero, hPd] at hd
    omega
  have hpe (t : ℝ) : q.eval t = p.eval t * ∏ k ∈ Y, (t - (k : ℝ)) := by
    rw [hp, eval_mul, eval_prod]
    simp
  have hYlt (k : ℕ) (hk : k ∈ Y) : k < m := by
    change k ∈ otherNodes (s.map Fin.castSuccEmb) (Fin.last m) at hk
    rw [border_otherNodes] at hk
    obtain ⟨i, _, rfl⟩ := mem_image.mp hk
    exact i.isLt
  have hpn : 0 < p.eval (m : ℝ) := by
    have hrootProd : 0 ≤ ∏ k ∈ Y, ((m : ℝ) - k) := prod_nonneg (fun k hk =>
      sub_nonneg.mpr (by exact_mod_cast (hYlt k hk).le))
    rw [hpe] at hqpos
    by_contra! h
    exact (mul_nonpos_of_nonpos_of_nonneg h hrootProd).not_gt hqpos
  have hpl : 0 < p.leadingCoeff := by
    rcases lt_trichotomy p.leadingCoeff 0 with hl | hl | hl
    · have hpnon : p.eval (m : ℝ) ≤ 0 := by
        rw [eval_eq_sum]
        exact sum_nonpos (fun k _ => mul_nonpos_of_nonpos_of_nonneg
          (nonpos_of_mul_nonneg_left (hsign k) hl) (by positivity))
      exact (hpnon.not_gt hpn).elim
    · exact (hpne (leadingCoeff_eq_zero.mp hl)).elim
    · exact hl
  refine ⟨p, hpd, (fun k => nonneg_of_mul_nonneg_left (hsign k) hpl), ?_, ?_⟩
  · rw [← borderNumerator_coeff s]
    change p.coeff s.card = q.coeff m
    conv_rhs => rw [← hsc, show q = p * P from hp,
      coeff_mul_add_eq_of_natDegree_le hpd hPd.le, ← hPd, coeff_natDegree, hPm, mul_one]
  · intro t
    rw [frozenBorder, ← cardinalNumerator_eval]
    change q.eval (t : ℝ) = _
    rw [hpe]
    congr 1
    change (∏ k ∈ otherNodes (s.map Fin.castSuccEmb) (Fin.last m), ((t : ℝ) - k)) = _
    rw [border_otherNodes, prod_image]
    exact fun _ _ _ _ h => Fin.val_injective h

private theorem frozenBorder_empty_det (m t : ℕ) :
    (frozenBorder (∅ : Finset (Fin m)) t).det =
      (∏ i : Fin m, ((t : ℝ) - i.val)) / (m.factorial : ℝ) := by
  obtain ⟨p, hd, _, hc, he⟩ := border_factor (∅ : Finset (Fin m))
  have hnat : p.natDegree = 0 := Nat.eq_zero_of_le_zero hd
  have hf : (frozen (∅ : Finset (Fin m))).det = 1 := by
    have hm : frozen (∅ : Finset (Fin m)) = shiftedVandermonde (0 : Fin m → ℝ) := by
      ext i j
      simp [frozen, shiftedVandermonde]
    rw [hm, shiftedVandermonde_det_zero]
  simp only [card_empty, hf] at hc
  rw [he, sdiff_empty, eq_C_of_natDegree_eq_zero hnat, eval_C, hc]
  ring

/-- Among extensions by an ordered terminal node, the determinant growth is at
least its growth with no frozen columns. -/
theorem frozenBorder_lower (s : Finset (Fin m)) {t : ℕ} (ht : m ≤ t) :
    (frozen s).det * (frozenBorder (∅ : Finset (Fin m)) t).det ≤ (frozenBorder s t).det := by
  obtain ⟨p, _, hp, hc, he⟩ := border_factor s
  have hdiff (i : Fin m) : 0 ≤ (t : ℝ) - i.val :=
    sub_nonneg.mpr (by exact_mod_cast i.isLt.le.trans ht)
  have hprod : (∏ i ∈ s, ((t : ℝ) - i.val)) ≤ (t : ℝ) ^ s.card := by
    simpa only [prod_const] using prod_le_prod (fun i _ => hdiff i)
      (fun i _ => sub_le_self (t : ℝ) (Nat.cast_nonneg i.val))
  have hpe : p.coeff s.card * (t : ℝ) ^ s.card ≤ p.eval (t : ℝ) := by
    rw [eval_eq_sum]
    by_cases hs : s.card ∈ p.support
    · exact single_le_sum (fun k _ => mul_nonneg (hp k) (by positivity)) hs
    · rw [notMem_support_iff.mp hs, zero_mul]
      exact sum_nonneg (fun k _ => mul_nonneg (hp k) (by positivity))
  rw [frozenBorder_empty_det, he]
  have hnonneg := prod_nonneg (fun i (_ : i ∈ univ \ s) => hdiff i)
  have hsplit := prod_sdiff (f := fun i : Fin m => ((t : ℝ) - i.val)) (subset_univ s)
  calc
    _ = (p.coeff s.card * ∏ i ∈ s, ((t : ℝ) - i.val)) *
        ∏ i ∈ univ \ s, ((t : ℝ) - i.val) := by rw [hc, ← hsplit]; ring
    _ ≤ (p.coeff s.card * (t : ℝ) ^ s.card) *
        ∏ i ∈ univ \ s, ((t : ℝ) - i.val) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (hp _)) hnonneg
    _ ≤ _ := mul_le_mul_of_nonneg_right hpe hnonneg

end

end FiniteJulia
