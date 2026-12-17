import FiniteJulia.Coefficients.FrozenCramer
import FiniteJulia.Sparse.SparseMonotone

/-! Positivity of frozen determinants and signs of their mixed cofactors. -/

open Matrix Finset Polynomial

namespace FiniteJulia

noncomputable section

variable {n : ℕ}

private def frozenAt (s : Finset (Fin n)) (z : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ∈ s then (if i.val = j.val + 1 then -1 else 0)
    else (z j) ^ i.val / (i.val.factorial : ℝ)

private theorem frozenAt_nat (s : Finset (Fin n)) :
    frozenAt s (fun j => (j.val : ℝ)) = frozen s := rfl

private theorem frozenAt_det_ne_zero (s : Finset (Fin n)) (z : Fin n → ℝ)
    (ht : ∀ k ∈ s, k.val + 1 < n)
    (hz : ∀ k ∉ s, 0 ≤ z k)
    (hinj : Set.InjOn z {k | k ∉ s}) :
    (frozenAt s z).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  let p : ℝ[X] := ∑ i : Fin n, monomial i.val (v i / (i.val.factorial : ℝ))
  have hcoeff (i : Fin n) : p.coeff i.val = v i / (i.val.factorial : ℝ) := by
    simp [p, finset_sum_coeff, coeff_monomial, Fin.val_inj]
  have hp : p ≠ 0 := by
    intro hp
    apply hv
    funext i
    have he := hcoeff i
    rw [hp, coeff_zero] at he
    exact (div_eq_zero_iff.mp he.symm).resolve_right (by positivity)
  let T := s.image (fun k => k.val + 1)
  let Z := (Finset.univ \ s).image z
  have hroots : ∀ x ∈ Z, p.eval x = 0 := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    have hh := congr_fun hvM k
    simp only [p, eval_finset_sum, eval_monomial]
    simp only [Matrix.vecMul, dotProduct, frozenAt, if_neg (mem_sdiff.mp hk).2,
      Pi.zero_apply] at hh
    convert hh using 1
    exact sum_congr rfl fun _ _ => by ring
  have hZnonneg : ∀ x ∈ Z, 0 ≤ x := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    exact hz k (mem_sdiff.mp hk).2
  have hTsupp : Disjoint p.support T := by
    apply disjoint_left.mpr
    intro d hd' hTd
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hTd
    let i : Fin n := ⟨k.val + 1, ht k hk⟩
    have he (l : Fin n) : l.val = k.val + 1 ↔ l = i :=
      show l.val = i.val ↔ l = i from Fin.val_inj
    have hh := congr_fun hvM k
    have hzv : v i = 0 := by
      simpa [Matrix.vecMul, dotProduct, frozenAt, hk, he, mul_ite] using hh
    exact (mem_support_iff.mp hd') (by change p.coeff i.val = 0; rw [hcoeff, hzv, zero_div])
  have hprange : p.support ⊆ range n := by
    intro d hd'
    apply mem_range.mpr
    by_contra! h
    apply mem_support_iff.mp hd'
    unfold p
    rw [finset_sum_coeff]
    apply sum_eq_zero
    intro i _
    rw [coeff_monomial, if_neg (by have := i.isLt; omega)]
  have hTrange : T ⊆ range n := by
    intro d hd'
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hd'
    exact mem_range.mpr (ht k hk)
  have hTc : T.card = s.card :=
    card_image_of_injective _ (fun i l h => Fin.ext (Nat.succ.inj h))
  have hZc : Z.card = n - s.card := by
    dsimp [Z]
    rw [card_image_of_injOn (fun i hi j hj h => hinj (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2 h),
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hbudget (A : Finset ℕ) (hArange : A ⊆ range n) (hAT : Disjoint A T) : A.card ≤ Z.card := by
    have hb := card_le_card (union_subset hArange hTrange)
    rw [card_union_of_disjoint hAT, card_range, hTc] at hb
    rw [hZc]
    omega
  have hc := support_card_gt_positive_roots hp (Z.erase 0)
    (fun x hx => lt_of_le_of_ne (hZnonneg _ (mem_of_mem_erase hx)) (ne_of_mem_erase hx).symm)
    (fun x hx => hroots x (mem_of_mem_erase hx))
  by_cases h0 : (0 : ℝ) ∈ Z
  -- A root at zero forces the constant coefficient to vanish, consuming the free zero row.
  · have hq0 : 0 ∉ p.support := by
      rw [mem_support_iff, coeff_zero_eq_eval_zero, hroots 0 h0]
      simp
    have hn : 0 < n := by
      obtain ⟨i, _, _⟩ := mem_image.mp h0
      exact Nat.zero_lt_of_lt i.isLt
    have hT0 : 0 ∉ T := by simp [T]
    have hh := hbudget (insert 0 p.support)
      (insert_subset (mem_range.mpr hn) hprange)
      (disjoint_insert_left.mpr ⟨hT0, hTsupp⟩)
    rw [card_insert_of_notMem hq0] at hh
    have hzpos := card_pos.mpr ⟨0, h0⟩
    rw [card_erase_of_mem h0] at hc
    omega
  · rw [erase_eq_of_notMem h0] at hc
    exact hc.not_ge (hbudget _ hprange hTsupp)

/-- Freezing proper subdiagonal columns leaves a strictly positive determinant. -/
theorem frozen_det_pos {s : Finset (Fin n)} (ht : ∀ k ∈ s, k.val + 1 < n) :
    0 < (frozen s).det := by
  apply (frozen_det_nonneg s).lt_of_ne
  symm
  rw [← frozenAt_nat]
  exact frozenAt_det_ne_zero s _ ht (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ _ _ h => Fin.ext (Nat.cast_injective h))

private theorem frozenAt_det_pos (s : Finset (Fin n)) (z : Fin n → ℝ)
    (ht : ∀ k ∈ s, k.val + 1 < n)
    (hz : ∀ k ∉ s, 0 ≤ z k)
    (hmono : StrictMonoOn z {k | k ∉ s}) :
    0 < (frozenAt s z).det := by
  let a (t : ℝ) (k : Fin n) := (1 - t) * (k.val : ℝ) + t * z k
  let f (t : ℝ) := (frozenAt s (a t)).det
  have hcont : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    by_cases hj : j ∈ s
    · simpa [frozenAt, hj] using continuous_const (y := (if i.val = j.val + 1 then -1 else 0 : ℝ))
    · simp only [frozenAt, if_neg hj, a]
      fun_prop
  have hf0 : f 0 = (frozen s).det := by simp [f, a, frozenAt_nat]
  have hf1 : f 1 = (frozenAt s z).det := by simp [f, a]
  by_contra! hn
  obtain ⟨t, ht01, ht0⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hf1.symm ▸ hn, hf0.symm ▸ (frozen_det_pos ht).le⟩)
  have htN : ∀ k ∉ s, 0 ≤ a t k := fun k hk => add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht01.2) (Nat.cast_nonneg _)) (mul_nonneg ht01.1 (hz k hk))
  have htMono : StrictMonoOn (a t) {k | k ∉ s} := by
    intro i hi j hj hij
    have hijR : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
    have hzlt := hmono hi hj hij
    by_cases h : t = 0
    · simpa [h, a] using hijR
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left hijR.le (sub_nonneg.mpr ht01.2))
        (mul_lt_mul_of_pos_left hzlt (lt_of_le_of_ne ht01.1 (Ne.symm h)))
  exact frozenAt_det_ne_zero s _ ht htN htMono.injOn ht0

private theorem exists_compare_perm (s : Finset (Fin n)) {j k : Fin n}
    (hj : j ∉ s) (hk : k ∉ s) :
    ∃ σ : Equiv.Perm (Fin n), σ k = j ∧
      (∀ l ∈ s, σ l = l) ∧
      StrictMonoOn σ {l | l ∉ insert k s} ∧
      (∀ l, l ∈ insert k s ↔ σ l ∈ insert j s) := by
  let A := univ \ insert k s
  let B := univ \ insert j s
  have hAB : A.card = B.card := by
    simp [A, B, card_sdiff_of_subset (subset_univ _), card_insert_of_notMem, hj, hk]
  -- Match the pure columns in increasing order and use the swap on frozen columns.
  let eo : A ≃o B := (A.orderIsoOfFin rfl).symm.trans (B.orderIsoOfFin hAB.symm)
  have hp (l : Fin n) : l ∈ insert k s ↔ Equiv.swap k j l ∈ insert j s := by
    by_cases h : l = k
    · subst l
      simp
    · by_cases h' : l = j
      · subst l
        simp [h, Ne.symm h, hj, hk]
      · simp [Equiv.swap_apply_of_ne_of_ne h h', h, h']
  let es := Equiv.subtypeEquiv (Equiv.swap k j) hp
  let el : {l // l ∉ insert k s} ≃ A := Equiv.subtypeEquivRight (by simp [A])
  let er : {l // l ∉ insert j s} ≃ B := Equiv.subtypeEquivRight (by simp [B])
  let ef := el.trans (eo.toEquiv.trans er.symm)
  let σ := Equiv.subtypeCongr es ef
  have hσ₁ (l : Fin n) (hl : l ∈ insert k s) : σ l = Equiv.swap k j l := by
    simp [σ, Equiv.subtypeCongr, Equiv.sumCompl_apply_symm_of_pos _ _ hl, es]
  have hσ₂ (l : Fin n) (hl : l ∉ insert k s) : σ l = ef ⟨l, hl⟩ := by
    simp [σ, Equiv.subtypeCongr, Equiv.sumCompl_apply_symm_of_neg _ _ hl]
  refine ⟨σ, by simp [hσ₁ k (mem_insert_self _ _)], ?_, ?_, ?_⟩
  · intro l hl
    have hlk : l ≠ k := fun h => hk (h ▸ hl)
    have hlj : l ≠ j := fun h => hj (h ▸ hl)
    rw [hσ₁ _ (mem_insert_of_mem hl), Equiv.swap_apply_of_ne_of_ne hlk hlj]
  · intro l hl m hm hlt
    have hl' : l ∉ insert k s := hl
    have hm' : m ∉ insert k s := hm
    rw [hσ₂ _ hl', hσ₂ _ hm']
    exact eo.strictMono (show el ⟨l, hl'⟩ < el ⟨m, hm'⟩ from hlt)
  · intro l
    by_cases hl : l ∈ insert k s
    · rw [hσ₁ _ hl]
      exact hp l
    · rw [hσ₂ _ hl]
      exact iff_of_false hl (ef ⟨l, hl⟩).property

/-- The pure subdiagonal column associated with a node index. -/
def frozenShiftColumn (k : Fin n) (i : Fin n) : ℝ :=
  if i.val = k.val + 1 then -1 else 0

private theorem perm_sign_mul_mixed_det_pos {s : Finset (Fin n)} {j k : Fin n}
    (hj : j ∉ s) (hk : k.val + 1 < n) (ht : ∀ l ∈ s, l.val + 1 < n)
    (σ : Equiv.Perm (Fin n)) (hσk : σ k = j)
    (hσs : ∀ l ∈ s, σ l = l)
    (hmono : StrictMonoOn σ {l | l ∉ insert k s})
    (hσmem : ∀ l, l ∈ insert k s ↔ σ l ∈ insert j s) :
    0 < ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((frozen s).updateCol j (frozenShiftColumn k)).det := by
  let z (l : Fin n) := ((σ l).val : ℝ)
  have hm : ((frozen s).updateCol j (frozenShiftColumn k)).submatrix id σ =
      frozenAt (insert k s) z := by
    ext i l
    simp only [submatrix_apply, id_eq]
    by_cases hl : l = k
    · subst l
      simp [hσk, frozenAt, frozenShiftColumn]
    · by_cases hs : l ∈ s
      · have hn : l ≠ j := fun h => hj (h ▸ hs)
        simp [hσs l hs, hn, frozen, frozenAt, hs]
      · have hl' : l ∉ insert k s := by simp [hl, hs]
        have hσl := (not_congr (hσmem l)).mp hl'
        have hσj : σ l ≠ j := fun h => hσl (h ▸ mem_insert_self _ _)
        have hσns : σ l ∉ s := fun h => hσl (mem_insert_of_mem h)
        simp [frozenAt, frozen, hσj, hσns, hl', z]
  rw [← Matrix.det_permute' σ, hm]
  refine frozenAt_det_pos _ _ (fun l hl => ?_) (fun _ _ => Nat.cast_nonneg _) ?_
  · rcases mem_insert.mp hl with rfl | hl
    · exact hk
    · exact ht _ hl
  · intro i hi j hj hij
    change ((σ i).val : ℝ) < ((σ j).val : ℝ)
    exact_mod_cast (show (σ i).val < (σ j).val from hmono hi hj hij)

/-- The determinant with a pure shift replacing a column is a scaled numerator coefficient. -/
theorem frozen_updateCol_shift_det (s : Finset (Fin n)) (j k : Fin n)
    (hk : k.val + 1 < n) :
    ((frozen s).updateCol j (frozenShiftColumn k)).det =
      -(((k.val + 1).factorial : ℕ) : ℝ) * (cardinalNumerator s j).coeff (k.val + 1) := by
  let r : Fin n := ⟨k.val + 1, hk⟩
  have he (i : Fin n) : i.val = k.val + 1 ↔ i = r :=
    show i.val = r.val ↔ i = r from Fin.val_inj
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  simp only [Matrix.mulVec, dotProduct, frozenShiftColumn, he, mul_ite, mul_neg, mul_one,
    mul_zero, sum_ite_eq', mem_univ, if_true]
  have hc : (cardinalNumerator s j).coeff r.val =
      (frozen s).adjugate j r / (r.val.factorial : ℝ) := by
    simp [cardinalNumerator, finset_sum_coeff, coeff_monomial, Fin.val_inj]
  change -(frozen s).adjugate j r =
    -(r.val.factorial : ℝ) * (cardinalNumerator s j).coeff r.val
  rw [hc]
  have hn : (r.val.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Exchanging the roles of two pure columns preserves the sign of the associated
shifted numerator coefficients. -/
theorem cardinalNumerator_cross_coeff_mul_nonneg {s : Finset (Fin n)} {j k : Fin n}
    (ht : ∀ l ∈ s, l.val + 1 < n)
    (hj : j ∉ s) (hk : k ∉ s) (hjt : j.val + 1 < n) (hkt : k.val + 1 < n) :
    0 ≤ (cardinalNumerator s j).coeff (k.val + 1) *
      (cardinalNumerator s k).coeff (j.val + 1) := by
  obtain ⟨σ, hσk, hσs, hmono, hmem⟩ := exists_compare_perm s hj hk
  have hs' (l : Fin n) (hl : l ∈ s) : σ.symm l = l := by
    rw [← hσs l hl, Equiv.symm_apply_apply, hσs l hl]
  have hmem' (l : Fin n) : l ∈ insert j s ↔ σ.symm l ∈ insert k s := by
    simpa using (hmem (σ.symm l)).symm
  have hmono' : StrictMonoOn σ.symm {l | l ∉ insert j s} := by
    intro a ha b hb hab
    by_contra! h
    have ha' := (not_congr (hmem' a)).mp ha
    have hb' := (not_congr (hmem' b)).mp hb
    exact hab.not_ge (by simpa using hmono.monotoneOn hb' ha' h)
  have h₁ := perm_sign_mul_mixed_det_pos hj hkt ht σ hσk hσs hmono hmem
  have h₂ := perm_sign_mul_mixed_det_pos hk hjt ht σ.symm
    (by rw [← hσk, Equiv.symm_apply_apply]) hs' hmono' hmem'
  rw [Equiv.Perm.sign_symm] at h₂
  rw [frozen_updateCol_shift_det s j k hkt] at h₁
  rw [frozen_updateCol_shift_det s k j hjt] at h₂
  have hp := mul_pos h₁ h₂
  by_contra! h
  have haux : 0 ≤ (((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2) *
      ((k.val + 1).factorial * (j.val + 1).factorial : ℝ) := by positivity
  have hn := mul_nonpos_of_nonneg_of_nonpos haux h.le
  apply (not_le_of_gt hp)
  convert hn using 1
  ring

end

end FiniteJulia
