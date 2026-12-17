import FiniteJulia.Sparse.PivotGrid
import FiniteJulia.Sparse.SparseLift
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Data.Nat.Dist

/-! Bounding a pivot coefficient by the corresponding power-grid cardinal polynomial. -/

open Polynomial Finset
open scoped BigOperators

namespace FiniteJulia

noncomputable section

private theorem support_rank {E : Finset ℕ} {r : ℕ} (hc : E.card = r) (i : Fin r) :
    (E.filter (· < E.orderEmbOfFin hc i)).card = i.val := by
  let w := E.orderEmbOfFin hc
  have h : (Iio i).map w.toEmbedding = E.filter (· < w i) := by
    ext k
    constructor
    · intro hk
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hk
      exact mem_filter.mpr ⟨orderEmbOfFin_mem _ _ _, w.strictMono (mem_Iio.mp hl)⟩
    · intro hk
      obtain ⟨hk, hlt⟩ := mem_filter.mp hk
      rw [← image_orderEmbOfFin_univ E hc] at hk
      obtain ⟨l, _, rfl⟩ := mem_image.mp hk
      exact mem_map.mpr ⟨l, mem_Iio.mpr (w.strictMono.lt_iff_lt.mp hlt), rfl⟩
  change (E.filter (· < w i)).card = i.val
  rw [← h, card_map, Fin.card_Iio]

private theorem plus_product_coeff_nonneg {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (hc : ∀ k ∈ S, 0 ≤ c k) (r : ℕ) : 0 ≤ (∏ k ∈ S, (X + C (c k))).coeff r := by
  classical
  induction S using Finset.induction_on generalizing r with
  | empty => by_cases h : r = 0 <;> simp [coeff_one, h]
  | @insert k S hk ih =>
    rw [prod_insert hk, coeff_mul]
    apply sum_nonneg
    intro a _
    rw [coeff_add, coeff_X, coeff_C]
    exact mul_nonneg (add_nonneg (by split_ifs <;> positivity)
      (by split_ifs <;> first | exact hc k (mem_insert_self _ _) | positivity))
      (ih (fun k' hk' => hc k' (mem_insert_of_mem hk')) _)

private theorem coeff_root_product_bound {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (hc : ∀ k ∈ S, 0 ≤ c k) {r : ℕ} (hr : r ≤ S.card) {x : ℝ} (hx : 0 ≤ x) :
    |(∏ k ∈ S, (X - C (c k))).coeff r| * x ^ r ≤ ∏ k ∈ S, (x + c k) := by
  let A : ℝ[X] := ∏ k ∈ S, (X + C (c k))
  let M := S.val.map c
  have hM : M.card = S.card := Multiset.card_map _ _
  have hrM : r ≤ M.card := hM.symm ▸ hr
  have hplus : A.coeff r = M.esymm (M.card - r) := by
    change (S.val.map (fun k => X + C (c k))).prod.coeff r = _
    simpa only [M, Multiset.map_map, Function.comp_apply] using
      Multiset.prod_X_add_C_coeff M hrM
  have hminus : (∏ k ∈ S, (X - C (c k))).coeff r =
      (-1) ^ (M.card - r) * M.esymm (M.card - r) := by
    change (S.val.map (fun k => X - C (c k))).prod.coeff r = _
    simpa only [M, Multiset.map_map, Function.comp_apply] using
      Multiset.prod_X_sub_C_coeff M hrM
  rw [hminus, ← hplus, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (plus_product_coeff_nonneg S c hc r)]
  have hA : A.eval x = ∏ k ∈ S, (x + c k) := by simp [A, eval_prod]
  rw [← hA, eval_eq_sum]
  change A.coeff r * x ^ r ≤ ∑ k ∈ A.support, A.coeff k * x ^ k
  have hnonneg (k : ℕ) : 0 ≤ A.coeff k * x ^ k :=
    mul_nonneg (plus_product_coeff_nonneg S c hc k) (pow_nonneg hx k)
  by_cases h : r ∈ A.support
  · exact single_le_sum (fun k _ => hnonneg k) h
  · rw [notMem_support_iff.mp h, zero_mul]
    exact sum_nonneg (fun k _ => hnonneg k)

/-- A gap on both sides of a pivot bounds its normalized coefficient by the
product for the corresponding evenly spaced lift. -/
theorem sparse_pivot_bound {q : ℝ[X]} {Y : Finset ℕ} {j e : ℕ}
    (hj : 0 < j) (hnot : j ∉ Y) (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : q.support.card + (if 0 ∈ Y then 1 else 0) ≤ Y.card + 1) (he : e ∈ q.support)
    (hg : ∀ f ∈ q.support, 33 * Nat.dist (q.support.filter (· < e)).card
      (q.support.filter (· < f)).card ≤ 32 * Nat.dist e f) :
    |q.coeff e| * (j : ℝ) ^ e ≤ |q.eval (j : ℝ)| *
      ∏ k ∈ Y.erase 0, (((k : ℝ) ^ (33 / 32 : ℝ) + (j : ℝ) ^ (33 / 32 : ℝ)) /
        |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|) := by
  let Z := (Y.erase 0).image root32
  let J := root32 j
  have hJpos : 0 < J := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) _
  have hZ : Z.card = (Y.erase 0).card := card_image_of_injective _ root32_strictMono.injective
  have hZpos (z : ℝ) (hz : z ∈ Z) : 0 < z := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (ne_of_mem_erase hk))) _
  have hJZ : J ∉ Z := fun h => by
    obtain ⟨k, hk, hkj⟩ := mem_image.mp h
    exact hnot (root32_strictMono.injective hkj ▸ mem_of_mem_erase hk)
  have hcard : q.support.card ≤ Z.card + 1 := by
    rw [hZ]
    by_cases h : 0 ∈ Y
    · rw [if_pos h] at hs
      have hpos : 0 < Y.card := card_pos.mpr ⟨0, h⟩
      rw [card_erase_of_mem h]
      omega
    · simpa [h, erase_eq_of_notMem h] using hs
  let Q₀ := lifted 32 0 q
  have hQ₀roots (z : ℝ) (hz : z ∈ Z) : Q₀.eval z = 0 := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    rw [lifted_eval, root32_pow32, hr k (mem_of_mem_erase hk), mul_zero]
  have hQ₀nonzero : Q₀ ≠ 0 := by
    rw [← support_nonempty, lifted_support _ _ (by decide)]
    exact (show q.support.Nonempty from ⟨e, he⟩).map
  have hQ₀card : Q₀.support.card = q.support.card := by
    rw [lifted_support _ _ (by decide), card_map]
  have hc : q.support.card = Z.card + 1 := by
    apply le_antisymm hcard
    have h := support_card_gt_positive_roots hQ₀nonzero Z hZpos hQ₀roots
    rw [hQ₀card] at h
    omega
  have hQ₀J : Q₀.eval J ≠ 0 := by
    intro h
    have hz (z) (hz : z ∈ insert J Z) : 0 < z :=
      (mem_insert.mp hz).elim (fun hz => hz ▸ hJpos) (hZpos z)
    have hroot (z) (hz : z ∈ insert J Z) : Q₀.eval z = 0 :=
      (mem_insert.mp hz).elim (fun hz => hz ▸ h) (hQ₀roots z)
    have hh := support_card_gt_positive_roots hQ₀nonzero _ hz hroot
    rw [card_insert_of_notMem hJZ, hQ₀card, hc] at hh
    exact hh.false
  let w := q.support.orderEmbOfFin hc
  have hiS : e ∈ Finset.univ.image w := by
    rw [image_orderEmbOfFin_univ]
    exact he
  obtain ⟨i, _, hi⟩ := mem_image.mp hiS
  change w i = e at hi
  let B := 33 * i.val
  let Q := lifted 32 B q
  let u (k : Fin (Z.card + 1)) := 32 * e + 33 * k.val
  let v (k : Fin (Z.card + 1)) := 32 * w k + B
  have hvi : v i = u i := by simp [u, v, hi, B]
  have hu : StrictMono u := fun _ _ h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (by decide)) _
  have hv : StrictMono v := fun _ _ h =>
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (w.strictMono h) (by decide)) _
  have hQv : Q.support = Finset.univ.image v := by
    rw [lifted_support _ _ (by decide), ← image_orderEmbOfFin_univ q.support hc,
      map_eq_image, image_image]
    rfl
  have rank_eq (k : Fin (Z.card + 1)) :
      (q.support.filter (· < w k)).card = k.val := support_rank hc k
  have hleft (k : Fin (Z.card + 1)) (hk : k < i) : v k ≤ u k := by
    have hw := w.strictMono hk
    have hh := hg (w k) (orderEmbOfFin_mem _ _ _)
    rw [← hi, rank_eq i, rank_eq k, Nat.dist_eq_sub_of_le_right hk.le,
      Nat.dist_eq_sub_of_le_right hw.le] at hh
    change 32 * w k + 33 * i.val ≤ 32 * e + 33 * k.val
    omega
  have hright (k : Fin (Z.card + 1)) (hk : k > i) : u k ≤ v k := by
    have hw := w.strictMono hk
    have hh := hg (w k) (orderEmbOfFin_mem _ _ _)
    rw [← hi, rank_eq i, rank_eq k, Nat.dist_eq_sub_of_le hk.le, Nat.dist_eq_sub_of_le hw.le] at hh
    change 32 * e + 33 * k.val ≤ 32 * w k + 33 * i.val
    omega
  have hQroots (z : ℝ) (hz : z ∈ Z) : Q.eval z = 0 := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    rw [lifted_eval, root32_pow32, hr k (mem_of_mem_erase hk), mul_zero]
  have hqJ : q.eval (j : ℝ) ≠ 0 := by
    change (lifted 32 0 q).eval (root32 j) ≠ 0 at hQ₀J
    simpa only [lifted_eval, pow_zero, one_mul, root32_pow32] using hQ₀J
  have hQJ : Q.eval J ≠ 0 := by
    rw [lifted_eval, show J ^ (32 : ℕ) = (j : ℝ) from root32_pow32 j]
    exact mul_ne_zero (pow_ne_zero _ hJpos.ne') hqJ
  let c (k : ℕ) := (k : ℝ) ^ (33 / 32 : ℝ)
  let R : ℝ[X] := ∏ k ∈ Y.erase 0, (X - C (c k))
  let P₀ := lifted 33 (32 * e) R
  have hReval (x : ℝ) : R.eval x = ∏ k ∈ Y.erase 0, (x - c k) := by
    simp [R, eval_prod]
  have hRden : R.eval (J ^ 33) ≠ 0 := by
    rw [hReval, show J ^ (33 : ℕ) = c j from root32_pow33 j]
    apply prod_ne_zero_iff.mpr
    intro k hk
    apply sub_ne_zero.mpr
    intro hh
    have hinj : Set.InjOn (fun y : ℝ => y ^ (33 / 32 : ℝ)) (Set.Ici 0) :=
      (Real.strictMonoOn_rpow_Ici_of_exponent_pos (by norm_num : (0 : ℝ) < 33 / 32)).injOn
    have hEq : (j : ℝ) = (k : ℝ) := hinj (Set.mem_Ici.mpr (Nat.cast_nonneg j))
      (Set.mem_Ici.mpr (Nat.cast_nonneg k)) hh
    exact hnot ((show j = k by exact_mod_cast hEq).symm ▸ mem_of_mem_erase hk)
  have hP₀J : P₀.eval J ≠ 0 := by
    rw [lifted_eval]
    exact mul_ne_zero (pow_ne_zero _ hJpos.ne') hRden
  let A := Q.eval J / P₀.eval J
  let P := C A * P₀
  have hPJ : P.eval J = Q.eval J := by
    simp [P, A, div_mul_cancel₀ _ hP₀J]
  have hProots (z : ℝ) (hz : z ∈ Z) : P.eval z = 0 := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    have h : P₀.eval (root32 k) = 0 := by
      rw [lifted_eval, root32_pow33, hReval, prod_eq_zero hk (sub_self _), mul_zero]
    rw [eval_mul, h, mul_zero]
  have hRdeg : R.natDegree = Z.card := by
    rw [hZ]
    exact natDegree_finset_prod_X_sub_C_eq_card _ _
  have hPu : P.support = Finset.univ.image u := by
    apply eq_of_subset_of_card_le
    · intro k hk
      have hk' : k ∈ P₀.support := mem_support_iff.mpr (fun hh =>
        (mem_support_iff.mp hk) (by simp [P, coeff_C_mul, hh]))
      rw [lifted_support _ _ (by decide)] at hk'
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hk'
      have hlt : l < Z.card + 1 := Nat.lt_succ_of_le ((le_natDegree_of_mem_supp _ hl).trans_eq hRdeg)
      exact mem_image.mpr ⟨⟨l, hlt⟩, mem_univ _, by simp [u, exponentLift, Nat.add_comm]⟩
    · have hPnonzero : P ≠ 0 := fun h => hQJ (by simp [← hPJ, h])
      have hh := support_card_gt_positive_roots hPnonzero _ hZpos hProots
      simpa [card_image_of_injective _ hu.injective] using hh
  have hcompare := sparse_pivot_grid hJpos hZpos hProots hQroots hPJ
    (hPJ.symm ▸ hQJ) hu hv hPu hQv i hvi hleft hright
  have hcoeQ : Q.coeff (u i) = q.coeff e := by
    rw [← hvi]
    change (lifted 32 B q).coeff (32 * w i + B) = q.coeff e
    rw [lifted_coeff _ _ (by decide), hi]
  have hcoeP : P.coeff (u i) = A * R.coeff i.val := by
    rw [coeff_C_mul]
    change A * P₀.coeff (32 * e + 33 * i.val) = _
    rw [Nat.add_comm (32 * e), lifted_coeff _ _ (by decide)]
  have hpower32 : J ^ (32 * e) = (j : ℝ) ^ e := by
    rw [pow_mul, show J ^ (32 : ℕ) = (j : ℝ) from root32_pow32 j]
  have hpower33 : (J ^ (33 : ℕ)) ^ i.val = J ^ B := by rw [← pow_mul]
  have hA : |A| = J ^ B * |q.eval (j : ℝ)| / (J ^ (32 * e) * |R.eval (J ^ 33)|) := by
    dsimp only [A]
    rw [abs_div, lifted_eval, lifted_eval, show J ^ (32 : ℕ) = (j : ℝ) from root32_pow32 j,
      abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hJpos.le _), abs_of_nonneg (pow_nonneg hJpos.le _)]
  have hb := coeff_root_product_bound (Y.erase 0) c
    (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _) (Nat.le_of_lt_succ i.isLt |>.trans_eq hZ)
    (pow_nonneg hJpos.le (33 : ℕ))
  change |R.coeff i.val| * (J ^ (33 : ℕ)) ^ i.val ≤ _ at hb
  rw [hcoeQ, hcoeP, abs_mul] at hcompare
  calc
    _ ≤ (|A| * |R.coeff i.val|) * (j : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right hcompare (pow_nonneg (Nat.cast_nonneg _) _)
    _ = |q.eval (j : ℝ)| * (|R.coeff i.val| * (J ^ (33 : ℕ)) ^ i.val) / |R.eval (J ^ 33)| := by
      rw [hA, ← hpower32, hpower33]
      field_simp [pow_ne_zero _ hJpos.ne', abs_ne_zero.mpr hRden]
    _ ≤ |q.eval (j : ℝ)| * (∏ k ∈ Y.erase 0, (J ^ 33 + c k)) / |R.eval (J ^ 33)| :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by
      rw [hReval, abs_prod, mul_div_assoc, ← prod_div_distrib,
        show J ^ (33 : ℕ) = (j : ℝ) ^ (33 / 32 : ℝ) from root32_pow33 j]
      congr 1
      apply prod_congr rfl
      intro k _
      rw [add_comm, abs_sub_comm]

end

end FiniteJulia
