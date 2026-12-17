import FiniteJulia.Sparse.SparseSwap
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Finset Polynomial
open scoped BigOperators

namespace FiniteJulia

noncomputable section

/-- Evaluation on a positive grid determines a polynomial supported on at
most as many specified exponents as there are grid points. -/
private theorem sparse_interp_unique {p q : ℝ[X]} {E : Finset ℕ} {Y : Finset ℝ}
    (hc : E.card ≤ Y.card) (hy : ∀ y ∈ Y, 0 < y)
    (hp : p.support ⊆ E) (hq : q.support ⊆ E)
    (he : ∀ y ∈ Y, p.eval y = q.eval y) : p = q := by
  by_contra hn
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hn
  have hroots : ∀ y ∈ Y, (p - q).eval y = 0 := fun y hy' => by
    rw [eval_sub, he y hy', sub_self]
  have hs : (p - q).support ⊆ E := by
    intro i hi
    by_contra hiE
    have hpi : p.coeff i = 0 := notMem_support_iff.mp (fun hm => hiE (hp hm))
    have hqi : q.coeff i = 0 := notMem_support_iff.mp (fun hm => hiE (hq hm))
    exact (mem_support_iff.mp hi) (by rw [coeff_sub, hpi, hqi, sub_self])
  have hgt := support_card_gt_positive_roots hd Y hy hroots
  exact hgt.not_ge ((card_le_card hs).trans hc)

/-- A polynomial on a specified set of exponents can interpolate arbitrary
values at the same number of distinct positive points. -/
theorem exists_sparse_interp (E : Finset ℕ) (Y : Finset ℝ)
    (hc : E.card = Y.card) (hy : ∀ y ∈ Y, 0 < y) (b : Y → ℝ) :
    ∃ p : ℝ[X], p.support ⊆ E ∧ ∀ y : Y, p.eval (y : ℝ) = b y := by
  classical
  let poly (a : E → ℝ) : ℝ[X] := ∑ i : E, monomial i.val (a i)
  have hcoeff (a : E → ℝ) (i : E) : (poly a).coeff i.val = a i := by
    simp [poly, finset_sum_coeff, coeff_monomial, Subtype.val_inj]
  have hsupp (a : E → ℝ) : (poly a).support ⊆ E := by
    intro i hi
    by_contra hni
    apply mem_support_iff.mp hi
    rw [show poly a = ∑ e : E, monomial e.val (a e) from rfl, finset_sum_coeff]
    apply sum_eq_zero
    intro e _
    have hne : e.val ≠ i := fun he => hni (he ▸ e.property)
    simp [coeff_monomial, hne]
  let A : (E → ℝ) →ₗ[ℝ] (Y → ℝ) := {
    toFun a y := ∑ i : E, a i * (y : ℝ) ^ i.val
    map_add' a a' := by
      funext y
      simp [add_mul, sum_add_distrib]
    map_smul' c a := by
      funext y
      simp [mul_assoc, mul_sum] }
  have heval (a : E → ℝ) (y : Y) : (poly a).eval (y : ℝ) = A a y := by
    change (poly a).eval (y : ℝ) = ∑ i : E, a i * (y : ℝ) ^ i.val
    simp [poly, eval_finset_sum, eval_monomial]
  have hA : Function.Injective A := by
    intro a a' he
    have hpoly : poly a = poly a' := by
      apply sparse_interp_unique hc.le hy (hsupp a) (hsupp a')
      intro y hy'
      rw [heval a ⟨y, hy'⟩, heval a' ⟨y, hy'⟩, he]
    funext i
    simpa only [hcoeff] using congrArg (fun p : ℝ[X] => p.coeff i.val) hpoly
  have hdim : Module.finrank ℝ (E → ℝ) = Module.finrank ℝ (Y → ℝ) := by simpa using hc
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hA b
  exact ⟨poly a, hsupp a, fun y => (heval a y).trans (congrFun ha y)⟩

/-- The interpolant vanishing on `Z` with nonzero value at `j` uses its
entire prescribed exponent set. -/
theorem exists_sparse_root_interpolant {E : Finset ℕ} {Z : Finset ℝ} {j v : ℝ}
    (hc : E.card = Z.card + 1) (hz : ∀ z ∈ Z, 0 < z) (hj : 0 < j)
    (hjZ : j ∉ Z) (hv : v ≠ 0) :
    ∃ p : ℝ[X], p.support = E ∧ (∀ z ∈ Z, p.eval z = 0) ∧ p.eval j = v := by
  classical
  let Y := insert j Z
  have hY : Y.card = E.card := by rw [show Y = insert j Z from rfl, card_insert_of_notMem hjZ, hc]
  have hpos : ∀ y ∈ Y, 0 < y := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hj
    · exact hz y hy
  let b (y : Y) : ℝ := if y.val = j then v else 0
  obtain ⟨p, hpE, hp⟩ := exists_sparse_interp E Y hY.symm hpos b
  have hpZ (z : ℝ) (hz : z ∈ Z) : p.eval z = 0 := by
    have hne : z ≠ j := fun he => hjZ (he ▸ hz)
    simpa [b, hne] using hp ⟨z, mem_insert_of_mem hz⟩
  have hpj : p.eval j = v := by simpa [b] using hp ⟨j, mem_insert_self j Z⟩
  have hpne : p ≠ 0 := fun h => hv (by simpa [h] using hpj.symm)
  have hcard : E.card ≤ p.support.card := by
    rw [hc]
    exact Nat.succ_le_of_lt (support_card_gt_positive_roots hpne Z hz hpZ)
  exact ⟨p, eq_of_subset_of_card_le hpE hcard, hpZ, hpj⟩

/-- To compare two ordered supports, change their exponents in increasing order.
Every mixed support is still strictly increasing. -/
private theorem sparse_ordered_compare
    {p q : ℝ[X]} {Z : Finset ℝ} {j x : ℝ}
    (hx : 0 < x) (hxj : x < j) (hz : ∀ z ∈ Z, 0 < z)
    (hp : ∀ z ∈ Z, p.eval z = 0) (hq : ∀ z ∈ Z, q.eval z = 0)
    (hj : p.eval j = q.eval j) (hn : p.eval j ≠ 0)
    {u v : Fin (Z.card + 1) → ℕ}
    (hu : StrictMono u) (hv : StrictMono v) (huv : u ≤ v)
    (hsu : p.support = univ.image u) (hsv : q.support = univ.image v) :
    |q.eval x| ≤ |p.eval x| := by
  classical
  let N := Z.card + 1
  have hjZ : j ∉ Z := fun hm => hn (hp j hm)
  have hjpos := hx.trans hxj
  let w (m : ℕ) (i : Fin N) := if i.val < m then u i else v i
  let E (m : ℕ) := univ.image (w m)
  have hw (m : ℕ) : StrictMono (w m) := by
    intro a b hab
    by_cases hb : b.val < m
    · have ha : a.val < m := lt_trans hab hb
      simpa [w, ha, hb] using hu hab
    · by_cases ha : a.val < m
      · simpa [w, ha, hb] using (huv a).trans_lt (hv hab)
      · simpa [w, ha, hb] using hv hab
  have hcard (m : ℕ) : (E m).card = N := by
    simp [E, card_image_of_injective _ (hw m).injective]
  choose P hPE hPZ hPj using fun m : ℕ =>
    exists_sparse_root_interpolant (hcard m) hz hjpos hjZ hn
  have huniq {a b : ℝ[X]} {m : ℕ} (ha : a.support ⊆ E m) (hb : b.support ⊆ E m)
      (haZ : ∀ z ∈ Z, a.eval z = 0) (hbZ : ∀ z ∈ Z, b.eval z = 0)
      (hab : a.eval j = b.eval j) : a = b := by
    have hY : (insert j Z).card = N := card_insert_of_notMem hjZ
    have hpos (y : ℝ) (hy : y ∈ insert j Z) : 0 < y := by
      rcases mem_insert.mp hy with rfl | hy
      · exact hjpos
      · exact hz y hy
    apply sparse_interp_unique (le_of_eq ((hcard m).trans hY.symm)) hpos ha hb
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hab
    · rw [haZ _ hy, hbZ _ hy]
  have hstep (m : ℕ) (hm : m < N) : |(P m).eval x| ≤ |(P (m + 1)).eval x| := by
    let i : Fin N := ⟨m, hm⟩
    have hi₁ : w m i = v i := by simp [w, i]
    have hi₂ : w (m + 1) i = u i := by simp [w, i]
    have hsame (a : Fin N) (ha : a ≠ i) : w m a = w (m + 1) a := by
      have hne : a.val ≠ m := fun h => ha (Fin.ext h)
      have hlt : a.val < m ↔ a.val < m + 1 := by omega
      simp [w, hlt]
    by_cases he : u i = v i
    · have hww : w m = w (m + 1) := by
        funext a
        by_cases ha : a = i
        · subst a
          rw [hi₁, hi₂, he]
        · exact hsame a ha
      have hEE : E m = E (m + 1) := congrArg (univ.image) hww
      have hP : P m = P (m + 1) :=
        huniq (hPE m).le (by rw [hPE (m + 1), hEE]) (hPZ m) (hPZ (m + 1))
          ((hPj m).trans (hPj (m + 1)).symm)
      rw [hP]
    · have hnot : v i ∉ E (m + 1) := by
        intro hmem
        obtain ⟨a, _, ha⟩ := mem_image.mp hmem
        by_cases hai : a = i
        · subst a
          exact he (hi₂.symm.trans ha)
        · exact hai ((hw m).injective ((hsame a hai).trans (ha.trans hi₁.symm)))
      have hE : E m = insert (v i) ((E (m + 1)).erase (u i)) := by
        have hmatch : (univ.erase i).image (w m) = (univ.erase i).image (w (m + 1)) :=
          image_congr (fun a ha => hsame a (mem_erase.mp ha).1)
        conv_lhs => rw [show E m = univ.image (w m) from rfl,
          ← insert_erase (mem_univ i), image_insert, hi₁, hmatch]
        rw [image_erase (hw (m + 1)).injective, hi₂]
      apply sparse_swap_below hx hxj hz (hPZ (m + 1)) (hPZ m)
        ((hPj (m + 1)).trans (hPj m).symm) (by rw [hPj]; exact hn)
      · rw [hPE, hcard]
      · rw [hPE]
        exact mem_image.mpr ⟨i, mem_univ i, hi₂⟩
      · exact (huv i).lt_of_ne he
      · rw [hPE]
        exact hnot
      · simpa only [hPE] using hE
  have hchain (m : ℕ) (hm : m ≤ N) : |(P 0).eval x| ≤ |(P m).eval x| := by
    induction m with
    | zero => rfl
    | succ m ih => exact (ih (by omega)).trans (hstep m (by omega))
  have hEq0 : q.support = E 0 := by simpa [E, w] using hsv
  have hwN (i : Fin N) : w N i = u i := if_pos i.isLt
  have hEqN : p.support = E N := by
    change p.support = univ.image (w N)
    rw [show w N = u from funext hwN]
    exact hsu
  have hQ : P 0 = q := huniq (hPE 0).le hEq0.le (hPZ 0) hq ((hPj 0).trans hj)
  have hP : P N = p := huniq (hPE N).le hEqN.le (hPZ N) hp (hPj N)
  simpa only [hQ, hP] using hchain N le_rfl

/-- An evenly spaced support bounds a sparse interpolation polynomial at positive
arguments smaller than the normalization node. -/
theorem sparse_grid_below
    {p q : ℝ[X]} {Z : Finset ℝ} {j x : ℝ} {d : ℕ}
    (hd : 0 < d) (hx : 0 < x) (hxj : x < j) (hz : ∀ z ∈ Z, 0 < z)
    (hp : ∀ z ∈ Z, p.eval z = 0) (hq : ∀ z ∈ Z, q.eval z = 0)
    (hj : p.eval j = q.eval j) (hn : p.eval j ≠ 0)
    (hc : q.support.card ≤ Z.card + 1)
    (hs : p.support ⊆ (range (Z.card + 1)).image (fun i => d * i))
    (hg : ∀ e ∈ q.support, d * (q.support.filter (· < e)).card ≤ e) :
    |q.eval x| ≤ |p.eval x| := by
  let N := Z.card + 1
  let u (i : Fin N) := d * i.val
  have hpne : p ≠ 0 := fun he => hn (by simp [he])
  have hqne : q ≠ 0 := fun he => hn (hj.trans (by simp [he]))
  have hpc : N ≤ p.support.card :=
    Nat.succ_le_of_lt (support_card_gt_positive_roots hpne Z hz hp)
  have hqc : q.support.card = N :=
    le_antisymm hc (Nat.succ_le_of_lt (support_card_gt_positive_roots hqne Z hz hq))
  let v := q.support.orderEmbOfFin hqc
  have hu : StrictMono u := fun _ _ hi => Nat.mul_lt_mul_of_pos_left hi hd
  have huv (i : Fin N) : u i ≤ v i := by
    have hcnt : i.val ≤ (q.support.filter (· < v i)).card := by
      calc
        i.val = ((Iio i).map v.toEmbedding).card := by simp [Fin.card_Iio]
        _ ≤ _ := by
          apply card_le_card
          intro a ha
          obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
          exact mem_filter.mpr ⟨orderEmbOfFin_mem _ _ _, v.strictMono (mem_Iio.mp hb)⟩
    exact (Nat.mul_le_mul_left d hcnt).trans (hg _ (orderEmbOfFin_mem _ _ _))
  have hsubset : p.support ⊆ univ.image u := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := mem_image.mp (hs hi)
    exact mem_image.mpr ⟨⟨k, mem_range.mp hk⟩, mem_univ _, rfl⟩
  have hsu : p.support = univ.image u := by
    apply eq_of_subset_of_card_le hsubset
    simpa [card_image_of_injective _ hu.injective] using hpc
  exact sparse_ordered_compare hx hxj hz hp hq hj hn hu v.strictMono huv hsu
    (image_orderEmbOfFin_univ _ _).symm

/-- Iterating the single-swap inequality compares an ordered sparse support to
the evenly spaced grid below it. -/
theorem sparse_grid
    {p q : ℝ[X]} {Z : Finset ℝ} {j x : ℝ} {d : ℕ}
    (hd : 0 < d) (hx : 0 < x) (hxj : x < j) (hz : ∀ z ∈ Z, x < z)
    (hp : ∀ z ∈ Z, p.eval z = 0) (hq : ∀ z ∈ Z, q.eval z = 0)
    (hj : p.eval j = q.eval j) (hn : p.eval j ≠ 0)
    (hc : q.support.card ≤ Z.card + 1)
    (hs : p.support ⊆ (range (Z.card + 1)).image (fun i => d * i))
    (hg : ∀ e ∈ q.support, d * (q.support.filter (· < e)).card ≤ e) :
    |q.eval x| ≤ |p.eval x| :=
  sparse_grid_below hd hx hxj (fun z hz' => hx.trans (hz z hz')) hp hq hj hn hc hs hg

end

end FiniteJulia
