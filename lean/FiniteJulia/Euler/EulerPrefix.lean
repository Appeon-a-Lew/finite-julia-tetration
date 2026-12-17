import FiniteJulia.Sparse.SparseGrid

/-! Extending the Euler moment estimate to moments on a larger finite node set. -/

open Finset Polynomial
open scoped BigOperators

namespace FiniteJulia

noncomputable section

/-- An Euler moment estimate for a sufficiently small positive node set. -/
def EulerMomentBound : Prop :=
  ∀ {J E : Finset ℕ} {u : ℕ} {c : ℕ → ℝ},
    u ∈ J → (∀ j ∈ J, u ≤ j) → 0 < u → J.card ≤ E.card + 1 →
      (∀ e ∈ E, ∑ j ∈ J, c j * (j : ℝ) ^ e = 0) →
      ∀ {x : ℝ}, 0 < x → x < 1 → |∑ j ∈ J, c j * x ^ j| ≤ |c u| * x ^ u

private theorem order_rank {J : Finset ℕ} (i : Fin J.card) :
    (J.filter (· < J.orderEmbOfFin rfl i)).card = i.val := by
  let w := J.orderEmbOfFin rfl
  have he : (Iio i).map w.toEmbedding = J.filter (· < w i) := by
    ext j
    constructor
    · intro hj
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hj
      exact mem_filter.mpr ⟨orderEmbOfFin_mem _ _ _, w.strictMono (mem_Iio.mp hk)⟩
    · intro hj
      obtain ⟨hj, hk⟩ := mem_filter.mp hj
      rw [← image_orderEmbOfFin_univ J rfl] at hj
      obtain ⟨l, _, rfl⟩ := mem_image.mp hj
      exact mem_map.mpr ⟨l, mem_Iio.mpr (w.strictMono.lt_iff_lt.mp hk), rfl⟩
  change (J.filter (· < w i)).card = i.val
  rw [← he, card_map, Fin.card_Iio]

/-- The final segment in the ordering of a finite set has the expected cardinality. -/
theorem tail_card (J : Finset ℕ) (t : ℕ) :
    (J.filter (fun j => t ≤ (J.filter (· < j)).card)).card = J.card - t := by
  let w := J.orderEmbOfFin rfl
  let S : Finset (Fin J.card) := univ.filter (fun i => t ≤ i.val)
  have he : S.map w.toEmbedding = J.filter (fun j => t ≤ (J.filter (· < j)).card) := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      refine mem_filter.mpr ⟨orderEmbOfFin_mem _ _ _, ?_⟩
      change t ≤ (J.filter (· < J.orderEmbOfFin rfl i)).card
      rw [order_rank]
      exact (mem_filter.mp hi).2
    · intro hj
      obtain ⟨hj, hk⟩ := mem_filter.mp hj
      rw [← image_orderEmbOfFin_univ J rfl] at hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by rwa [order_rank] at hk⟩, rfl⟩
  rw [← he, card_map]
  by_cases ht : t < J.card
  · have hS : S = Ici ⟨t, ht⟩ := by
      ext i
      simp [S, Fin.le_def]
    rw [hS, Fin.card_Ici]
  · have hS : S = ∅ := by
      ext i
      simp [S, show ¬t ≤ i.val by have := i.isLt; omega]
    rw [hS, card_empty]
    omega

/-- Sparse interpolation on a set of distinct positive natural nodes. -/
theorem exists_nat_interp (E K : Finset ℕ) (hc : E.card = K.card)
    (hk : ∀ k ∈ K, 0 < k) (b : K → ℝ) :
    ∃ p : ℝ[X], p.support ⊆ E ∧ ∀ k : K, p.eval (k.val : ℝ) = b k := by
  let R := K.image (fun k : ℕ => (k : ℝ))
  have hRcard : R.card = K.card := card_image_of_injective _ Nat.cast_injective
  have hpos (z : ℝ) (hz : z ∈ R) : 0 < z := by
    obtain ⟨k, h, rfl⟩ := mem_image.mp hz
    exact_mod_cast hk k h
  let f (k : K) : R := ⟨(k.val : ℝ), mem_image_of_mem _ k.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact Nat.cast_injective (congrArg Subtype.val hab)
    · intro z
      obtain ⟨k, hkm, he⟩ := mem_image.mp z.property
      exact ⟨⟨k, hkm⟩, Subtype.ext he⟩
  let eqv := Equiv.ofBijective f hf
  obtain ⟨p, hp, hval⟩ := exists_sparse_interp E R (hc.trans hRcard.symm) hpos
    (fun z => b (eqv.symm z))
  refine ⟨p, hp, fun k => ?_⟩
  simpa only [Equiv.symm_apply_apply] using hval (eqv k)

/-- A sparse polynomial is determined by its values on enough positive natural nodes. -/
theorem nat_interp_eq {p q : ℝ[X]} {E K : Finset ℕ} (hc : E.card ≤ K.card)
    (hk : ∀ k ∈ K, 0 < k) (hp : p.support ⊆ E) (hq : q.support ⊆ E)
    (he : ∀ k ∈ K, p.eval (k : ℝ) = q.eval (k : ℝ)) : p = q := by
  by_contra hn
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hn
  let R := K.image (fun k : ℕ => (k : ℝ))
  have hRcard : R.card = K.card := card_image_of_injective _ Nat.cast_injective
  have hpos (z : ℝ) (hz : z ∈ R) : 0 < z := by
    obtain ⟨k, h, rfl⟩ := mem_image.mp hz
    exact_mod_cast hk k h
  have hzero (z : ℝ) (hz : z ∈ R) : (p - q).eval z = 0 := by
    obtain ⟨k, h, rfl⟩ := mem_image.mp hz
    rw [eval_sub, he k h, sub_self]
  have hs : (p - q).support ⊆ E := by
    intro e hev
    by_contra heE
    have hpe : p.coeff e = 0 := notMem_support_iff.mp (fun h => heE (hp h))
    have hqe : q.coeff e = 0 := notMem_support_iff.mp (fun h => heE (hq h))
    exact mem_support_iff.mp hev (by rw [coeff_sub, hpe, hqe, sub_self])
  have h := support_card_gt_positive_roots hd R hpos hzero
  exact h.not_ge ((card_le_card hs).trans (hc.trans_eq hRcard.symm))

/-- For a larger node set, only the nodes preceding the last group of size
equal to the number of moment constraints enter the Euler bound. -/
theorem euler_prefix_bound (h : EulerMomentBound) {J E : Finset ℕ} {c : ℕ → ℝ}
    (hpos : ∀ j ∈ J, 0 < j) (hm : ∀ e ∈ E, ∑ j ∈ J, c j * (j : ℝ) ^ e = 0)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    |∑ j ∈ J, c j * x ^ j| ≤
      ∑ j ∈ J, if (J.filter (· < j)).card + E.card < J.card then |c j| else 0 := by
  classical
  let t := J.card - E.card
  let K := J.filter (fun j => t ≤ (J.filter (· < j)).card)
  have hK : K ⊆ J := filter_subset _ _
  have hcard : K.card = J.card - t := tail_card J t
  obtain ⟨G, hGE, hGK⟩ := exists_subset_card_eq (s := E)
    (show K.card ≤ E.card by rw [hcard]; dsimp [t]; omega)
  have hKpos (j : ℕ) (hj : j ∈ K) : 0 < j := hpos j (hK hj)
  let b (k : K) : ℝ := x ^ k.val
  obtain ⟨p, hp, hpval⟩ := exists_nat_interp G K hGK hKpos b
  choose L hLsupp hL using fun k : K =>
    exists_nat_interp G K hGK hKpos (fun l => if l = k then (1 : ℝ) else 0)
  have hrepr (r : ℝ[X]) (hR : r.support ⊆ G) (j : ℕ) :
      r.eval (j : ℝ) = ∑ k : K, (L k).eval (j : ℝ) * r.eval (k.val : ℝ) := by
    let A := ∑ k : K, C (r.eval (k.val : ℝ)) * L k
    have hA : A.support ⊆ G := by
      intro e he
      by_contra heG
      apply mem_support_iff.mp he
      simp only [A, finset_sum_coeff, coeff_C_mul]
      exact sum_eq_zero fun k _ => by
        rw [notMem_support_iff.mp (fun h => heG (hLsupp k h)), mul_zero]
    have heq : r = A := by
      apply nat_interp_eq hGK.le hKpos hR hA
      intro k hk
      have hh (z : K) : (L z).eval (k : ℝ) = if (⟨k, hk⟩ : K) = z then 1 else 0 :=
        hL z ⟨k, hk⟩
      simp only [A, eval_finset_sum, eval_mul, eval_C, hh, mul_ite, mul_one, mul_zero]
      simp only [sum_ite_eq, mem_univ, if_true]
    calc
      _ = A.eval (j : ℝ) := by rw [← heq]
      _ = _ := by
        simp only [A, eval_finset_sum, eval_mul, eval_C]
        exact sum_congr rfl fun _ _ => mul_comm _ _
  have herr (j : ℕ) (hj : j ∈ J) (hjK : j ∉ K) : |x ^ j - p.eval (j : ℝ)| ≤ 1 := by
    let w (k : ℕ) : ℝ := if hk : k ∈ K then -(L ⟨k, hk⟩).eval (j : ℝ) else 1
    have hmin (k : ℕ) (hk : k ∈ insert j K) : j ≤ k := by
      rcases mem_insert.mp hk with rfl | hm
      · rfl
      by_contra! hlt
      have hle : (J.filter (· < k)).card ≤ (J.filter (· < j)).card :=
        card_le_card (fun l hl => mem_filter.mpr ⟨(mem_filter.mp hl).1, (mem_filter.mp hl).2.trans hlt⟩)
      have htj := (mem_filter.mp hm).2.trans hle
      exact hjK (mem_filter.mpr ⟨hj, htj⟩)
    have hsum (g : ℕ → ℝ) : ∑ k ∈ insert j K, w k * g k =
        g j - ∑ k : K, (L k).eval (j : ℝ) * g k.val := by
      rw [sum_insert hjK]
      simp only [w, dif_neg hjK, one_mul, sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_attach K]
      simp [neg_mul, sum_neg_distrib]
    have hG (e : ℕ) (he : e ∈ G) :
        ∑ k ∈ insert j K, w k * (k : ℝ) ^ e = 0 := by
      rw [hsum]
      have hh := hrepr (X ^ e) (by rw [support_X_pow one_ne_zero]; exact singleton_subset_iff.mpr he) j
      simp only [eval_X_pow] at hh
      exact sub_eq_zero.mpr hh
    have hh := h (J := insert j K) (E := G) (u := j) (c := w)
      (mem_insert_self _ _) hmin (hpos j hj)
      (by rw [card_insert_of_notMem hjK, hGK]) hG hx hx1
    rw [hsum, show w j = 1 by simp [w, hjK], abs_one, one_mul] at hh
    have hval := hrepr p hp j
    simp only [hpval, b] at hval
    rw [← hval] at hh
    exact hh.trans (pow_le_one₀ hx.le hx1.le)
  have hzero : ∑ j ∈ J, c j * p.eval (j : ℝ) = 0 := by
    simp only [eval_eq_sum, Polynomial.sum_def, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro e he
    calc
      _ = p.coeff e * ∑ j ∈ J, c j * (j : ℝ) ^ e := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hm e (hGE (hp he)), mul_zero]
  have hdiff : ∑ j ∈ J, c j * x ^ j = ∑ j ∈ J, c j * (x ^ j - p.eval (j : ℝ)) := by
    simp only [mul_sub, sum_sub_distrib, hzero, sub_zero]
  rw [hdiff]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  by_cases hjK : j ∈ K
  · have he := hpval ⟨j, hjK⟩
    change p.eval (j : ℝ) = x ^ j at he
    rw [he, sub_self, mul_zero, abs_zero]
    split <;> positivity
  · have hlt : (J.filter (· < j)).card + E.card < J.card := by
      have hlt : (J.filter (· < j)).card < t :=
        lt_of_not_ge (fun h => hjK (mem_filter.mpr ⟨hj, h⟩))
      dsimp [t] at hlt
      omega
    rw [if_pos hlt, abs_mul]
    exact (mul_le_mul_of_nonneg_left (herr j hj hjK) (abs_nonneg _)).trans_eq (mul_one _)

end

end FiniteJulia
