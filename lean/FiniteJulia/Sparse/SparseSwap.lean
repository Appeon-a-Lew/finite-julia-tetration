import FiniteJulia.Sparse.SparseMonotone
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Order.Interval.Finset.Fin

/-! Replacing one exponent by a larger exponent in a saturated interpolation problem. -/

open Polynomial Finset
open scoped BigOperators

namespace FiniteJulia

noncomputable section

private def rootFactors (Z : Finset ℝ) : ℝ[X] :=
  ∏ z ∈ Z, (X - C z)

private theorem rootFactors_eval (Z : Finset ℝ) (x : ℝ) :
    (rootFactors Z).eval x = ∏ z ∈ Z, (x - z) := by
  simp [rootFactors, eval_prod]

private theorem rootFactors_eval_ne_zero {Z : Finset ℝ} {x : ℝ} (hx : x ∉ Z) :
    (rootFactors Z).eval x ≠ 0 := by
  rw [rootFactors_eval]
  exact prod_ne_zero_iff.mpr (fun z hz => sub_ne_zero.mpr (fun h => hx (h ▸ hz)))

private theorem factor_lift_alternation {p : ℝ[X]} {Z : Finset ℝ}
    (hpos : ∀ z ∈ Z, 0 < z) (hroot : ∀ z ∈ Z, p.eval z = 0) :
    ∃ a : ℝ[X], p = a * rootFactors Z ∧
      ∀ k, AlternatingCoefficients a k → Nonempty (AlternatingCoefficients p (k + Z.card)) := by
  induction Z using Finset.induction_on generalizing p with
  | empty =>
    exact ⟨p, by simp [rootFactors], fun _ h => by simpa using (Nonempty.intro h)⟩
  | @insert z Z hz ih =>
    obtain ⟨b, hb⟩ := dvd_iff_isRoot.mpr (hroot z (mem_insert_self _ _))
    rw [mul_comm] at hb
    have hbroot (y : ℝ) (hy : y ∈ Z) : b.eval y = 0 := by
      have h := hroot _ (mem_insert_of_mem hy)
      rw [hb, eval_mul, eval_sub, eval_X, eval_C] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (fun he => hz (he ▸ hy)))
    obtain ⟨a, ha, hlift⟩ := ih (fun y hy => hpos y (mem_insert_of_mem hy)) hbroot
    refine ⟨a, ?_, fun k h => ?_⟩
    · rw [hb, ha]
      simp only [rootFactors, prod_insert hz]
      ac_rfl
    · obtain ⟨h'⟩ := hlift k h
      rw [hb, card_insert_of_notMem hz, ← Nat.add_assoc]
      exact ⟨h'.mul_X_sub_C (hpos z (mem_insert_self _ _))⟩

private def altSingleton {p : ℝ[X]} (hp : p ≠ 0) : AlternatingCoefficients p 0 where
  index := fun _ => p.natDegree
  increasing := Fin.strictMono_iff_lt_succ.mpr Fin.elim0
  nonzero := fun _ => leadingCoeff_ne_zero.mpr hp
  opposite := Fin.elim0
  last := rfl

private def altOppositeLeading {p : ℝ[X]} {t : ℕ} (h : p.coeff t * p.leadingCoeff < 0) :
    AlternatingCoefficients p 1 := by
  have ht : p.coeff t ≠ 0 := fun hz => by simp [hz] at h
  have hl : p.leadingCoeff ≠ 0 := fun hz => by simp [hz] at h
  have hlt : t < p.natDegree := (le_natDegree_of_ne_zero ht).lt_of_ne (fun he => by
    rw [he] at h
    exact (mul_self_nonneg _).not_gt h)
  refine ⟨Fin.cons t (fun _ => p.natDegree), ?_, ?_, ?_, rfl⟩
  · exact Fin.strictMono_iff_lt_succ.mpr (fun i => by
      have hi : i = 0 := Subsingleton.elim _ _
      simpa [hi] using hlt)
  · exact fun i => Fin.cases ht (fun _ => hl) i
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact h

private def altEmbedding {p : ℝ[X]} {k : ℕ} (h : AlternatingCoefficients p k) :
    Fin (k + 1) ↪ ℕ := ⟨h.index, h.increasing.injective⟩

private theorem alt_map_subset {p : ℝ[X]} {k : ℕ} (h : AlternatingCoefficients p k) :
    Finset.univ.map (altEmbedding h) ⊆ p.support :=
  fun _ hm => by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hm
    exact mem_support_iff.mpr (h.nonzero i)

private theorem alt_map_eq {p : ℝ[X]} {k : ℕ} (h : AlternatingCoefficients p k)
    (hc : p.support.card = k + 1) :
    Finset.univ.map (altEmbedding h) = p.support := by
  apply eq_of_subset_of_card_le (alt_map_subset h)
  simp [hc]

private theorem alt_rank {p : ℝ[X]} {k : ℕ} (h : AlternatingCoefficients p k)
    (hc : p.support.card = k + 1) (i : Fin (k + 1)) :
    (p.support.filter (fun j => j < h.index i)).card = i.val := by
  have he : (Iio i).map (altEmbedding h) = p.support.filter (fun j => j < h.index i) := by
    ext j
    constructor
    · intro hj
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hj
      exact mem_filter.mpr ⟨mem_support_iff.mpr (h.nonzero l), h.increasing (mem_Iio.mp hl)⟩
    · intro hj
      obtain ⟨hj, hlt⟩ := mem_filter.mp hj
      rw [← alt_map_eq h hc] at hj
      obtain ⟨l, _, rfl⟩ := mem_map.mp hj
      exact mem_map.mpr ⟨l, mem_Iio.mpr (h.increasing.lt_iff_lt.mp hlt), rfl⟩
  rw [← he, card_map, Fin.card_Iio]

private theorem alt_trailing_sign {p : ℝ[X]} {k : ℕ} (h : AlternatingCoefficients p k)
    (hc : p.support.card = k + 1) (i : Fin (k + 1)) :
    0 < ((-1 : ℝ) ^ i.val * p.coeff (h.index i)) * p.trailingCoeff := by
  have hmin : h.index 0 = p.natTrailingDegree := by
    apply le_antisymm _ (natTrailingDegree_le_of_ne_zero (h.nonzero 0))
    have hs : p.natTrailingDegree ∈ p.support :=
      mem_support_iff.mpr (coeff_natTrailingDegree_ne_zero.mpr
        (fun hz => h.nonzero 0 (by simp [hz])))
    rw [← alt_map_eq h hc] at hs
    obtain ⟨l, _, hl⟩ := mem_map.mp hs
    exact (h.increasing.monotone (Fin.zero_le l)).trans_eq hl
  induction i using Fin.induction with
  | zero => simpa [hmin, trailingCoeff] using mul_self_pos.mpr (h.nonzero 0)
  | succ i ih =>
    apply pos_of_mul_pos_left (b := (p.coeff (h.index i.castSucc)) ^ 2) _ (sq_nonneg _)
    convert mul_pos ih (neg_pos.mpr (h.opposite i)) using 1
    rw [Fin.val_succ, pow_succ]
    simp only [Fin.coe_castSucc]
    ring

private theorem saturated_factor {p : ℝ[X]} {Z : Finset ℝ} (hp : p ≠ 0)
    (hpos : ∀ z ∈ Z, 0 < z) (hroot : ∀ z ∈ Z, p.eval z = 0)
    (hc : p.support.card = Z.card + 1) :
    ∃ a : ℝ[X], p = a * rootFactors Z ∧ a ≠ 0 ∧
      (∀ i, 0 ≤ a.coeff i * a.leadingCoeff) ∧ Nonempty (AlternatingCoefficients p Z.card) := by
  obtain ⟨a, ha, hlift⟩ := factor_lift_alternation hpos hroot
  have hane : a ≠ 0 := fun h => hp (by simp [ha, h])
  refine ⟨a, ha, hane, ?_, by simpa using hlift 0 (altSingleton hane)⟩
  intro i
  by_contra! hh
  obtain ⟨h⟩ := hlift 1 (altOppositeLeading hh)
  have hle := card_le_card (alt_map_subset h)
  simp [hc] at hle

private theorem eval_mul_coeff_pos {p : ℝ[X]} (hp : p ≠ 0)
    (h : ∀ k, 0 ≤ p.coeff k * p.leadingCoeff) {i : ℕ} (hi : p.coeff i ≠ 0)
    {x : ℝ} (hx : 0 < x) : 0 < p.eval x * p.coeff i := by
  rw [eval_eq_sum]
  change 0 < (∑ k ∈ p.support, p.coeff k * x ^ k) * p.coeff i
  rw [Finset.sum_mul]
  apply Finset.sum_pos'
  · intro k _
    have hk : 0 ≤ p.coeff k * p.coeff i := by
      apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hp))
      convert mul_nonneg (h k) (h i) using 1
      ring
    rw [mul_right_comm]
    exact mul_nonneg hk (pow_nonneg hx.le _)
  · exact ⟨i, mem_support_iff.mpr hi, by
      rw [mul_right_comm]
      exact mul_pos (mul_self_pos.mpr hi) (pow_pos hx _)⟩

private theorem eval_pair_pos {p : ℝ[X]} (hp : p ≠ 0)
    (h : ∀ k, 0 ≤ p.coeff k * p.leadingCoeff) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < p.eval x * p.eval y := by
  apply pos_of_mul_pos_left (b := p.leadingCoeff ^ 2) _ (sq_nonneg _)
  have h₁ := eval_mul_coeff_pos hp h (leadingCoeff_ne_zero.mpr hp) hx
  have h₂ := eval_mul_coeff_pos hp h (leadingCoeff_ne_zero.mpr hp) hy
  convert mul_pos h₁ h₂ using 1
  change p.eval x * p.eval y * p.leadingCoeff ^ 2 =
    p.eval x * p.leadingCoeff * (p.eval y * p.leadingCoeff)
  ring

private theorem rootFactors_trailingCoeff {Z : Finset ℝ} (h0 : 0 ∉ Z) :
    (rootFactors Z).trailingCoeff = (rootFactors Z).eval 0 := by
  have hc : (rootFactors Z).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact rootFactors_eval_ne_zero h0
  rw [trailingCoeff, natTrailingDegree_eq_zero.mpr (Or.inr hc), coeff_zero_eq_eval_zero]

/-- The sign of a coefficient relative to the trailing coefficient is determined by its rank. -/
theorem AlternatingCoefficients.coeff_mul_trailing_sign {p : ℝ[X]} {k e : ℕ}
    (h : AlternatingCoefficients p k) (hc : p.support.card = k + 1) (he : e ∈ p.support) :
    0 < ((-1 : ℝ) ^ (p.support.filter (· < e)).card * p.coeff e) * p.trailingCoeff := by
  rw [← alt_map_eq h hc] at he
  obtain ⟨i, _, hi⟩ := mem_map.mp he
  change h.index i = e at hi
  have hcard := alt_rank h hc i
  rw [← hi, hcard]
  exact alt_trailing_sign h hc i

/-- The leading and trailing coefficients have the sign relation of the full alternating sequence. -/
theorem AlternatingCoefficients.leading_mul_trailing_sign {p : ℝ[X]} {k : ℕ}
    (h : AlternatingCoefficients p k) (hc : p.support.card = k + 1) :
    0 < ((-1 : ℝ) ^ k * p.leadingCoeff) * p.trailingCoeff := by
  simpa only [Fin.val_last, h.last, coeff_natDegree] using alt_trailing_sign h hc (Fin.last k)

/-- Saturating the sparse positive-root bound forces a full alternating coefficient sequence. -/
theorem sparse_alternating {p : ℝ[X]} {Z : Finset ℝ} (hp : p ≠ 0)
    (hpos : ∀ z ∈ Z, 0 < z) (hroot : ∀ z ∈ Z, p.eval z = 0)
    (hc : p.support.card = Z.card + 1) : Nonempty (AlternatingCoefficients p Z.card) := by
  obtain ⟨_, _, _, _, h⟩ := saturated_factor hp hpos hroot hc
  exact h

/-- Two saturated cardinal polynomials with the same nonzero normalization have
leading coefficients of the same sign. -/
theorem sparse_leading_mul_pos {p q : ℝ[X]} {Z : Finset ℝ} {j : ℝ}
    (hjpos : 0 < j) (hz : ∀ z ∈ Z, 0 < z)
    (hp : ∀ z ∈ Z, p.eval z = 0) (hq : ∀ z ∈ Z, q.eval z = 0)
    (hj : p.eval j = q.eval j) (hn : p.eval j ≠ 0)
    (hc : p.support.card = Z.card + 1) (hd : q.support.card = Z.card + 1) :
    0 < p.leadingCoeff * q.leadingCoeff := by
  have hpne : p ≠ 0 := fun h => hn (by simp [h])
  have hqne : q ≠ 0 := fun h => hn (by simp [hj, h])
  obtain ⟨a, ha, hane, has, _⟩ := saturated_factor hpne hz hp hc
  obtain ⟨b, hb, hbne, hbs, _⟩ := saturated_factor hqne hz hq hd
  have hmonic : (rootFactors Z).Monic := monic_prod_X_sub_C _ _
  have hjZ : j ∉ Z := fun h => hn (hp j h)
  have hab : a.eval j = b.eval j := by
    rw [ha, hb, eval_mul, eval_mul] at hj
    exact mul_right_cancel₀ (rootFactors_eval_ne_zero hjZ) hj
  rw [ha, hb, leadingCoeff_mul, leadingCoeff_mul, hmonic, mul_one, mul_one]
  apply pos_of_mul_pos_left (b := (b.eval j) ^ 2) _ (sq_nonneg _)
  have h₁ := eval_mul_coeff_pos hane has (leadingCoeff_ne_zero.mpr hane) hjpos
  have h₂ := eval_mul_coeff_pos hbne hbs (leadingCoeff_ne_zero.mpr hbne) hjpos
  convert mul_pos h₁ h₂ using 1
  change a.leadingCoeff * b.leadingCoeff * (b.eval j) ^ 2 =
    a.eval j * a.leadingCoeff * (b.eval j * b.leadingCoeff)
  rw [hab]
  ring

/-- The difference of two cardinal polynomials on supports related by one swap
uses the entire union of those supports. -/
theorem sparse_swap_sub_support {p q : ℝ[X]} {Z : Finset ℝ} {j : ℝ} {a b : ℕ}
    (hjpos : 0 < j) (hz : ∀ z ∈ Z, 0 < z)
    (hp : ∀ z ∈ Z, p.eval z = 0) (hq : ∀ z ∈ Z, q.eval z = 0)
    (hj : p.eval j = q.eval j) (hn : p.eval j ≠ 0)
    (hc : p.support.card = Z.card + 1) (ha : a ∈ p.support) (hb : b ∉ p.support)
    (hs : q.support = insert b (p.support.erase a)) :
    (p - q).support = insert b p.support := by
  have hqa : q.coeff a = 0 := by
    apply notMem_support_iff.mp
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    simp [hs, hab]
  have hdne : p - q ≠ 0 := fun h => (mem_support_iff.mp ha) (by
    have he := congrArg (fun d : ℝ[X] => d.coeff a) h
    simpa [coeff_sub, hqa] using he)
  have hjZ : j ∉ Z := fun h => hn (hp j h)
  have hdu : (p - q).support ⊆ insert b p.support := by
    intro l hl
    by_contra! hh
    have hpl : p.coeff l = 0 := notMem_support_iff.mp (fun h => hh (mem_insert_of_mem h))
    have hql : q.coeff l = 0 := by
      apply notMem_support_iff.mp
      rw [hs]
      exact fun hm => hh ((mem_insert.mp hm).elim
        (fun h => h ▸ mem_insert_self _ _) (fun h => mem_insert_of_mem (mem_of_mem_erase h)))
    exact mem_support_iff.mp hl (by simp [hpl, hql])
  have hdz (z : ℝ) (h : z ∈ insert j Z) : (p - q).eval z = 0 := by
    rcases mem_insert.mp h with rfl | h
    · simp [hj]
    · simp [hp z h, hq z h]
  have hpos (z : ℝ) (h : z ∈ insert j Z) : 0 < z := (mem_insert.mp h).elim
    (fun h => h ▸ hjpos) (hz z)
  apply eq_of_subset_of_card_le hdu
  have hle := support_card_gt_positive_roots hdne _ hpos hdz
  rw [card_insert_of_notMem hjZ] at hle
  rw [card_insert_of_notMem hb, hc]
  omega

/-- Raising one exponent of a saturated cardinal polynomial can only decrease
the magnitude of its evaluation between zero and the normalization node. -/
theorem sparse_swap_below {p q : ℝ[X]} {Z : Finset ℝ} {j x : ℝ} {e f : ℕ}
    (hx : 0 < x) (hxj : x < j) (hz : ∀ z ∈ Z, 0 < z)
    (hp : ∀ z ∈ Z, p.eval z = 0) (hq : ∀ z ∈ Z, q.eval z = 0)
    (hj : p.eval j = q.eval j) (hn : p.eval j ≠ 0) (hc : p.support.card = Z.card + 1)
    (he : e ∈ p.support) (hef : e < f) (hf : f ∉ p.support)
    (hs : q.support = insert f (p.support.erase e)) :
    |q.eval x| ≤ |p.eval x| := by
  by_cases hxZ : x ∈ Z
  · rw [hp x hxZ, hq x hxZ]
  let d := p - q
  have hpne : p ≠ 0 := fun h => hn (by simp [h])
  have hqne : q ≠ 0 := fun h => hn (by simp [hj, h])
  have hqcard : q.support.card = Z.card + 1 := by
    rw [hs, card_insert_of_notMem (fun h => hf (mem_of_mem_erase h)), card_erase_of_mem he]
    omega
  have hqe : q.coeff e = 0 := by
    apply notMem_support_iff.mp
    simp [hs, hef.ne]
  have hde : d.coeff e = p.coeff e := by simp [d, hqe]
  have hdne : d ≠ 0 := fun h => (mem_support_iff.mp he) (by simpa [h] using hde.symm)
  have hjZ : j ∉ Z := fun h => hn (hp j h)
  have hdz (z : ℝ) (h : z ∈ insert j Z) : d.eval z = 0 := by
    rcases mem_insert.mp h with rfl | h
    · simp [d, hj]
    · simp [d, hp z h, hq z h]
  have hZpos (z : ℝ) (h : z ∈ insert j Z) : 0 < z := (mem_insert.mp h).elim
    (fun h => h ▸ hx.trans hxj) (hz z)
  have hdc : d.support = insert f p.support := sparse_swap_sub_support (hx.trans hxj) hz hp hq hj hn hc he hf hs
  have hdcard : d.support.card = (insert j Z).card + 1 := by
    rw [hdc, card_insert_of_notMem hf, card_insert_of_notMem hjZ, hc]
  obtain ⟨a, hpa, ha, haSign, ⟨hpAlt⟩⟩ := saturated_factor hpne hz hp hc
  obtain ⟨b, hqb, hb, hbSign, _⟩ := saturated_factor hqne hz hq hqcard
  obtain ⟨c, hdc', hh, hcSign, ⟨hdAlt⟩⟩ := saturated_factor hdne hZpos hdz hdcard
  have hpq : 0 < p.eval x * q.eval x := by
    have hab : a.eval j = b.eval j := by
      rw [hpa, hqb, eval_mul, eval_mul] at hj
      exact mul_right_cancel₀ (rootFactors_eval_ne_zero hjZ) hj
    have habX : 0 < a.eval x * b.eval x := by
      apply pos_of_mul_pos_left (b := (b.eval j) ^ 2) _ (sq_nonneg _)
      convert mul_pos (eval_pair_pos ha haSign hx (hx.trans hxj))
        (eval_pair_pos hb hbSign hx (hx.trans hxj)) using 1
      rw [hab]
      ring
    rw [hpa, hqb, eval_mul, eval_mul, mul_mul_mul_comm]
    exact mul_pos habX (mul_self_pos.mpr (rootFactors_eval_ne_zero hxZ))
  have htr : 0 < p.trailingCoeff * d.trailingCoeff := by
    have hpe : e ∈ Finset.univ.map (altEmbedding hpAlt) := by rwa [alt_map_eq hpAlt hc]
    have hde' : e ∈ Finset.univ.map (altEmbedding hdAlt) := by
      rw [alt_map_eq hdAlt hdcard, hdc]
      exact mem_insert_of_mem he
    obtain ⟨i, _, hi⟩ := mem_map.mp hpe
    obtain ⟨l, _, hl⟩ := mem_map.mp hde'
    change hpAlt.index i = e at hi
    change hdAlt.index l = e at hl
    have hfilter : d.support.filter (fun k => k < e) = p.support.filter (fun k => k < e) := by
      rw [hdc]
      ext k
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | h, hlt⟩
        · omega
        · exact ⟨h, hlt⟩
      · rintro ⟨h, hlt⟩
        exact ⟨Or.inr h, hlt⟩
    have hir := alt_rank hpAlt hc i
    have hlr := alt_rank hdAlt hdcard l
    rw [hi] at hir
    rw [hl, hfilter] at hlr
    have hrank : i.val = l.val := hir.symm.trans hlr
    have hpSign := alt_trailing_sign hpAlt hc i
    have hdSign := alt_trailing_sign hdAlt hdcard l
    rw [hi, hrank] at hpSign
    rw [hl, hde] at hdSign
    apply pos_of_mul_pos_left (b := ((-1 : ℝ) ^ l.val * p.coeff e) ^ 2) _ (sq_nonneg _)
    convert mul_pos hpSign hdSign using 1
    ring
  have h0Z : 0 ∉ Z := fun h => (lt_irrefl _ (hz 0 h))
  have h0JZ : 0 ∉ insert j Z := fun h => (lt_irrefl _ (hZpos 0 h))
  have hinsert (y : ℝ) : (rootFactors (insert j Z)).eval y = (y - j) * (rootFactors Z).eval y := by
    rw [rootFactors_eval, rootFactors_eval, prod_insert hjZ]
  have hfac : 0 < ((rootFactors Z).eval x * (rootFactors Z).eval 0) *
      ((rootFactors (insert j Z)).eval x * (rootFactors (insert j Z)).eval 0) := by
    rw [hinsert, hinsert]
    calc
      _ = ((rootFactors Z).eval x * (rootFactors Z).eval 0) ^ 2 * ((x - j) * (0 - j)) := by ring
      _ > 0 := mul_pos (sq_pos_of_ne_zero (mul_ne_zero
        (rootFactors_eval_ne_zero hxZ) (rootFactors_eval_ne_zero h0Z)))
        (mul_pos_of_neg_of_neg (sub_neg.mpr hxj) (sub_neg.mpr (hx.trans hxj)))
  have h₁ := eval_mul_coeff_pos ha haSign (coeff_natTrailingDegree_ne_zero.mpr ha) hx
  have h₂ := eval_mul_coeff_pos hh hcSign (coeff_natTrailingDegree_ne_zero.mpr hh) hx
  have hpd : 0 < p.eval x * d.eval x := by
    apply pos_of_mul_pos_left (b := p.trailingCoeff * d.trailingCoeff) _ htr.le
    rw [hpa, hdc', eval_mul, eval_mul, trailingCoeff_mul, trailingCoeff_mul,
      rootFactors_trailingCoeff h0Z, rootFactors_trailingCoeff h0JZ]
    convert mul_pos (mul_pos h₁ h₂) hfac using 1
    change a.eval x * (rootFactors Z).eval x * (c.eval x * (rootFactors (insert j Z)).eval x) *
        (a.trailingCoeff * (rootFactors Z).eval 0 *
          (c.trailingCoeff * (rootFactors (insert j Z)).eval 0)) = _
    simp only [trailingCoeff]
    ring
  rw [show d.eval x = p.eval x - q.eval x by simp [d]] at hpd
  rcases mul_pos_iff.mp hpq with ⟨hp', hq'⟩ | ⟨hp', hq'⟩
  · rw [abs_of_pos hp', abs_of_pos hq']
    exact (sub_pos.mp (pos_of_mul_pos_right hpd hp'.le)).le
  · rw [abs_of_neg hp', abs_of_neg hq']
    exact neg_le_neg (sub_neg.mp (neg_of_mul_pos_right hpd hp'.le)).le

/-- Raising one exponent of a saturated cardinal polynomial can only decrease
the magnitude of its evaluation below all prescribed nodes. -/
theorem sparse_swap {p q : ℝ[X]} {Z : Finset ℝ} {j x : ℝ} {e f : ℕ}
    (hx : 0 < x) (hxj : x < j) (hz : ∀ z ∈ Z, x < z)
    (hp : ∀ z ∈ Z, p.eval z = 0) (hq : ∀ z ∈ Z, q.eval z = 0)
    (hj : p.eval j = q.eval j) (hn : p.eval j ≠ 0) (hc : p.support.card = Z.card + 1)
    (he : e ∈ p.support) (hef : e < f) (hf : f ∉ p.support)
    (hs : q.support = insert f (p.support.erase e)) :
    |q.eval x| ≤ |p.eval x| :=
  sparse_swap_below hx hxj (fun z hz' => hx.trans (hz z hz')) hp hq hj hn hc he hef hf hs

end

end FiniteJulia
