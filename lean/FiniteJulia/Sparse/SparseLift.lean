import FiniteJulia.Sparse.SparseGrid
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A power-grid comparison after lifting exponents by an affine map. -/

open Polynomial Finset
open scoped BigOperators

namespace FiniteJulia

noncomputable section

/-- The embedding that multiplies exponents by a positive integer and adds an offset. -/
def exponentLift (d B : ℕ) (hd : 0 < d) : ℕ ↪ ℕ :=
  ⟨fun k => d * k + B, fun _ _ h => Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h)⟩

/-- The polynomial obtained by substituting a power and multiplying by a monomial. -/
def lifted (d B : ℕ) (p : ℝ[X]) : ℝ[X] :=
  expand ℝ d p * X ^ B

/-- Evaluate the substitution and monomial factor of a lifted polynomial. -/
theorem lifted_eval (d B : ℕ) (p : ℝ[X]) (x : ℝ) :
    (lifted d B p).eval x = x ^ B * p.eval (x ^ d) := by
  rw [lifted, eval_mul, expand_eval, eval_X_pow, mul_comm]

/-- A coefficient at its lifted exponent is the original coefficient. -/
theorem lifted_coeff (d B : ℕ) (hd : 0 < d) (p : ℝ[X]) (k : ℕ) :
    (lifted d B p).coeff (d * k + B) = p.coeff k := by
  rw [lifted, coeff_mul_X_pow, coeff_expand_mul' hd]

/-- Lifting the polynomial maps its support along the corresponding exponent embedding. -/
theorem lifted_support (d B : ℕ) (hd : 0 < d) (p : ℝ[X]) :
    (lifted d B p).support = p.support.map (exponentLift d B hd) := by
  ext e
  constructor
  · intro he
    rw [mem_support_iff, lifted, coeff_mul_X_pow'] at he
    split_ifs at he with hB
    · rw [coeff_expand hd] at he
      split_ifs at he with he'
      · refine mem_map.mpr ⟨(e - B) / d, mem_support_iff.mpr he, ?_⟩
        change d * ((e - B) / d) + B = e
        rw [Nat.mul_div_cancel' he', Nat.sub_add_cancel hB]
      · contradiction
    · contradiction
  · intro he
    obtain ⟨k, hk, rfl⟩ := mem_map.mp he
    rw [mem_support_iff]
    change (expand ℝ d p * X ^ B).coeff (d * k + B) ≠ 0
    rw [coeff_mul_X_pow, coeff_expand_mul' hd]
    exact mem_support_iff.mp hk

private theorem lifted_rank (d B : ℕ) (hd : 0 < d) (p : ℝ[X]) (k : ℕ) :
    ((lifted d B p).support.filter (· < d * k + B)).card =
      (p.support.filter (· < k)).card := by
  rw [lifted_support _ _ hd, filter_map, card_map]
  congr 1
  ext l
  simp [Function.comp_def, exponentLift, Nat.mul_lt_mul_left hd]

/-- The nonnegative thirty-second root of a natural node. -/
def root32 (k : ℕ) : ℝ := (k : ℝ) ^ (1 / 32 : ℝ)

/-- The node lift preserves strict order. -/
theorem root32_strictMono : StrictMono root32 := by
  intro a b hab
  exact Real.rpow_lt_rpow (Nat.cast_nonneg a) (by exact_mod_cast hab) (by norm_num)

/-- Raising a lifted node to power thirty-two recovers the original node. -/
theorem root32_pow32 (k : ℕ) : root32 k ^ (32 : ℕ) = (k : ℝ) := by
  rw [root32, ← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
  norm_num

/-- Raising a lifted node to power thirty-three gives the comparison power. -/
theorem root32_pow33 (k : ℕ) : root32 k ^ (33 : ℕ) = (k : ℝ) ^ (33 / 32 : ℝ) := by
  rw [root32, ← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
  congr 1
  norm_num

/-- A lower bound on exponent positions gives a power-grid estimate for positive
arguments below the normalization node. -/
theorem sparse_lift_at {q : ℝ[X]} {j : ℕ} {Y : Finset ℕ} {B : ℕ} (hj : 2 ≤ j)
    (hnot : j ∉ Y) (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : q.support.card + (if 0 ∈ Y then 1 else 0) ≤ Y.card + 1)
    (hg : ∀ e ∈ q.support, 33 * (q.support.filter (· < e)).card ≤ 32 * e + B)
    (t : ℝ) (ht : 0 < t) (ht' : t < (j : ℝ) ^ (1 / 32 : ℝ)) :
    t ^ B * |q.eval (t ^ 32)| ≤ ((j : ℝ) ^ B * |q.eval (j : ℝ)|) *
      ∏ k ∈ Y.erase 0, (|(k : ℝ) ^ (33 / 32 : ℝ) - t ^ 33| /
        |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|) := by
  by_cases hq : q = 0
  · simp [hq]
  let Z := (Y.erase 0).image root32
  let J := root32 j
  let Q := lifted 32 B q
  have hZ : Z.card = (Y.erase 0).card :=
    card_image_of_injective _ root32_strictMono.injective
  have hcard : Q.support.card ≤ Z.card + 1 := by
    rw [lifted_support _ _ (by decide), card_map, hZ]
    by_cases hy : 0 ∈ Y
    · rw [if_pos hy] at hs
      have hY : 0 < Y.card := card_pos.mpr ⟨0, hy⟩
      rw [card_erase_of_mem hy]
      omega
    · simpa [hy, erase_eq_of_notMem hy] using hs
  have hZpos (z : ℝ) (hz : z ∈ Z) : 0 < z := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (ne_of_mem_erase hk)
    exact zero_lt_one.trans_le (by simpa [root32] using root32_strictMono.monotone hk1)
  have htJ : t < J := ht'
  have hJ : J ∉ Z := fun hz => by
    obtain ⟨k, hk, he⟩ := mem_image.mp hz
    exact hnot (root32_strictMono.injective he ▸ mem_of_mem_erase hk)
  have hQroot (z : ℝ) (hz : z ∈ Z) : Q.eval z = 0 := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    rw [lifted_eval, root32_pow32, hr k (mem_of_mem_erase hk), mul_zero]
  have hQnonzero : Q ≠ 0 := by
    rw [← support_nonempty, lifted_support _ _ (by decide)]
    exact (support_nonempty.mpr hq).map
  have hQJ : Q.eval J ≠ 0 := by
    intro h
    have hroot (z : ℝ) (hz : z ∈ insert J Z) : Q.eval z = 0 := by
      rcases mem_insert.mp hz with rfl | hz
      · exact h
      · exact hQroot z hz
    have hpos (z : ℝ) (hz : z ∈ insert J Z) : 0 < z := by
      rcases mem_insert.mp hz with rfl | hz
      · exact ht.trans htJ
      · exact hZpos z hz
    have hc := support_card_gt_positive_roots hQnonzero _ hpos hroot
    rw [card_insert_of_notMem hJ] at hc
    exact hc.not_ge hcard
  have hQrank (e : ℕ) (he : e ∈ Q.support) :
      33 * (Q.support.filter (· < e)).card ≤ e := by
    rw [lifted_support _ _ (by decide)] at he
    obtain ⟨k, hk, rfl⟩ := mem_map.mp he
    change 33 * (Q.support.filter (· < 32 * k + B)).card ≤ 32 * k + B
    rw [lifted_rank _ _ (by decide)]
    exact hg k hk
  let R : ℝ[X] := ∏ k ∈ Y.erase 0, (X - C ((k : ℝ) ^ (33 / 32 : ℝ)))
  let P₀ := lifted 33 0 R
  have hP₀eval (u : ℝ) :
      P₀.eval u = ∏ k ∈ Y.erase 0, (u ^ 33 - (k : ℝ) ^ (33 / 32 : ℝ)) := by
    rw [lifted_eval, pow_zero, one_mul]
    simp [R, eval_prod]
  have hP₀J : P₀.eval J ≠ 0 := by
    rw [hP₀eval, show J ^ (33 : ℕ) = (j : ℝ) ^ (33 / 32 : ℝ) from root32_pow33 j]
    apply prod_ne_zero_iff.mpr
    intro k hk
    apply sub_ne_zero.mpr
    intro he
    have hinj : Set.InjOn (fun y : ℝ => y ^ (33 / 32 : ℝ)) (Set.Ici 0) :=
      (Real.strictMonoOn_rpow_Ici_of_exponent_pos (by norm_num : (0 : ℝ) < 33 / 32)).injOn
    have hk' : (j : ℝ) = (k : ℝ) :=
      hinj (Set.mem_Ici.mpr (Nat.cast_nonneg j)) (Set.mem_Ici.mpr (Nat.cast_nonneg k)) he
    have he' : j = k := by exact_mod_cast hk'
    exact hnot (he'.symm ▸ mem_of_mem_erase hk)
  let P := C (Q.eval J / P₀.eval J) * P₀
  have hPJ : P.eval J = Q.eval J := by
    simp [P, div_mul_cancel₀ _ hP₀J]
  have hProot (z : ℝ) (hz : z ∈ Z) : P.eval z = 0 := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    have hv : P₀.eval (root32 k) = 0 := by
      rw [hP₀eval, root32_pow33]
      exact prod_eq_zero hk (sub_self _)
    rw [eval_mul, hv, mul_zero]
  have hPgrid : P.support ⊆ (range (Z.card + 1)).image (fun i => 33 * i) := by
    have hRdeg : R.natDegree = Z.card := by
      rw [hZ]
      exact natDegree_finset_prod_X_sub_C_eq_card _ _
    intro e he
    have he' : e ∈ P₀.support := by
      apply mem_support_iff.mpr
      intro hh
      exact mem_support_iff.mp he (by simp [P, coeff_C_mul, hh])
    rw [lifted_support _ _ (by decide)] at he'
    obtain ⟨k, hk, rfl⟩ := mem_map.mp he'
    refine mem_image.mpr ⟨k, mem_range.mpr ?_, by simp [exponentLift]⟩
    exact Nat.lt_succ_of_le ((le_natDegree_of_mem_supp _ hk).trans_eq hRdeg)
  have hcomp := sparse_grid_below (d := 33) (by decide) ht htJ hZpos hProot hQroot hPJ
    (hPJ.symm ▸ hQJ) hcard hPgrid hQrank
  have hQt : |Q.eval t| = t ^ B * |q.eval (t ^ 32)| := by
    rw [lifted_eval, abs_mul, abs_of_nonneg (pow_nonneg ht.le _)]
  have hQJabs : |Q.eval J| = J ^ B * |q.eval (j : ℝ)| := by
    rw [lifted_eval, show J ^ (32 : ℕ) = (j : ℝ) from root32_pow32 j,
      abs_mul, abs_of_nonneg (pow_nonneg (ht.trans htJ).le _)]
  have hPE : |P.eval t| = (J ^ B * |q.eval (j : ℝ)|) *
      ∏ k ∈ Y.erase 0, (|(k : ℝ) ^ (33 / 32 : ℝ) - t ^ 33| /
        |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|) := by
    change |(C (Q.eval J / P₀.eval J) * P₀).eval t| = _
    rw [eval_mul, eval_C, abs_mul, abs_div, hQJabs, hP₀eval, hP₀eval,
      show J ^ (33 : ℕ) = (j : ℝ) ^ (33 / 32 : ℝ) from root32_pow33 j,
      abs_prod, abs_prod, prod_div_distrib]
    simp_rw [abs_sub_comm (t ^ (33 : ℕ)), abs_sub_comm ((j : ℝ) ^ (33 / 32 : ℝ))]
    ring
  rw [hQt, hPE] at hcomp
  have hJle : J ≤ (j : ℝ) :=
    Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ j by omega)) (by norm_num)
  exact hcomp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ht.trans htJ).le hJle _) (abs_nonneg _))
    (prod_nonneg (fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _))))

/-- A lower bound on the positions of the exponents gives a power-grid estimate
below the positive interpolation nodes. -/
theorem sparse_lift {q : ℝ[X]} {j : ℕ} {Y : Finset ℕ} {B : ℕ} (hj : 2 ≤ j)
    (hnot : j ∉ Y) (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : q.support.card + (if 0 ∈ Y then 1 else 0) ≤ Y.card + 1)
    (hg : ∀ e ∈ q.support, 33 * (q.support.filter (· < e)).card ≤ 32 * e + B)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    t ^ B * |q.eval (t ^ 32)| ≤ ((j : ℝ) ^ B * |q.eval (j : ℝ)|) *
      ∏ k ∈ Y.erase 0, (|(k : ℝ) ^ (33 / 32 : ℝ) - t ^ 33| /
        |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|) :=
  sparse_lift_at hj hnot hr hs hg t ht (ht'.trans_le (by
    simpa [root32] using root32_strictMono.monotone (show 1 ≤ j by omega)))

end

end FiniteJulia
