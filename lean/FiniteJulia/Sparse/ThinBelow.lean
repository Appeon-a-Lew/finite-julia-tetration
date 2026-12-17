import FiniteJulia.Sparse.ThinMoment
import FiniteJulia.Sparse.MassBelow

open Finset Matrix
open scoped BigOperators Classical

namespace FiniteJulia

noncomputable section

private theorem thin_average_le_one {n : ℕ} (P : Finset (Fin n) → Prop) :
    frozenAverage n (fun s => if P s then 1 else 0) ≤ 1 := by
  rw [← frozenAverage_const n 1]
  apply frozenAverage_mono
  intro s
  split <;> norm_num

private theorem thin_event_scaled_base {B : ℝ} (hB : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n x : ℕ, x ≤ n →
      B ^ x * frozenAverage n (fun s => if thinEvent x (x / pivotWindow) s then 1 else 0) ≤ K := by
  obtain ⟨a, ha⟩ := exists_nat_ge B
  have hBexp : B ≤ Real.exp (a : ℝ) := by linarith [Real.add_one_le_exp (a : ℝ)]
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  let W := pivotWindow
  let l := 16 * a * W + 24
  let m₀ := 8192 * l + 12
  have hW : 0 < W := (by decide : 0 < 8192).trans_le pivotWindow_lower
  have hK : (1 : ℝ) ≤ B ^ (W * m₀) := one_le_pow₀ hB
  refine ⟨B ^ (W * m₀), hK, fun n x hn => ?_⟩
  let p := x / W
  let T := frozenAverage n (fun s => if thinEvent x p s then 1 else 0)
  have hxp : x < W * (p + 1) :=
    (Nat.div_lt_iff_lt_mul hW).mp (Nat.lt_succ_self p) |>.trans_eq (Nat.mul_comm _ _)
  change B ^ x * T ≤ _
  by_cases hp : m₀ ≤ p
  · have hp' : 8192 * l + 12 ≤ p := hp
    have hp₁ : 1 ≤ p := by omega
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp₁
    have hthin : T ≤ Real.exp ((2 * (p : ℝ) + 1) - (l : ℝ) * (p : ℝ) / 8) :=
      thin_event_bound (by omega) (by omega : 8192 * l ≤ p) (Nat.mul_div_le x W) hn
    have hxp' : x ≤ 2 * W * p := by
      refine hxp.le.trans ?_
      calc
        _ ≤ W * (2 * p) := Nat.mul_le_mul_left W (by omega)
        _ = _ := by ring
    have hxpR : (x : ℝ) ≤ 2 * (W : ℝ) * p := by exact_mod_cast hxp'
    have hlR : (l : ℝ) = 16 * (a : ℝ) * (W : ℝ) + 24 := by push_cast [l]; rfl
    have hscale := mul_le_mul_of_nonneg_left hxpR (Nat.cast_nonneg (α := ℝ) a)
    apply le_trans _ hK
    calc
      _ ≤ B ^ x * Real.exp ((2 * (p : ℝ) + 1) - (l : ℝ) * (p : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left hthin (pow_nonneg hB₀ _)
      _ ≤ Real.exp (a : ℝ) ^ x * Real.exp ((2 * (p : ℝ) + 1) - (l : ℝ) * (p : ℝ) / 8) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB₀ hBexp _) (Real.exp_nonneg _)
      _ ≤ 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff, hlR]
        nlinarith only [hscale, hpR]
  · have hle : T ≤ 1 := thin_average_le_one _
    exact (mul_le_of_le_one_right (pow_nonneg hB₀ _) hle).trans
      (pow_le_pow_right₀ hB (hxp.le.trans (Nat.mul_le_mul_left W (by omega))))

/-- The determinant weight of a prefix with few free nodes beats every fixed exponential
in the cutoff, up to a factor exponential in the allowed number of free nodes. -/
theorem thin_free_exp_general {B : ℝ} (hB : 1 ≤ B) :
    ∃ K A : ℝ, 0 ≤ K ∧ 1 ≤ A ∧ ∀ n x m : ℕ, x ≤ n →
      B ^ x * frozenAverage n (fun s => if (freeNodes s x).card ≤ m + 1 then 1 else 0) ≤
        K * A ^ m := by
  obtain ⟨K, hK, hthin⟩ := thin_event_scaled_base hB
  obtain ⟨D, hD, hfactorial⟩ := prefix_factorial_bound
  let W := pivotWindow
  let A := B ^ (W * 8192)
  let E := Real.exp (B ^ W)
  have hW : 0 < W := (by decide : 0 < 8192).trans_le pivotWindow_lower
  have hA : 1 ≤ A := one_le_pow₀ hB
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  refine ⟨A ^ 2 + E * D + K, A, by positivity, hA, fun n x m hn => ?_⟩
  let p := x / W
  have hxp : x < W * (p + 1) :=
    (Nat.div_lt_iff_lt_mul hW).mp (Nat.lt_succ_self p) |>.trans_eq (Nat.mul_comm _ _)
  have hpoint (s : Finset (Fin n)) :
      B ^ x * (if (freeNodes s x).card ≤ m + 1 then 1 else 0) ≤
        A ^ (m + 2) + E * ((prefixDefect s).factorial : ℝ) +
          B ^ x * (if thinEvent x p s then 1 else 0) := by
    by_cases hs : (freeNodes s x).card ≤ m + 1
    · rw [if_pos hs, mul_one]
      by_cases ht : thinEvent x p s
      · rw [if_pos ht, mul_one]
        exact le_add_of_nonneg_left (by positivity)
      rw [if_neg ht, mul_zero, add_zero]
      change ¬(8192 * ((freeNodes s x).card + 1) ≤ p ∧ prefixDefect s ≤ p) at ht
      rcases not_and_or.mp ht with hfree | hdef
      · apply le_add_of_le_of_nonneg _ (by positivity)
        have hxp' : x ≤ (W * 8192) * (m + 2) := by
          apply hxp.le.trans
          calc
            _ ≤ W * (8192 * (m + 2)) := Nat.mul_le_mul_left _ (by omega)
            _ = _ := by ring
        dsimp [A]
        rw [← pow_mul]
        exact pow_le_pow_right₀ hB hxp'
      · apply le_add_of_nonneg_of_le (by positivity)
        have hxp' : x ≤ W * prefixDefect s :=
          hxp.le.trans (Nat.mul_le_mul_left W (by omega))
        apply (pow_le_pow_right₀ hB hxp').trans
        rw [pow_mul]
        exact (div_le_iff₀ (by positivity)).mp
          (Real.pow_div_factorial_le_exp (B ^ W) (pow_nonneg hB₀ _) _)
    · rw [if_neg hs, mul_zero]
      have hcost : 0 ≤ A ^ (m + 2) + E * ((prefixDefect s).factorial : ℝ) :=
        add_nonneg (pow_nonneg hA₀ _) (mul_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))
      split
      · rw [mul_one]
        exact add_nonneg hcost (pow_nonneg hB₀ _)
      · simpa only [mul_zero, add_zero] using hcost
  rw [← frozenAverage_mul]
  apply (frozenAverage_mono hpoint).trans
  rw [frozenAverage_add, frozenAverage_add, frozenAverage_const, frozenAverage_mul,
    frozenAverage_mul]
  calc
    _ ≤ A ^ (m + 2) + E * D + K :=
      add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left (hfactorial n) (Real.exp_nonneg _)) _)
        (hthin n x hn)
    _ = A ^ 2 * A ^ m + (E * D + K) := by rw [pow_add]; ring
    _ ≤ A ^ 2 * A ^ m + (E * D + K) * A ^ m :=
      add_le_add_left (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)) _
    _ = _ := by ring

/-- With at most one free node, the determinant weight beats every fixed exponential in the cutoff. -/
theorem thin_free_exp {B : ℝ} (hB : 1 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n x : ℕ, x ≤ n →
      B ^ x * frozenAverage n (fun s => if (freeNodes s x).card ≤ 1 then 1 else 0) ≤ K := by
  obtain ⟨K, A, hK, _, h⟩ := thin_free_exp_general hB
  exact ⟨K, hK, fun n x hx => by simpa using h n x 0 hx⟩

/-- Below the normalization node, the pointwise evaluation costs at most a fixed
exponential in that node and a factorial in the prefix defect. -/
theorem cardinalNumerator_below_factorial :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (n : ℕ) (j : Fin n) (x : ℕ), 0 < x → x ≤ j.val →
      ∀ s : Finset (Fin n), j ∉ s →
        |(cardinalNumerator s j).eval (x : ℝ)| ≤
          D ^ j.val * ((prefixDefect s).factorial : ℝ) * (frozen s).det := by
  obtain ⟨C, hC, hproduct⟩ := below_product_bound
  let D := Real.exp 1 * C
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hC
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  refine ⟨D, hD, fun n j x hx hxj s hjs => ?_⟩
  have hdet := frozen_det_nonneg s
  rcases hxj.eq_or_lt with rfl | hlt
  · rw [cardinalNumerator_node j j hjs, if_pos rfl, abs_of_nonneg hdet]
    exact le_mul_of_one_le_left hdet
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) (by exact_mod_cast Nat.factorial_pos _))
  by_cases ht : ∀ k ∈ s, k.val + 1 < n
  · let Y := (otherNodes s j).erase 0
    have hnot := not_mem_otherNodes s j
    have hp := hproduct j.val x Y hx hlt (fun h => hnot (Finset.mem_of_mem_erase h))
      (fun k hk => Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1)
    have hb := sparse_lift_below (by omega : 2 ≤ j.val) hnot (cardinalNumerator_zero s j)
      (cardinalNumerator_sparse hjs ht) (cardinalNumerator_grid hjs) hx hlt
    rw [cardinalNumerator_node j j hjs, if_pos rfl, abs_of_nonneg hdet] at hb
    apply hb.trans
    have hcost : (j.val : ℝ) ^ prefixDefect s ≤
        Real.exp 1 ^ j.val * ((prefixDefect s).factorial : ℝ) := by
      rw [← Real.exp_nat_mul, mul_one]
      exact (div_le_iff₀ (by positivity)).mp
        (Real.pow_div_factorial_le_exp j.val (Nat.cast_nonneg _) _)
    have hP : 0 ≤ ∏ k ∈ Y, |(k : ℝ) ^ (33 / 32 : ℝ) - (x : ℝ) ^ (33 / 32 : ℝ)| /
        |(k : ℝ) ^ (33 / 32 : ℝ) - (j.val : ℝ) ^ (33 / 32 : ℝ)| :=
      Finset.prod_nonneg fun _ _ => by positivity
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hcost hdet) hp hP (by positivity)).trans_eq
    dsimp [D]
    rw [mul_pow]
    ring
  · push Not at ht
    obtain ⟨k, hk, hkt⟩ := ht
    rw [cardinalNumerator_zero_of_terminal hjs hk (not_lt.mpr hkt), abs_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg hD₀ _) (Nat.cast_nonneg _)) hdet

/-- Earlier positive integer evaluations contribute geometrically little to the
determinant average when the prefix has few free nodes. -/
theorem thin_below_general :
    ∃ C A : ℝ, 0 ≤ C ∧ 1 ≤ A ∧ ∀ (n m : ℕ) (j : Fin n) (x : ℕ), 0 < x → x ≤ j.val →
      (∑ s ∈ (Finset.univ.erase j).powerset,
          if (freeNodes s j.val).card ≤ m + 1 then |(cardinalNumerator s j).eval (x : ℝ)| else 0) /
          (realMatrix n).det ≤ C * A ^ m * (1 / 2 : ℝ) ^ j.val := by
  obtain ⟨D, hD, hbelow⟩ := cardinalNumerator_below_factorial
  obtain ⟨E, hE, hsq⟩ := prefix_factorial_sq_bound
  let B := (2 * D) ^ 2
  have hB : 1 ≤ B := one_le_pow₀ (by linarith)
  obtain ⟨K, A, hK, hA, hthin⟩ := thin_free_exp_general hB
  refine ⟨E + K, A, add_nonneg hE hK, hA, fun n m j x hx hxj => ?_⟩
  let V := (Finset.univ.erase j).powerset
  let P (s : Finset (Fin n)) := (freeNodes s j.val).card ≤ m + 1
  let I (s : Finset (Fin n)) : ℝ := if P s then 1 else 0
  let z (s : Finset (Fin n)) : ℝ := ((prefixDefect s).factorial : ℝ)
  let f (s : Finset (Fin n)) : ℝ := if P s then |(cardinalNumerator s j).eval (x : ℝ)| else 0
  have hI (s : Finset (Fin n)) : 0 ≤ I s := by
    unfold I
    split <;> norm_num
  have hB₀ := zero_le_one.trans hB
  have hpoint (s : Finset (Fin n)) (hs : s ∈ V) :
      (2 : ℝ) ^ j.val * f s ≤ (z s ^ 2 + B ^ j.val * I s) * (frozen s).det := by
    have hjs : j ∉ s := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hs h)).1 rfl
    have hdet := frozen_det_nonneg s
    have htwo : 0 ≤ (2 : ℝ) ^ j.val := by positivity
    by_cases hs' : P s
    · simp only [f, I, if_pos hs', mul_one]
      have hb := hbelow n j x hx hxj s hjs
      calc
        _ ≤ (2 : ℝ) ^ j.val * (D ^ j.val * z s * (frozen s).det) :=
          mul_le_mul_of_nonneg_left hb htwo
        _ = ((2 * D) ^ j.val * z s) * (frozen s).det := by rw [mul_pow]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hdet
          have heq : B ^ j.val = ((2 * D) ^ j.val) ^ 2 := by
            dsimp [B]
            rw [← pow_mul, ← pow_mul, Nat.mul_comm]
          rw [heq]
          nlinarith only [sq_nonneg ((2 * D) ^ j.val - z s), sq_nonneg ((2 * D) ^ j.val),
            sq_nonneg (z s)]
    · simp only [f, I, if_neg hs', mul_zero, add_zero]
      exact mul_nonneg (sq_nonneg _) hdet
  have hscaled : (2 : ℝ) ^ j.val * ((∑ s ∈ V, f s) / (realMatrix n).det) ≤
      (E + K) * A ^ m := by
    rw [← mul_div_assoc, Finset.mul_sum]
    calc
      _ ≤ frozenAverage n (fun s => z s ^ 2 + B ^ j.val * I s) := by
        apply div_le_div_of_nonneg_right _ (realMatrix_det_pos n).le
        apply (Finset.sum_le_sum fun s hs => hpoint s hs).trans
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr (Finset.erase_subset _ _))
          (fun s _ _ => mul_nonneg
            (add_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hB₀ _) (hI s))) (frozen_det_nonneg _))
      _ = frozenAverage n (fun s => z s ^ 2) + B ^ j.val * frozenAverage n I := by
        rw [frozenAverage_add, frozenAverage_mul]
      _ ≤ E + K * A ^ m := add_le_add (hsq n) (hthin n j.val m j.isLt.le)
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add_right (le_mul_of_one_le_right hE (one_le_pow₀ hA)) _
  change (∑ s ∈ V, f s) / (realMatrix n).det ≤ _
  calc
    _ = ((2 : ℝ) ^ j.val * ((∑ s ∈ V, f s) / (realMatrix n).det)) * (1 / 2 : ℝ) ^ j.val := by
      rw [mul_right_comm, ← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hscaled (by positivity)

end
end FiniteJulia
