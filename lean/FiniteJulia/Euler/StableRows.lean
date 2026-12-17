import FiniteJulia.Euler.StableDefect
import FiniteJulia.Euler.PrefixRows
import FiniteJulia.Sparse.ThinBelow

open Finset Polynomial Matrix
open scoped BigOperators Classical

namespace FiniteJulia

noncomputable section

variable {n : ℕ}

private def defectMask (x : ℕ) (s : Finset (Fin n)) : Prop :=
  (freeNodes s x).card ≤ prefixDefect s + 2

private abbrev stableMask (x : ℕ) (s : Finset (Fin n)) : Prop :=
  (freeNodes s x).card ≤ stableDefect s + 2

private theorem stableMask_defect {x : ℕ} {s : Finset (Fin n)} (h : stableMask x s) :
    defectMask x s :=
  h.trans (Nat.add_le_add_right (stableDefect_le s) 2)

private theorem defect_mask_scaled {B : ℝ} (hB : 1 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n x : ℕ, x ≤ n →
      B ^ x * frozenAverage n (fun s => if defectMask x s then 1 else 0) ≤ K := by
  obtain ⟨K, A, hK, hA, hthin⟩ := thin_free_exp_general (B := 2 * B) (by linarith)
  obtain ⟨F, hF, hfactorial⟩ := prefix_factorial_bound
  obtain ⟨d, hd⟩ := exists_nat_ge A
  let c := d + 1
  let E := Real.exp (B ^ c)
  have hc : 0 < c := Nat.succ_pos _
  have hA₂ : A ≤ (2 : ℝ) ^ c := by
    have hd₂ : d < 2 ^ d := Nat.lt_two_pow_self
    have hdR : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hd₂.le
    exact (hd.trans hdR).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ d))
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hF₀ : 0 ≤ F := zero_le_one.trans hF
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  refine ⟨E * F + K * A, by positivity, fun n x hx => ?_⟩
  let p := x / c
  let G : Finset (Fin n) → ℝ := fun s => if (freeNodes s x).card ≤ p + 2 then 1 else 0
  have hG₀ (s : Finset (Fin n)) : 0 ≤ G s := by
    unfold G
    split <;> norm_num
  have hx' : x < c * (p + 1) :=
    (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self p) |>.trans_eq (Nat.mul_comm _ _)
  have hpoint (s : Finset (Fin n)) :
      B ^ x * (if defectMask x s then 1 else 0) ≤
        E * ((prefixDefect s).factorial : ℝ) + B ^ x * G s := by
    by_cases hs : defectMask x s
    · rw [if_pos hs, mul_one]
      by_cases hsp : prefixDefect s ≤ p
      · have hsmall : (freeNodes s x).card ≤ p + 2 := hs.trans (Nat.add_le_add_right hsp 2)
        rw [show G s = 1 from if_pos hsmall, mul_one]
        exact le_add_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))
      · apply le_add_of_le_of_nonneg _ (mul_nonneg (pow_nonneg hB₀ _) (hG₀ s))
        have hxb : x ≤ c * prefixDefect s :=
          hx'.le.trans (Nat.mul_le_mul_left c (by omega))
        apply (pow_le_pow_right₀ hB hxb).trans
        rw [pow_mul]
        exact (div_le_iff₀ (by positivity)).mp
          (Real.pow_div_factorial_le_exp (B ^ c) (pow_nonneg hB₀ _) _)
    · rw [if_neg hs, mul_zero]
      exact add_nonneg (mul_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (pow_nonneg hB₀ _) (hG₀ s))
  have hG : B ^ x * frozenAverage n G ≤ K * A := by
    have h := hthin n x (p + 1) hx
    change (2 * B) ^ x * frozenAverage n G ≤ K * A ^ (p + 1) at h
    rw [mul_pow] at h
    apply (mul_le_mul_iff_of_pos_left (pow_pos (by norm_num : (0 : ℝ) < 2) x)).mp
    rw [← mul_assoc]
    apply h.trans
    have hAp : A ^ p ≤ (2 : ℝ) ^ x := by
      apply (pow_le_pow_left₀ hA₀ hA₂ _).trans
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le x c)
    calc
      _ = (K * A) * A ^ p := by rw [pow_succ']; ring
      _ ≤ (K * A) * (2 : ℝ) ^ x := mul_le_mul_of_nonneg_left hAp (mul_nonneg hK hA₀)
      _ = _ := mul_comm _ _
  rw [← frozenAverage_mul]
  apply (frozenAverage_mono hpoint).trans
  rw [frozenAverage_add, frozenAverage_mul, frozenAverage_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hfactorial n) (Real.exp_nonneg _)) hG

private def weakEval (j : Fin n) (x : ℕ) : ℝ :=
  (∑ s ∈ (univ.erase j).powerset, if defectMask j.val s then
    |(cardinalNumerator s j).eval (x : ℝ)| else 0) / (realMatrix n).det

private def stableCoeff (j : Fin n) (e : ℕ) : ℝ :=
  (∑ s ∈ (univ.erase j).powerset, if stableMask j.val s then
    |(cardinalNumerator s j).coeff e| else 0) / (realMatrix n).det

private theorem weakEval_nonneg (j : Fin n) (x : ℕ) : 0 ≤ weakEval j x :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> positivity) (realMatrix_det_pos _).le

private theorem weakEval_le (j : Fin n) (x : ℕ) : weakEval j x ≤ cardinalMass j x :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => by split <;> simp) (realMatrix_det_pos _).le

private theorem stableCoeff_le (j : Fin n) (e : ℕ) : stableCoeff j e ≤ coeffMass j e :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => by split <;> simp) (realMatrix_det_pos _).le

private theorem weakEval_below :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (j : Fin n) (x : ℕ), 0 < x → x ≤ j.val →
      weakEval j x ≤ C * (1 / 2 : ℝ) ^ j.val := by
  obtain ⟨D, hD, hbelow⟩ := cardinalNumerator_below_factorial
  obtain ⟨E, hE, hsq⟩ := prefix_factorial_sq_bound
  let B := (2 * D) ^ 2
  have hB : 1 ≤ B := one_le_pow₀ (by linarith)
  obtain ⟨K, hK, hthin⟩ := defect_mask_scaled hB
  refine ⟨E + K, add_nonneg hE hK, fun n j x hx hxj => ?_⟩
  let V := (Finset.univ.erase j).powerset
  let I (s : Finset (Fin n)) : ℝ := if defectMask j.val s then 1 else 0
  let z (s : Finset (Fin n)) : ℝ := ((prefixDefect s).factorial : ℝ)
  let f (s : Finset (Fin n)) : ℝ := if defectMask j.val s then
    |(cardinalNumerator s j).eval (x : ℝ)| else 0
  have hI (s : Finset (Fin n)) : 0 ≤ I s := by
    unfold I
    split <;> norm_num
  have hB₀ := zero_le_one.trans hB
  have hpoint (s : Finset (Fin n)) (hs : s ∈ V) :
      (2 : ℝ) ^ j.val * f s ≤ (z s ^ 2 + B ^ j.val * I s) * (frozen s).det := by
    have hjs : j ∉ s := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hs h)).1 rfl
    have hdet := frozen_det_nonneg s
    by_cases hs' : defectMask j.val s
    · simp only [f, I, if_pos hs', mul_one]
      have hb := hbelow n j x hx hxj s hjs
      calc
        _ ≤ (2 : ℝ) ^ j.val * (D ^ j.val * z s * (frozen s).det) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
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
  have hscaled : (2 : ℝ) ^ j.val * ((∑ s ∈ V, f s) / (realMatrix n).det) ≤ E + K := by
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
      _ ≤ _ := add_le_add (hsq n) (hthin n j.val j.isLt.le)
  change (∑ s ∈ V, f s) / (realMatrix n).det ≤ _
  calc
    _ = ((2 : ℝ) ^ j.val * ((∑ s ∈ V, f s) / (realMatrix n).det)) * (1 / 2 : ℝ) ^ j.val := by
      rw [mul_right_comm, ← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hscaled (by positivity)

private theorem stableCoeff_transfer (j k : Fin n) (hne : j ≠ k) (hk : k.val + 1 < n) :
    ((k.val + 1).factorial : ℝ) * stableCoeff j (k.val + 1) ≤ weakEval j k.val := by
  let S := (univ.erase j).powerset
  let T := ((univ.erase j).erase k).powerset
  let f (s : Finset (Fin n)) := if stableMask j.val s then
    |(cardinalNumerator s j).coeff (k.val + 1)| else 0
  let g (s : Finset (Fin n)) := if defectMask j.val s then
    |(cardinalNumerator s j).eval (k.val : ℝ)| else 0
  have hsub : T ⊆ S := powerset_mono.mpr (erase_subset _ _)
  have hks (s : Finset (Fin n)) (hs : s ∈ T) : k ∉ s :=
    fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl
  have heq : ∑ s ∈ T, f s = ∑ s ∈ S, f s := by
    apply sum_subset hsub
    intro s hs h
    have hj : j ∉ s := fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl
    have hks' : k ∈ s := by
      by_contra hk'
      exact h (mem_powerset.mpr fun l hl => mem_erase.mpr
        ⟨fun he => hk' (he ▸ hl), mem_powerset.mp hs hl⟩)
    simp [f, omitted_coefficient hj hks' hk]
  have hinj : Set.InjOn (insert k : Finset (Fin n) → Finset (Fin n)) ↑T := by
    intro s hs t ht he
    simpa only [erase_insert (hks s hs), erase_insert (hks t ht)] using
      congrArg (fun A : Finset (Fin n) => A.erase k) he
  have hi : T.image (insert k) ⊆ S := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (insert_subset (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)
      (mem_powerset.mp (hsub ht)))
  change _ * ((∑ s ∈ S, f s) / _) ≤ (∑ s ∈ S, g s) / _
  rw [← heq, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (realMatrix_det_pos _).le
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi (f := g)
    (fun s _ _ => by unfold g; split <;> positivity))
  rw [sum_image hinj]
  apply sum_le_sum
  intro s hs
  have hcount : (freeNodes (insert k s) j.val).card ≤ (freeNodes s j.val).card := by
    apply card_le_card
    apply filter_subset_filter
    intro l hl
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
    exact mem_image_of_mem _ (mem_sdiff.mpr
      ⟨mem_univ _, fun h => (mem_sdiff.mp hi).2 (mem_insert_of_mem h)⟩)
  unfold f g
  by_cases h : stableMask j.val s
  · have hmask : defectMask j.val (insert k s) :=
      (hcount.trans h).trans (Nat.add_le_add_right (stableDefect_le_insert s k) 2)
    rw [if_pos h, if_pos hmask, ← cardinalNumerator_transfer j k hne (hks s hs) hk,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((k.val + 1).factorial : ℝ))]
  · rw [if_neg h, mul_zero]
    split <;> positivity

private theorem stableCoeff_bound (j : Fin n) {k : ℕ} (hk : k < n) :
    stableCoeff j (k + 1) ≤
      ((if k = j.val then 1 else 0) + weakEval j k) / ((k + 1).factorial : ℝ) := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  by_cases ht : k + 1 < n
  · let i : Fin n := ⟨k, hk⟩
    have hi : i.val = k := rfl
    rw [← hi]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl]
      exact (mul_le_mul_of_nonneg_left (stableCoeff_le i _) (by positivity)).trans
        ((coeffMass_diagonal i ht).trans (le_add_of_nonneg_right (weakEval_nonneg _ _)))
    · rw [if_neg (fun h' => h (Fin.ext h'.symm)), zero_add]
      exact stableCoeff_transfer j i h ht
  · have hz (s : Finset (Fin n)) : (cardinalNumerator s j).coeff (k + 1) = 0 :=
      notMem_support_iff.mp (fun h => ht (cardinalNumerator_support_lt h))
    simp only [stableCoeff, hz, abs_zero, ite_self, sum_const_zero, zero_div, mul_zero]
    exact add_nonneg (by split <;> norm_num) (weakEval_nonneg _ _)

private theorem stable_row_sum_le (j : Fin n) (hj : 0 < j.val) :
    ∑ k ∈ range n, stableCoeff j (k + 1) ≤
      weakEval j 1 + 2 * ∑ k ∈ Ico 1 n, stableCoeff j (k + 1) := by
  let T := (univ.erase j).powerset
  let F (k : ℕ) (s : Finset (Fin n)) := if stableMask j.val s then
    |(cardinalNumerator s j).coeff (k + 1)| else 0
  let G (s : Finset (Fin n)) := if defectMask j.val s then
    |(cardinalNumerator s j).eval (1 : ℝ)| else 0
  have hl (s : Finset (Fin n)) (hs : s ∈ T) :
      F 0 s ≤ G s + ∑ k ∈ Ico 1 n, F k s := by
    by_cases h : stableMask j.val s
    · have hjs : j ∉ s := fun hh => (mem_erase.mp (mem_powerset.mp hs hh)).1 rfl
      have hw := stableMask_defect h
      simpa only [F, G, if_pos h, if_pos hw, if_neg hj.ne', zero_add] using cardinal_linear_le j hjs
    · simp only [F, if_neg h, sum_const_zero, add_zero]
      unfold G
      split <;> positivity
  have h := sum_le_sum hl
  rw [sum_add_distrib, sum_comm (t := Ico 1 n)] at h
  have h' : stableCoeff j 1 ≤ weakEval j 1 + ∑ k ∈ Ico 1 n, stableCoeff j (k + 1) := by
    have hh := div_le_div_of_nonneg_right h (realMatrix_det_pos n).le
    rw [add_div, sum_div (s := Ico 1 n)] at hh
    simpa only [stableCoeff, weakEval, Nat.cast_one, F, G, T, Nat.zero_add] using hh
  rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ n), sum_range_one]
  simpa only [two_mul, ← add_assoc] using add_le_add_right h' (∑ k ∈ Ico 1 n, stableCoeff j (k + 1))

private theorem stable_factorial_half (k : ℕ) :
    1 / ((k + 1).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
  have hf : 2 ^ k ≤ (k + 1).factorial := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ', Nat.factorial_succ (k + 1)]
      exact Nat.mul_le_mul (by omega) ih
  rw [div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hf)

private theorem stable_half_split {j k : ℕ} (h : j ≤ k) :
    (1 / 2 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ j * (3 / 4 : ℝ) ^ k := by
  apply (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4 * (3 / 4)) k).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    (by positivity)

/-- Absolute coefficient rows selected by a transfer-stable prefix defect
have a uniform geometric bound. -/
theorem stable_rows :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (j : Fin n), 0 < j.val →
      (∑ k ∈ range n, (∑ s ∈ (Finset.univ.erase j).powerset,
        if (freeNodes s j.val).card ≤ stableDefect s + 2 then
          |(cardinalNumerator s j).coeff (k + 1)| else 0) / (realMatrix n).det) ≤
        C * (3 / 4 : ℝ) ^ j.val := by
  obtain ⟨C, hC, hbelow⟩ := weakEval_below
  obtain ⟨K, hK, hK'⟩ := free_nodes_moment
  let W := 1 + C + K
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨C + 8 * W, by positivity, fun n j hj => ?_⟩
  change (∑ k ∈ range n, stableCoeff j (k + 1)) ≤ _
  let r : ℝ := 3 / 4
  have hr : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hr2 : (1 / 2 : ℝ) ≤ r := by norm_num [r]
  have hb (x : ℕ) (hx : 0 < x) (hxj : x ≤ j.val) : weakEval j x ≤ C * r ^ j.val :=
    (hbelow n j x hx hxj).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr2 _) hC)
  have hterm (k : ℕ) (hk : k ∈ Ico 1 n) :
      stableCoeff j (k + 1) ≤ W * r ^ j.val * r ^ k := by
    have hkn := (mem_Ico.mp hk).2
    apply (stableCoeff_bound j hkn).trans
    by_cases hkj : k ≤ j.val
    · rw [add_div]
      have hdiag : (if k = j.val then (1 : ℝ) else 0) / ((k + 1).factorial : ℝ) ≤
          r ^ j.val * r ^ k := by
        split_ifs with he
        · subst k
          exact (stable_factorial_half _).trans (stable_half_split le_rfl)
        · rw [zero_div]
          positivity
      have hrest : weakEval j k / ((k + 1).factorial : ℝ) ≤ C * r ^ j.val * r ^ k := by
        rw [← mul_one_div]
        exact mul_le_mul (hb k (mem_Ico.mp hk).1 hkj)
          ((stable_factorial_half _).trans (pow_le_pow_left₀ (by norm_num) hr2 _))
          (by positivity) (by positivity)
      apply (add_le_add hdiag hrest).trans
      have hWC : 1 + C ≤ W := le_add_of_nonneg_right hK
      calc
        _ = (1 + C) * r ^ j.val * r ^ k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWC (pow_nonneg hr _))
          (pow_nonneg hr _)
    · rw [if_neg (by omega), zero_add]
      have hgt : j.val < k := by omega
      apply (div_le_div_of_nonneg_right (weakEval_le j k)
        (by positivity : 0 ≤ ((k + 1).factorial : ℝ))).trans
      apply (mass_above_tiny j hgt).trans
      let f := frozenAverage n (fun s => 1 / (((freeNodes s k).card - 2).factorial : ℝ))
      have h6 : (6 : ℝ) ^ k * f = (12 ^ k * f) * (1 / 2 : ℝ) ^ k := by
        rw [mul_right_comm, ← mul_pow]
        norm_num
      rw [h6, mul_assoc W]
      have hKW : K ≤ W := le_add_of_nonneg_left (by positivity)
      exact mul_le_mul ((hK' n k hkn).trans hKW) (stable_half_split hgt.le)
        (by positivity) hW
  have hs : (∑ k ∈ Ico 1 n, W * r ^ j.val * r ^ k) ≤ W * r ^ j.val * 4 := by
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply ((summable_geometric_of_lt_one hr hr1).sum_le_tsum (Ico 1 n)
      (fun k _ => pow_nonneg hr _)).trans
    rw [tsum_geometric_of_lt_one hr hr1]
    norm_num [r]
  apply (stable_row_sum_le j hj).trans
  apply (add_le_add (hb 1 (by decide) hj)
    (mul_le_mul_of_nonneg_left ((sum_le_sum hterm).trans hs) (by norm_num : (0 : ℝ) ≤ 2))).trans_eq
  unfold r
  ring

end
end FiniteJulia
