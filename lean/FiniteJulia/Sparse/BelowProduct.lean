import FiniteJulia.Germs.PowerProduct
import Mathlib.Order.Interval.Finset.Nat

open Finset
open scoped BigOperators Real

namespace FiniteJulia

private theorem factorial_le_prod_positive (T : Finset ℕ) (h0 : 0 ∉ T) :
    T.card.factorial ≤ ∏ k ∈ T, k := by
  induction T using Finset.induction_on_max with
  | h0 => simp
  | step a T hmax ih =>
    have ha : a ∉ T := fun h => (hmax a h).false
    have hT₀ : 0 ∉ T := fun h => h0 (Finset.mem_insert_of_mem h)
    have ha₀ : 0 < a := Nat.pos_of_ne_zero fun h => h0 (h ▸ Finset.mem_insert_self a T)
    have hsub : insert a T ⊆ Icc 1 a := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Finset.mem_Icc.mpr ⟨ha₀, le_rfl⟩
      · exact Finset.mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero fun h => hT₀ (h ▸ hk), (hmax k hk).le⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ha, Nat.card_Icc, Nat.add_sub_cancel] at hcard
    rw [Finset.card_insert_of_notMem ha, Nat.factorial_succ, Finset.prod_insert ha]
    exact Nat.mul_le_mul hcard (ih hT₀)

private theorem factorial_le_prod_inj {T : Finset ℕ} {f : ℕ → ℕ}
    (hpos : ∀ k ∈ T, 0 < f k) (hi : Set.InjOn f T) :
    (T.card.factorial : ℝ) ≤ ∏ k ∈ T, (f k : ℝ) := by
  have hzero : 0 ∉ T.image f := by
    intro h
    obtain ⟨k, hk, hf⟩ := Finset.mem_image.mp h
    exact (hpos k hk).ne' hf
  rw [← Nat.cast_prod]
  have h := factorial_le_prod_positive (T.image f) hzero
  rw [Finset.card_image_of_injOn hi, Finset.prod_image hi] at h
  exact_mod_cast h

private theorem power_numerator_ratio_bound (x : ℕ) (Y : Finset ℕ)
    (hpos : ∀ k ∈ Y, 0 < k) :
    (∏ k ∈ Y, |(k : ℝ) ^ (33 / 32 : ℝ) - (x : ℝ) ^ (33 / 32 : ℝ)| /
        (k : ℝ) ^ (33 / 32 : ℝ)) ≤ Real.exp (2 * (x : ℝ)) := by
  let f (k : ℕ) := |(k : ℝ) ^ (33 / 32 : ℝ) - (x : ℝ) ^ (33 / 32 : ℝ)| /
    (k : ℝ) ^ (33 / 32 : ℝ)
  let A := Y.filter (fun k => k < x)
  let B := Y.filter (fun k => ¬ k < x)
  have hA : (∏ k ∈ A, f k) ≤ Real.exp (2 * (x : ℝ)) := by
    calc
      _ ≤ ∏ k ∈ A, ((x : ℝ) / (k : ℝ)) ^ 2 := by
        apply Finset.prod_le_prod (fun k _ => by dsimp [f]; positivity)
        intro k hk
        obtain ⟨hkY, hkx⟩ := Finset.mem_filter.mp hk
        have hkR : (0 : ℝ) < k := by exact_mod_cast hpos k hkY
        have hkxR : (k : ℝ) ≤ x := by exact_mod_cast hkx.le
        have hp : (0 : ℝ) ≤ 33 / 32 := by norm_num
        have habs := sub_nonpos.mpr (Real.rpow_le_rpow hkR.le hkxR hp)
        dsimp [f]
        rw [abs_of_nonpos habs, neg_sub]
        calc
          _ ≤ (x : ℝ) ^ (33 / 32 : ℝ) / (k : ℝ) ^ (33 / 32 : ℝ) :=
            div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
          _ = ((x : ℝ) / (k : ℝ)) ^ (33 / 32 : ℝ) :=
            (Real.div_rpow (Nat.cast_nonneg _) hkR.le _).symm
          _ ≤ ((x : ℝ) / (k : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hkR).mpr hkxR) (by norm_num)
      _ = (∏ k ∈ A, (x : ℝ) / (k : ℝ)) ^ 2 := Finset.prod_pow _ _ _
      _ ≤ (Real.exp (x : ℝ)) ^ 2 := by
        apply pow_le_pow_left₀ (Finset.prod_nonneg (fun k _ => by positivity))
        have hfac : (A.card.factorial : ℝ) ≤ ∏ k ∈ A, (k : ℝ) :=
          factorial_le_prod_inj (f := id) (fun k hk => hpos k (Finset.mem_filter.mp hk).1)
            (fun _ _ _ _ h => h)
        rw [Finset.prod_div_distrib, Finset.prod_const]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac).trans
          (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _)
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hB : (∏ k ∈ B, f k) ≤ 1 := by
    refine Finset.prod_le_one (fun k _ => by dsimp [f]; positivity) fun k hk => ?_
    obtain ⟨hkY, hkx⟩ := Finset.mem_filter.mp hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hpos k hkY
    have hxkR : (x : ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_gt hkx
    have hp : (0 : ℝ) ≤ 33 / 32 := by norm_num
    dsimp [f]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _) hxkR hp)),
      div_le_iff₀ (Real.rpow_pos_of_pos hkR _), one_mul]
    exact sub_le_self _ (by positivity)
  change (∏ k ∈ Y, f k) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not Y (fun k => k < x) f]
  simpa only [mul_one] using mul_le_mul hA hB
    (Finset.prod_nonneg (fun k _ => by dsimp [f]; positivity)) (Real.exp_nonneg _)

/-- A uniform exponential bound for the power-spaced product when the evaluation node is below the reference node. -/
theorem below_product_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (j x : ℕ) (Y : Finset ℕ),
      0 < x → x < j → j ∉ Y → (∀ k ∈ Y, 0 < k) →
      (∏ k ∈ Y, |(k : ℝ) ^ (33 / 32 : ℝ) - (x : ℝ) ^ (33 / 32 : ℝ)| /
        |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|) ≤ C ^ j := by
  obtain ⟨C, hC, hCprod⟩ := power_product_bound
  refine ⟨C * Real.exp 2, one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp (by norm_num)), ?_⟩
  intro j x Y hx hxj hnot hpos
  let d (k : ℕ) : ℝ := |(k : ℝ) ^ (33 / 32 : ℝ) - (j : ℝ) ^ (33 / 32 : ℝ)|
  let a (k : ℕ) : ℝ := |(k : ℝ) ^ (33 / 32 : ℝ) - (x : ℝ) ^ (33 / 32 : ℝ)|
  let b (k : ℕ) : ℝ := (k : ℝ) ^ (33 / 32 : ℝ)
  have hb (k : ℕ) (hk : k ∈ Y) : 0 < b k :=
    Real.rpow_pos_of_pos (by exact_mod_cast hpos k hk) _
  change (∏ k ∈ Y, a k / d k) ≤ _
  calc
    _ = (∏ k ∈ Y, b k / d k) * ∏ k ∈ Y, a k / b k := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [mul_comm (b k / d k), ← mul_div_assoc, div_mul_cancel₀ _ (hb k hk).ne']
    _ ≤ C ^ j * Real.exp (2 * (x : ℝ)) :=
      mul_le_mul (hCprod j Y (hx.trans hxj) hnot hpos) (power_numerator_ratio_bound x Y hpos)
        (Finset.prod_nonneg (fun k _ => by dsimp [a, b]; positivity)) (by positivity)
    _ ≤ C ^ j * Real.exp (2 * (j : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_left 2 hxj.le))
        (by positivity)
    _ = (C * Real.exp 2) ^ j := by rw [mul_comm (2 : ℝ), Real.exp_nat_mul, mul_pow]

private theorem factorial_le_prod_left {Y : Finset ℕ} {j : ℕ}
    (hY : ∀ k ∈ Y, k < j) :
    (Y.card.factorial : ℝ) ≤ ∏ k ∈ Y, |(j : ℝ) - (k : ℝ)| := by
  calc
    _ ≤ ∏ k ∈ Y, ((j - k : ℕ) : ℝ) :=
      factorial_le_prod_inj (fun k hk => Nat.sub_pos_of_lt (hY k hk)) (by
        intro k hk l hl h
        have hk' := hY k hk
        have hl' := hY l hl
        change j - k = j - l at h
        omega)
    _ = _ := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Nat.cast_sub (hY k hk).le, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (hY k hk).le))]

private theorem factorial_le_prod_right {Y : Finset ℕ} {j : ℕ}
    (hY : ∀ k ∈ Y, j < k) :
    (Y.card.factorial : ℝ) ≤ ∏ k ∈ Y, |(j : ℝ) - (k : ℝ)| := by
  calc
    _ ≤ ∏ k ∈ Y, ((k - j : ℕ) : ℝ) :=
      factorial_le_prod_inj (fun k hk => Nat.sub_pos_of_lt (hY k hk)) (by
        intro k hk l hl h
        have hk' := hY k hk
        have hl' := hY l hl
        change k - j = l - j at h
        omega)
    _ = _ := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Nat.cast_sub (hY k hk).le, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (hY k hk).le)),
        neg_sub]

/-- Distinct positive distances on either side of the reference node give a factorial denominator. -/
theorem small_node_product (x j : ℕ) (Y : Finset ℕ) (hj : 0 < j) (hnot : j ∉ Y) :
    (∏ k ∈ Y, ((x : ℝ) / |(j : ℝ) - (k : ℝ)|)) ≤
      (2 * (x : ℝ)) ^ Y.card / (Y.card.factorial : ℝ) := by
  let A := Y.filter (fun k => k < j)
  let B := Y.filter (fun k => ¬ k < j)
  let d (k : ℕ) : ℝ := |(j : ℝ) - (k : ℝ)|
  have hA (k : ℕ) (hk : k ∈ A) : k < j := (Finset.mem_filter.mp hk).2
  have hB (k : ℕ) (hk : k ∈ B) : j < k := by
    obtain ⟨hkY, hkj⟩ := Finset.mem_filter.mp hk
    have hne : j ≠ k := fun h => hnot (h ▸ hkY)
    omega
  have hcard : A.card + B.card = Y.card :=
    Finset.filter_card_add_filter_neg_card_eq_card (fun k => k < j)
  have hchoose_eq : (Y.card.choose A.card : ℝ) * (A.card.factorial : ℝ) *
      (B.card.factorial : ℝ) = (Y.card.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show A.card ≤ Y.card by omega)
    rw [show Y.card - A.card = B.card by omega] at h
    exact_mod_cast h
  have hchoose : (Y.card.choose A.card : ℝ) ≤ (2 : ℝ) ^ Y.card := by
    exact_mod_cast Nat.choose_le_two_pow Y.card A.card
  have hden : 0 < ∏ k ∈ Y, d k := by
    refine Finset.prod_pos fun k hk => ?_
    by_cases hzero : k = 0
    · subst k
      have hjR : (0 : ℝ) < j := by exact_mod_cast hj
      simpa [d, abs_of_pos hjR] using hjR
    · exact abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast
        (show j ≠ k from fun h => hnot (h ▸ hk))))
  have hfac : (Y.card.factorial : ℝ) ≤ (2 : ℝ) ^ Y.card * ∏ k ∈ Y, d k := by
    rw [← Finset.prod_filter_mul_prod_filter_not Y (fun k => k < j) d]
    calc
      _ = (Y.card.choose A.card : ℝ) * ((A.card.factorial : ℝ) * (B.card.factorial : ℝ)) := by
        rw [← mul_assoc, hchoose_eq]
      _ ≤ (2 : ℝ) ^ Y.card * ((∏ k ∈ A, d k) * ∏ k ∈ B, d k) :=
        mul_le_mul hchoose
          (mul_le_mul (factorial_le_prod_left hA) (factorial_le_prod_right hB)
            (by positivity) (Finset.prod_nonneg (fun k _ => abs_nonneg _)))
          (by positivity) (by positivity)
  change (∏ k ∈ Y, (x : ℝ) / d k) ≤ _
  rw [Finset.prod_div_distrib, Finset.prod_const, div_le_div_iff₀ hden (by positivity)]
  calc
    _ ≤ (x : ℝ) ^ Y.card * ((2 : ℝ) ^ Y.card * ∏ k ∈ Y, d k) :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = _ := by rw [mul_pow]; ring

end FiniteJulia
