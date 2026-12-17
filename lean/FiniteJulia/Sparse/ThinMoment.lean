import FiniteJulia.Sparse.ThinPivot
import FiniteJulia.Sparse.ThinIteration
import FiniteJulia.Sparse.ThinCounting
import FiniteJulia.Coefficients.DefectMoment

/-! Uniform factorial decay in the number of free nodes before a cutoff.
Very sparse and very dense shift prefixes are controlled separately. -/
open Finset
open scoped Classical
namespace FiniteJulia
noncomputable section

def thinEvent {n : ℕ} (x m : ℕ) (s : Finset (Fin n)) : Prop :=
  8192 * ((freeNodes s x).card + 1) ≤ m ∧ prefixDefect s ≤ m

theorem thin_event_bound {n m x l : ℕ} (hm : 12 ≤ m) (hl : 8192*l ≤ m)
    (hx : pivotWindow*m ≤ x) (hn : x ≤ n) :
    frozenAverage n (fun s => if thinEvent x m s then 1 else 0) ≤
      Real.exp ((2*(m:ℝ)+1) - (l:ℝ)*m/8) := by
  have hw := (Nat.mul_le_mul_right m pivotWindow_lower).trans hx
  exact frozen_prefix_exp_bound (fun s hs =>
    thin_iteration hm hl (by omega) (thin_pivot_step hm hx hn) s hs.1 hs.2)

private theorem twelve_le_exp_four : (12:ℝ) ≤ Real.exp 4 := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 4
  rw [← Real.exp_nat_mul] at h₄
  norm_num at h₄
  linarith

private theorem thin_event_scaled_aux {W m x : ℕ} {y : ℝ}
    (hm : 1 ≤ m) (hx : x < W*(m+1))
    (hy : y ≤ Real.exp ((2*(m:ℝ)+1) - ((64*W+24:ℕ):ℝ)*m/8)) :
    (12:ℝ)^x * y ≤ 1 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx' : (x:ℝ) < W*((m:ℝ)+1) := by exact_mod_cast hx
  apply (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (12:ℝ)^x)).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) twelve_le_exp_four x)
    (Real.exp_nonneg _)).trans
  rw [← Real.exp_nat_mul, ← Real.exp_add,Real.exp_le_one_iff]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) W]

private theorem thin_event_scaled :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n x : ℕ, x ≤ n →
    (12:ℝ)^x * frozenAverage n
      (fun s => if thinEvent x (x / pivotWindow) s then 1 else 0) ≤ C := by
  let W := pivotWindow
  let l := 64*W+24
  let m₀ := 8192*l+12
  have hW : 0 < W := lt_of_lt_of_le (by decide : 0 < 8192) pivotWindow_lower
  have hC : (1:ℝ) ≤ 12^(W*m₀) := one_le_pow₀ (by norm_num)
  refine ⟨(12:ℝ)^(W*m₀),hC,fun n x hn => ?_⟩
  let m := x / W
  have hxm : x < W * (m+1) := (Nat.div_lt_iff_lt_mul hW).mp (Nat.lt_succ_self m)
    |>.trans_eq (Nat.mul_comm _ _)
  change _ * frozenAverage n (fun s => if thinEvent x m s then 1 else 0) ≤ _
  by_cases hm : m₀ ≤ m
  · have he : 8192*l + 12 ≤ m := hm
    apply le_trans _ hC
    exact thin_event_scaled_aux (by omega : 1 ≤ m) hxm
      (thin_event_bound (by omega) (by omega : 8192*l ≤ m) (Nat.mul_div_le x W) hn)
  · have hle : frozenAverage n (fun s => if thinEvent x m s then 1 else 0) ≤ 1 := by
      apply le_trans _ (frozenAverage_const n 1).le
      apply frozenAverage_mono
      intro s
      split <;> norm_num
    exact (mul_le_of_le_one_right (by positivity) hle).trans
      (pow_le_pow_right₀ (by norm_num) (hxm.le.trans (Nat.mul_le_mul_left W (by omega))))

private theorem scaled_factorial_aux {W m x k b : ℕ}
    (hx : x < W*(m+1)) (hk : ¬(8192*(k+1) ≤ m ∧ b ≤ m)) :
    (12:ℝ)^x * (1 / ((k-2).factorial:ℝ)) ≤
      (12:ℝ)^(W*8192*3) * Real.exp (12^(W*8192):ℝ) +
        Real.exp (12^W:ℝ) * (b.factorial:ℝ) := by
  rcases not_and_or.mp hk with hk|hb
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hx' : x ≤ W*8192*3 + (W*8192)*(k-2) := by
      apply hx.le.trans
      calc
        _ ≤ W * (8192 * (3 + (k-2))) := Nat.mul_le_mul_left W (by omega)
        _ = _ := by ring
    rw [mul_one_div]
    apply (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 12) hx')
      (by positivity : 0 ≤ ((k-2).factorial:ℝ))).trans
    rw [pow_add,pow_mul (12:ℝ) (W*8192) (k-2),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) _) (by positivity)
  · apply le_add_of_nonneg_of_le (by positivity)
    have hx' := hx.le.trans (Nat.mul_le_mul_left W (show m+1 ≤ b by omega))
    have h₁ : (1:ℝ) ≤ (k-2).factorial := by exact_mod_cast Nat.factorial_pos (k-2)
    apply (mul_le_of_le_one_right (by positivity) (one_div_le_one_div_of_le zero_lt_one h₁
      |>.trans (by norm_num : (1:ℝ) / 1 ≤ 1))).trans
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 12) hx').trans
    rw [pow_mul]
    exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (by positivity) _)

/-- After averaging over the finite determinant expansion, a factorial in
the number of positive roots absorbs a fixed exponential in the cutoff. -/
theorem free_nodes_moment :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n x : ℕ, x < n →
      (12:ℝ)^x * frozenAverage n
        (fun s => 1 / (((freeNodes s x).card - 2).factorial:ℝ)) ≤ K := by
  obtain ⟨C,hC,hthin⟩ := thin_event_scaled
  obtain ⟨D,hD,hprefix⟩ := prefix_factorial_bound
  let W := pivotWindow
  let A := (12:ℝ)^(W*8192*3) * Real.exp (12^(W*8192):ℝ)
  let B := Real.exp (12^W:ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := Real.exp_nonneg _
  have hC0 := zero_lt_one.trans_le hC
  have hD0 := zero_lt_one.trans_le hD
  have hW : 0 < W := lt_of_lt_of_le (by decide : 0 < 8192) pivotWindow_lower
  refine ⟨A + B * D + C, by positivity, fun n x hn => ?_⟩
  let m := x / W
  have hxm : x < W * (m+1) := (Nat.div_lt_iff_lt_mul hW).mp (Nat.lt_succ_self m)
    |>.trans_eq (Nat.mul_comm _ _)
  have h (s : Finset (Fin n)) :
      (12:ℝ)^x * (1 / (((freeNodes s x).card-2).factorial:ℝ)) ≤
        A + B * ((prefixDefect s).factorial:ℝ) +
        (12:ℝ)^x * (if thinEvent x m s then 1 else 0) := by
    split_ifs with ht
    · apply le_add_of_nonneg_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hf : (1:ℝ) ≤ ((freeNodes s x).card - 2).factorial :=
        by exact_mod_cast Nat.factorial_pos _
      exact (one_div_le_one_div_of_le zero_lt_one hf).trans (by norm_num)
    · rw [mul_zero, add_zero]
      exact scaled_factorial_aux hxm ht
  rw [← frozenAverage_mul]
  apply (frozenAverage_mono h).trans
  rw [frozenAverage_add,frozenAverage_add,frozenAverage_const,frozenAverage_mul,frozenAverage_mul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hprefix n) hB))
    (hthin n x hn.le)

end
end FiniteJulia
