import FiniteJulia.Systems.ShiftKernel
import FiniteJulia.Systems.PositiveMatrix

/-! Unconditional, dimension-independent bounds on the shifted diagonal
and paired entries of the rational Julia inverse. -/

namespace FiniteJulia
noncomputable section
variable {n : ℕ}

private theorem varyShifts_det_pos (i j : Fin n) (s t : ℚ)
    (hp : ∀ c : Fin (n + 1), 0 ≤ 1 + (if c = i.castSucc then s else 0) +
      (if c = j.castSucc then t else 0)) :
    0 < (varyShifts i j s t).det := by
  let v (c : Fin (n + 1)) : ℝ :=
    1 + (if c = i.castSucc then (s : ℝ) else 0) +
      (if c = j.castSucc then (t : ℝ) else 0)
  have hv : ∀ c, 0 ≤ v c := by
    intro c
    have h := hp c
    dsimp [v]
    split_ifs at * <;> exact_mod_cast h
  have hm : shiftedVandermonde v = (Rat.castHom ℝ).mapMatrix (varyShifts i j s t) := by
    ext r c
    have hi : (r = i.succ ∧ c = i.castSucc) ↔ r.val = c.val + 1 ∧ c = i.castSucc := by
      rw [and_congr_left_iff]
      intro hc
      rw [hc,← Fin.val_inj]
      rfl
    have hj : (r = j.succ ∧ c = j.castSucc) ↔ r.val = c.val + 1 ∧ c = j.castSucc := by
      rw [and_congr_left_iff]
      intro hc
      rw [hc,← Fin.val_inj]
      rfl
    by_cases h : r.val = c.val + 1
    · simp [v, shiftedVandermonde, varyShifts,linearSystem,hi,hj,h]
      split_ifs <;> push_cast <;> ring
    · simp [v, shiftedVandermonde, varyShifts,linearSystem,hi,hj,h]
  have h := shiftedVandermonde_det_pos v hv
  rw [hm, ← RingHom.map_det] at h
  change (0 : ℝ) < ((varyShifts i j s t).det : ℝ) at h
  exact_mod_cast h

/-- Every shifted diagonal entry of the inverse is between -1 and 0. -/
theorem inverse_shift_diagonal (i : Fin n) :
    -1 < (linearSystem (n + 1))⁻¹ i.castSucc i.succ ∧
      (linearSystem (n + 1))⁻¹ i.castSucc i.succ ≤ 0 := by
  have hM := zero_lt_one.trans_le (one_le_linearSystem_det (n + 1))
  have h (s : ℚ) (hs : -1 ≤ s) : 0 < 1 + s * shiftEntry i i := by
    have hh := varyShifts_det_pos i i s 0 (by
      intro c
      by_cases hc : c = i.castSucc <;> simp [hc]
      linarith)
    rw [det_varyShifts hM.ne'] at hh
    simpa using pos_of_mul_pos_right hh hM.le
  have hl : 0 ≤ shiftEntry i i := by
    by_contra! hneg
    have ht := h (1 / -shiftEntry i i) (le_trans (by norm_num)
      (div_pos zero_lt_one (neg_pos.mpr hneg)).le)
    rw [div_neg,neg_mul,div_mul_cancel₀ _ hneg.ne] at ht
    linarith
  have hu := h (-1) le_rfl
  unfold shiftEntry at hl hu
  constructor <;> linarith

/-- The product bound is invariant under any positive diagonal rescaling. -/
theorem inverse_shift_product (i j : Fin n) (hij : i ≠ j) :
    |(linearSystem (n + 1))⁻¹ i.castSucc j.succ *
      (linearSystem (n + 1))⁻¹ j.castSucc i.succ| ≤ 1 / 4 := by
  have hM := zero_lt_one.trans_le (one_le_linearSystem_det (n + 1))
  have h (s t : ℚ) (hs : -1 ≤ s) (ht : -1 ≤ t) : 0 < (varyShifts i j s t).det := by
    apply varyShifts_det_pos
    intro c
    by_cases hi : c = i.castSucc
    · simp [hi,hij]
      linarith
    by_cases hj : c = j.castSucc
    · simp [hj,hij.symm]
      linarith
    · simp [hi,hj]
  simpa only [shiftEntry, neg_mul_neg] using (shiftEntry_bounds_of_pos i j hM h).2.2

end
end FiniteJulia
