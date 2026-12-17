import FiniteJulia.Sparse.SparseSwap

/-! Moving a neighboring exponent away from a pivot decreases the magnitude
of the coefficient at that pivot. -/

open Polynomial Finset

namespace FiniteJulia

noncomputable section

private theorem sign_power_sq (k : ℕ) : (((-1 : ℝ) ^ k) ^ 2) = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem paired_rank_sign {p q : ℝ[X]} {m n i δ : ℕ}
    (hp : AlternatingCoefficients p m) (hq : AlternatingCoefficients q n)
    (hpc : p.support.card = m + 1) (hqc : q.support.card = n + 1)
    (hpi : i ∈ p.support) (hqi : i ∈ q.support)
    (h : (q.support.filter (· < i)).card = (p.support.filter (· < i)).card + δ) :
    0 < ((-1 : ℝ) ^ δ * (p.trailingCoeff * q.trailingCoeff)) * (p.coeff i * q.coeff i) := by
  let r := (p.support.filter (· < i)).card
  have hp' := hp.coeff_mul_trailing_sign hpc hpi
  have hq' := hq.coeff_mul_trailing_sign hqc hqi
  rw [h, pow_add] at hq'
  calc
    _ < (((-1 : ℝ) ^ r * p.coeff i) * p.trailingCoeff) *
        (((-1 : ℝ) ^ r * (-1 : ℝ) ^ δ * q.coeff i) * q.trailingCoeff) := mul_pos hp' hq'
    _ = (((-1 : ℝ) ^ r) ^ 2) *
        (((-1 : ℝ) ^ δ * (p.trailingCoeff * q.trailingCoeff)) * (p.coeff i * q.coeff i)) := by ring
    _ = _ := by rw [sign_power_sq, one_mul]

/-- The pivot coefficient cannot increase in magnitude when one other exponent
moves strictly farther away on the same side of the pivot. -/
theorem sparse_pivot_swap {p q : ℝ[X]} {Z : Finset ℝ} {j : ℝ} {e a b : ℕ}
    (hjpos : 0 < j) (hz : ∀ z ∈ Z, 0 < z)
    (hp : ∀ z ∈ Z, p.eval z = 0) (hq : ∀ z ∈ Z, q.eval z = 0)
    (hj : p.eval j = q.eval j) (hn : p.eval j ≠ 0)
    (hc : p.support.card = Z.card + 1) (he : e ∈ p.support) (ha : a ∈ p.support)
    (hb : b ∉ p.support) (hdir : b < a ∧ a < e ∨ e < a ∧ a < b)
    (hs : q.support = insert b (p.support.erase a)) :
    |q.coeff e| ≤ |p.coeff e| := by
  let d := p - q
  have hpne : p ≠ 0 := fun h => hn (by simp [h])
  have hqne : q ≠ 0 := fun h => hn (by simp [hj, h])
  have hca : a ≠ e := by rcases hdir with h | h <;> omega
  have hqa : q.coeff a = 0 := by
    apply notMem_support_iff.mp
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    simp [hs, hab]
  have hqe : e ∈ q.support := by
    rw [hs]
    exact mem_insert_of_mem (mem_erase.mpr ⟨hca.symm, he⟩)
  have hda : d.coeff a = p.coeff a := by simp [d, hqa]
  have hdne : d ≠ 0 := fun h => (mem_support_iff.mp ha) (by simpa [h] using hda.symm)
  have hqc : q.support.card = Z.card + 1 := by
    rw [hs, card_insert_of_notMem (fun h => hb (mem_of_mem_erase h)), card_erase_of_mem ha]
    omega
  have hds : d.support = insert b p.support :=
    sparse_swap_sub_support hjpos hz hp hq hj hn hc ha hb hs
  have hjZ : j ∉ Z := fun h => hn (hp j h)
  have hdc : d.support.card = (insert j Z).card + 1 := by
    rw [hds, card_insert_of_notMem hb, card_insert_of_notMem hjZ, hc]
  have hdz (z : ℝ) (h : z ∈ insert j Z) : d.eval z = 0 := by
    rcases mem_insert.mp h with rfl | h
    · simp [d, hj]
    · simp [d, hp z h, hq z h]
  have hdpos (z : ℝ) (h : z ∈ insert j Z) : 0 < z :=
    (mem_insert.mp h).elim (fun h => h ▸ hjpos) (hz z)
  obtain ⟨hP⟩ := sparse_alternating hpne hz hp hc
  obtain ⟨hQ⟩ := sparse_alternating hqne hz hq hqc
  obtain ⟨hD⟩ := sparse_alternating hdne hdpos hdz hdc
  have hlead := sparse_leading_mul_pos hjpos hz hp hq hj hn hc hqc
  have htr : 0 < p.trailingCoeff * q.trailingCoeff := by
    apply pos_of_mul_pos_left (b := p.leadingCoeff * q.leadingCoeff) _ hlead.le
    calc
      0 < (((-1 : ℝ) ^ Z.card * p.leadingCoeff) * p.trailingCoeff) *
          (((-1 : ℝ) ^ Z.card * q.leadingCoeff) * q.trailingCoeff) :=
        mul_pos (hP.leading_mul_trailing_sign hc) (hQ.leading_mul_trailing_sign hqc)
      _ = (((-1 : ℝ) ^ Z.card) ^ 2) *
          ((p.trailingCoeff * q.trailingCoeff) * (p.leadingCoeff * q.leadingCoeff)) := by ring
      _ = _ := by rw [sign_power_sq, one_mul]
  have hqRank : (q.support.filter (· < e)).card = (p.support.filter (· < e)).card := by
    rw [hs, filter_insert, filter_erase]
    rcases hdir with h | h
    · rw [if_pos (h.1.trans h.2), card_insert_of_notMem, card_erase_of_mem (mem_filter.mpr ⟨ha, h.2⟩)]
      · have hpos : 0 < (p.support.filter (· < e)).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, h.2⟩⟩
        omega
      · exact fun hh => hb (mem_filter.mp (mem_of_mem_erase hh)).1
    · rw [if_neg (not_lt.mpr (h.1.trans h.2).le), erase_eq_of_notMem]
      exact fun hh => (not_lt_of_ge h.1.le) (mem_filter.mp hh).2
  have hpq : 0 < p.coeff e * q.coeff e := by
    have h := paired_rank_sign hP hQ hc hqc he hqe (δ := 0) (by simpa using hqRank)
    exact pos_of_mul_pos_right (by simpa using h) htr.le
  have hdRank (i : ℕ) :
      (d.support.filter (· < i)).card = (p.support.filter (· < i)).card +
        (if b < i then 1 else 0) := by
    rw [hds, filter_insert]
    split_ifs
    · rw [card_insert_of_notMem (fun h => hb (mem_filter.mp h).1)]
    · rw [Nat.add_zero]
  have hdelta : (b < a) ↔ (b < e) := by rcases hdir with h | h <;> omega
  have hAD : a ∈ d.support := by rw [hds]; exact mem_insert_of_mem ha
  have hED : e ∈ d.support := by rw [hds]; exact mem_insert_of_mem he
  let δ := if b < a then 1 else 0
  have hshift : 0 < (-1 : ℝ) ^ δ * (p.trailingCoeff * d.trailingCoeff) := by
    have h := paired_rank_sign hP hD hc hdc ha hAD (hdRank a)
    rw [hda] at h
    exact pos_of_mul_pos_left h (mul_self_nonneg _)
  have hpD : 0 < p.coeff e * d.coeff e := by
    have h := paired_rank_sign hP hD hc hdc he hED (δ := δ) (by
      simpa [δ, hdelta] using hdRank e)
    exact pos_of_mul_pos_right h hshift.le
  change 0 < p.coeff e * (p - q).coeff e at hpD
  rw [coeff_sub] at hpD
  rcases mul_pos_iff.mp hpq with ⟨hp', hq'⟩ | ⟨hp', hq'⟩
  · rw [abs_of_pos hp', abs_of_pos hq']
    exact (sub_pos.mp (pos_of_mul_pos_right hpD hp'.le)).le
  · rw [abs_of_neg hp', abs_of_neg hq']
    exact neg_le_neg (sub_neg.mp (neg_of_mul_pos_right hpD hp'.le)).le

end

end FiniteJulia
