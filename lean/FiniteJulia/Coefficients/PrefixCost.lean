import FiniteJulia.Coefficients.FrozenCost
import FiniteJulia.Coefficients.BorderCollapse
import FiniteJulia.Coefficients.BorderLower
import FiniteJulia.Coefficients.BorderSingleton

/-! Localize a change of columns to a prefix of length m. All constants
in the determinant comparison depend on m, even if the ambient matrix
is much larger. -/
open Finset
namespace FiniteJulia
noncomputable section
variable {m n : ℕ}

private theorem suffix_pos (m n : ℕ) : 0 < (frozen (shiftSuffix m n)).det :=
  frozen_det_pos (fun _ h => (mem_shiftSuffix.mp h).2)

private theorem suffix_border (h : m < n) :
    (frozen (shiftSuffix m n)).det = (frozenBorder (∅ : Finset (Fin m)) (n-1)).det := by
  simpa only [map_empty,empty_union] using frozen_det_suffix h ∅

private theorem many_shift_upper (h : m < n)
    (p : Finset (Fin m)) :
    (frozen (p.map (Fin.castLEEmb h.le) ∪ shiftSuffix m n)).det ≤
      (16:ℝ)^(m*p.card) * (frozen (shiftSuffix m n)).det := by
  induction p using Finset.induction_on with
  | empty => simp
  | @insert j p hj ih =>
    let e := Fin.castLEEmb h.le
    let t := p.map e ∪ shiftSuffix m n
    have ht : e j ∉ t := by
      have hjm : (e j).val < m := j.isLt
      simp [t,hj,mem_shiftSuffix,not_le.mpr hjm]
    have hs : (frozen (insert (e j) (shiftSuffix m n))).det ≤
        (16:ℝ)^m * (frozen (shiftSuffix m n)).det := by
      have hdet := frozen_det_suffix h {j}
      rw [map_singleton, singleton_union] at hdet
      rw [suffix_border h]
      exact hdet.trans_le (frozenBorder_singleton_upper j (by omega))
    have hc := frozen_det_marginal subset_union_right ht
    rw [map_insert,insert_union,card_insert_of_notMem hj,Nat.mul_add,Nat.mul_one,pow_add]
    apply le_of_mul_le_mul_right _ (suffix_pos m n)
    refine hc.trans ?_
    apply (mul_le_mul hs ih (frozen_det_nonneg _) (mul_nonneg (by positivity) (suffix_pos m n).le)).trans_eq
    ring

private theorem prefix_ratio (h : m < n)
    (p u : Finset (Fin m)) (hp : ∀ k ∈ p, k.val+1 < m) :
    (frozen u).det * (frozen (p.map (Fin.castLEEmb h.le) ∪ shiftSuffix m n)).det ≤
      (64:ℝ)^(m*p.card) *
        (frozen ((p ∪ u).map (Fin.castLEEmb h.le) ∪ shiftSuffix m n)).det := by
  have hm := many_shift_upper h p
  have hu := frozen_det_union_cost u hp
  rw [union_comm u p] at hu
  have hb' := frozenBorder_lower (p ∪ u) (t := n-1) (by omega)
  rw [← suffix_border h,← frozen_det_suffix h] at hb'
  apply (mul_le_mul hu hm (frozen_det_nonneg _) (mul_nonneg (by positivity)
    (frozen_det_nonneg _))).trans
  calc
    _ = 64^(m*p.card) * ((frozen (p ∪ u)).det * (frozen (shiftSuffix m n)).det) := by
      rw [show (64:ℝ) = 4*16 by norm_num,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb' (by positivity)

/-- A comparison uniform in all choices of columns after the prefix. -/
theorem prefix_cost (h : m < n)
    (s : Finset (Fin n)) (u : Finset (Fin m)) (hs : ∀ k ∈ s, k.val+1 ≠ m) :
    (frozen u).det * (frozen s).det ≤
      (64:ℝ)^(m*(s.filter fun k => k.val < m).card) *
        (frozen (s ∪ u.map (Fin.castLEEmb h.le))).det := by
  by_cases hn : ∀ k ∈ s, k.val + 1 < n
  · let e := Fin.castLEEmb h.le
    let p := univ.filter fun i : Fin m => e i ∈ s
    let t := p.map e ∪ shiftSuffix m n
    have he (k : Fin m) : (e k).val = k.val := rfl
    have hm : p.map e = s.filter fun k => k.val < m := by
      ext k
      rw [mem_map,mem_filter]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨(mem_filter.mp hi).2,i.isLt⟩
      · rintro ⟨hk,hkm⟩
        exact ⟨⟨k.val,hkm⟩,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
    have hc := (congrArg Finset.card hm).symm
    rw [card_map] at hc
    have hp (k : Fin m) (hk : k ∈ p) : k.val+1 < m := by
      have hne := hs (e k) (mem_filter.mp hk).2
      rw [he] at hne
      omega
    have hst : s ⊆ t := by
      intro k hk
      by_cases hkm : k.val < m
      · exact mem_union_left _ (by rw [hm]; exact mem_filter.mpr ⟨hk,hkm⟩)
      · exact mem_union_right _ (mem_shiftSuffix.mpr ⟨not_lt.mp hkm,hn k hk⟩)
    have ht : 0 < (frozen t).det := by
      apply frozen_det_pos
      intro k hk
      rcases mem_union.mp hk with hk|hk
      · rw [hm] at hk
        exact hn k (mem_filter.mp hk).1
      · exact (mem_shiftSuffix.mp hk).2
    have hmarg := frozen_det_union_marginal (u := u.map e) hst (by
      intro k hk hk'
      rcases mem_union.mp hk' with hk'|hk'
      · rw [hm] at hk'
        exact (mem_filter.mp hk').1
      · obtain ⟨i,_,rfl⟩ := mem_map.mp hk
        exact False.elim ((not_le.mpr i.isLt) (mem_shiftSuffix.mp hk').1))
    have hcost := prefix_ratio h p u hp
    rw [map_union, union_right_comm] at hcost
    rw [hc]
    apply le_of_mul_le_mul_right _ ht
    calc
      _ = ((frozen u).det * (frozen t).det) * (frozen s).det := by ring
      _ ≤ (64^(m * p.card) * (frozen (t ∪ u.map e)).det) * (frozen s).det :=
        mul_le_mul_of_nonneg_right hcost (frozen_det_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc,mul_assoc]
        exact mul_le_mul_of_nonneg_left hmarg (by positivity)
  · push_neg at hn
    obtain ⟨k,hk,hkn⟩ := hn
    rw [frozen_det_zero_of_terminal hk (not_lt_of_ge hkn),mul_zero]
    exact mul_nonneg (by positivity) (frozen_det_nonneg _)

end
end FiniteJulia
