import FiniteJulia.Sparse.SparseGrid
import FiniteJulia.Sparse.SparsePivot

open Finset Polynomial
open scoped BigOperators

namespace FiniteJulia

noncomputable section

private theorem root_interpolants_eq {p q : ℝ[X]} {Z : Finset ℝ} {j : ℝ}
    (hjpos : 0 < j) (hz : ∀ z ∈ Z, 0 < z) (hjZ : j ∉ Z)
    (hp : ∀ z ∈ Z, p.eval z = 0) (hq : ∀ z ∈ Z, q.eval z = 0)
    (hj : p.eval j = q.eval j) (hc : p.support.card = Z.card + 1)
    (hs : p.support = q.support) : p = q := by
  classical
  by_contra he
  have hdiff : p - q ≠ 0 := sub_ne_zero.mpr he
  have hpos (z : ℝ) (hm : z ∈ insert j Z) : 0 < z := by
    rcases mem_insert.mp hm with rfl | hm
    · exact hjpos
    · exact hz _ hm
  have hroot (z : ℝ) (hm : z ∈ insert j Z) : (p - q).eval z = 0 := by
    rw [eval_sub]
    rcases mem_insert.mp hm with rfl | hm
    · rw [hj, sub_self]
    · rw [hp _ hm, hq _ hm, sub_self]
  have hsub : (p - q).support ⊆ p.support := by
    intro k hk
    by_contra hnk
    have hp0 := notMem_support_iff.mp hnk
    have hq0 := notMem_support_iff.mp (by rwa [← hs] : k ∉ q.support)
    exact (mem_support_iff.mp hk) (by rw [coeff_sub, hp0, hq0, sub_self])
  have hgt := support_card_gt_positive_roots hdiff (insert j Z) hpos hroot
  rw [card_insert_of_notMem hjZ, ← hc] at hgt
  exact hgt.not_ge (card_le_card hsub)

/-- Moving all nonpivot exponents outwards decreases the absolute pivot
coefficient of the normalized sparse interpolant. -/
theorem sparse_pivot_grid
    {p q : ℝ[X]} {Z : Finset ℝ} {j : ℝ}
    (hjpos : 0 < j) (hz : ∀ z ∈ Z, 0 < z)
    (hp : ∀ z ∈ Z, p.eval z = 0) (hq : ∀ z ∈ Z, q.eval z = 0)
    (hj : p.eval j = q.eval j) (hn : p.eval j ≠ 0)
    {u v : Fin (Z.card + 1) → ℕ} (hu : StrictMono u) (hv : StrictMono v)
    (hpu : p.support = univ.image u) (hqv : q.support = univ.image v)
    (i : Fin (Z.card + 1)) (hi : v i = u i)
    (hleft : ∀ k < i, v k ≤ u k) (hright : ∀ k > i, u k ≤ v k) :
    |q.coeff (u i)| ≤ |p.coeff (u i)| := by
  classical
  let N := Z.card + 1
  have hjZ : j ∉ Z := fun hm => hn (hp j hm)
  let rank (k : Fin N) : Fin N :=
    if h : k ≤ i then k else ⟨N + i.val - k.val, by
      have hk : i.val < k.val := lt_of_not_ge h
      have := k.isLt
      omega⟩
  have hrank_left (k : Fin N) (hk : k ≤ i) : rank k = k := by simp [rank, hk]
  have hrank_right (k : Fin N) (hk : i < k) :
      (rank k).val = N + i.val - k.val := by
    simp [rank, not_le.mpr hk]
  have hrank_above (k : Fin N) (hk : i < k) : i < rank k := by
    change i.val < (rank k).val
    rw [hrank_right k hk]
    have := k.isLt
    omega
  have hrank : Function.Involutive rank := by
    intro k
    by_cases hk : k ≤ i
    · rw [hrank_left k hk, hrank_left k hk]
    · have hki := lt_of_not_ge hk
      apply Fin.ext
      rw [hrank_right _ (hrank_above k hki), hrank_right k hki]
      have := k.isLt
      omega
  let w (m : ℕ) (k : Fin N) := if (rank k).val < m then v k else u k
  let E (m : ℕ) := univ.image (w m)
  have hmid (m : ℕ) : w m i = u i := by simp [w, hi]
  have hw (m : ℕ) : StrictMono (w m) := by
    intro a b hab
    by_cases ha : (rank a).val < m
    · by_cases hb : (rank b).val < m
      · simpa [w, ha, hb] using hv hab
      · have hai : a ≤ i := by
          by_contra! hi'
          have hib := hi'.trans hab
          rw [hrank_right a hi'] at ha
          rw [hrank_right b hib] at hb
          have hab' : a.val < b.val := hab
          omega
        have hle : v a ≤ u a := by
          rcases hai.lt_or_eq with ha' | rfl
          · exact hleft _ ha'
          · exact hi.le
        simpa [w, ha, hb] using hle.trans_lt (hu hab)
    · by_cases hb : (rank b).val < m
      · have hib : i ≤ b := by
          by_contra! hb'
          rw [hrank_left a (hab.trans hb').le] at ha
          rw [hrank_left b hb'.le] at hb
          have hab' : a.val < b.val := hab
          omega
        have hle : u b ≤ v b := by
          rcases hib.lt_or_eq with hb' | rfl
          · exact hright _ hb'
          · exact hi.ge
        simpa [w, ha, hb] using (hu hab).trans_le hle
      · simpa [w, ha, hb] using hu hab
  have hcard (m : ℕ) : (E m).card = N := by
    simp [E, card_image_of_injective _ (hw m).injective]
  choose P hPE hPZ hPj using fun m : ℕ =>
    exists_sparse_root_interpolant (hcard m) hz hjpos hjZ hn
  have hPcard (m : ℕ) : (P m).support.card = N := by rw [hPE, hcard]
  have hstep (m : ℕ) (hm : m < N) :
      |(P (m + 1)).coeff (u i)| ≤ |(P m).coeff (u i)| := by
    obtain ⟨k, hk⟩ := hrank.surjective ⟨m, hm⟩
    have hkm : (rank k).val = m := congrArg Fin.val hk
    have hk₁ : w m k = u k := by simp [w, hkm]
    have hk₂ : w (m + 1) k = v k := by simp [w, hkm]
    have hsame (a : Fin N) (ha : a ≠ k) : w m a = w (m + 1) a := by
      have hnval : (rank a).val ≠ m :=
        fun he => ha (hrank.injective (Fin.ext (he.trans hkm.symm)))
      have hlt : (rank a).val < m ↔ (rank a).val < m + 1 := by omega
      simp [w, hlt]
    by_cases he : u k = v k
    · have hww : w m = w (m + 1) := by
        funext a
        by_cases ha : a = k
        · subst a
          rw [hk₁, hk₂, he]
        · exact hsame a ha
      have hEE : E m = E (m + 1) := congrArg (univ.image) hww
      have hP : P m = P (m + 1) :=
        root_interpolants_eq hjpos hz hjZ (hPZ m) (hPZ (m + 1))
          ((hPj m).trans (hPj (m + 1)).symm) (hPcard m) (by rw [hPE, hPE, hEE])
      rw [hP]
    · have hnot : v k ∉ E m := by
        intro hmem
        obtain ⟨a, _, ha⟩ := mem_image.mp hmem
        by_cases hak : a = k
        · subst a
          exact he (hk₁.symm.trans ha)
        · exact hak ((hw (m + 1)).injective ((hsame a hak).symm.trans (ha.trans hk₂.symm)))
      have hE : E (m + 1) = insert (v k) ((E m).erase (u k)) := by
        have hmatch : (univ.erase k).image (w (m + 1)) = (univ.erase k).image (w m) :=
          image_congr (fun a ha => (hsame a (mem_erase.mp ha).1).symm)
        conv_lhs => rw [show E (m + 1) = univ.image (w (m + 1)) from rfl,
          ← insert_erase (mem_univ k), image_insert, hk₂, hmatch]
        rw [image_erase (hw m).injective, hk₁]
      have hdir : v k < u k ∧ u k < u i ∨ u i < u k ∧ u k < v k := by
        rcases lt_trichotomy k i with hki | rfl | hik
        · exact Or.inl ⟨(hleft k hki).lt_of_ne (Ne.symm he), hu hki⟩
        · exact (he hi.symm).elim
        · exact Or.inr ⟨hu hik, (hright k hik).lt_of_ne he⟩
      apply sparse_pivot_swap hjpos hz (hPZ m) (hPZ (m + 1))
        ((hPj m).trans (hPj (m + 1)).symm) (by rw [hPj]; exact hn) (hPcard m)
      · rw [hPE]
        exact mem_image.mpr ⟨i, mem_univ i, hmid m⟩
      · rw [hPE]
        exact mem_image.mpr ⟨k, mem_univ k, hk₁⟩
      · rw [hPE]
        exact hnot
      · exact hdir
      · simpa only [hPE] using hE
  have hchain (m : ℕ) (hm : m ≤ N) : |(P m).coeff (u i)| ≤ |(P 0).coeff (u i)| := by
    induction m with
    | zero => rfl
    | succ m ih => exact (hstep m (by omega)).trans (ih (by omega))
  have hE0 : E 0 = p.support := by simp [E, w, hpu]
  have hwN (k : Fin N) : w N k = v k := if_pos (rank k).isLt
  have hEN : E N = q.support := by
    change univ.image (w N) = q.support
    rw [show w N = v from funext hwN, hqv]
  have hP : P 0 = p :=
    root_interpolants_eq hjpos hz hjZ (hPZ 0) hp (hPj 0) (hPcard 0) (by rw [hPE, hE0])
  have hQ : P N = q :=
    root_interpolants_eq hjpos hz hjZ (hPZ N) hq ((hPj N).trans hj) (hPcard N)
      (by rw [hPE, hEN])
  simpa only [hP, hQ] using hchain N le_rfl

end

end FiniteJulia
