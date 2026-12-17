import FiniteJulia.Sparse.SparseGrid
import FiniteJulia.Sparse.SparseCardinal

open Finset Polynomial
open scoped BigOperators

namespace FiniteJulia

noncomputable section

private def realNodes (Y : Finset ℕ) : Finset ℝ :=
  Y.map ⟨fun n : ℕ => (n : ℝ), Nat.cast_injective⟩

private theorem cast_mem_nodes {Y : Finset ℕ} {k : ℕ} (hk : k ∈ Y) :
    (k : ℝ) ∈ realNodes Y := mem_map.mpr ⟨k, hk, rfl⟩

private theorem positive_realNodes {Y : Finset ℕ} (hy : ∀ k ∈ Y, 0 < k) :
    ∀ z ∈ realNodes Y, 0 < z := by
  intro z hz
  obtain ⟨k, hk, rfl⟩ := mem_map.mp hz
  change (0 : ℝ) < (k : ℝ)
  exact_mod_cast hy k hk

private theorem eval_mul_leading_pos {p : ℝ[X]} (hp : p ≠ 0)
    (hs : ∀ k, 0 ≤ p.coeff k * p.leadingCoeff) {a : ℝ}
    (ha : 0 ≤ a) (hna : 0 < a ∨ p.eval a ≠ 0) :
    0 < p.eval a * p.leadingCoeff := by
  have hterm (k : ℕ) : 0 ≤ (p.coeff k * a^k) * p.leadingCoeff := by
    rw [mul_right_comm]
    exact mul_nonneg (hs k) (pow_nonneg ha _)
  rcases hna with ha' | hna
  · rw [eval_eq_sum]
    change 0 < (∑ k ∈ p.support, p.coeff k * a^k) * p.leadingCoeff
    rw [sum_mul]
    apply sum_pos' (fun k _ => hterm k)
    refine ⟨p.natDegree, natDegree_mem_support_of_nonzero hp, ?_⟩
    rw [mul_right_comm, coeff_natDegree]
    exact mul_pos (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hp)) (pow_pos ha' _)
  · apply lt_of_le_of_ne _ (mul_ne_zero hna (leadingCoeff_ne_zero.mpr hp)).symm
    rw [eval_eq_sum]
    change 0 ≤ (∑ k ∈ p.support, p.coeff k * a^k) * p.leadingCoeff
    rw [sum_mul]
    exact sum_nonneg fun k _ => hterm k

private def nodePair (Y : Finset ℕ) (a b : ℝ) : ℝ :=
  ∏ k ∈ Y, (a - (k : ℝ)) * (b - (k : ℝ))

private theorem positive_of_shared_factor {a b c : ℝ}
    (ha : 0 < a * c) (hb : 0 < b * c) : 0 < a * b := by
  apply pos_of_mul_pos_left (b := c^2) _ (sq_nonneg c)
  convert mul_pos ha hb using 1
  ring

/-- The sign of a pair of evaluations is determined by the prescribed root
product, including at zero when the evaluation there is nonzero. -/
private theorem sparse_pair_sign {p : ℝ[X]} {Y : Finset ℕ} {a b : ℝ}
    (hp : p ≠ 0) (hr : ∀ k ∈ Y, p.eval (k : ℝ) = 0)
    (hs : p.support.card + (if 0 ∈ Y then 1 else 0) ≤ Y.card + 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : 0 < a ∨ p.eval a ≠ 0) (hb' : 0 < b ∨ p.eval b ≠ 0)
    (havoidA : ∀ k ∈ Y, a ≠ (k : ℝ)) (havoidB : ∀ k ∈ Y, b ≠ (k : ℝ)) :
    0 < (p.eval a * p.eval b) * nodePair Y a b := by
  classical
  obtain ⟨f, hf, hsign⟩ := sparse_factor_at_nodes_coeff_sign hr hs
  have hfne : f ≠ 0 := fun h => hp (by simp [hf, h])
  have hval (t : ℝ) : p.eval t = f.eval t * ∏ k ∈ Y, (t - (k : ℝ)) := by
    simp [hf, eval_prod]
  have hfa : 0 < a ∨ f.eval a ≠ 0 := ha'.imp_right fun h he => h (by rw [hval, he, zero_mul])
  have hfb : 0 < b ∨ f.eval b ≠ 0 := hb'.imp_right fun h he => h (by rw [hval, he, zero_mul])
  have heval := positive_of_shared_factor
    (eval_mul_leading_pos hfne hsign ha hfa) (eval_mul_leading_pos hfne hsign hb hfb)
  have hpair : nodePair Y a b = (∏ k ∈ Y, (a - (k : ℝ))) * (∏ k ∈ Y, (b - (k : ℝ))) :=
    prod_mul_distrib
  have hpairne : nodePair Y a b ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro k hk
    exact mul_ne_zero (sub_ne_zero.mpr (havoidA k hk)) (sub_ne_zero.mpr (havoidB k hk))
  convert mul_pos heval (sq_pos_of_ne_zero hpairne) using 1
  rw [hval a, hval b, hpair]
  ring

/-- Interpolate with an exact exponent set, allowing the value node to be
zero when exponent zero is in the prescribed set. -/
private theorem exists_root_interp_nonneg {E Y : Finset ℕ} {j : ℕ} {v : ℝ}
    (hc : E.card = Y.card + 1) (hy : ∀ k ∈ Y, 0 < k)
    (hjY : j ∉ Y) (hv : v ≠ 0) (hzE : j = 0 → 0 ∈ E) :
    ∃ p : ℝ[X], p.support = E ∧ (∀ k ∈ Y, p.eval (k : ℝ) = 0) ∧ p.eval (j : ℝ) = v := by
  classical
  by_cases hj : j = 0
  · subst j
    have hE0 := hzE rfl
    have hcard : (E.erase 0).card = (realNodes Y).card := by
      rw [card_erase_of_mem hE0, hc, realNodes, card_map]
      omega
    obtain ⟨f, hf, hval⟩ := exists_sparse_interp (E.erase 0) (realNodes Y)
      hcard (positive_realNodes hy) (fun _ => -v)
    let p : ℝ[X] := C v + f
    have hf0 : f.eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero]
      exact notMem_support_iff.mp (fun h => (notMem_erase _ _) (hf h))
    have hp0 : p.eval 0 = v := by simp [p, hf0]
    have hps : p.support ⊆ E := by
      intro i hi
      by_contra hni
      have hi0 : i ≠ 0 := fun h => hni (h ▸ hE0)
      have hfi : f.coeff i = 0 := notMem_support_iff.mp (fun h => hni (mem_of_mem_erase (hf h)))
      exact mem_support_iff.mp hi (by simp [p, coeff_add, coeff_C, hi0, hfi])
    have hpr (k : ℕ) (hk : k ∈ Y) : p.eval (k : ℝ) = 0 := by
      simpa [p] using congrArg (fun a : ℝ => v + a) (hval ⟨k, cast_mem_nodes hk⟩)
    have hpne : p ≠ 0 := fun he => hv (by simpa [he] using hp0.symm)
    have hsize : E.card ≤ p.support.card := by
      rw [hc, ← show (realNodes Y).card = Y.card by simp [realNodes]]
      apply Nat.succ_le_of_lt (support_card_gt_positive_roots hpne _ (positive_realNodes hy) ?_)
      intro z hz
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hz
      exact hpr k hk
    exact ⟨p, eq_of_subset_of_card_le hps hsize, hpr, by simpa using hp0⟩
  · have hjpos : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
    have hj' : (j : ℝ) ∉ realNodes Y := by
      intro hm
      obtain ⟨k, hk, he⟩ := mem_map.mp hm
      exact hjY (Nat.cast_injective (show (k : ℝ) = j from he) ▸ hk)
    have hc' : E.card = (realNodes Y).card + 1 := by simpa [realNodes] using hc
    obtain ⟨p, hp, hr, hv'⟩ :=
      exists_sparse_root_interpolant hc' (positive_realNodes hy) hjpos hj' hv
    exact ⟨p, hp, fun k hk => hr k (cast_mem_nodes hk), hv'⟩

private theorem sparse_truncate_step {q : ℝ[X]} {Y : Finset ℕ} {x j y : ℕ}
    (hjx : j < x) (hnot : j ∉ Y) (hx : x ∉ Y) (hy : ∀ k ∈ Y, 0 < k)
    (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0) (hs : q.support.card ≤ Y.card + 1)
    (hn : q.eval (j : ℝ) ≠ 0) (hY : y ∈ Y) (hxy : x < y) :
    ∃ p : ℝ[X], p.eval (j : ℝ) = q.eval (j : ℝ) ∧
      (∀ k ∈ Y.erase y, p.eval (k : ℝ) = 0) ∧
      p.support = q.support.erase q.natDegree ∧ |q.eval (x : ℝ)| ≤ |p.eval (x : ℝ)| := by
  classical
  let Y₀ := Y.erase y
  let E := q.support.erase q.natDegree
  have hqne : q ≠ 0 := fun he => hn (by simp [he])
  have hqcard : q.support.card = Y.card + 1 := by
    apply le_antisymm hs
    have hh := support_card_gt_positive_roots hqne (realNodes Y) (positive_realNodes hy)
      (fun z hz => by
        obtain ⟨k, hk, rfl⟩ := mem_map.mp hz
        exact hr k hk)
    rw [realNodes, card_map] at hh
    omega
  have hdeg := natDegree_mem_support_of_nonzero hqne
  have hE : E.card = Y₀.card + 1 := by
    change (q.support.erase q.natDegree).card = (Y.erase y).card + 1
    rw [card_erase_of_mem hdeg, card_erase_of_mem hY, hqcard]
    have := card_pos.mpr (⟨y, hY⟩ : Y.Nonempty)
    omega
  have hzero : j = 0 → 0 ∈ E := by
    intro hj
    have hq0 : 0 ∈ q.support := mem_support_iff.mpr (by
      rw [coeff_zero_eq_eval_zero]
      simpa [hj] using hn)
    have hdeg0 : q.natDegree ≠ 0 := by
      intro h
      have hq1 : q.support.card ≤ 1 := by
        apply le_trans (card_le_card (t := {0}) ?_) (by simp)
        intro k hk
        exact mem_singleton.mpr (by have := le_natDegree_of_mem_supp k hk; omega)
      have := card_pos.mpr (⟨y, hY⟩ : Y.Nonempty)
      omega
    exact mem_erase.mpr ⟨Ne.symm hdeg0, hq0⟩
  have hsubY : Y₀ ⊆ Y := erase_subset _ _
  have hjY₀ : j ∉ Y₀ := fun hm => hnot (hsubY hm)
  obtain ⟨p, hpE, hpr, hpj⟩ := exists_root_interp_nonneg hE
    (fun k hk => hy k (hsubY hk)) hjY₀ hn hzero
  refine ⟨p, hpj, hpr, hpE, ?_⟩
  have hpne : p ≠ 0 := fun he => hn (by simpa [he] using hpj.symm)
  let d := p - q
  have hdne : d ≠ 0 := by
    intro he
    have hpeq := sub_eq_zero.mp he
    have hm : q.natDegree ∈ p.support := by simpa [hpeq] using hdeg
    rw [hpE] at hm
    have hmE : q.natDegree ∈ q.support.erase q.natDegree := hm
    exact (notMem_erase _ _) hmE
  have hdroot (k : ℕ) (hk : k ∈ insert j Y₀) : d.eval (k : ℝ) = 0 := by
    rw [show d = p - q from rfl, eval_sub]
    rcases mem_insert.mp hk with rfl | hk
    · rw [hpj, sub_self]
    · rw [hpr _ hk, hr _ (hsubY hk), sub_self]
  have hdsub : d.support ⊆ q.support := by
    intro k hk
    by_contra! hnk
    have hp0 : p.coeff k = 0 := notMem_support_iff.mp (fun h =>
      hnk (mem_of_mem_erase (hpE ▸ h)))
    exact mem_support_iff.mp hk (by simp [d, coeff_sub, hp0, notMem_support_iff.mp hnk])
  have hdbudget : d.support.card + (if 0 ∈ insert j Y₀ then 1 else 0) ≤
      (insert j Y₀).card + 1 := by
    rw [card_insert_of_notMem hjY₀]
    change _ ≤ (Y.erase y).card + 1 + 1
    rw [card_erase_of_mem hY]
    have hYpos := card_pos.mpr (⟨y, hY⟩ : Y.Nonempty)
    by_cases hj : j = 0
    · have hd0 : 0 ∉ d.support := notMem_support_iff.mpr (by
        rw [coeff_zero_eq_eval_zero]
        simpa [hj] using hdroot j (mem_insert_self _ _))
      have hq0 : 0 ∈ q.support := mem_support_iff.mpr (by
        rw [coeff_zero_eq_eval_zero]
        simpa [hj] using hn)
      have hds : d.support ⊆ q.support.erase 0 := fun _ hk =>
        mem_erase.mpr ⟨fun he => hd0 (he ▸ hk), hdsub hk⟩
      have hh := card_le_card hds
      rw [card_erase_of_mem hq0] at hh
      simp [hj]
      omega
    · have h0 : 0 ∉ insert j (Y.erase y) := by
        intro hm
        rcases mem_insert.mp hm with hh | hh
        · exact hj hh.symm
        · exact (hy 0 (mem_of_mem_erase hh)).false.elim
      rw [if_neg h0]
      have hh := card_le_card hdsub
      omega
  have hY₀0 : 0 ∉ Y₀ := fun hm => (hy 0 (hsubY hm)).false.elim
  have hY0 : 0 ∉ Y := fun hm => (hy 0 hm).false.elim
  have hpc : p.support.card ≤ Y₀.card + 1 := by rw [hpE, hE]
  have hxp : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hyp : 0 < (y : ℝ) := by exact_mod_cast (hy y hY)
  have hjreal : (j : ℝ) < x := by exact_mod_cast hjx
  have hxyreal : (x : ℝ) < y := by exact_mod_cast hxy
  have hjavoid (k : ℕ) (hk : k ∈ Y) : (j : ℝ) ≠ k := fun he =>
    hnot ((Nat.cast_injective he).symm ▸ hk)
  have hxavoid (k : ℕ) (hk : k ∈ Y) : (x : ℝ) ≠ k := fun he =>
    hx ((Nat.cast_injective he).symm ▸ hk)
  have hyavoid (k : ℕ) (hk : k ∈ Y₀) : (y : ℝ) ≠ k := by
    exact_mod_cast (mem_erase.mp hk).1.symm
  have hqp := sparse_pair_sign hqne hr (by simpa [hY0] using hs)
    (by positivity : 0 ≤ (j : ℝ)) hxp.le (.inr hn) (.inl hxp) hjavoid hxavoid
  have hpp := sparse_pair_sign hpne hpr (by simpa [hY₀0] using hpc)
    (by positivity : 0 ≤ (j : ℝ)) hxp.le (.inr (hpj ▸ hn)) (.inl hxp)
    (fun k hk => hjavoid k (hsubY hk)) (fun k hk => hxavoid k (hsubY hk))
  have hsplit : nodePair Y (j : ℝ) x =
      (((j : ℝ) - y) * ((x : ℝ) - y)) * nodePair Y₀ (j : ℝ) x := by
    rw [show Y = insert y Y₀ from (insert_erase hY).symm]
    rw [nodePair, prod_insert (notMem_erase _ _)]
    rfl
  rw [hsplit] at hqp
  have hYneg : 0 < ((j : ℝ) - y) * ((x : ℝ) - y) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr (hjreal.trans hxyreal)) (sub_neg.mpr hxyreal)
  have hqp' : 0 < (q.eval (j : ℝ) * q.eval (x : ℝ)) * nodePair Y₀ (j : ℝ) x := by
    apply pos_of_mul_pos_left (b := ((j : ℝ) - y) * ((x : ℝ) - y)) _ hYneg.le
    convert hqp using 1
    ring
  have hsame : 0 < q.eval (x : ℝ) * p.eval (x : ℝ) := by
    apply positive_of_shared_factor (c := q.eval (j : ℝ) * nodePair Y₀ (j : ℝ) x)
    · convert hqp' using 1
      ring
    · rw [hpj] at hpp
      convert hpp using 1
      ring
  have hpp' := sparse_pair_sign hpne hpr (by simpa [hY₀0] using hpc)
    hxp.le hyp.le (.inl hxp) (.inl hyp) (fun k hk => hxavoid k (hsubY hk)) hyavoid
  have hdp := sparse_pair_sign hdne hdroot hdbudget hxp.le hyp.le (.inl hxp) (.inl hyp)
    (fun k hk => by
      rcases mem_insert.mp hk with rfl | hk
      · exact hjreal.ne'
      · exact hxavoid k (hsubY hk))
    (fun k hk => by
      rcases mem_insert.mp hk with rfl | hk
      · exact (hjreal.trans hxyreal).ne'
      · exact hyavoid k hk)
  have hdy : d.eval (y : ℝ) = p.eval (y : ℝ) := by simp [d, hr y hY]
  rw [nodePair, prod_insert hjY₀, hdy] at hdp
  have hfactor : 0 < ((x : ℝ) - j) * ((y : ℝ) - j) :=
    mul_pos (sub_pos.mpr hjreal) (sub_pos.mpr (hjreal.trans hxyreal))
  have hdp' : 0 < (d.eval (x : ℝ) * p.eval (y : ℝ)) * nodePair Y₀ (x : ℝ) y := by
    apply pos_of_mul_pos_left (b := ((x : ℝ) - j) * ((y : ℝ) - j)) _ hfactor.le
    convert hdp using 1
    simp only [nodePair]
    ring
  have hsame' : 0 < d.eval (x : ℝ) * p.eval (x : ℝ) := by
    apply positive_of_shared_factor (c := p.eval (y : ℝ) * nodePair Y₀ (x : ℝ) y)
    · simpa only [mul_assoc] using hdp'
    · simpa only [mul_assoc] using hpp'
  rw [show d = p - q from rfl, eval_sub] at hsame'
  rcases mul_pos_iff.mp hsame with ⟨hqx, hpx⟩ | ⟨hqx, hpx⟩
  · rw [abs_of_pos hqx, abs_of_pos hpx]
    exact sub_nonneg.mp (pos_of_mul_pos_left hsame' hpx.le).le
  · rw [abs_of_neg hqx, abs_of_neg hpx, neg_le_neg_iff]
    exact sub_nonpos.mp (neg_of_mul_pos_left hsame' hpx.le).le

/-- Upper roots can be removed with the largest exponents while increasing
the absolute evaluation at the comparison point. -/
theorem sparse_truncate_nonneg {q : ℝ[X]} {Y : Finset ℕ} {x j : ℕ}
    (hjx : j < x) (hnot : j ∉ Y) (hx : x ∉ Y) (hy : ∀ k ∈ Y, 0 < k)
    (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : q.support.card ≤ Y.card + 1) (hn : q.eval (j : ℝ) ≠ 0)
    (hd : (q.support.filter (x < ·)).card ≤ (Y.filter (x < ·)).card) :
    ∃ p : ℝ[X], p.eval (j : ℝ) = q.eval (j : ℝ) ∧
      (∀ k ∈ Y.filter (· < x), p.eval (k : ℝ) = 0) ∧
      p.support.card ≤ (Y.filter (· < x)).card + 1 ∧ p.natDegree ≤ x ∧
      |q.eval (x : ℝ)| ≤ |p.eval (x : ℝ)| := by
  classical
  induction Y using Finset.strongInductionOn generalizing q with
  | _ Y ih =>
      by_cases hex : (Y.filter (x < ·)).Nonempty
      · obtain ⟨y, hymem⟩ := hex
        obtain ⟨hyY, hxy⟩ := mem_filter.mp hymem
        obtain ⟨p, hpj, hpr, hpE, hpge⟩ :=
          sparse_truncate_step hjx hnot hx hy hr hs hn hyY hxy
        have hsub : Y.erase y ⊆ Y := erase_subset _ _
        have hqne : q ≠ 0 := fun he => hn (by simp [he])
        have hpc : p.support.card ≤ (Y.erase y).card + 1 := by
          rw [hpE, card_erase_of_mem (natDegree_mem_support_of_nonzero hqne),
            card_erase_of_mem hyY]
          have := card_pos.mpr (⟨y, hyY⟩ : Y.Nonempty)
          omega
        have hpd : (p.support.filter (x < ·)).card ≤
            ((Y.erase y).filter (x < ·)).card := by
          rw [hpE, filter_erase, filter_erase, card_erase_of_mem hymem]
          by_cases hdeg : x < q.natDegree
          · rw [card_erase_of_mem (mem_filter.mpr ⟨natDegree_mem_support_of_nonzero hqne, hdeg⟩)]
            exact Nat.sub_le_sub_right hd 1
          · have hzero : q.support.filter (x < ·) = ∅ := by
              apply eq_empty_iff_forall_notMem.mpr
              intro k hk
              have hle := le_natDegree_of_mem_supp _ (mem_filter.mp hk).1
              have := (mem_filter.mp hk).2
              omega
            simp [hzero]
        obtain ⟨f, hfj, hfroot, hfc, hfd, hfge⟩ := ih (Y.erase y) (erase_ssubset hyY)
          (fun hm => hnot (hsub hm)) (fun hm => hx (hsub hm))
          (fun k hk => hy k (hsub hk)) hpr hpc (hpj.symm ▸ hn) hpd
        have hlow : (Y.erase y).filter (· < x) = Y.filter (· < x) := by
          rw [filter_erase, erase_eq_of_notMem]
          exact fun hm => (mem_filter.mp hm).2.not_gt hxy
        rw [hlow] at hfroot hfc
        exact ⟨f, hfj.trans hpj, hfroot, hfc, hfd, hpge.trans hfge⟩
      · have hnone : Y.filter (x < ·) = ∅ := not_nonempty_iff_eq_empty.mp hex
        have hlow : Y.filter (· < x) = Y := by
          ext k
          rw [mem_filter, and_iff_left_iff_imp]
          intro hk
          have hkx : k ≠ x := fun he => hx (he ▸ hk)
          have hnk : ¬ x < k := fun h => by
            have hm := mem_filter.mpr ⟨hk, h⟩
            rw [hnone] at hm
            exact notMem_empty _ hm
          omega
        have hdeg : q.natDegree ≤ x := by
          by_contra! he
          have hqne : q ≠ 0 := fun he => hn (by simp [he])
          have hm : q.natDegree ∈ q.support.filter (x < ·) :=
            mem_filter.mpr ⟨natDegree_mem_support_of_nonzero hqne, he⟩
          have hh := card_pos.mpr (⟨q.natDegree, hm⟩ : (q.support.filter (x < ·)).Nonempty)
          rw [hnone, card_empty] at hd
          omega
        rw [hlow]
        exact ⟨q, rfl, hr, hs, hdeg, le_rfl⟩

/-- The positive normalization case of sparse upper-root truncation. -/
theorem sparse_truncate {q : ℝ[X]} {Y : Finset ℕ} {x j : ℕ} (_hj : 0 < j)
    (hjx : j < x) (hnot : j ∉ Y) (hx : x ∉ Y) (hy : ∀ k ∈ Y, 0 < k)
    (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : q.support.card ≤ Y.card + 1) (hn : q.eval (j : ℝ) ≠ 0)
    (hd : (q.support.filter (x < ·)).card ≤ (Y.filter (x < ·)).card) :
    ∃ p : ℝ[X], p.eval (j : ℝ) = q.eval (j : ℝ) ∧
      (∀ k ∈ Y.filter (· < x), p.eval (k : ℝ) = 0) ∧
      p.support.card ≤ (Y.filter (· < x)).card + 1 ∧ p.natDegree ≤ x ∧
      |q.eval (x : ℝ)| ≤ |p.eval (x : ℝ)| :=
  sparse_truncate_nonneg hjx hnot hx hy hr hs hn hd

end

end FiniteJulia
