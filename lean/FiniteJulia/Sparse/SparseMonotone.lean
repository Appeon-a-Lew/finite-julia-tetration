import FiniteJulia.Systems.LinearSystem
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

open Polynomial Set

namespace FiniteJulia

noncomputable section

/-- A nonzero polynomial has fewer distinct positive roots than nonzero coefficients. -/
theorem support_card_gt_positive_roots {q : ℝ[X]} (hq : q ≠ 0) (Z : Finset ℝ)
    (hpos : ∀ z ∈ Z, 0 < z) (hroot : ∀ z ∈ Z, q.eval z = 0) :
    Z.card < q.support.card := by
  have hex : Nonempty (AlternatingCoefficients q Z.card) := by
    induction Z using Finset.induction_on generalizing q with
    | empty =>
      simp only [Finset.card_empty]
      exact ⟨{
        index := fun _ => q.natDegree
        increasing := Fin.strictMono_iff_lt_succ.mpr Fin.elim0
        nonzero := fun _ => leadingCoeff_ne_zero.mpr hq
        opposite := Fin.elim0
        last := rfl }⟩
    | @insert z Z hz ih =>
      obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr (hroot z (Finset.mem_insert_self _ _))
      rw [mul_comm] at hp
      have hp' : p ≠ 0 := fun he => hq (by simp [hp, he])
      have hpRoot (w : ℝ) (hw : w ∈ Z) : p.eval w = 0 := by
        have hh := hroot w (Finset.mem_insert_of_mem hw)
        rw [hp, eval_mul, eval_sub, eval_X, eval_C] at hh
        exact (mul_eq_zero.mp hh).resolve_right
          (sub_ne_zero.mpr (fun he => hz (he ▸ hw)))
      obtain ⟨hc⟩ := ih hp' (fun w hw => hpos w (Finset.mem_insert_of_mem hw)) hpRoot
      rw [hp, Finset.card_insert_of_notMem hz]
      exact ⟨hc.mul_X_sub_C (hpos z (Finset.mem_insert_self _ _))⟩
  obtain ⟨c⟩ := hex
  let f (i : Fin (Z.card + 1)) : q.support :=
    ⟨c.index i, mem_support_iff.mpr (c.nonzero i)⟩
  have hf : Function.Injective f := fun _ _ h => c.increasing.injective (congrArg Subtype.val h)
  have hc : Z.card + 1 ≤ q.support.card := by simpa using Fintype.card_le_of_injective f hf
  omega

private def succEmbedding : ℕ ↪ ℕ := ⟨Nat.succ, fun _ _ h => Nat.succ.inj h⟩

private theorem derivative_support_map (q : ℝ[X]) :
    q.derivative.support.map succEmbedding = q.support.erase 0 := by
  ext i
  cases i with
  | zero => simp [succEmbedding, Finset.mem_map]
  | succ i => simpa [succEmbedding, Finset.mem_map, Nat.succ_eq_add_one] using
      mem_support_derivative q i

private theorem derivative_support_card (q : ℝ[X]) :
    q.derivative.support.card = (q.support.erase 0).card := by
  simpa using congrArg Finset.card (derivative_support_map q)

private theorem derivative_support_erase_card (q : ℝ[X]) :
    (q.derivative.support.erase 0).card = ((q.support.erase 0).erase 1).card := by
  calc
    _ = ((q.derivative.support.erase 0).map succEmbedding).card := by simp only [Finset.card_map]
    _ = _ := by rw [Finset.map_erase, derivative_support_map]; rfl

private theorem card_le_of_derivative_interleaving {q : ℝ[X]} {Y R : Finset ℝ}
    (hr : ∀ y ∈ Y, q.eval y = 0)
    (hR : ∀ y ∈ Y, ∀ z, y < z → q.derivative.eval z = 0 → z ∈ R) :
    Y.card ≤ R.card + 1 := by
  apply Finset.card_le_of_interleaved
  intro u hu v hv huv _
  obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_zero huv q.continuousOn ((hr _ hu).trans (hr _ hv).symm)
  rw [q.deriv] at hz'
  exact ⟨z, hR u hu z hz.1 hz', hz.1, hz.2⟩

private theorem exists_derivative_zero_of_peak {q : ℝ[X]} {a x b : ℝ}
    (hx : x ∈ Icc a b) (ha : q.eval a < q.eval x) (hb : q.eval b < q.eval x) :
    ∃ z ∈ Ioo a b, q.derivative.eval z = 0 := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ q.continuousOn
  have hle : q.eval x ≤ q.eval z := isMaxOn_iff.mp hmax x hx
  have hl : a < z := hz.1.lt_of_ne fun he => (ha.trans_le hle).ne (congrArg q.eval he)
  have hr : z < b := hz.2.lt_of_ne fun he => (hb.trans_le hle).ne' (congrArg q.eval he)
  exact ⟨z, ⟨hl, hr⟩, by rw [← q.deriv]; exact (hmax.isLocalMax (Icc_mem_nhds hl hr)).deriv_eq_zero⟩

private theorem sparse_eval_unit_antitone {q : ℝ[X]} {Y : Finset ℝ}
    (hy : ∀ k ∈ Y, 1 ≤ k) (hr : ∀ k ∈ Y, q.eval k = 0)
    (hs : (q.support.erase 0).card ≤ Y.card) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy' : y ≤ 1) :
    |q.eval y| ≤ |q.eval x| := by
  by_contra! ho
  have hqd : q.derivative ≠ 0 := by
    intro h
    rw [eq_C_of_derivative_eq_zero h, eval_C, eval_C] at ho
    exact (lt_irrefl _) ho
  have hds : q.derivative.support.card ≤ Y.card := by rwa [derivative_support_card]
  have hY : Y.Nonempty :=
    Finset.card_pos.mp ((Finset.card_pos.mpr (support_nonempty.mpr hqd)).trans_le hds)
  let a := Y.min' hY
  have ha : a ∈ Y := Y.min'_mem hY
  have hya : y ≤ a := hy'.trans (hy a ha)
  have hqa : q.eval a = 0 := hr a ha
  have hzero : ∃ c ∈ Ioo x a, q.derivative.eval c = 0 := by
    by_cases hsign : 0 ≤ q.eval y
    · have h : |q.eval x| < q.eval y := by simpa only [abs_of_nonneg hsign] using ho
      exact exists_derivative_zero_of_peak ⟨hxy, hya⟩ ((le_abs_self _).trans_lt h)
        (hqa ▸ (abs_nonneg _).trans_lt h)
    · have h : |q.eval x| < -q.eval y := by
        simpa only [abs_of_neg (lt_of_not_ge hsign)] using ho
      obtain ⟨c, hc, hh⟩ := exists_derivative_zero_of_peak (q := -q) ⟨hxy, hya⟩
        (by simpa only [eval_neg] using (neg_le_abs _).trans_lt h)
        (by simpa only [eval_neg, hqa, neg_zero] using (abs_nonneg _).trans_lt h)
      exact ⟨c, hc, by simpa using hh⟩
  obtain ⟨c, hc, hcq⟩ := hzero
  let R := q.derivative.roots.toFinset.filter (fun z => 0 < z)
  have hcpos : 0 < c := hx.trans_lt hc.1
  have hcR : c ∈ R := by
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hqd).mpr hcq), hcpos⟩
  have hcount : Y.card ≤ (R.erase c).card + 1 := by
    apply card_le_of_derivative_interleaving hr
    intro u hu z huz hz
    have hcz := hc.2.trans ((Y.min'_le u hu).trans_lt huz)
    exact Finset.mem_erase.mpr ⟨hcz.ne', Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hqd).mpr hz), hcpos.trans hcz⟩⟩
  have hR : R.card < q.derivative.support.card := support_card_gt_positive_roots hqd R
    (fun _ hz => (Finset.mem_filter.mp hz).2)
    (fun _ hz => (mem_roots hqd).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1))
  have hcRpos := Finset.card_pos.mpr ⟨c, hcR⟩
  rw [Finset.card_erase_of_mem hcR] at hcount
  omega

private def realNodes (Y : Finset ℕ) : Finset ℝ :=
  Y.map ⟨fun n : ℕ => (n : ℝ), Nat.cast_injective⟩

private theorem one_le_of_mem_realNodes {Y : Finset ℕ} (hy : 0 ∉ Y) {u : ℝ}
    (hu : u ∈ realNodes Y) : 1 ≤ u := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hu
  have hkpos : 0 < k := Nat.pos_of_ne_zero (fun he => hy (he ▸ hk))
  change (1 : ℝ) ≤ (k : ℝ)
  exact_mod_cast Nat.succ_le_of_lt hkpos

private theorem eval_eq_zero_of_mem_realNodes {q : ℝ[X]} {Y : Finset ℕ}
    (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0) {u : ℝ} (hu : u ∈ realNodes Y) :
    q.eval u = 0 := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hu
  exact hr k hk

/-- On the unit interval a sparse polynomial with enough positive integer roots has
absolute value bounded by its absolute value at zero. -/
theorem sparse_eval_unit_le {q : Polynomial ℝ} {Y : Finset ℕ}
    (hy : 0 ∉ Y) (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : (q.support.erase 0).card ≤ Y.card) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |q.eval x| ≤ |q.eval 0| :=
  sparse_eval_unit_antitone (fun _ => one_le_of_mem_realNodes hy)
    (fun _ => eval_eq_zero_of_mem_realNodes hr) (by simpa [realNodes] using hs) le_rfl hx hx'

private theorem sparse_deriv_unit_antitone {q : Polynomial ℝ} {Y : Finset ℕ}
    (hy : 0 ∉ Y) (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : ((q.support.erase 0).erase 1).card + 1 ≤ Y.card)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy' : y ≤ 1) :
    |q.derivative.eval y| ≤ |q.derivative.eval x| := by
  by_cases hqd : q.derivative = 0
  · simp [hqd]
  let R := q.derivative.roots.toFinset.filter (fun z => 1 ≤ z)
  have hc : (realNodes Y).card ≤ R.card + 1 := by
    apply card_le_of_derivative_interleaving (fun _ => eval_eq_zero_of_mem_realNodes hr)
    intro u hu z huz hz
    exact Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hqd).mpr hz),
        (one_le_of_mem_realNodes hy hu).trans huz.le⟩
  have hc' : Y.card ≤ R.card + 1 := by simpa [realNodes] using hc
  refine sparse_eval_unit_antitone (Y := R) (fun _ hz => (Finset.mem_filter.mp hz).2)
    (fun _ hz => (mem_roots hqd).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1))
    ?_ hx hxy hy'
  rw [derivative_support_erase_card]
  omega

/-- The derivative of a sparse polynomial with enough positive integer roots has
absolute value at one bounded by its absolute value at zero. -/
theorem sparse_deriv_unit_le {q : Polynomial ℝ} {Y : Finset ℕ}
    (hy : 0 ∉ Y) (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : ((q.support.erase 0).erase 1).card + 1 ≤ Y.card) :
    |q.derivative.eval 1| ≤ |q.derivative.eval 0| :=
  sparse_deriv_unit_antitone hy hr hs le_rfl zero_le_one le_rfl

/-- When one is a prescribed root, the derivative there has magnitude at most the
absolute value of the polynomial at zero. -/
theorem sparse_deriv_unit_le_eval_zero {q : Polynomial ℝ} {Y : Finset ℕ}
    (hy : 0 ∉ Y) (h1 : 1 ∈ Y) (hr : ∀ k ∈ Y, q.eval (k : ℝ) = 0)
    (hs : ((q.support.erase 0).erase 1).card + 1 ≤ Y.card) :
    |q.derivative.eval 1| ≤ |q.eval 0| := by
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope (fun z => q.eval z) (by norm_num : (0 : ℝ) < 1)
    q.continuousOn q.differentiableOn
  rw [q.deriv, show q.eval 1 = 0 by simpa using hr 1 h1,
    sub_zero, zero_sub, div_one] at he
  simpa only [he, abs_neg] using sparse_deriv_unit_antitone hy hr hs hc.1.le hc.2.le le_rfl

end

end FiniteJulia
