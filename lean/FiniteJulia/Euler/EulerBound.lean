import FiniteJulia.Sparse.SparseMonotone
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold

open Finset Polynomial Set
open scoped BigOperators

namespace FiniteJulia

noncomputable section

private def momentPoly (J : Finset ℕ) (c : ℕ → ℝ) (m : ℕ) : ℝ[X] :=
  ∑ j ∈ J, monomial j (c j * (j : ℝ)^m)

private theorem momentPoly_eval (J : Finset ℕ) (c : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    (momentPoly J c m).eval x = ∑ j ∈ J, c j * (j : ℝ)^m * x^j := by
  simp [momentPoly, eval_finset_sum]

private theorem momentPoly_zero (J : Finset ℕ) (c : ℕ → ℝ) (m : ℕ)
    (hJ : ∀ j ∈ J, 0 < j) : (momentPoly J c m).eval 0 = 0 := by
  rw [momentPoly_eval]
  exact sum_eq_zero fun j hj => by simp [zero_pow (hJ j hj).ne']

private theorem momentPoly_succ (J : Finset ℕ) (c : ℕ → ℝ) (m : ℕ)
    (hJ : ∀ j ∈ J, 0 < j) :
    momentPoly J c (m + 1) = X * (momentPoly J c m).derivative := by
  simp only [momentPoly, derivative_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [derivative_monomial, X_mul_monomial, Nat.sub_add_cancel (hJ j hj)]
  congr 1
  rw [pow_succ, mul_assoc]

private theorem signed_slope_point {P : ℝ[X]} {a b s : ℝ} (hab : a < b)
    (h : 0 < s * (P.eval b - P.eval a)) :
    ∃ y ∈ Ioo a b, 0 < s * P.derivative.eval y := by
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope P.eval hab P.continuousOn P.differentiableOn
  rw [P.deriv] at he
  refine ⟨y, hy, ?_⟩
  rw [he, ← mul_div_assoc]
  exact div_pos h (sub_pos.mpr hab)

private def previous {k : ℕ} (a : Fin (k + 1) → ℝ) (i : Fin (k + 1)) : ℝ :=
  if h : 0 < i.val then a ⟨i.val - 1, by have := i.isLt; omega⟩ else 0

private theorem previous_zero {k : ℕ} (a : Fin (k + 1) → ℝ) : previous a 0 = 0 := by
  simp [previous]

private theorem ordered_between {k : ℕ} {a b : Fin (k + 1) → ℝ} (ha : StrictMono a)
    (hl : ∀ i, previous a i < b i) (hr : ∀ i, b i < a i) : StrictMono b := by
  intro i j hij
  have hij' : i.val < j.val := hij
  have h : 0 < j.val := by omega
  have hi : i ≤ (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (k + 1)) := by
    change i.val ≤ j.val - 1
    omega
  have hle : a i ≤ previous a j := by simpa [previous, h] using ha.monotone hi
  exact ((hr i).trans_le hle).trans (hl j)

private theorem previous_nonneg {k : ℕ} {a : Fin (k + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (i : Fin (k + 1)) : 0 ≤ previous a i := by
  by_cases hi : 0 < i.val
  · simpa [previous, hi] using (ha ⟨i.val - 1, by have := i.isLt; omega⟩).le
  · simp [previous, hi]

private theorem alternating_slope {k : ℕ} {P : ℝ[X]} {a : Fin (k + 1) → ℝ}
    (ha : StrictMono a) (hs : ∀ i, 0 < (-1 : ℝ)^i.val * P.eval (a i))
    (i : Fin (k + 1)) (hi : 0 < i.val) :
    ∃ y ∈ Ioo (previous a i) (a i), 0 < (-1 : ℝ)^i.val * P.derivative.eval y := by
  let j : Fin (k + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
  have hji : j < i := by change i.val - 1 < i.val; omega
  have hjival : i.val = j.val + 1 := by dsimp [j]; omega
  rw [show previous a i = a j by simp [previous, hi, j]]
  apply signed_slope_point (ha hji)
  have he : (-1 : ℝ)^i.val * (P.eval (a i) - P.eval (a j)) =
      (-1 : ℝ)^i.val * P.eval (a i) + (-1 : ℝ)^j.val * P.eval (a j) := by
    rw [hjival, pow_succ]
    ring
  rw [he]
  exact add_pos (hs i) (hs j)

private structure MomentChain (P : ℝ[X]) (u : ℕ) (A : ℝ) (k : ℕ) where
  point : Fin (k + 1) → ℝ
  increasing : StrictMono point
  positive : ∀ i, 0 < point i
  below_one : ∀ i, point i < 1
  first : A * (point 0)^u < P.eval (point 0)
  alternating : ∀ i, 0 < (-1 : ℝ)^i.val * P.eval (point i)

private theorem advance_chain {P : ℝ[X]} {u k : ℕ} {A : ℝ}
    (hu : 0 < u) (hA : 0 ≤ A) (h0 : P.eval 0 = 0) (h : MomentChain P u A k) :
    ∃ g : MomentChain (X * P.derivative) u (A * u) k,
      ∀ i, g.point i < h.point i := by
  classical
  let Q := X * P.derivative
  have hQ (y : ℝ) : Q.eval y = y * P.derivative.eval y := by simp [Q]
  have hfirst : ∃ y ∈ Ioo 0 (h.point 0), (A * u) * y^u < Q.eval y := by
    let G : ℝ[X] := P - C A * X^u
    have hG : 0 < (1 : ℝ) * (G.eval (h.point 0) - G.eval 0) := by
      simpa [G, h0, zero_pow hu.ne', sub_pos] using h.first
    obtain ⟨y, hy, hder⟩ := signed_slope_point (h.positive 0) hG
    refine ⟨y, hy, ?_⟩
    have hder' : A * (u : ℝ) * y^(u-1) < P.derivative.eval y := by
      simpa [G, derivative_sub, derivative_C_mul, derivative_X_pow, sub_pos, mul_assoc] using hder
    rw [hQ]
    have he : y * y^(u-1) = y^u := by rw [← pow_succ', Nat.sub_add_cancel hu]
    calc
      _ = y * (A * (u : ℝ) * y^(u-1)) := by rw [← he]; ring
      _ < _ := mul_lt_mul_of_pos_left hder' hy.1
  have hex (i : Fin (k + 1)) :
      ∃ y ∈ Ioo (previous h.point i) (h.point i),
        0 < (-1 : ℝ)^i.val * Q.eval y ∧ (i = 0 → (A * u) * y^u < Q.eval y) := by
    by_cases hi : i = 0
    · subst i
      obtain ⟨y, hy, hyQ⟩ := hfirst
      refine ⟨y, by simpa [previous_zero] using hy, ?_, fun _ => hyQ⟩
      have hnonneg : 0 ≤ (A * (u : ℝ)) * y^u :=
        mul_nonneg (mul_nonneg hA (Nat.cast_nonneg _)) (pow_nonneg hy.1.le _)
      simpa using hnonneg.trans_lt hyQ
    · have hip : 0 < i.val := Nat.pos_of_ne_zero (fun hval => hi (Fin.ext hval))
      obtain ⟨y, hy, hsign⟩ := alternating_slope h.increasing h.alternating i hip
      refine ⟨y, hy, ?_, fun he => (hi he).elim⟩
      have hypos := (previous_nonneg h.positive i).trans_lt hy.1
      rw [hQ, mul_left_comm]
      exact mul_pos hypos hsign
  choose y hy hsign hhigh using hex
  refine ⟨⟨y, ordered_between h.increasing (fun i => (hy i).1) (fun i => (hy i).2),
    fun i => (previous_nonneg h.positive i).trans_lt (hy i).1,
    fun i => (hy i).2.trans (h.below_one i), (hhigh 0) rfl, hsign⟩, fun i => (hy i).2⟩

private theorem advance_chain_with_zero {P : ℝ[X]} {u k : ℕ} {A : ℝ}
    (hu : 0 < u) (hA : 0 ≤ A) (h0 : P.eval 0 = 0) (h1 : P.eval 1 = 0)
    (h : MomentChain P u A k) :
    Nonempty (MomentChain (X * P.derivative) u (A * u) (k + 1)) := by
  obtain ⟨g, hg⟩ := advance_chain hu hA h0 h
  let a := h.point (Fin.last k)
  have hsign : 0 < (-1 : ℝ)^(k + 1) * (P.eval 1 - P.eval a) := by
    have he : (-1 : ℝ)^(k + 1) * (P.eval 1 - P.eval a) =
        (-1 : ℝ)^k * P.eval a := by rw [h1, pow_succ]; ring
    rw [he]
    exact h.alternating (Fin.last k)
  obtain ⟨b, hb, hder⟩ := signed_slope_point (h.below_one (Fin.last k)) hsign
  have hbp : 0 < b := (h.positive (Fin.last k)).trans hb.1
  let f : Fin (k + 1 + 1) → ℝ := Fin.snoc g.point b
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [f, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      exact (hg (Fin.last k)).trans hb.1
    · simp only [f, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact g.increasing (Fin.castSucc_lt_succ j)
  · intro i
    exact Fin.lastCases (by simpa [f] using hbp) (fun j => by simpa [f] using g.positive j) i
  · intro i
    exact Fin.lastCases (by simpa [f] using hb.2) (fun j => by simpa [f] using g.below_one j) i
  · have hzero : f 0 = g.point 0 := by simp [f]
    rw [hzero]
    exact g.first
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [f, Fin.snoc_last, Fin.val_last, eval_mul, eval_X, mul_left_comm]
      exact mul_pos hbp hder
    · simpa [f] using g.alternating j

private theorem alternating_roots {k : ℕ} {P : ℝ[X]} {a : Fin (k + 1) → ℝ}
    (ha : StrictMono a) (hpos : ∀ i, 0 < a i)
    (hs : ∀ i, 0 < (-1 : ℝ)^i.val * P.eval (a i)) :
    ∃ Z : Finset ℝ, Z.card = k ∧ (∀ z ∈ Z, 0 < z) ∧ (∀ z ∈ Z, P.eval z = 0) := by
  classical
  have hbetween (i : Fin k) :
      ∃ z ∈ Ioo (a i.castSucc) (a i.succ), P.eval z = 0 := by
    have h₁ := hs i.castSucc
    have h₂ := hs i.succ
    simp only [Fin.coe_castSucc, Fin.val_succ, pow_succ] at h₁ h₂
    have hab := (ha (Fin.castSucc_lt_succ i)).le
    rcases neg_one_pow_eq_or ℝ i.val with he | he
    · rw [he] at h₁ h₂
      exact intermediate_value_Ioo' hab P.continuousOn ⟨by linarith, by linarith⟩
    · rw [he] at h₁ h₂
      exact intermediate_value_Ioo hab P.continuousOn ⟨by linarith, by linarith⟩
  choose z hz hroot using hbetween
  have hzmono : StrictMono z := by
    intro i j hij
    have hle : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    exact (hz i).2.trans_le (ha.monotone hle) |>.trans (hz j).1
  refine ⟨univ.image z, by simp [Finset.card_image_of_injective _ hzmono.injective], ?_, ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact (hpos i.castSucc).trans (hz i).1
  · intro t ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact hroot i

private theorem chain_impossible {P H : ℝ[X]} {u k : ℕ} {A : ℝ}
    (h : MomentChain P u A k) (he : ∀ t : ℝ, P.eval t = t^u * H.eval t)
    (h0 : H.eval 0 ≤ A) (hc : H.derivative.support.card ≤ k) : False := by
  classical
  have hfirst : A < H.eval (h.point 0) := by
    have hpow : 0 < (h.point 0)^u := pow_pos (h.positive 0) _
    have hf := h.first
    rw [he, mul_comm A] at hf
    exact (mul_lt_mul_iff_right₀ hpow).mp hf
  have hsign (i : Fin (k + 1)) : 0 < (-1 : ℝ)^i.val * H.eval (h.point i) := by
    have hpow : 0 < (h.point i)^u := pow_pos (h.positive i) _
    have hs := h.alternating i
    rw [he, mul_left_comm] at hs
    exact pos_of_mul_pos_right hs hpow.le
  have hpoint (i : Fin (k + 1)) :
      ∃ y ∈ Ioo (previous h.point i) (h.point i),
        0 < (-1 : ℝ)^i.val * H.derivative.eval y := by
    by_cases hi : i = 0
    · subst i
      rw [previous_zero]
      apply signed_slope_point (h.positive 0)
      simpa only [Fin.val_zero, pow_zero, one_mul, sub_pos] using h0.trans_lt hfirst
    · exact alternating_slope h.increasing hsign i
        (Nat.pos_of_ne_zero (fun he => hi (Fin.ext he)))
  choose y hy hs using hpoint
  have hypos (i : Fin (k + 1)) : 0 < y i := (previous_nonneg h.positive i).trans_lt (hy i).1
  obtain ⟨Z, hZ, hZpos, hZroot⟩ :=
    alternating_roots (ordered_between h.increasing (fun i => (hy i).1) (fun i => (hy i).2))
      hypos hs
  have hne : H.derivative ≠ 0 := fun hz => by simpa [hz] using hs 0
  have hgt := support_card_gt_positive_roots hne Z hZpos hZroot
  exact hgt.not_ge (hZ ▸ hc)

private theorem filter_moment_step (E : Finset ℕ) (m : ℕ) :
    E.filter (· < m + 1) =
      if m ∈ E then insert m (E.filter (· < m)) else E.filter (· < m) := by
  by_cases hm : m ∈ E
  · rw [if_pos hm]
    ext e
    by_cases he : e = m
    · subst e
      simp [hm]
    · have hlt : e < m + 1 ↔ e < m := by omega
      simp [he, hlt]
  · rw [if_neg hm]
    ext e
    by_cases he : e = m
    · subst e
      simp [hm]
    · have hlt : e < m + 1 ↔ e < m := by omega
      simp [hlt]

private theorem euler_moment_one_sided {J E : Finset ℕ} {u : ℕ} {c : ℕ → ℝ}
    (hu : u ∈ J) (hmin : ∀ j ∈ J, u ≤ j) (hpos : 0 < u)
    (hc : J.card ≤ E.card + 1)
    (hm : ∀ e ∈ E, ∑ j ∈ J, c j * (j : ℝ)^e = 0)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    (∑ j ∈ J, c j * x^j) ≤ |c u| * x^u := by
  classical
  by_contra! hbig
  have hJ (j : ℕ) (hj : j ∈ J) : 0 < j := hpos.trans_le (hmin j hj)
  let A (m : ℕ) : ℝ := |c u| * (u : ℝ)^m
  have hA (m : ℕ) : 0 ≤ A m := by dsimp [A]; positivity
  have hAsucc (m : ℕ) : A (m + 1) = A m * (u : ℝ) := by simp [A, pow_succ, mul_assoc]
  have hchain (m : ℕ) :
      Nonempty (MomentChain (momentPoly J c m) u (A m) (E.filter (· < m)).card) := by
    induction m with
    | zero =>
        simp only [Nat.not_lt_zero, filter_false, Finset.card_empty]
        have hfirst : A 0 * x^u < (momentPoly J c 0).eval x := by
          simpa [A, momentPoly_eval] using hbig
        refine ⟨⟨fun _ => x, ?_, fun _ => hx, fun _ => hx1, hfirst, ?_⟩⟩
        · intro i j h
          rw [Fin.eq_zero i, Fin.eq_zero j] at h
          exact (lt_irrefl _ h).elim
        · intro i
          have hi : i = 0 := Fin.eq_zero i
          have hnonneg : 0 ≤ A 0 * x^u := mul_nonneg (hA 0) (pow_nonneg hx.le _)
          simpa [hi] using hnonneg.trans_lt hfirst
    | succ m ih =>
        obtain ⟨g⟩ := ih
        rw [filter_moment_step, momentPoly_succ J c m hJ, hAsucc]
        by_cases he : m ∈ E
        · rw [if_pos he, card_insert_of_notMem (by simp)]
          have hP1 : (momentPoly J c m).eval 1 = 0 := by
            simpa [momentPoly_eval] using hm m he
          exact advance_chain_with_zero hpos (hA m) (momentPoly_zero J c m hJ) hP1 g
        · rw [if_neg he]
          obtain ⟨g', _⟩ := advance_chain hpos (hA m) (momentPoly_zero J c m hJ) g
          exact ⟨g'⟩
  let M := E.sup id + 1
  have hEM : E.filter (· < M) = E := by
    apply filter_eq_self.mpr
    intro e he
    exact Nat.lt_succ_of_le (le_sup (f := id) he)
  obtain ⟨g⟩ := hchain M
  rw [hEM] at g
  let H : ℝ[X] := ∑ j ∈ J, monomial (j - u) (c j * (j : ℝ)^M)
  have heval (t : ℝ) : (momentPoly J c M).eval t = t^u * H.eval t := by
    rw [momentPoly_eval]
    simp only [H, eval_finset_sum, eval_monomial, mul_sum]
    apply sum_congr rfl
    intro j hj
    have he : t^j = t^u * t^(j - u) := by rw [← pow_add, Nat.add_sub_of_le (hmin j hj)]
    rw [he]
    ring
  have hH0 : H.eval 0 ≤ A M := by
    simp only [H, eval_finset_sum, eval_monomial]
    rw [sum_eq_single u]
    · simp only [Nat.sub_self, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    · intro j hj hju
      have hju' : j - u ≠ 0 := by have := hmin j hj; omega
      simp [zero_pow hju']
    · exact fun h => (h hu).elim
  have hsub : H.derivative.support ⊆ (J.erase u).image (fun j => j - u - 1) := by
    intro k hk
    by_contra! hb
    apply mem_support_iff.mp hk
    rw [show H = ∑ j ∈ J, monomial (j - u) (c j * (j : ℝ)^M) from rfl,
      derivative_sum, finset_sum_coeff]
    apply sum_eq_zero
    intro j hj
    by_cases hju : j = u
    · rw [derivative_monomial]
      simp [hju]
    · have hne : j - u - 1 ≠ k := fun he =>
        hb (mem_image.mpr ⟨j, mem_erase.mpr ⟨hju, hj⟩, he⟩)
      simp [derivative_monomial, coeff_monomial, hne]
  have hcard := (card_le_card hsub).trans card_image_le
  rw [card_erase_of_mem hu] at hcard
  exact chain_impossible g heval hH0 (by omega)

/-- Prescribed zero Euler moments keep the polynomial value below the
absolute contribution of its least exponent on the open unit interval. -/
theorem euler_moment_bound {J E : Finset ℕ} {u : ℕ} {c : ℕ → ℝ}
    (hu : u ∈ J) (hmin : ∀ j ∈ J, u ≤ j) (hpos : 0 < u)
    (hc : J.card ≤ E.card + 1)
    (hm : ∀ e ∈ E, ∑ j ∈ J, c j * (j : ℝ)^e = 0)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    |∑ j ∈ J, c j * x^j| ≤ |c u| * x^u := by
  have h₁ := euler_moment_one_sided hu hmin hpos hc hm hx hx1
  have hneg : ∀ e ∈ E, ∑ j ∈ J, (-c j) * (j : ℝ)^e = 0 := by
    intro e he
    simp [neg_mul, sum_neg_distrib, hm e he]
  have h₂ := euler_moment_one_sided hu hmin hpos hc hneg hx hx1
  simp only [neg_mul, sum_neg_distrib, abs_neg] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

end

end FiniteJulia
