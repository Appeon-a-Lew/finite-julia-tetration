import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import FiniteJulia.Systems.JuliaMatrix

open Polynomial
open scoped Matrix

namespace FiniteJulia

noncomputable section

/-- An increasing sequence of nonzero coefficients with alternating signs,
ending at the leading coefficient. -/
structure AlternatingCoefficients (p : ℝ[X]) (k : ℕ) where
  index : Fin (k + 1) → ℕ
  increasing : StrictMono index
  nonzero : ∀ i, p.coeff (index i) ≠ 0
  opposite : ∀ i : Fin k, p.coeff (index i.castSucc) * p.coeff (index i.succ) < 0
  last : index (Fin.last k) = p.natDegree

private def AlternatingCoefficients.singleton {p : ℝ[X]} (hp : p ≠ 0) :
    AlternatingCoefficients p 0 where
  index := fun _ => p.natDegree
  increasing := Fin.strictMono_iff_lt_succ.mpr Fin.elim0
  nonzero := fun _ => leadingCoeff_ne_zero.mpr hp
  opposite := Fin.elim0
  last := rfl

private theorem opposite_signs_of_mul_neg {a b c d : ℝ} (h₁ : a * c < 0)
    (h₂ : b * d < 0) (h₃ : c * d < 0) : a * b < 0 := by
  rcases mul_neg_iff.mp h₁ with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
    rcases mul_neg_iff.mp h₂ with ⟨hb, hd⟩ | ⟨hb, hd⟩ <;>
    rcases mul_neg_iff.mp h₃ with ⟨hc', hd'⟩ | ⟨hc', hd'⟩ <;>
    first | exact mul_neg_of_neg_of_pos ha hb | exact mul_neg_of_pos_of_neg ha hb | linarith

/-- Multiplying by `X - r` for positive `r` introduces a sign alternation.
At the first coefficient carrying each specified sign of `q`, the product
coefficient has the opposite sign. The leading coefficient supplies the last
alternation. -/
def AlternatingCoefficients.mul_X_sub_C {q : ℝ[X]} {k : ℕ}
    (h : AlternatingCoefficients q k) {r : ℝ} (hr : 0 < r) :
    AlternatingCoefficients (q * (X - C r)) (k + 1) := by
  let start : Fin (k + 1) → ℕ := Fin.cons 0 fun i => h.index i.castSucc + 1
  have hstart (i : Fin (k + 1)) : start i ≤ h.index i := by
    refine Fin.cases (Nat.zero_le _) (fun j => ?_) i
    exact h.increasing (Fin.castSucc_lt_succ j)
  have existsIndex (i : Fin (k + 1)) :
      ∃ j, start i ≤ j ∧ 0 < q.coeff j * q.coeff (h.index i) :=
    ⟨h.index i, hstart i, mul_self_pos.mpr (h.nonzero i)⟩
  classical
  let firstIndex (i : Fin (k + 1)) : ℕ := Nat.find (existsIndex i)
  have hfirst (i : Fin (k + 1)) :
      start i ≤ firstIndex i ∧ 0 < q.coeff (firstIndex i) * q.coeff (h.index i) :=
    Nat.find_spec (existsIndex i)
  have hle (i : Fin (k + 1)) : firstIndex i ≤ h.index i :=
    Nat.find_min' (existsIndex i) ⟨hstart i, mul_self_pos.mpr (h.nonzero i)⟩
  have hbefore (i : Fin (k + 1)) (j : ℕ) (hj : firstIndex i = j + 1) :
      q.coeff j * q.coeff (h.index i) ≤ 0 := by
    by_cases hjs : start i ≤ j
    · have hlt : j < firstIndex i := by omega
      exact le_of_not_gt (fun hpos => Nat.find_min (existsIndex i) hlt ⟨hjs, hpos⟩)
    · refine Fin.cases (fun hj' hjs' => ?_) (fun l hj' hjs' => ?_) i hj hjs
      · exact False.elim (hjs' (Nat.zero_le _))
      · have hprev := (hfirst l.succ).1
        have heq : j = h.index l.castSucc := by
          change ¬ h.index l.castSucc + 1 ≤ j at hjs'
          change h.index l.castSucc + 1 ≤ firstIndex l.succ at hprev
          omega
        rw [heq]
        exact (h.opposite l).le
  let p := q * (X - C r)
  have hflip (i : Fin (k + 1)) :
      p.coeff (firstIndex i) * q.coeff (h.index i) < 0 := by
    have hpos := (hfirst i).2
    cases hj : firstIndex i with
    | zero =>
      rw [hj] at hpos
      simp only [p, mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub,
        neg_mul, neg_lt_zero]
      calc
        q.coeff 0 * r * q.coeff (h.index i) =
            q.coeff 0 * q.coeff (h.index i) * r := by ring
        _ > 0 := mul_pos hpos hr
    | succ j =>
      have hprev := hbefore i j hj
      rw [hj] at hpos
      rw [show p = q * (X - C r) from rfl, coeff_mul_X_sub_C, sub_mul]
      have hterm : 0 < q.coeff (j + 1) * r * q.coeff (h.index i) := by
        rw [mul_right_comm]
        exact mul_pos hpos hr
      linarith
  have hdeg : p.natDegree = q.natDegree + 1 := by
    rw [show p = q * (X - C r) from rfl, natDegree_mul
      (fun hq => h.nonzero (Fin.last k) (by simp [hq])) (X_sub_C_ne_zero r), natDegree_X_sub_C]
  have hlead : p.coeff (q.natDegree + 1) = q.coeff q.natDegree := by
    simp [p, coeff_mul_X_sub_C]
  refine ⟨Fin.snoc firstIndex (q.natDegree + 1), ?_, ?_, ?_, by simpa using hdeg.symm⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      exact (hle _).trans_lt (by rw [h.last]; omega)
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hnext := (hfirst j.succ).1
      change h.index j.castSucc + 1 ≤ firstIndex j.succ at hnext
      exact (hle _).trans_lt (by omega)
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, hlead, ← h.last]
      exact h.nonzero _
    · rw [Fin.snoc_castSucc]
      exact fun hz => by simpa [show p.coeff (firstIndex j) = 0 from hz] using hflip j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hlead, ← h.last]
      exact hflip _
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact opposite_signs_of_mul_neg (hflip _) (hflip _) (h.opposite j)

/-- The distinct positive roots of a real polynomial give a lower bound on
the number of alternations among its coefficients. -/
private theorem AlternatingCoefficients.of_roots {p : ℝ[X]} (hp : p ≠ 0) {k : ℕ}
    (r : Fin k → ℝ) (hr : Function.Injective r) (hpos : ∀ i, 0 < r i)
    (hroot : ∀ i, p.eval (r i) = 0) : Nonempty (AlternatingCoefficients p k) := by
  induction k generalizing p with
  | zero => exact ⟨.singleton hp⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := (dvd_iff_isRoot.mpr (hroot 0))
    rw [mul_comm] at hq
    have hqne : q ≠ 0 := by
      intro hz
      exact hp (by simp [hq, hz])
    have hqroot (i : Fin k) : q.eval (r i.succ) = 0 := by
      have he := hroot i.succ
      rw [hq, eval_mul, eval_sub, eval_X, eval_C] at he
      exact (mul_eq_zero.mp he).resolve_right
        (sub_ne_zero.mpr (fun h => Fin.succ_ne_zero i (hr h)))
    obtain ⟨hc⟩ := ih hqne (fun i => r i.succ) (hr.comp (Fin.succ_injective k))
      (fun i => hpos i.succ) hqroot
    rw [hq]
    exact ⟨hc.mul_X_sub_C (hpos 0)⟩

private theorem alternating_values_roots {p : ℝ[X]} {k : ℕ} {x : Fin (k + 1) → ℝ}
    (hx : StrictMono x) (hnonneg : ∀ i, 0 ≤ x i)
    (hopp : ∀ i : Fin k, p.eval (x i.castSucc) * p.eval (x i.succ) < 0)
    {t : ℝ} (ht : x (Fin.last k) < t) (hroot : p.eval t = 0) :
    ∃ r : Fin (k + 1) → ℝ, StrictMono r ∧ (∀ i, 0 < r i) ∧ (∀ i, p.eval (r i) = 0) := by
  have hbetween (i : Fin k) : ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), p.eval y = 0 := by
    have hle := (hx (Fin.castSucc_lt_succ i)).le
    rcases mul_neg_iff.mp (hopp i) with h | h
    · exact intermediate_value_Ioo' hle p.continuousOn ⟨h.2, h.1⟩
    · exact intermediate_value_Ioo hle p.continuousOn h
  choose y hy hyroot using hbetween
  refine ⟨Fin.snoc y t, ?_, ?_, ?_⟩
  · intro i j hij
    refine Fin.lastCases (fun hj => ?_) (fun l hj => ?_) j hij
    · refine Fin.lastCases (fun h => (lt_irrefl _ h).elim) (fun l _ => ?_) i hj
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact (hy l).2.trans ((hx.monotone (Fin.le_last _)).trans_lt ht)
    · refine Fin.lastCases (fun h => (not_lt_of_ge (Fin.le_last _) h).elim) (fun m hm => ?_) i hj
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hml : m.succ ≤ l.castSucc := by
        change m.val + 1 ≤ l.val
        change m.val < l.val at hm
        omega
      exact (hy m).2.trans ((hx.monotone hml).trans_lt (hy l).1)
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact (hnonneg _).trans_lt ht
    · rw [Fin.snoc_castSucc]
      exact (hnonneg _).trans_lt (hy j).1
  · intro i
    exact Fin.lastCases (by simpa using hroot) (fun j => by simpa using hyroot j) i

/-- A polynomial whose values at successive nonnegative integers are positive
multiples of its shifted coefficients cannot also vanish at the next integer
unless it is zero. -/
private theorem eq_zero_of_eval_coeff {p : ℝ[X]} {n : ℕ} (hn : 0 < n)
    (hdeg : p.natDegree ≤ n) (weight : ℕ → ℝ) (hweight : ∀ j < n, 0 < weight j)
    (heval : ∀ j < n, p.eval (j : ℝ) = weight j * p.coeff (j + 1))
    (hlast : p.eval (n : ℝ) = 0) : p = 0 := by
  by_contra hp
  have hzero : p.coeff 0 = weight 0 * p.coeff 1 := by
    simpa [← coeff_zero_eq_eval_zero] using heval 0 hn
  have hall (k : ℕ) : Nonempty (AlternatingCoefficients p k) := by
    induction k with
    | zero => exact ⟨.singleton hp⟩
    | succ k ih =>
      obtain ⟨hc⟩ := ih
      have hbound (i) : hc.index i ≤ n :=
        (hc.increasing.monotone (Fin.le_last i)).trans (hc.last ▸ hdeg)
      let x (i : Fin (k + 1)) : ℝ := ((hc.index i - 1 : ℕ) : ℝ)
      have hx : StrictMono x := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        have hlt := hc.increasing (Fin.castSucc_lt_succ i)
        have hsub : hc.index i.castSucc - 1 < hc.index i.succ - 1 := by
          by_contra! h
          have hi : hc.index i.castSucc = 0 := by omega
          have hj : hc.index i.succ = 1 := by omega
          have hcopp := hc.opposite i
          rw [hi, hj, hzero] at hcopp
          rw [mul_assoc] at hcopp
          exact (mul_nonneg (hweight 0 hn).le (mul_self_nonneg _)).not_gt hcopp
        unfold x
        exact_mod_cast hsub
      let c (i : Fin (k + 1)) : ℝ :=
        if hc.index i = 0 then 1 else weight (hc.index i - 1)
      have hvalue (i : Fin (k + 1)) : p.eval (x i) = c i * p.coeff (hc.index i) := by
        cases hi : hc.index i with
        | zero => simp [x, c, hi, ← coeff_zero_eq_eval_zero]
        | succ j =>
          have hj : j < n := by have := hbound i; omega
          simpa [x, c, hi, Nat.succ_eq_add_one] using heval j hj
      have hcpos (i : Fin (k + 1)) : 0 < c i := by
        by_cases hi : hc.index i = 0
        · simp [c, hi]
        · simp only [c, if_neg hi]
          exact hweight _ (by have := hbound i; omega)
      have hopp (i : Fin k) : p.eval (x i.castSucc) * p.eval (x i.succ) < 0 := by
        rw [hvalue, hvalue]
        convert mul_neg_of_pos_of_neg (mul_pos (hcpos i.castSucc) (hcpos i.succ))
          (hc.opposite i) using 1
        ring
      have hxlast : x (Fin.last k) < (n : ℝ) := by
        have h : hc.index (Fin.last k) - 1 < n := by have := hbound (Fin.last k); omega
        unfold x
        exact_mod_cast h
      obtain ⟨r, hr, hpos, hroot⟩ := alternating_values_roots hx (fun i => by positivity) hopp hxlast hlast
      exact AlternatingCoefficients.of_roots hp r hr.injective hpos hroot
  obtain ⟨hc⟩ := hall (n + 1)
  let f (i : Fin (n + 1 + 1)) : Fin (n + 1) := ⟨hc.index i, by
    have h := hc.increasing.monotone (Fin.le_last i)
    rw [hc.last] at h
    omega⟩
  have hf : Function.Injective f := fun _ _ he => hc.increasing.injective (congrArg Fin.val he)
  have hcard := Fintype.card_le_of_injective f hf
  simp at hcard

/-- The shifted coefficient argument applies to any strictly positive real
weights on the subdiagonal. -/
theorem det_ne_zero_of_pos_shift {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) (ht : ∀ j, 0 < t j)
    (hentry : ∀ i j, M i j =
      (j.val : ℝ) ^ i.val / (i.val.factorial : ℝ) -
        if i.val = j.val + 1 then t j else 0) : M.det ≠ 0 := by
  match n with
  | 0 => simp
  | 1 => simp [hentry]
  | n + 2 =>
    intro hdet
    obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    let p : ℝ[X] := ∑ i : Fin (n + 2), monomial i.val (v i / (i.val.factorial : ℝ))
    have hdeg : p.natDegree ≤ n + 1 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_monomial_le _).trans (by have := i.isLt; omega)
    have hcoeff (i : Fin (n + 2)) : p.coeff i.val = v i / (i.val.factorial : ℝ) := by
      classical
      simp [p, finset_sum_coeff, coeff_monomial, Fin.val_inj]
    have heval (j : Fin (n + 2)) :
        p.eval (j.val : ℝ) =
          t j * ∑ i : Fin (n + 2), if i.val = j.val + 1 then v i else 0 := by
      have h := congr_fun hvM j
      simp only [Matrix.vecMul, dotProduct, hentry, mul_sub, Finset.sum_sub_distrib,
        Pi.zero_apply] at h
      calc
        p.eval (j.val : ℝ) = ∑ i : Fin (n + 2),
            v i * ((j.val : ℝ) ^ i.val / (i.val.factorial : ℝ)) := by
          simp only [p, eval_finset_sum, eval_monomial]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin (n + 2), v i * (if i.val = j.val + 1 then t j else 0) :=
          sub_eq_zero.mp h
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [mul_comm]
    let weight (j : ℕ) : ℝ := if hj : j < n + 2 then t ⟨j, hj⟩ * (j + 1).factorial else 1
    have hweight (j : ℕ) (hj : j < n + 1) : 0 < weight j := by
      simp only [weight, dif_pos (by omega : j < n + 2)]
      exact mul_pos (ht _) (by positivity)
    have hshift (j : ℕ) (hj : j < n + 1) :
        p.eval (j : ℝ) = weight j * p.coeff (j + 1) := by
      let next : Fin (n + 2) := ⟨j + 1, by omega⟩
      have hj' : j < n + 2 := by omega
      have h := heval ⟨j, hj'⟩
      change p.eval (j : ℝ) =
        t ⟨j, hj'⟩ * ∑ i : Fin (n + 2), if i.val = next.val then v i else 0 at h
      simp only [Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      change p.eval (j : ℝ) = weight j * p.coeff next.val
      rw [h, hcoeff next]
      simp only [weight, dif_pos hj']
      have hf : (↑(j + 1).factorial : ℝ) ≠ 0 := by positivity
      change t ⟨j, hj'⟩ * v next =
        t ⟨j, hj'⟩ * (↑(j + 1).factorial : ℝ) * (v next / (↑(j + 1).factorial : ℝ))
      field_simp
    have hlast : p.eval ((n + 1 : ℕ) : ℝ) = 0 := by
      have h := heval (Fin.last (n + 1))
      rw [Fin.val_last] at h
      rw [h, Finset.sum_eq_zero, mul_zero]
      intro i _
      exact if_neg (by have := i.isLt; omega)
    have hp := eq_zero_of_eval_coeff (by omega) hdeg weight hweight hshift hlast
    apply hv
    funext i
    have hc := hcoeff i
    rw [hp, coeff_zero] at hc
    exact (div_eq_zero_iff.mp hc.symm).resolve_right (by positivity)

/-- The rational matrix of the truncated Julia equation is nonsingular. -/
theorem linearSystem_det_ne_zero (n : ℕ) : (linearSystem n).det ≠ 0 := by
  intro hdet
  let M := (Rat.castHom ℝ).mapMatrix (linearSystem n)
  have hM : M.det = 0 := by
    rw [show M = (Rat.castHom ℝ).mapMatrix (linearSystem n) from rfl,
      ← RingHom.map_det, hdet, map_zero]
  apply det_ne_zero_of_pos_shift M (fun _ => 1) (fun _ => zero_lt_one) _ hM
  intro i j
  by_cases hij : i.val = j.val + 1 <;> simp [M, linearSystem, hij]

end

end FiniteJulia
