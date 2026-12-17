import FiniteJulia.Basic
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.NormNum.Irrational

/-! Conditional arithmetic results for the conditional convergence exponent.
The convergence development does not import this file. -/
open Set Complex AlgebraicIndependent
open scoped ComplexConjugate Real
namespace FiniteJulia
noncomputable section

/-- Schanuel's conjecture in finite rank form. The rank of a finite set in
the algebraic matroid is the size of a largest algebraically independent subset. -/
def Schanuel : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℂ), LinearIndependent ℚ x →
    (univ : Set (Fin n)).encard ≤ (matroid ℚ ℂ).eRk (range x ∪ range (exp ∘ x))

private abbrev base {n : ℕ} (y : Fin n → ℂ) := Algebra.adjoin ℚ (range y)

private theorem generator {n : ℕ} (y : Fin n → ℂ) (i : Fin n) :
    IsAlgebraic (base y) (y i) :=
  isAlgebraic_algebraMap (A := ℂ) (⟨y i, Algebra.subset_adjoin (mem_range_self i)⟩ : base y)

/-- A tuple of the same length over which the inputs and exponentials are
algebraic must itself be algebraically independent. -/
private theorem Schanuel.transfer (sc : Schanuel) {n : ℕ} {x y : Fin n → ℂ}
    (hx : LinearIndependent ℚ x)
    (ha : ∀ i, IsAlgebraic (base y) (x i))
    (he : ∀ i, IsAlgebraic (base y) (exp (x i))) :
    AlgebraicIndependent ℚ y := by
  let M := matroid ℚ ℂ
  have sub : range x ∪ range (exp ∘ x) ⊆ M.closure (range y) := by
    unfold M
    rw [matroid_closure_eq]
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ha i
    · exact he i
  have low := (sc n x hx).trans (M.eRk_mono sub)
  rw [M.eRk_closure_eq] at low
  have up := encard_image_le y univ
  rw [image_univ] at up
  have inj : Function.Injective y := by
    suffices h : InjOn y univ from fun _ _ => h (mem_univ _) (mem_univ _)
    apply (finite_univ).injOn_of_encard_image_eq
    rw [image_univ]
    exact le_antisymm up (low.trans (M.eRk_le_encard _))
  apply AlgebraicIndependent.of_subtype_range inj
  exact matroid_indep_iff.mp
    ((M.isRkFinite_of_finite (finite_range y)).indep_of_encard_le_eRk (up.trans low))

variable {L : ℂ}

private theorem pair_li (ha : 0 < L.re) (hb : 0 < L.im) :
    LinearIndependent ℚ ![L, conj L] := by
  apply linearIndependent_fin2.mpr
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  intro q h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [Rat.smul_def] at hr hi
  nlinarith

private theorem fixed_transfer (sc : Schanuel) (hf : exp L = L)
    (ha : 0 < L.re) (hb : 0 < L.im) (y : Fin 2 → ℂ)
    (h : IsAlgebraic (base y) L) (hc : IsAlgebraic (base y) (conj L)) :
    AlgebraicIndependent ℚ y := by
  apply sc.transfer (pair_li ha hb)
  · intro i; fin_cases i <;> first | exact h | exact hc
  · intro i; fin_cases i <;> simp [exp_conj, hf, h, hc]

theorem fixed_powers (sc : Schanuel) (hf : exp L = L)
    (ha : 0 < L.re) (hb : 0 < L.im) (n : ℕ) (hn : 0 < n) :
    AlgebraicIndependent ℚ ![L ^ n, conj L ^ n] :=
  fixed_transfer sc hf ha hb _ (IsAlgebraic.of_pow hn (generator _ 0))
    (IsAlgebraic.of_pow hn (generator _ 1))

theorem angle_not_rat (sc : Schanuel) (hf : exp L = L)
    (ha : 0 < L.re) (hb : 0 < L.im) (q : ℚ) : L.im ≠ (q : ℝ) * π := by
  intro h
  have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have diff : L - conj L = 2 * (L.im : ℂ) * I := by
    apply Complex.ext <;> simp; ring
  have eq : (q.den : ℂ) * L = q.den * conj L + (q.num : ℂ) * (2 * π * I) := by
    rw [← sub_eq_iff_eq_add', ← mul_sub, diff, h, ofReal_mul, ofReal_ratCast, Rat.cast_def]
    field_simp
  have hp := congrArg exp eq
  rw [exp_add, exp_nat_mul, exp_nat_mul, exp_int_mul, exp_two_pi_mul_I,
    one_zpow, mul_one, exp_conj, hf] at hp
  exact (show (0 : Fin 2) ≠ 1 by decide)
    ((fixed_powers sc hf ha hb _ q.den_pos).injective (a₁ := 0) (a₂ := 1) hp)

private theorem coords {R : Subalgebra ℚ ℂ}
    (ha : IsAlgebraic R (L.re : ℂ)) (hb : IsAlgebraic R (L.im : ℂ)) :
    IsAlgebraic R L ∧ IsAlgebraic R (conj L) := by
  have hi : IsAlgebraic R I := by
    apply IsAlgebraic.of_pow (show 0 < 2 by decide)
    rw [I_sq]
    exact isAlgebraic_one.neg
  constructor
  · simpa only [re_add_im] using ha.add (hb.mul hi)
  · have hc := re_add_im (conj L)
    rw [conj_re, conj_im, ofReal_neg] at hc
    exact hc ▸ ha.add (hb.neg.mul hi)

theorem fixed_coordinates (sc : Schanuel) (hf : exp L = L)
    (ha : 0 < L.re) (hb : 0 < L.im) :
    AlgebraicIndependent ℚ ![(L.re : ℂ), (L.im : ℂ)] := by
  let y := ![(L.re : ℂ), (L.im : ℂ)]
  have h := coords (L := L) (R := base y) (generator y 0) (generator y 1)
  exact fixed_transfer sc hf ha hb y h.1 h.2

private theorem inputs_li (sc : Schanuel) (hf : exp L = L)
    (ha : 0 < L.re) (hb : 0 < L.im) :
    LinearIndependent ℚ ![L, conj L, (π : ℂ) * I, 1] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [Fin.sum_univ_succ, Rat.smul_def] at hr hi
  have hr' : g 0 + g 1 = 0 := by
    by_contra hne
    have hn : ((g 0 + g 1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne
    have he : L.re = ((-g 3 / (g 0 + g 1) : ℚ) : ℝ) := by
      rw [Rat.cast_div, eq_div_iff hn, Rat.cast_add, Rat.cast_neg]
      linarith
    have ht : Transcendental ℚ (L.re : ℂ) :=
      (fixed_coordinates sc hf ha hb).transcendental 0
    rw [he, ofReal_ratCast] at ht
    apply ht
    simpa using (isAlgebraic_algebraMap (A := ℂ) (-g 3 / (g 0 + g 1) : ℚ))
  have hi' : g 0 - g 1 = 0 := by
    by_contra hne
    have hn : ((g 0 - g 1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne
    apply angle_not_rat sc hf ha hb (-g 2 / (g 0 - g 1))
    rw [Rat.cast_div, div_mul_eq_mul_div, eq_div_iff hn, Rat.cast_sub, Rat.cast_neg]
    linarith
  have h0 : g 0 = 0 := by linarith
  have h1 : g 1 = 0 := by linarith
  simp [h0, h1, Real.pi_ne_zero] at hr hi
  intro i
  fin_cases i <;> simp [h0, h1, hr, hi]

/-- It suffices to recover the four real quantities algebraically from y. -/
private theorem recover (sc : Schanuel) (hf : exp L = L)
    (ha : 0 < L.re) (hb : 0 < L.im) (y : Fin 4 → ℂ)
    (ar : IsAlgebraic (base y) (L.re : ℂ))
    (br : IsAlgebraic (base y) (L.im : ℂ))
    (pr : IsAlgebraic (base y) (π : ℂ))
    (er : IsAlgebraic (base y) (exp 1)) :
    AlgebraicIndependent ℚ y := by
  obtain ⟨hL, hc⟩ := coords ar br
  have hi : IsAlgebraic (base y) I := by
    apply IsAlgebraic.of_pow (show 0 < 2 by decide)
    rw [I_sq]
    exact isAlgebraic_one.neg
  apply sc.transfer (inputs_li sc hf ha hb)
  · intro i
    fin_cases i
    · exact hL
    · exact hc
    · exact pr.mul hi
    · exact isAlgebraic_one
  · intro i
    fin_cases i
    · simpa [hf] using (show IsAlgebraic (base y) L from hL)
    · simp [exp_conj, hf, hc]
    · simp [exp_pi_mul_I, isAlgebraic_one.neg]
    · exact er

private def embed : ℝ →ₐ[ℚ] ℂ :=
  { Complex.ofRealHom with commutes' := by intro r; simp }

theorem constants_independent (sc : Schanuel) (hf : exp L = L)
    (ha : 0 < L.re) (hb : 0 < L.im) :
    AlgebraicIndependent ℚ ![L.re, L.im, π, Real.exp 1] := by
  apply AlgebraicIndependent.of_comp embed
  let y := embed ∘ ![L.re, L.im, π, Real.exp 1]
  apply recover sc hf ha hb y (generator y 0) (generator y 1) (generator y 2)
  simpa only [ofReal_exp, ofReal_one] using
    (show IsAlgebraic (base y) ((Real.exp 1 : ℝ) : ℂ) from generator y 3)

/-- The power of N when the boundary maximum grows like the square root of N. -/
def alpha (a b : ℝ) : ℝ :=
  1 / 2 - rho (2 * π * b / (a ^ 2 + b ^ 2)) (π / (π - b))

theorem alpha_formula (a b : ℝ) :
    alpha a b = 1 / 2 - (1 - b / π) * (2 * π * b / (a ^ 2 + b ^ 2) - 1) := by
  unfold alpha rho
  rw [div_div_eq_mul_div]
  have hp := Real.pi_ne_zero
  rw [show (1 : ℝ) - b / π = (π - b) / π by field_simp]
  ring

private theorem recover_square {a b : ℝ} (hb : 0 < b) (hbp : b < π) :
    a ^ 2 = (2 * π * b * (π - b)) / ((1 / 2 - alpha a b) * π + (π - b)) - b ^ 2 := by
  have hp := Real.pi_pos
  have hp' : 0 < π - b := sub_pos.mpr hbp
  have hd : 0 < a ^ 2 + b ^ 2 := by positivity
  have h : (1 / 2 - alpha a b) * π + (π - b) =
      (2 * π * b * (π - b)) / (a ^ 2 + b ^ 2) := by
    rw [alpha_formula]
    field_simp
    ring
  rw [h, div_div_eq_mul_div]
  field_simp
  ring

private theorem real_pos (hf : exp L = L) (hb : 0 < L.im) : 0 < L.re := by
  have hi := congrArg Complex.im hf
  rw [exp_im] at hi
  have h := mul_lt_mul_of_pos_left (Real.sin_lt hb) (Real.exp_pos L.re)
  rw [hi] at h
  exact Real.one_lt_exp_iff.mp (lt_of_mul_lt_mul_right (by simpa using h :
    1 * L.im < Real.exp L.re * L.im) hb.le)

/-- Eliminate the real part using the fixed point equation. -/
theorem alpha_sin (hf : exp L = L) (hb : 0 < L.im) :
    alpha L.re L.im =
      1 / 2 - (1 - L.im / π) * (2 * π * Real.sin L.im ^ 2 / L.im - 1) := by
  have hi := congrArg Complex.im hf
  rw [exp_im] at hi
  have hr : L.re ^ 2 + L.im ^ 2 = Real.exp L.re ^ 2 := by
    rw [← Complex.norm_exp, hf, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have he := Real.exp_pos L.re
  rw [alpha_formula, hr]
  have h : 2 * π * L.im / Real.exp L.re ^ 2 =
      2 * π * Real.sin L.im ^ 2 / L.im := by
    field_simp
    nlinarith [congrArg (fun x : ℝ => x ^ 2) hi]
  rw [h]

private theorem independent_of_recovering_alpha (sc : Schanuel) (hf : exp L = L)
    (hb : 0 < L.im) (hbp : L.im < π) (r : ℝ)
    (al : IsAlgebraic (base (embed ∘ ![L.im, r, π, Real.exp 1])) (alpha L.re L.im : ℂ)) :
    AlgebraicIndependent ℚ ![L.im, r, π, Real.exp 1] := by
  apply AlgebraicIndependent.of_comp embed
  let y := embed ∘ ![L.im, r, π, Real.exp 1]
  have br : IsAlgebraic (base y) (L.im : ℂ) := generator y 0
  have pr : IsAlgebraic (base y) (π : ℂ) := generator y 2
  have er : IsAlgebraic (base y) (exp 1) := by
    simpa only [ofReal_exp, ofReal_one] using
      (show IsAlgebraic (base y) ((Real.exp 1 : ℝ) : ℂ) from generator y 3)
  apply recover sc hf (real_pos hf hb) hb y _ br pr er
  apply IsAlgebraic.of_pow (show 0 < 2 by decide)
  rw [← ofReal_pow, recover_square hb hbp]
  push_cast
  have one : IsAlgebraic (base y) (1 : ℂ) := isAlgebraic_one
  have two : IsAlgebraic (base y) (2 : ℂ) := by rw [← one_add_one_eq_two]; exact one.add one
  have half : IsAlgebraic (base y) (1 / 2 : ℂ) := by
    rw [div_eq_mul_inv]
    exact one.mul two.inv
  rw [div_eq_mul_inv (2 * _ * _ * _)]
  exact ((((two.mul pr).mul br).mul (pr.sub br)).mul
    ((((half.sub al).mul pr).add (pr.sub br)).inv)).sub (br.pow 2)

/-- The imaginary part remains independent even after replacing the real
part with the exponent. -/
theorem angle_alpha_independent (sc : Schanuel) (hf : exp L = L)
    (hb : 0 < L.im) (hbp : L.im < π) :
    AlgebraicIndependent ℚ ![L.im, alpha L.re L.im, π, Real.exp 1] := by
  apply independent_of_recovering_alpha sc hf hb hbp
  exact generator (embed ∘ ![L.im, alpha L.re L.im, π, Real.exp 1]) 1

/-- The geometric exponent enjoys the same independence property. -/
theorem angle_rho_independent (sc : Schanuel) (hf : exp L = L)
    (hb : 0 < L.im) (hbp : L.im < π) :
    AlgebraicIndependent ℚ ![L.im, rho (2 * π * L.im / ‖L‖ ^ 2) (π / (π - L.im)),
      π, Real.exp 1] := by
  let r := rho (2 * π * L.im / ‖L‖ ^ 2) (π / (π - L.im))
  let y := embed ∘ ![L.im, r, π, Real.exp 1]
  have rr : IsAlgebraic (base y) (r : ℂ) := generator y 1
  have one : IsAlgebraic (base y) (1 : ℂ) := isAlgebraic_one
  have two : IsAlgebraic (base y) (2 : ℂ) := by rw [← one_add_one_eq_two]; exact one.add one
  apply independent_of_recovering_alpha sc hf hb hbp
  have ha : alpha L.re L.im = 1 / 2 - r := by
    unfold alpha r
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [ha,ofReal_sub,ofReal_div,ofReal_one,ofReal_ofNat,div_eq_mul_inv]
  exact (one.mul two.inv).sub rr

/-- Conditional algebraic independence of the three constants in the question. -/
theorem alpha_independent (sc : Schanuel) (hf : exp L = L)
    (hb : 0 < L.im) (hbp : L.im < π) :
    AlgebraicIndependent ℚ ![alpha L.re L.im, π, Real.exp 1] := by
  have h := (angle_alpha_independent sc hf hb hbp).comp Fin.succ (Fin.succ_injective 3)
  have eq : ![L.im, alpha L.re L.im, π, Real.exp 1] ∘ (Fin.succ : Fin 3 → Fin 4) =
      ![alpha L.re L.im, π, Real.exp 1] := by
    funext i
    fin_cases i <;> rfl
  exact eq ▸ h

theorem alpha_transcendental (sc : Schanuel) (hf : exp L = L)
    (hb : 0 < L.im) (hbp : L.im < π) :
    Transcendental ℚ (alpha L.re L.im) :=
  (alpha_independent sc hf hb hbp).transcendental 0

theorem alpha_irrational (sc : Schanuel) (hf : exp L = L)
    (hb : 0 < L.im) (hbp : L.im < π) :
    Irrational (alpha L.re L.im) :=
  (alpha_transcendental sc hf hb hbp).irrational

end
end FiniteJulia
