import FiniteJulia.Basic
import FiniteJulia.Systems.JuliaMatrix
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The actual analytic condition on the residual is equivalent to a finite
linear system. We use entire power series, so no derivative convention or
formal truncation hypothesis is needed. -/
open Filter FormalMultilinearSeries Polynomial
open scoped Topology
namespace FiniteJulia
noncomputable section

/-- Vanishing through degree n-1 is equivalent to divisibility of the germ by z^n. -/
theorem germ_factor_iff {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : HasFPowerSeriesAt f (ofScalars ℂ c) 0) (n : ℕ) :
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), f z = z ^ n * g z) ↔
    ∀ i < n, c i = 0 := by
  by_cases hz : ofScalars ℂ c = 0
  · have hc : c = 0 := (ofScalars_series_eq_zero ℂ).mp hz
    have hf := h.locally_zero_iff.mpr hz
    exact iff_of_true ⟨fun _ => 0, analyticAt_const, by simpa using hf⟩ (by simp [hc])
  have horder : analyticOrderAt f 0 = ↑(ofScalars ℂ c).order :=
    h.analyticAt.analyticOrderAt_eq_natCast.mpr
      ⟨_, (h.has_fpower_series_iterate_dslope_fslope _).analyticAt,
       h.iterate_dslope_fslope_ne_zero hz, h.eq_pow_order_mul_iterate_dslope⟩
  have aux := natCast_le_analyticOrderAt (n := n) h.analyticAt
  simp only [horder, Nat.cast_le, sub_zero, smul_eq_mul] at aux
  rw [← aux]
  constructor
  · intro hn i hi
    exact (ofScalars_eq_zero ℂ i).mp (apply_eq_zero_of_lt_order (hi.trans_le hn))
  · intro hc
    exact le_of_not_gt (fun ht => apply_order_ne_zero hz
      ((ofScalars_eq_zero ℂ _).mpr (hc _ ht)))

/-- Polynomial parametrization with normalized constant term. -/
def fromTail {n : ℕ} (x : Fin n → ℂ) : ℂ[X] :=
  1 + ∑ j, C (x j) * X ^ (j.val + 1)

theorem fromTail_eval {n : ℕ} (x : Fin n → ℂ) (z : ℂ) :
    (fromTail x).eval z = 1 + ∑ j, x j * z ^ (j.val + 1) := by
  simp [fromTail, eval_finset_sum]

@[simp] theorem fromTail_zero {n : ℕ} (x : Fin n → ℂ) : (fromTail x).eval 0 = 1 := by
  simp [fromTail_eval]

theorem fromTail_degree {n : ℕ} (x : Fin n → ℂ) : (fromTail x).natDegree ≤ n := by
  apply natDegree_add_le_of_degree_le
  · simp
  · apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_X_pow_le _ _).trans j.isLt

theorem fromTail_coeff {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    (fromTail x).coeff (i.val + 1) = x i := by
  simp [fromTail, coeff_one, ← Fin.ext_iff]

theorem fromTail_recover {n : ℕ} {p : ℂ[X]} (hd : p.natDegree ≤ n) (h0 : p.eval 0 = 1) :
    fromTail (fun i : Fin n => p.coeff (i.val + 1)) = p := by
  apply Polynomial.funext
  intro z
  rw [fromTail_eval, eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_range_succ',
    ← Fin.sum_univ_eq_sum_range, add_comm]
  simpa [← coeff_zero_eq_eval_zero] using h0.symm

private theorem sum_exp (d z : ℂ) :
    HasSum (fun i : ℕ => z ^ i * (d ^ i / i.factorial)) (Complex.exp (d * z)) := by
  rw [Complex.exp_eq_exp_ℂ]
  convert NormedSpace.expSeries_div_hasSum_exp ℂ (d * z) using 1
  funext i
  rw [mul_pow]
  ring

private theorem sum_monomial (j : ℕ) (z : ℂ) :
    HasSum (fun i : ℕ => z ^ i * (if i = j then (1 : ℂ) else 0)) (z ^ j) := by
  convert hasSum_ite_eq j (z ^ j) using 1
  funext i
  by_cases hij : i = j <;> simp [hij]

def residualCoeff {n : ℕ} (x : Fin n → ℂ) (i : ℕ) : ℂ :=
  ((-1 : ℂ) ^ i / i.factorial - if i = 0 then 1 else 0) +
  ∑ j, x j * ((j.val : ℂ) ^ i / i.factorial - if i = j.val + 1 then 1 else 0)

theorem residual_series {n : ℕ} (x : Fin n → ℂ) :
    HasFPowerSeriesAt (residual (fromTail x).eval) (ofScalars ℂ (residualCoeff x)) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  apply Eventually.of_forall
  intro z
  simp only [zero_add, coeff_ofScalars, smul_eq_mul]
  have hs := hasSum_sum (s := Finset.univ) (fun (j : Fin n) _ =>
    (((sum_exp j.val z).sub (sum_monomial (j.val + 1) z)).mul_left (x j)))
  convert ((sum_exp (-1) z).sub (sum_monomial 0 z)).add hs using 1
  · funext i
    simp only [residualCoeff, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _
      ring
  · simp only [residual, fromTail_eval, Complex.exp_nat_mul, neg_one_mul, pow_zero,
      mul_add, mul_one, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
    have hn := Complex.exp_ne_zero z
    simp only [Complex.exp_neg, pow_succ, ← mul_assoc]
    simp_rw [show ∀ j : Fin n, (Complex.exp z)⁻¹ * x j * Complex.exp z ^ j.val *
      Complex.exp z = x j * Complex.exp z ^ j.val by intro j; field_simp]
    ring

open Matrix

theorem julia_iff_system {n : ℕ} (x : Fin n → ℂ) :
    JuliaSystem (fromTail x) n ↔
    (Rat.castHom ℂ).mapMatrix (linearSystem n) *ᵥ x = fun i => (forcing n i : ℂ) := by
  have h := germ_factor_iff (residual_series x) n
  rw [JuliaSystem, h, and_iff_right (fromTail_degree x), and_iff_right (fromTail_zero x),
    funext_iff]
  have r (i : Fin n) : residualCoeff x i =
      ((Rat.castHom ℂ).mapMatrix (linearSystem n) *ᵥ x) i - (forcing n i : ℂ) := by
    simp only [residualCoeff, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply, linearSystem, forcing, Rat.coe_castHom]
    push_cast
    simp only [apply_ite (fun q : ℚ => (q : ℂ)), Rat.cast_one, Rat.cast_zero]
    rw [← neg_sub (if i.val = 0 then (1 : ℂ) else 0), add_comm, ← sub_eq_add_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  conv_rhs => enter [i]; rw [← sub_eq_zero, ← r]
  exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩

/-- The distinguished solution is defined over the rationals. -/
def weights (n : ℕ) : Fin n → ℚ := (linearSystem n)⁻¹ *ᵥ forcing n

def juliaPoly (n : ℕ) : ℂ[X] := fromTail fun i => (weights n i : ℂ)

theorem juliaPoly_rational (n i : ℕ) : ∃ a : ℚ, (juliaPoly n).coeff i = (a : ℂ) := by
  cases i with
  | zero => exact ⟨1, by simp [juliaPoly, coeff_zero_eq_eval_zero]⟩
  | succ i =>
    by_cases hi : i < n
    · exact ⟨weights n ⟨i, hi⟩, fromTail_coeff _ ⟨i, hi⟩⟩
    · refine ⟨0, ?_⟩
      rw [Rat.cast_zero]
      apply coeff_eq_zero_of_natDegree_lt
      exact (fromTail_degree (fun j => (weights n j : ℂ))).trans_lt (by omega)

theorem system_of_det {n : ℕ} (hd : (linearSystem n).det ≠ 0) :
    JuliaSystem (juliaPoly n) n := by
  have h : linearSystem n *ᵥ weights n = forcing n := by
    rw [weights, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]
  rw [juliaPoly, julia_iff_system]
  ext i
  rw [← h]
  simp [Matrix.mulVec, dotProduct]

theorem unique_of_det {n : ℕ} (hd : (linearSystem n).det ≠ 0)
    {p : ℂ[X]} (hp : JuliaSystem p n) : p = juliaPoly n := by
  have hu : IsUnit ((Rat.castHom ℂ).mapMatrix (linearSystem n)) := by
    rw [isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact (isUnit_iff_ne_zero.mpr hd).map _
  have hr := fromTail_recover hp.1 hp.2.1
  have h₁ := (julia_iff_system _).mp (hr.symm ▸ hp : JuliaSystem
    (fromTail fun i : Fin n => p.coeff (i.val + 1)) n)
  have h₂ := (julia_iff_system _).mp (system_of_det hd)
  exact hr.symm.trans (congrArg fromTail (mulVec_injective_of_isUnit hu (h₁.trans h₂.symm)))

end
end FiniteJulia
