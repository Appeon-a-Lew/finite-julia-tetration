import FiniteJulia.Tip.StripPairing
import FiniteJulia.Tip.TipSymbol
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Boundary identities for the rescaled problem at a fixed point.
The coordinate is the logarithm of the Möbius variable. Its right half
of a turn is the interior chart and the other half is the exterior chart. -/

namespace FiniteJulia
open Filter Set MeasureTheory Complex
open scoped FourierTransform Topology ComplexConjugate Real
noncomputable section

/-- Product of the jump with the reflected value on the opposite band. -/
def reflectedJump (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (F z - F (z - 2 * (π:ℂ) * I)) * conj (F (conj z))

structure TipProfile (K : ℂ) (F : ℂ → ℂ) : Prop where
  hol : Differentiable ℂ F
  shift : ∀ z : ℂ, F (z+K) = exp K * F z
  pos : bandDecay F 0 π
  neg : bandDecay F (-2*π) (-π)
  jump : bandDecay (reflectedJump F) 0 π

namespace TipProfile
variable {K : ℂ} {F : ℂ → ℂ} (h : TipProfile K F)
include h

theorem reflected_hol : Differentiable ℂ (reflectedJump F) := by
  have h₁ : Differentiable ℂ (fun z => conj (F (conj z))) := by
    intro z
    simpa only [conj_conj] using (h.hol (conj z)).hasDerivAt.conj_conj.differentiableAt
  exact (h.hol.sub (h.hol.comp (differentiable_id.sub_const _))).mul h₁

/-- The jump and the outside values are orthogonal in the paired integrals. -/
theorem orthogonal :
    (∫ x, (lineAt F 0 x - lineAt F (-2*π) x) * conj (lineAt F 0 x)) +
    (∫ x, (lineAt F (-π) x - lineAt F π x) * conj (lineAt F (-π) x)) = 0 := by
  have he := line_integrals_equal h.reflected_hol Real.pi_pos.le h.jump
  have h₀ (x : ℝ) : lineAt (reflectedJump F) 0 x =
      (lineAt F 0 x - lineAt F (-2*π) x) * conj (lineAt F 0 x) := by
    simp [lineAt,reflectedJump,sub_eq_add_neg]
  have h₁ (x : ℝ) : lineAt (reflectedJump F) π x =
      -((lineAt F (-π) x - lineAt F π x) * conj (lineAt F (-π) x)) := by
    simp only [lineAt,reflectedJump,map_add,map_mul,conj_ofReal,conj_I,ofReal_neg]
    rw [show (x:ℂ) + π*I - 2*π*I = x + -(π:ℂ)*I by ring,
      mul_neg,neg_mul]
    ring
  simp_rw [h₀,h₁,integral_neg] at he
  exact eq_neg_iff_add_eq_zero.mp he

theorem line_shift (y x : ℝ) :
    lineAt F y x = exp (-K) * lineAt F (y+K.im) (x+K.re) := by
  rw [lineAt, lineAt,show ((↑(x+K.re) : ℂ) + ↑(y+K.im)*I) = (x + (y:ℂ)*I) + K by
    push_cast; linear_combination re_add_im K, h.shift,← mul_assoc,← exp_add,neg_add_cancel,
    exp_zero,one_mul]

/-- Holomorphic control fills the intervening levels by the complex period. -/
theorem gap (hτ : 7.94 ≤ K.im ∧ K.im ≤ 7.96) : bandDecay F 0 (K.im-π) := by
  obtain ⟨A,a,hA,ha,h₁⟩ := h.pos
  obtain ⟨B,b,hB,hb,h₂⟩ := h.neg
  let d := min a b
  let C := Real.exp K.re * B * Real.exp (b*|K.re|)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨max A C,d,lt_max_of_lt_left hA,lt_min ha hb,fun y hy x => ?_⟩
  rcases le_total y π with hle|hge
  · refine (h₁ y ⟨hy.1,hle⟩ x).trans (mul_le_mul (le_max_left _ _) ?_ (Real.exp_nonneg _) (by positivity))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (abs_nonneg _))
  have hy' : y-K.im ∈ Icc (-2*π) (-π) := by
    constructor <;> linarith [hτ.2,hy.2,Real.pi_gt_three]
  have he := h.line_shift (y-K.im) (x-K.re)
  rw [sub_add_cancel,sub_add_cancel,exp_neg] at he
  replace he := congrArg (fun z => exp K * z) he
  dsimp only at he
  rw [mul_inv_cancel_left₀ (exp_ne_zero _)] at he
  rw [← he,norm_mul,norm_exp]
  refine (mul_le_mul_of_nonneg_left (h₂ _ hy' _) (Real.exp_nonneg _)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ C) (Real.exp_nonneg _))
  unfold C
  rw [← mul_assoc,mul_assoc (Real.exp K.re * B),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub x K.re) hb.le
  have hd := mul_le_mul_of_nonneg_right (min_le_right a b) (abs_nonneg x)
  dsimp only [d]
  linarith


theorem frequency_shift {y : ℝ} (hτ : 7.94 ≤ K.im ∧ K.im ≤ 7.96)
    (hy : y ∈ Icc (-2*π) (-π)) (ξ : ℝ) :
    let k := 2*π*ξ
    𝓕 (lineAt F y) ξ =
      exp (↑(-(K.re + k * (K.im + y))) - ↑(K.im-k*K.re) * I) * 𝓕 (lineAt F 0) ξ := by
  intro k
  have hy₀ : 0 ≤ y + K.im := by linarith [hy.1,hτ.1,Real.pi_lt_d4]
  have hey : y + K.im ≤ K.im - π := by linarith [hy.2]
  have hline := funext (h.line_shift y)
  rw [hline]
  have hfac (g : ℝ → ℂ) : 𝓕 (fun x => exp (-K) * g x) ξ = exp (-K) * 𝓕 g ξ := by
    simp_rw [Real.fourierIntegral_real_eq_integral_exp_smul, smul_eq_mul,
      mul_left_comm _ (exp (-K)),integral_const_mul]
  rw [hfac (fun x => lineAt F (y+K.im) (x+K.re)), fourier_translate,
    line_fourier_shift h.hol hy₀ ((h.gap hτ).mono le_rfl hey) ξ, sub_zero,ofReal_exp,
    ← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  congr 2
  dsimp only [k]
  push_cast
  linear_combination re_add_im K

end TipProfile
end
end FiniteJulia
