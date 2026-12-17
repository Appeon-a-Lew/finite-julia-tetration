import FiniteJulia.Selection.StripLeftDisk
import FiniteJulia.Welding.StripExpStep
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Cancellation in the Cayley coordinate gives a sharper exponential
displacement estimate on a wider part of the left strip. -/

namespace FiniteJulia

open Complex Set
open scoped ComplexConjugate

private theorem exp_neg_22_le : Real.exp (-(2.2 : ℝ)) ≤ 0.112 := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (2.2 : ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
  linarith only [hsum]

theorem UpperFixed.norm_stripBase_sub_fixed_le {L u : ℂ} (hL : UpperFixed L)
    (hu : u.re ≤ -(2.2 : ℝ)) : ‖stripBase L u - L‖ ≤ 0.34 := by
  let t := stripBaseExp L u
  have ht : ‖t‖ ≤ 0.112 := by
    rw [show t = stripBaseExp L u from rfl, stripBaseExp_norm]
    exact (Real.exp_le_exp.mpr hu).trans exp_neg_22_le
  have hd : 0.888 ≤ ‖1 - t‖ := by
    have h := norm_le_norm_sub_add (1 : ℂ) t
    rw [norm_one] at h
    linarith only [h, ht]
  have hξ : stripBaseExp L u ≠ 1 :=
    stripBaseExp_ne_one_of_re_neg (by linarith only [hu])
  rw [stripBase_sub_fixed hξ, norm_div, norm_mul, sub_conj_fixed_norm, abs_of_pos hL.pos]
  change 2 * L.im * ‖t‖ / ‖1 - t‖ ≤ _
  rw [div_le_iff₀ (by linarith only [hd] : 0 < ‖1 - t‖)]
  have hp := mul_le_mul (show 2 * L.im ≤ 2.68 by linarith only [hL.im_bounds.2])
    ht (norm_nonneg _) (by norm_num)
  linarith only [hp, hd]

private theorem norm_exp_remainder_four {z : ℂ} (hz : ‖z‖ ≤ 0.526) :
    ‖exp z - 1 - z - z^2 / 2 - z^3 / 6‖ ≤ 0.053 * ‖z‖^4 := by
  have h := Complex.exp_bound (x := z) (n := 4) (hz.trans (by norm_num)) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : exp z - 1 - z - z^2 / 2 - z^3 / 6 =
      exp z - (1 + z + z^2 / 2 + z^3 / 6) := by ring
  rw [he]
  exact h.trans (by linarith only [pow_nonneg (norm_nonneg z) 4])

private theorem UpperFixed.strip_exp_step_of_distance {L u : ℂ} (hL : UpperFixed L)
    (hu : u.re < 0) (hDist : ‖stripBase L u - L‖ ≤ 0.526) :
    ∃ v : ℂ, stripBase L v = exp (stripBase L u) ∧ ‖v - (u + L)‖ < 0.39 ∧
      (‖stripBase L u - L‖ ≤ 0.34 → ‖v - (u + L)‖ < 0.25) := by
  let z := stripBase L u
  let t := stripBaseExp L u
  let d := z - L
  let D := L - conj L
  let w := exp z
  let E := exp d - 1
  let T := E - d - d^2 / 2 - d^3 / 6
  let B := D / 6 + (1 - L) / 2
  let K := E / d * ((D + d) / (D + L * E))
  have hξ : stripBaseExp L u ≠ 1 :=
    stripBaseExp_ne_one_of_re_neg (by linarith only [hu])
  have hD : ‖D‖ = 2 * L.im := by
    rw [show D = L - conj L from rfl, sub_conj_fixed_norm, abs_of_pos hL.pos]
  have hD₀ : D ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hD]
    exact mul_pos zero_lt_two hL.pos
  have ht₀ : t ≠ 0 := exp_ne_zero _
  have hd₀ : d ≠ 0 := by
    change stripBase L u - L ≠ 0
    rw [stripBase_sub_fixed hξ]
    exact div_ne_zero (mul_ne_zero hD₀ ht₀) (sub_ne_zero.mpr hξ.symm)
  have hd : ‖d‖ ≤ 0.526 := hDist
  have hdP := norm_pos_iff.mpr hd₀
  have hT : ‖T‖ ≤ 0.053 * ‖d‖^4 := norm_exp_remainder_four hd
  have hDhi : ‖D‖ ≤ 2.68 := by rw [hD]; linarith only [hL.im_bounds.2]
  have hEnorm : ‖E‖ ≤ ‖d‖ + ‖d‖^2 / 2 + ‖d‖^3 / 6 + 0.053 * ‖d‖^4 := by
    rw [show E = ((d + d^2 / 2) + d^3 / 6) + T by dsimp [T]; ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ hT)
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
    rw [norm_div, norm_div, norm_pow, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
      show ‖(6 : ℂ)‖ = 6 by norm_num]
  have hE : ‖E‖ ≤ 0.693 := by
    linarith only [hEnorm, hd, pow_le_pow_left₀ hdP.le hd 2, pow_le_pow_left₀ hdP.le hd 3,
      pow_le_pow_left₀ hdP.le hd 4]
  have hLnorm : ‖L‖ ≤ 1.375 := by
    linarith only [hL.radius_lt_eleven_eighths]
  have hden_raw : 2 * L.im ≤ ‖D + L * E‖ + ‖L‖ * ‖E‖ := by
    have hh := norm_le_norm_sub_add D (-(L * E))
    rwa [sub_neg_eq_add, norm_neg, norm_mul, hD] at hh
  have hden : 1.719 ≤ ‖D + L * E‖ := by
    have hp := mul_le_mul hLnorm hE (norm_nonneg _) (by norm_num)
    linarith only [hden_raw, hp, hL.precise_bounds.2.2.1]
  have hden₀ : D + L * E ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hden)
  have hcoef : D / 2 + 1 - L = ((1 - L.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [D]
  have hKeq : K - 1 = ((((1 - L.re : ℝ) : ℂ) * d + B * d^2) + D * (T / d) +
      (1 - L) * (d^3 / 6 + T)) / (D + L * E) := by
    have hKmul : K * (D + L * E) = E / d * (D + d) := by
      dsimp only [K]
      rw [mul_assoc, div_mul_cancel₀ _ hden₀]
    rw [eq_div_iff hden₀, sub_mul, hKmul, ← hcoef]
    dsimp only [T, B]
    field_simp [hd₀]
    ring
  have h1L : ‖(1 : ℂ) - L‖ ≤ 1.51 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im, zero_sub]
    have hr := pow_le_pow_left₀ (by linarith only [hL.precise_bounds.2.1] : 0 ≤ 1 - L.re)
      (by linarith only [hL.precise_bounds.1] : 1 - L.re ≤ 0.682) 2
    have hi := pow_le_pow_left₀ hL.pos.le hL.im_bounds.2.le 2
    nlinarith only [hr, hi]
  have hB : ‖B‖ ≤ 0.41 := by
    have hBr : B.re = (1 - L.re) / 2 := by simp [B,D,sub_re]
    have hBi : B.im = -(L.im / 6) := by simp [B,D,sub_im]; ring
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [Complex.sq_norm, normSq_apply, hBr, hBi]
    have hr := pow_le_pow_left₀ (by linarith only [hL.precise_bounds.2.1] : 0 ≤ (1 - L.re) / 2)
      (by linarith only [hL.precise_bounds.1] : (1 - L.re) / 2 ≤ 0.341) 2
    have hi := pow_le_pow_left₀ (by linarith only [hL.pos] : 0 ≤ L.im / 6)
      (by linarith only [hL.im_bounds.2] : L.im / 6 ≤ 0.224) 2
    nlinarith only [hr, hi]
  have hTd : ‖T / d‖ ≤ 0.053 * ‖d‖^3 := by
    rw [norm_div, div_le_iff₀ hdP, mul_assoc, ← pow_succ]
    exact hT
  have hcoefN : ‖((1 - L.re : ℝ) : ℂ)‖ ≤ 0.682 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith only [hL.precise_bounds.2.1])]
    linarith only [hL.precise_bounds.1]
  have hTail : ‖d^3 / 6 + T‖ ≤ ‖d‖^3 / 6 + 0.053 * ‖d‖^4 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hT)
    rw [norm_div, norm_pow, show ‖(6 : ℂ)‖ = 6 by norm_num]
  have hKnum : ‖(((1 - L.re : ℝ) : ℂ) * d + B * d^2) + D * (T / d) +
      (1 - L) * (d^3 / 6 + T)‖ ≤
      0.682 * ‖d‖ + 0.41 * ‖d‖^2 + 2.68 * (0.053 * ‖d‖^3) +
        1.51 * (‖d‖^3 / 6 + 0.053 * ‖d‖^4) := by
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) le_rfl).trans
    apply (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    gcongr
  have hK : ‖K - 1‖ ≤ 0.315 := by
    rw [hKeq, norm_div, div_le_iff₀ (norm_pos_iff.mpr hden₀)]
    linarith only [hKnum, hden, hd, pow_le_pow_left₀ hdP.le hd 2,
      pow_le_pow_left₀ hdP.le hd 3, pow_le_pow_left₀ hdP.le hd 4]
  have hK₀ : K ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg, norm_one] at hK
    norm_num at hK
  have hlog : ‖log K‖ < 0.39 := by
    have hh := Complex.norm_log_one_add_le (hK.trans_lt (by norm_num : (0.315 : ℝ) < 1))
    rw [show (1 : ℂ) + (K - 1) = K by ring] at hh
    have hh' : (1 - ‖K - 1‖)⁻¹ ≤ (0.685 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith only [hK])
    have hp := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hK 2) hh'
      (inv_nonneg.mpr (by linarith only [hK])) (by positivity)
    linarith only [hh, hp, hK]
  have hlogSmall (hs : ‖d‖ ≤ 0.34) : ‖log K‖ < 0.25 := by
    have hEs : ‖E‖ ≤ 0.41 := by
      linarith only [hEnorm, hs, pow_le_pow_left₀ hdP.le hs 2, pow_le_pow_left₀ hdP.le hs 3,
        pow_le_pow_left₀ hdP.le hs 4]
    have hds : 2.1 ≤ ‖D + L * E‖ := by
      linarith only [hden_raw, hL.im_bounds.1, mul_le_mul hLnorm hEs (norm_nonneg _) (by norm_num)]
    have hKs : ‖K - 1‖ ≤ 0.196 := by
      rw [hKeq, norm_div, div_le_iff₀ (norm_pos_iff.mpr hden₀)]
      linarith only [hKnum, hds, hs, pow_le_pow_left₀ hdP.le hs 2,
        pow_le_pow_left₀ hdP.le hs 3, pow_le_pow_left₀ hdP.le hs 4]
    have hh := norm_log_one_add_le_div (show ‖K - 1‖ < 1 from hKs.trans_lt (by norm_num))
    rw [show (1 : ℂ) + (K - 1) = K by ring] at hh
    apply hh.trans_lt
    rw [div_lt_iff₀ (by linarith only [hKs] : 0 < 1 - ‖K - 1‖)]
    linarith only [hKs]
  have hwL : w - L = L * E := by
    have he : L + d = z := by dsimp [d]; ring
    rw [show w = exp z from rfl, ← he, exp_add, hL.fixed]
    dsimp [E]
    ring
  have hwconj : w - conj L = D + L * E := by dsimp only [D]; rw [← hwL]; ring
  have hC : t * L * K = stripCayley L w := by
    rw [show t = stripCayley L z from (hL.stripCayley_stripBase hξ).symm, stripCayley, stripCayley, hwL,
      hwconj]
    change d / (z - conj L) * L * K = _
    rw [show z - conj L = D + d by dsimp [D,d]; ring]
    have hDdz : D + d ≠ 0 := by
      have hzEq : D + d = stripBase L u - conj L := by dsimp [D,d,z]; ring
      rw [hzEq, stripBase_sub_conj_fixed hξ]
      exact div_ne_zero hD₀ (sub_ne_zero.mpr hξ.symm)
    dsimp only [K]
    field_simp [hd₀, hden₀, hDdz]
  let v := u + L + log K
  have hvE : stripBaseExp L v = t * L * K := by
    unfold stripBaseExp
    rw [show v + ((L.im : ℂ) - Real.pi) * I =
      (u + ((L.im : ℂ) - Real.pi) * I) + L + log K by dsimp [v]; ring,
      exp_add, exp_add, hL.fixed, exp_log hK₀]
    rfl
  refine ⟨v, hL.stripBase_eq_of_stripBaseExp_eq_stripCayley ?_ (hvE.trans hC), ?_, ?_⟩
  · exact sub_ne_zero.mp (hwconj ▸ hden₀)
  · rwa [show v - (u + L) = log K by dsimp [v]; ring]
  · rw [show v - (u + L) = log K by dsimp [v]; ring]
    exact hlogSmall

theorem UpperFixed.strip_exp_step_moderate {L u : ℂ} (hL : UpperFixed L)
    (hu : u.re ≤ -(2.2 : ℝ)) :
    ∃ v : ℂ, stripBase L v = exp (stripBase L u) ∧ ‖v - (u + L)‖ < 0.25 := by
  have hd := hL.norm_stripBase_sub_fixed_le hu
  obtain ⟨v, he, _, hv⟩ := hL.strip_exp_step_of_distance (by linarith only [hu])
    (hd.trans (by norm_num))
  exact ⟨v, he, hv hd⟩

private theorem exp_neg_163_le : Real.exp (-(1.63 : ℝ)) ≤ 0.196 := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (1.63 : ℝ)) (by norm_num) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
  linarith only [hsum]

theorem UpperFixed.strip_exp_step_middle {L u : ℂ} (hL : UpperFixed L)
    (hu : u.re ≤ -(1.63 : ℝ)) (hc : Real.cos (u.im + L.im - Real.pi) ≤ 0) :
    ∃ v : ℂ, stripBase L v = exp (stripBase L u) ∧ ‖v - (u + L)‖ < 0.39 := by
  let t := stripBaseExp L u
  have hx : u.re < 0 := by linarith only [hu]
  have hξ : stripBaseExp L u ≠ 1 := stripBaseExp_ne_one_of_re_neg hx
  have ht : ‖t‖ ≤ 0.196 := by
    rw [show t = stripBaseExp L u from rfl, stripBaseExp_norm]
    exact (Real.exp_le_exp.mpr hu).trans exp_neg_163_le
  have hre : t.re ≤ 0 := by
    have hshift : (u + ((L.im : ℂ) - Real.pi) * I).im = u.im + L.im - Real.pi := by
      simp only [add_im, mul_I_im, sub_re, ofReal_re]
      ring
    rw [show t = stripBaseExp L u from rfl, stripBaseExp, exp_re, hshift]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hc
  have hden : 1 ≤ ‖1 - t‖ := by
    exact (by simp only [sub_re, one_re]; linarith only [hre] : 1 ≤ (1 - t).re).trans (re_le_norm _)
  have hd : ‖stripBase L u - L‖ ≤ 0.526 := by
    rw [stripBase_sub_fixed hξ, norm_div, norm_mul, sub_conj_fixed_norm, abs_of_pos hL.pos]
    change 2 * L.im * ‖t‖ / ‖1 - t‖ ≤ _
    have hp := mul_le_mul (show 2 * L.im ≤ 2.68 by linarith only [hL.im_bounds.2])
      ht (norm_nonneg _) (by norm_num)
    rw [div_le_iff₀ (by linarith only [hden] : 0 < ‖1 - t‖)]
    linarith only [hp, hden]
  obtain ⟨v, he, hv, _⟩ := hL.strip_exp_step_of_distance hx hd
  exact ⟨v, he, hv⟩

end FiniteJulia
