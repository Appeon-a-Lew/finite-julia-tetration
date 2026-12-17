import FiniteJulia.Winding.StripBaseGeometry
import FiniteJulia.Constants.PreciseFixed

open Complex Metric Set
open scoped ComplexConjugate

namespace FiniteJulia

noncomputable section

/-- The Cayley coordinate of the two conjugate fixed points. -/
def stripCayley (L z : ℂ) : ℂ := (z - L) / (z - conj L)

theorem sub_conj_fixed_norm (L : ℂ) : ‖L - conj L‖ = 2 * |L.im| := by
  have he : L - conj L = (2 * (L.im : ℂ)) * I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, two_mul]
  rw [he, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  norm_num

private theorem sub_conj_fixed_ne {L : ℂ} (h : UpperFixed L) : L - conj L ≠ 0 := by
  apply norm_pos_iff.mp
  rw [sub_conj_fixed_norm, abs_of_pos h.pos]
  exact mul_pos zero_lt_two h.pos

theorem stripBase_sub_fixed {L u : ℂ} (hξ : stripBaseExp L u ≠ 1) :
    stripBase L u - L = (L - conj L) * stripBaseExp L u / (1 - stripBaseExp L u) := by
  rw [stripBase_formula]
  field_simp [sub_ne_zero.mpr hξ.symm]
  ring

theorem stripBase_sub_conj_fixed {L u : ℂ} (hξ : stripBaseExp L u ≠ 1) :
    stripBase L u - conj L = (L - conj L) / (1 - stripBaseExp L u) := by
  rw [stripBase_formula]
  field_simp [sub_ne_zero.mpr hξ.symm]
  ring

theorem UpperFixed.stripCayley_stripBase {L u : ℂ} (h : UpperFixed L)
    (hξ : stripBaseExp L u ≠ 1) : stripCayley L (stripBase L u) = stripBaseExp L u := by
  rw [stripCayley, stripBase_sub_fixed hξ, stripBase_sub_conj_fixed hξ]
  field_simp [sub_ne_zero.mpr hξ.symm, sub_conj_fixed_ne h]

theorem UpperFixed.stripBase_eq_of_stripBaseExp_eq_stripCayley {L u w : ℂ} (h : UpperFixed L)
    (hw : w ≠ conj L) (he : stripBaseExp L u = stripCayley L w) : stripBase L u = w := by
  have hξ : stripBaseExp L u ≠ 1 := by
    intro heq
    rw [he, stripCayley, div_eq_one_iff_eq (sub_ne_zero.mpr hw)] at heq
    exact sub_conj_fixed_ne h (by linear_combination -heq)
  rw [stripBase_formula]
  apply (div_eq_iff (sub_ne_zero.mpr hξ.symm)).mpr
  rw [he, stripCayley]
  field_simp [sub_ne_zero.mpr hw]
  ring

private theorem norm_one_add_lower {z w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ‖z‖) :
    1 - ‖z‖ ≤ ‖1 + w‖ := by
  have h := norm_le_norm_sub_add (1 : ℂ) (-w)
  rw [norm_one, sub_neg_eq_add, norm_neg] at h
  linarith [mem_closedBall_zero_iff.mp hw]

private theorem log_slit_of_mem_closedBall {z w : ℂ} (hz : ‖z‖ < 1)
    (hw : w ∈ closedBall (0 : ℂ) ‖z‖) : 1 + w ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  rw [Complex.add_re, Complex.one_re]
  linarith [(abs_le.mp (abs_re_le_norm w)).1, mem_closedBall_zero_iff.mp hw]

/-- A norm estimate for the principal logarithm near one. -/
theorem norm_log_one_add_le_div {z : ℂ} (hz : ‖z‖ < 1) :
    ‖log (1 + z)‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  let D := closedBall (0 : ℂ) ‖z‖
  have hd (w : ℂ) (hw : w ∈ D) :
      HasDerivWithinAt (fun w : ℂ => log (1 + w)) (1 + w)⁻¹ D w := by
    have hh := (Complex.hasDerivAt_log (log_slit_of_mem_closedBall hz hw)).comp_const_add 1 w
    exact hh.hasDerivWithinAt
  have hbound (w : ℂ) (hw : w ∈ D) : ‖(1 + w)⁻¹‖ ≤ (1 - ‖z‖)⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ (sub_pos.mpr hz) (norm_one_add_lower hw)
  have hh := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbound (mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
  simpa only [add_zero, log_one, sub_zero, div_eq_inv_mul] using hh

/-- The linear approximation to the logarithm has a quadratic norm error. -/
theorem norm_log_one_add_remainder_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖log (1 + z) - z‖ ≤ (‖z‖ / (1 - ‖z‖)) * ‖z‖ := by
  let D := closedBall (0 : ℂ) ‖z‖
  have hd (w : ℂ) (hw : w ∈ D) :
      HasDerivWithinAt (fun w : ℂ => log (1 + w) - w) ((1 + w)⁻¹ - 1) D w := by
    have hh := (Complex.hasDerivAt_log (log_slit_of_mem_closedBall hz hw)).comp_const_add 1 w
    exact (hh.sub (hasDerivAt_id w)).hasDerivWithinAt
  have hbound (w : ℂ) (hw : w ∈ D) : ‖(1 + w)⁻¹ - 1‖ ≤ ‖z‖ / (1 - ‖z‖) := by
    have he : (1 + w)⁻¹ - 1 = -w / (1 + w) := by
      field_simp [slitPlane_ne_zero (log_slit_of_mem_closedBall hz hw)]
      ring
    rw [he, norm_div, norm_neg]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hz)
      (norm_one_add_lower hw)).trans
      (div_le_div_of_nonneg_right (mem_closedBall_zero_iff.mp hw) (sub_nonneg.mpr hz.le))
  have hh := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbound (mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
  simpa only [add_zero, log_one, sub_zero] using hh

theorem exp_neg_430_lt : Real.exp (-(4.30 : ℝ)) < (0.014 : ℝ) := by
  rw [Real.exp_neg, ← one_div]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  have hsum := Real.sum_le_exp_of_nonneg (x := (4.30 : ℝ)) (by norm_num) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
  linarith

/-- Far to the left, applying the logarithm to the Möbius strip coordinate
corresponds to translation by `-L` up to a small complex error. -/
theorem UpperFixed.stripBase_log_step_bounds {L u : ℂ} (h : UpperFixed L)
    (hu : u.re < -(4.30 : ℝ)) :
    ∃ v : ℂ, stripBase L v = log (stripBase L u) ∧ ‖v - (u - L)‖ < (0.08 : ℝ) ∧
      ‖v - (u - L)‖ ≤ 8 * Real.exp u.re := by
  let t := stripBaseExp L u
  let z := stripBase L u
  let w := log z
  let d := (z - L) / L
  have ht : ‖t‖ < (0.014 : ℝ) := by
    rw [show ‖t‖ = Real.exp u.re from stripBaseExp_norm L u]
    exact (Real.exp_lt_exp.mpr hu).trans exp_neg_430_lt
  have ht₀ : t ≠ 0 := exp_ne_zero _
  have ht₁ : t ≠ 1 := stripBaseExp_ne_one_of_re_neg (by linarith)
  have hLpos : 0 < ‖L‖ := zero_lt_one.trans h.one_lt
  have hL : L ≠ 0 := norm_pos_iff.mp hLpos
  have htip := sub_conj_fixed_ne h
  have hzL : z - L ≠ 0 := by
    rw [show z - L = _ from stripBase_sub_fixed ht₁]
    exact div_ne_zero (mul_ne_zero htip ht₀) (sub_ne_zero.mpr ht₁.symm)
  have hzConj : z - conj L ≠ 0 := by
    rw [show z - conj L = _ from stripBase_sub_conj_fixed ht₁]
    exact div_ne_zero htip (sub_ne_zero.mpr ht₁.symm)
  have hlow : 1 - ‖t‖ ≤ ‖1 - t‖ := by
    have he := norm_le_norm_sub_add (1 : ℂ) t
    rw [norm_one] at he
    linarith
  have hden : 0 < ‖1 - t‖ := by linarith only [hlow, ht]
  have hZ : ‖z - L‖ < (0.039 : ℝ) := by
    have hnum : 2 * L.im * ‖t‖ ≤ 2 * (1.339 : ℝ) * 0.014 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h.im_bounds.2.le zero_le_two)
        ht.le (norm_nonneg _) (by norm_num)
    rw [show z - L = _ from stripBase_sub_fixed ht₁, norm_div, norm_mul, sub_conj_fixed_norm,
      abs_of_pos h.pos, div_lt_iff₀ hden]
    linarith only [hlow, ht, hnum]
  have hZscale : ‖z - L‖ ≤ 3 * ‖t‖ := by
    rw [show z - L = _ from stripBase_sub_fixed ht₁, norm_div, norm_mul, sub_conj_fixed_norm,
      abs_of_pos h.pos, div_le_iff₀ hden]
    calc
      _ ≤ (3 * ‖1 - t‖) * ‖t‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [h.im_bounds.2, ht, hlow]) (norm_nonneg _)
      _ = _ := by ring
  have hlo := h.im_bounds.1.trans_le (im_le_norm L)
  have hD : ‖d‖ < (0.03 : ℝ) := by
    change ‖(z - L) / L‖ < (0.03 : ℝ)
    rw [norm_div, div_lt_iff₀ hLpos]
    linarith only [hZ, hlo]
  have hDscale : ‖d‖ ≤ (9 / 4 : ℝ) * ‖t‖ := by
    change ‖(z - L) / L‖ ≤ (9 / 4 : ℝ) * ‖t‖
    rw [norm_div, div_le_iff₀ hLpos]
    calc
      _ ≤ 3 * ‖t‖ := hZscale
      _ ≤ ((9 / 4 : ℝ) * ‖L‖) * ‖t‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [hlo]) (norm_nonneg _)
      _ = _ := by ring
  have hD₀ : d ≠ 0 := div_ne_zero hzL hL
  have hD₁ : ‖d‖ < 1 := hD.trans (by norm_num)
  have hDpos := norm_pos_iff.mpr hD₀
  have hratio : ‖d‖ / (1 - ‖d‖) < (0.031 : ℝ) := by
    rw [div_lt_iff₀ (sub_pos.mpr hD₁)]
    linarith only [hD]
  have hRatioScale : ‖d‖ / (1 - ‖d‖) ≤ (2.4 : ℝ) * ‖t‖ := by
    have hdpos := sub_pos.mpr hD₁
    calc
      _ ≤ ((9 / 4 : ℝ) * ‖t‖) / (1 - ‖d‖) := div_le_div_of_nonneg_right hDscale hdpos.le
      _ = ((9 / 4 : ℝ) / (1 - ‖d‖)) * ‖t‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hdpos).mpr (by linarith only [hD])) (norm_nonneg _)
  have hlogNorm := (norm_log_one_add_le_div hD₁).trans_lt hratio
  have hwL : w - L = log (1 + d) := by
    have harg := abs_lt.mp ((abs_im_le_norm _).trans_lt hlogNorm)
    have hprincipal := Complex.log_exp (x := L + log (1 + d))
      (by rw [Complex.add_im]; linarith [h.pos, Real.pi_gt_three, harg.1])
      (by rw [Complex.add_im]; linarith [h.lt, Real.pi_gt_three, harg.2])
    have h1d : (1 : ℂ) + d ≠ 0 :=
      slitPlane_ne_zero (log_slit_of_mem_closedBall hD₁ (mem_closedBall_zero_iff.mpr le_rfl))
    have hexp : exp (L + log (1 + d)) = z := by
      rw [exp_add, h.fixed, exp_log h1d, mul_add, mul_one, show d = (z - L) / L from rfl, mul_div_cancel₀ _ hL]
      ring
    rw [hexp] at hprincipal
    change log z - L = _
    rw [hprincipal, add_sub_cancel_left]
  have hW : ‖w - L‖ < (0.031 : ℝ) := by rwa [hwL]
  have hWscale : ‖w - L‖ ≤ (2.4 : ℝ) * ‖t‖ := by
    rw [hwL]
    exact (norm_log_one_add_le_div hD₁).trans hRatioScale
  have hwNorm : (2.64 : ℝ) < ‖w - conj L‖ := by
    have hh := norm_le_norm_sub_add (L - conj L) (L - w)
    rw [show L - conj L - (L - w) = w - conj L by ring, norm_sub_rev L w, sub_conj_fixed_norm,
      abs_of_pos h.pos] at hh
    linarith only [hh, hW, h.im_bounds.1]
  have hwConj : w - conj L ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 2.64).trans hwNorm)
  let A := (w - L) / d
  let B := (z - conj L) / (w - conj L)
  let K := A * B
  have hAle : ‖A - 1‖ ≤ ‖d‖ / (1 - ‖d‖) := by
    have he : A - 1 = (w - L - d) / d := by unfold A; field_simp
    rw [he, hwL, norm_div]
    exact (div_le_iff₀ hDpos).mpr (norm_log_one_add_remainder_le hD₁)
  have hA : ‖A - 1‖ < (0.04 : ℝ) := hAle.trans_lt (hratio.trans (by norm_num))
  have hAscale : ‖A - 1‖ ≤ (2.4 : ℝ) * ‖t‖ := hAle.trans hRatioScale
  have hBform : ‖B - 1‖ = ‖z - w‖ / ‖w - conj L‖ := by
    have he : B - 1 = (z - w) / (w - conj L) := by unfold B; field_simp; ring
    rw [he, norm_div]
  have hZW : ‖z - w‖ ≤ ‖z - L‖ + ‖w - L‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (z - L) (w - L)
  have hB : ‖B - 1‖ < (0.03 : ℝ) := by
    rw [hBform, div_lt_iff₀ (norm_pos_iff.mpr hwConj)]
    linarith only [hZ, hW, hwNorm, hZW]
  have hBscale : ‖B - 1‖ ≤ (2.1 : ℝ) * ‖t‖ := by
    rw [hBform, div_le_iff₀ (norm_pos_iff.mpr hwConj)]
    calc
      _ ≤ 3 * ‖t‖ + (2.4 : ℝ) * ‖t‖ := hZW.trans (add_le_add hZscale hWscale)
      _ ≤ ((2.1 : ℝ) * ‖w - conj L‖) * ‖t‖ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [hwNorm]) (norm_nonneg _)
      _ = _ := by ring
  have hBnorm : ‖B‖ ≤ 1 + (0.03 : ℝ) := by
    have hh := norm_le_norm_sub_add B (1 : ℂ)
    rw [norm_one] at hh
    linarith only [hh, hB]
  have hKle : ‖K - 1‖ ≤ ‖A - 1‖ * ‖B‖ + ‖B - 1‖ := by
    rw [show K - 1 = (A - 1) * B + (B - 1) by dsimp [K]; ring]
    simpa only [norm_mul] using norm_add_le ((A - 1) * B) (B - 1)
  have hK : ‖K - 1‖ < (0.072 : ℝ) := by
    calc
      _ ≤ ‖A - 1‖ * ‖B‖ + ‖B - 1‖ := hKle
      _ ≤ 0.04 * (1 + 0.03) + 0.03 :=
        add_le_add (mul_le_mul hA.le hBnorm (norm_nonneg _) (by norm_num)) hB.le
      _ < _ := by norm_num
  have hKscale : ‖K - 1‖ ≤ (4.6 : ℝ) * ‖t‖ := by
    apply hKle.trans
    calc
      _ ≤ (2.4 : ℝ) * ‖t‖ * (1 + 0.03) + (2.1 : ℝ) * ‖t‖ :=
        add_le_add (mul_le_mul hAscale hBnorm (norm_nonneg _) (by positivity)) hBscale
      _ ≤ _ := by linarith only [norm_nonneg t]
  have hK₀ : K ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg, norm_one] at hK
    norm_num at hK
  have hKpos : 0 < 1 - ‖K - 1‖ := sub_pos.mpr (hK.trans (by norm_num))
  have hlogKle : ‖log K‖ ≤ ‖K - 1‖ / (1 - ‖K - 1‖) := by
    simpa only [add_sub_cancel] using norm_log_one_add_le_div (sub_pos.mp hKpos)
  have hlogK : ‖log K‖ < (0.08 : ℝ) := by
    apply hlogKle.trans_lt
    rw [div_lt_iff₀ hKpos]
    linarith only [hK]
  have hlogKscale : ‖log K‖ ≤ 8 * Real.exp u.re := by
    rw [← stripBaseExp_norm L u]
    apply hlogKle.trans
    calc
      _ ≤ ((4.6 : ℝ) * ‖t‖) / (1 - ‖K - 1‖) := div_le_div_of_nonneg_right hKscale hKpos.le
      _ = ((4.6 : ℝ) / (1 - ‖K - 1‖)) * ‖t‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hKpos).mpr (by linarith only [hK])) (norm_nonneg _)
  have hCayley : stripCayley L w = t / L * K := by
    have hCz : stripCayley L z = t := h.stripCayley_stripBase ht₁
    rw [← hCz]
    dsimp only [stripCayley, K, A, B, d]
    field_simp
  let v := u - L + log K
  have hv : stripBaseExp L v = stripCayley L w := by
    rw [hCayley, stripBaseExp, show v + ((L.im : ℂ) - Real.pi) * I =
      (u + ((L.im : ℂ) - Real.pi) * I) - L + log K by dsimp [v]; ring,
      exp_add, exp_sub, h.fixed, exp_log hK₀]
    rfl
  refine ⟨v, h.stripBase_eq_of_stripBaseExp_eq_stripCayley (sub_ne_zero.mp hwConj) hv, ?_⟩
  simpa only [v, add_sub_cancel_left] using And.intro hlogK hlogKscale

theorem UpperFixed.stripBase_log_step {L u : ℂ} (h : UpperFixed L)
    (hu : u.re < -(4.30 : ℝ)) :
    ∃ v : ℂ, stripBase L v = log (stripBase L u) ∧ ‖v - (u - L)‖ < (0.08 : ℝ) := by
  obtain ⟨v, hv, hclose, _⟩ := h.stripBase_log_step_bounds hu
  exact ⟨v, hv, hclose⟩

end

end FiniteJulia
