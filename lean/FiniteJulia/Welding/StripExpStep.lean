import FiniteJulia.Welding.StripLogStep

/-! Quantitative displacement of the exponential in the far-left strip coordinate. -/

open Complex
open scoped ComplexConjugate

namespace FiniteJulia

private theorem fixed_norm_le_138 {L : ℂ} (h : UpperFixed L) : ‖L‖ ≤ 1.38 := by
  have hre : |L.re| ≤ (0.319 : ℝ) := by
    rw [abs_of_pos h.re_pos]
    linarith [h.precise_bounds.2.1]
  have him : |L.im| ≤ (1.34 : ℝ) := by
    rw [abs_of_pos h.pos]
    linarith [h.im_bounds.2]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hre 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) him 2
  rw [sq_abs] at h₁ h₂
  nlinarith only [h₁, h₂]

private theorem fixed_separation {L : ℂ} (h : UpperFixed L) : 2.67 ≤ ‖L - conj L‖ := by
  rw [sub_conj_fixed_norm, abs_of_pos h.pos]
  linarith [h.im_bounds.1]

private theorem exp_displacement_of_strip_distance {L u : ℂ} (h : UpperFixed L) (hu : u.re < 0)
    {δ : ℝ} (hδ : δ ≤ 0.04) (hdist : ‖stripBase L u - L‖ ≤ δ) :
    ∃ v : ℂ, stripBase L v = exp (stripBase L u) ∧ ‖v - (u + L)‖ ≤ 2.5 * δ := by
  let z := stripBase L u
  let t := stripBaseExp L u
  let d := z - L
  let w := exp z
  have hd : ‖d‖ ≤ δ := hdist
  have hδ₀ : 0 ≤ δ := (norm_nonneg d).trans hd
  have ht₀ : t ≠ 0 := exp_ne_zero _
  have hL₀ : L ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h.one_lt)
  have hξ : t ≠ 1 := stripBaseExp_ne_one_of_re_neg hu
  have hCt : stripCayley L z = t := h.stripCayley_stripBase hξ
  have hd₀ : d ≠ 0 := by
    intro hn
    apply ht₀
    rw [← hCt, stripCayley, show z - L = 0 from hn, zero_div]
  have hsep : 0 < ‖L - conj L‖ := (by norm_num : (0 : ℝ) < 2.67).trans_le (fixed_separation h)
  have hzC : z - conj L ≠ 0 := by
    change stripBase L u - conj L ≠ 0
    rw [stripBase_sub_conj_fixed hξ]
    exact div_ne_zero (norm_pos_iff.mp hsep) (sub_ne_zero.mpr hξ.symm)
  have hwL : w - L = L * (exp d - 1) := by
    have he : L + d = z := by dsimp [d]; ring
    dsimp only [w]
    rw [← he, exp_add, h.fixed]
    ring
  have hE : ‖exp d - 1 - d‖ ≤ ‖d‖ ^ 2 :=
    Complex.norm_exp_sub_one_sub_id_le (hd.trans (hδ.trans (by norm_num)))
  have hwD : ‖w - L‖ ≤ 1.44 * δ := by
    have hwd := norm_le_norm_sub_add (exp d - 1) d
    rw [hwL, norm_mul]
    calc
      _ ≤ ‖L‖ * (‖d‖ ^ 2 + ‖d‖) :=
        mul_le_mul_of_nonneg_left (hwd.trans (add_le_add_right hE _)) (norm_nonneg _)
      _ ≤ 1.38 * (δ ^ 2 + δ) := mul_le_mul (fixed_norm_le_138 h)
        (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hd 2) hd) (by positivity) (by norm_num)
      _ ≤ _ := by nlinarith only [mul_nonneg hδ₀ (sub_nonneg.mpr hδ), hδ₀]
  have hwSep : 2.6 ≤ ‖w - conj L‖ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub L w (conj L)
    rw [norm_sub_rev L w] at htri
    linarith only [htri, fixed_separation h, hwD, hδ]
  have hw₀ : w - conj L ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 2.6).trans_le hwSep)
  let a := (exp d - 1) / d
  let b := (z - conj L) / (w - conj L)
  let c := stripCayley L w / (t * L)
  have ha : ‖a - 1‖ ≤ δ := by
    have ha' : a - 1 = (exp d - 1 - d) / d := by dsimp [a]; field_simp
    rw [ha', norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hd₀)).mpr
    exact hE.trans (by simpa only [pow_two] using mul_le_mul_of_nonneg_right hd (norm_nonneg d))
  have hb : ‖b - 1‖ ≤ δ := by
    have hb' : b - 1 = (z - w) / (w - conj L) := by dsimp [b]; field_simp; ring
    rw [hb', norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hw₀)).mpr
    calc
      _ ≤ ‖z - L‖ + ‖w - L‖ := by
        simpa only [norm_sub_rev L w] using norm_sub_le_norm_sub_add_norm_sub z L w
      _ ≤ δ + 1.44 * δ := add_le_add hdist hwD
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hwSep hδ₀, hδ₀]
  have hc : c = a * b := by
    change (w - L) / (w - conj L) / (t * L) = _
    rw [hwL, ← hCt]
    dsimp only [stripCayley, a, b]
    change _ / (d / (z - conj L) * L) = _
    field_simp
  have hcD : ‖c - 1‖ ≤ 2.04 * δ := by
    have hc' : c - 1 = ((a - 1) * (b - 1) + (a - 1)) + (b - 1) := by rw [hc]; ring
    rw [hc']
    calc
      _ ≤ ‖(a - 1) * (b - 1) + (a - 1)‖ + ‖b - 1‖ := norm_add_le _ _
      _ ≤ (‖a - 1‖ * ‖b - 1‖ + ‖a - 1‖) + ‖b - 1‖ := by
        rw [← norm_mul]
        exact add_le_add_right (norm_add_le _ _) _
      _ ≤ (δ * δ + δ) + δ :=
        add_le_add (add_le_add (mul_le_mul ha hb (norm_nonneg _) hδ₀) ha) hb
      _ ≤ _ := by nlinarith only [mul_nonneg hδ₀ (sub_nonneg.mpr hδ)]
  have hcSmall : ‖c - 1‖ < 1 := by linarith only [hcD, hδ]
  have hc₀ : c ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg, norm_one] at hcSmall
    exact (lt_irrefl _ hcSmall)
  have hlog : ‖log c‖ ≤ 2.5 * δ := by
    have hg := norm_log_one_add_le_div hcSmall
    rw [show (1 : ℂ) + (c - 1) = c by ring] at hg
    apply hg.trans
    apply (div_le_iff₀ (sub_pos.mpr hcSmall)).mpr
    have hden : 0.91 ≤ 1 - ‖c - 1‖ := by linarith only [hcD, hδ]
    nlinarith only [hcD, mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 2.5 * δ), hδ₀]
  let v := u + L + log c
  have hv : stripBaseExp L v = t * L * c := by
    unfold stripBaseExp
    rw [show v + ((L.im : ℂ) - Real.pi) * I =
      (u + ((L.im : ℂ) - Real.pi) * I) + L + log c by dsimp [v]; ring,
      exp_add, exp_add, h.fixed, exp_log hc₀]
    rfl
  have hcay : t * L * c = stripCayley L w := by
    dsimp only [c]
    exact mul_div_cancel₀ _ (mul_ne_zero ht₀ hL₀)
  refine ⟨v, h.stripBase_eq_of_stripBaseExp_eq_stripCayley (sub_ne_zero.mp hw₀) (hv.trans hcay), ?_⟩
  rw [show v - (u + L) = log c by dsimp [v]; ring]
  exact hlog

private theorem strip_distance_of_exp {L u : ℂ} (h : UpperFixed L) (hu : u.re < 0)
    {s : ℝ} (hs : ‖stripBaseExp L u‖ ≤ s) (hs₁ : s < 1) :
    ‖stripBase L u - L‖ ≤ (2 * 1.34 * s) / (1 - s) := by
  let t := stripBaseExp L u
  have hs₀ : 0 ≤ s := (norm_nonneg t).trans hs
  have hden : 1 - s ≤ ‖1 - t‖ := by
    have hh := norm_le_norm_sub_add (1 : ℂ) t
    rw [norm_one] at hh
    linarith
  rw [stripBase_sub_fixed (stripBaseExp_ne_one_of_re_neg hu), norm_div, norm_mul,
    sub_conj_fixed_norm, abs_of_pos h.pos]
  change (2 * L.im * ‖t‖) / ‖1 - t‖ ≤ _
  calc
    _ ≤ (2 * L.im * ‖t‖) / (1 - s) :=
      div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two h.pos.le) (norm_nonneg _))
        (sub_pos.mpr hs₁) hden
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul (by linarith [h.im_bounds.2]) hs (norm_nonneg _) (by norm_num)) (sub_nonneg.mpr hs₁.le)

private theorem exp_neg_65_le : Real.exp (-(6.5 : ℝ)) ≤ 0.0016 := by
  rw [Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have hsum := Real.sum_le_exp_of_nonneg (x := (6.5 : ℝ)) (by norm_num) 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
  linarith

/-- The exponential translates the far-left strip coordinate by `L` with error less than `0.10`. -/
theorem UpperFixed.strip_exp_step {L u : ℂ} (h : UpperFixed L) (hu : u.re < -(4.30 : ℝ)) :
    ∃ v : ℂ, stripBase L v = exp (stripBase L u) ∧ ‖v - (u + L)‖ < 0.10 := by
  have hu₀ : u.re < 0 := hu.trans (by norm_num)
  have ht : ‖stripBaseExp L u‖ ≤ 0.014 := by
    rw [stripBaseExp_norm]
    exact ((Real.exp_lt_exp.mpr hu).trans exp_neg_430_lt).le
  have hd : ‖stripBase L u - L‖ ≤ 0.039 :=
    (strip_distance_of_exp h hu₀ ht (by norm_num)).trans (by norm_num)
  obtain ⟨v, hv, he⟩ := exp_displacement_of_strip_distance h hu₀ (by norm_num) hd
  exact ⟨v, hv, he.trans_lt (by norm_num)⟩

/-- Further to the left the exponential displacement has error less than `0.03`. -/
theorem UpperFixed.strip_exp_step_far {L u : ℂ} (h : UpperFixed L) (hu : u.re < -(6.5 : ℝ)) :
    ∃ v : ℂ, stripBase L v = exp (stripBase L u) ∧ ‖v - (u + L)‖ < 0.03 := by
  have hu₀ : u.re < 0 := hu.trans (by norm_num)
  have ht : ‖stripBaseExp L u‖ ≤ 0.0016 := by
    rw [stripBaseExp_norm]
    exact (Real.exp_le_exp.mpr hu.le).trans exp_neg_65_le
  have hd : ‖stripBase L u - L‖ ≤ 0.0044 :=
    (strip_distance_of_exp h hu₀ ht (by norm_num)).trans (by norm_num)
  obtain ⟨v, hv, he⟩ := exp_displacement_of_strip_distance h hu₀ (by norm_num) hd
  exact ⟨v, hv, he.trans_lt (by norm_num)⟩

end FiniteJulia
