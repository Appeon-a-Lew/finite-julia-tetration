import FiniteJulia.Estimates.Sector
import FiniteJulia.Estimates.Cut

open Complex Set
open scoped ComplexConjugate

namespace FiniteJulia
noncomputable section

private def cornerUpper (L : ℂ) (ε y : ℝ) : ℂ :=
  (ε * (L.im + y) / L.im ^ 2 : ℝ) + I

private def cornerLower (L : ℂ) (ε y : ℝ) : ℂ :=
  (ε * (L.im - y) / L.im ^ 2 : ℝ) - I

private def cornerUpperPower (L : ℂ) (ε y : ℝ) : ℂ :=
  Complex.exp ((-(Real.pi * sectorExponent L) : ℝ) * I) *
    cornerUpper L ε y ^ (sectorExponent L : ℂ)

private def cornerLowerPower (L : ℂ) (ε y : ℝ) : ℂ :=
  cornerLower L ε y ^ (sectorExponent L : ℂ)

private def cornerKernel (L : ℂ) (ε y : ℝ) : ℂ :=
  cornerUpperPower L ε y * conj (cornerLowerPower L ε y)

@[simp] private theorem cornerUpper_im (L : ℂ) (ε y : ℝ) : (cornerUpper L ε y).im = 1 := by
  simp only [cornerUpper, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add]

@[simp] private theorem cornerLower_im (L : ℂ) (ε y : ℝ) : (cornerLower L ε y).im = -1 := by
  simp only [cornerLower, Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub]

private theorem cornerUpper_ne_zero (L : ℂ) (ε y : ℝ) : cornerUpper L ε y ≠ 0 := by
  intro h
  simpa using congrArg Complex.im h

private theorem cornerLower_ne_zero (L : ℂ) (ε y : ℝ) : cornerLower L ε y ≠ 0 := by
  intro h
  simpa using congrArg Complex.im h

private theorem sub_seam_upper {L : ℂ} (hb : 0 < L.im) (ε y : ℝ) :
    L - seam L ε y = ((L.im - y : ℝ) : ℂ) * cornerUpper L ε y := by
  apply Complex.ext
  · simp only [cornerUpper, Complex.sub_re, seam_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.mul_re, zero_mul, sub_zero, add_zero]
    field_simp [hb.ne']
    ring
  · simp only [Complex.sub_im, seam_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      cornerUpper_im, mul_one, zero_mul, add_zero]

private theorem sub_seam_lower {L : ℂ} (hb : 0 < L.im) (ε y : ℝ) :
    conj L - seam L ε y = ((L.im + y : ℝ) : ℂ) * cornerLower L ε y := by
  apply Complex.ext <;> simp only [cornerLower, Complex.sub_re, Complex.sub_im,
    seam_re, seam_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, zero_sub,
    zero_mul, sub_zero, add_zero] <;>
    field_simp [hb.ne'] <;> ring

private theorem cpow_scale {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) :
    ((x : ℂ) * w) ^ (r : ℂ) = ((x ^ r : ℝ) : ℂ) * w ^ (r : ℂ) := by
  rcases hx.eq_or_lt with hx | hx
  · simp [← hx, Real.zero_rpow hr.ne', Complex.zero_cpow (ofReal_ne_zero.mpr hr.ne')]
  have hx' := ofReal_ne_zero.mpr hx.ne'
  rw [Complex.ofReal_cpow hx.le, Complex.cpow_def_of_ne_zero (mul_ne_zero hx' hw),
    Complex.log_ofReal_mul hx hw, Complex.ofReal_log hx.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hx',
    ← Complex.cpow_def_of_ne_zero hw]

private theorem sectorNumerator_seam {L : ℂ} (hb : 0 < L.im) (hπ : L.im < Real.pi / 2)
    (ε y : ℝ) (hy : y ≤ L.im) :
    sectorNumerator L (seam L ε y) =
      (((L.im - y) ^ sectorExponent L : ℝ) : ℂ) * cornerUpperPower L ε y := by
  rw [sectorNumerator, sub_seam_upper hb, cpow_scale (sub_nonneg.mpr hy) (sectorExponent_pos hπ)
    (cornerUpper_ne_zero L ε y), cornerUpperPower]
  ring

private theorem sectorDenominator_seam {L : ℂ} (hb : 0 < L.im) (hπ : L.im < Real.pi / 2)
    (ε y : ℝ) (hy : -L.im ≤ y) :
    sectorDenominator L (seam L ε y) =
      (((L.im + y) ^ sectorExponent L : ℝ) : ℂ) * cornerLowerPower L ε y := by
  rw [sectorDenominator, sub_seam_lower hb, cpow_scale (by linarith) (sectorExponent_pos hπ)
    (cornerLower_ne_zero L ε y), cornerLowerPower]

private theorem sectorNumerator_seam_mul_conj_im {L : ℂ} (hb : 0 < L.im)
    (hπ : L.im < Real.pi / 2) (ε : ℝ) {y : ℝ} (hy : y ∈ Icc (-L.im) L.im) :
    (sectorNumerator L (seam L ε y) * conj (sectorDenominator L (seam L ε y))).im =
      ((L.im - y) ^ sectorExponent L * (L.im + y) ^ sectorExponent L) *
        (cornerKernel L ε y).im := by
  rw [sectorNumerator_seam hb hπ ε y hy.2, sectorDenominator_seam hb hπ ε y hy.1,
    map_mul, Complex.conj_ofReal, cornerKernel]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
    add_zero, sub_zero]
  ring

private theorem div_im_eq (w v : ℂ) :
    (w / v).im = (w * conj v).im / normSq v := by
  simp only [Complex.div_im, Complex.mul_im, Complex.conj_im, Complex.conj_re]
  ring

private theorem corner_log_im (L : ℂ) (u v : ℂ) :
    ((Complex.log u - Complex.log v - (Real.pi : ℂ) * I) * (sectorExponent L : ℂ)).im =
      sectorExponent L * (u.arg - v.arg - Real.pi) := by
  simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.log_im, mul_one, mul_zero, zero_add, add_zero]
  ring

private theorem cornerKernel_im_neg_of_arg {L : ℂ} (hπ : L.im < Real.pi / 2) (ε y : ℝ)
    (hlo : L.im < (cornerUpper L ε y).arg - (cornerLower L ε y).arg)
    (hhi : (cornerUpper L ε y).arg - (cornerLower L ε y).arg < Real.pi) :
    (cornerKernel L ε y).im < 0 := by
  let u := cornerUpper L ε y
  let v := cornerLower L ε y
  let w := (Complex.log u - Complex.log v - (Real.pi : ℂ) * I) * (sectorExponent L : ℂ)
  have hw₁ : -Real.pi < w.im := by
    simp only [w, corner_log_im]
    calc
      -Real.pi = sectorExponent L * (L.im - Real.pi) := by
        linarith only [sectorExponent_mul hπ]
      _ < _ := mul_lt_mul_of_pos_left (sub_lt_sub_right hlo _) (sectorExponent_pos hπ)
  have hw₂ : w.im < 0 := by
    simp only [w, corner_log_im]
    exact mul_neg_of_pos_of_neg (sectorExponent_pos hπ) (sub_neg.mpr hhi)
  have hEq : cornerUpperPower L ε y / cornerLowerPower L ε y = Complex.exp w := by
    rw [cornerUpperPower, cornerLowerPower,
      Complex.cpow_def_of_ne_zero (cornerUpper_ne_zero L ε y),
      Complex.cpow_def_of_ne_zero (cornerLower_ne_zero L ε y), ← Complex.exp_add, ← Complex.exp_sub]
    congr 1
    dsimp only [w, u, v]
    push_cast
    ring
  have hb : cornerLowerPower L ε y ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (cornerLower_ne_zero L ε y))
  have h : (cornerUpperPower L ε y / cornerLowerPower L ε y).im < 0 := by
    rw [hEq, Complex.exp_im]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt hw₂ hw₁)
  rw [div_im_eq, div_lt_iff₀ (Complex.normSq_pos.mpr hb), zero_mul] at h
  exact h

private theorem cornerKernel_im_neg {L : ℂ} (hL : Complex.exp L = L)
    (hb : 0 < L.im) (hπ : L.im < Real.pi / 2) {ε : ℝ} (hε : 0 < ε)
    (hseam : ∀ y : ℝ, |y| < L.im → seam L ε y ∈ leftDomain L)
    {y : ℝ} (hy : y ∈ Icc (-L.im) L.im) : (cornerKernel L ε y).im < 0 := by
  rcases hy.1.eq_or_lt with heq | hyl
  · subst y
    have hu : cornerUpper L ε (-L.im) = I := by simp [cornerUpper]
    have hvre : 0 < (cornerLower L ε (-L.im)).re := by
      simp only [cornerLower, Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero]
      exact div_pos (mul_pos hε (by linarith)) (by positivity)
    have hvim : (cornerLower L ε (-L.im)).im < 0 := by simp
    have hv₀ := Complex.arg_neg_iff.mpr hvim
    have hvπ := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hvre)
    apply cornerKernel_im_neg_of_arg hπ
    · rw [hu, Complex.arg_I]; linarith
    · rw [hu, Complex.arg_I]; linarith
  rcases hy.2.eq_or_lt with heq | hyu
  · subst y
    have hv : cornerLower L ε L.im = -I := by simp [cornerLower]
    have hure : 0 < (cornerUpper L ε L.im).re := by
      simp only [cornerUpper, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
      exact div_pos (mul_pos hε (by positivity)) (by positivity)
    have huim : (cornerUpper L ε L.im).im = 1 := by simp
    have hu₀ : 0 < (cornerUpper L ε L.im).arg := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (by rw [huim]; exact zero_le_one)) ?_
      intro he
      have hi := (Complex.arg_eq_zero_iff.mp he.symm).2
      rw [huim] at hi
      exact one_ne_zero hi
    have huπ := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hure)
    apply cornerKernel_im_neg_of_arg hπ
    · rw [hv, Complex.arg_neg_I]; linarith
    · rw [hv, Complex.arg_neg_I]; linarith
  have hy' := abs_lt.mpr ⟨hyl, hyu⟩
  have hT := sectorT_im_neg hL hb hπ (hseam y hy')
  rw [sectorT, div_im_eq, sectorNumerator_seam_mul_conj_im hb hπ ε hy] at hT
  have hden : sectorDenominator L (seam L ε y) ≠ 0 := by
    rw [sectorDenominator_seam hb hπ ε y hy.1]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by linarith) _).ne')
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (cornerLower_ne_zero L ε y)))
  rw [div_lt_iff₀ (Complex.normSq_pos.mpr hden), zero_mul] at hT
  have hp : 0 < (L.im - y) ^ sectorExponent L * (L.im + y) ^ sectorExponent L :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)
  by_contra! hnonneg
  exact hT.not_ge (mul_nonneg hp.le hnonneg)

private theorem normSq_corner_gap (a b c : ℂ) :
    normSq (a - conj c * b) - normSq (a - c * b) = 4 * c.im * (a * conj b).im := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem cornerUpperPower_continuous (L : ℂ) (ε : ℝ) :
    Continuous (cornerUpperPower L ε) := by
  have hu : Continuous (cornerUpper L ε) := by unfold cornerUpper; fun_prop
  have hU (y : ℝ) : cornerUpper L ε y ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp))
  exact continuous_const.mul (hu.cpow continuous_const hU)

private theorem cornerLowerPower_continuous (L : ℂ) (ε : ℝ) :
    Continuous (cornerLowerPower L ε) := by
  have hv : Continuous (cornerLower L ε) := by unfold cornerLower; fun_prop
  have hV (y : ℝ) : cornerLower L ε y ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp))
  exact hv.cpow continuous_const hV

private theorem cornerKernel_continuous (L : ℂ) (ε : ℝ) : Continuous (cornerKernel L ε) :=
  (cornerUpperPower_continuous L ε).mul (Complex.continuous_conj.comp
    (cornerLowerPower_continuous L ε))

/-- The disk coordinate has a power-law gap from unit norm along the parabolic seam. -/
theorem sectorMap_seam_gap {L : ℂ} (hL : Complex.exp L = L) (hre : 0 < L.re)
    (hb : 0 < L.im) (hπ : L.im < Real.pi / 2) {ε : ℝ} (hε : 0 < ε)
    (hseam : ∀ y : ℝ, |y| < L.im → seam L ε y ∈ leftDomain L) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, |y| < L.im →
      ‖sectorMap L (seam L ε y)‖ ≤ 1 - c * (L.im - |y|) ^ sectorExponent L := by
  let S := Icc (-L.im) L.im
  let A (y : ℝ) := sectorNumerator L (seam L ε y)
  let B (y : ℝ) := sectorDenominator L (seam L ε y)
  let C := sectorT L 0
  let Q (y : ℝ) := A y - conj C * B y
  let F (y : ℝ) := (2 * C.im * (cornerKernel L ε y).im) / (1 + normSq (Q y))
  have hν := sectorExponent_pos hπ
  have hA : ContinuousOn A S := by
    have hc : Continuous (fun y : ℝ => (((L.im - y) ^ sectorExponent L : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hν.le).comp
        (continuous_const.sub continuous_id))
    exact (hc.mul (cornerUpperPower_continuous L ε)).continuousOn.congr
      (fun y hy => sectorNumerator_seam hb hπ ε y hy.2)
  have hB : ContinuousOn B S := by
    have hc : Continuous (fun y : ℝ => (((L.im + y) ^ sectorExponent L : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hν.le).comp
        (continuous_const.add continuous_id))
    exact (hc.mul (cornerLowerPower_continuous L ε)).continuousOn.congr
      (fun y hy => sectorDenominator_seam hb hπ ε y hy.1)
  have hQ : ContinuousOn Q S := hA.sub (continuousOn_const.mul hB)
  have hFn : Continuous (fun y => 2 * C.im * (cornerKernel L ε y).im) :=
    continuous_const.mul (Complex.continuous_im.comp (cornerKernel_continuous L ε))
  have hFd (y : ℝ) : 0 < 1 + normSq (Q y) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg _)
  have hF : ContinuousOn F S :=
    hFn.continuousOn.div (continuousOn_const.add (Complex.continuous_normSq.comp_continuousOn hQ))
      (fun y _ => (hFd y).ne')
  have h0 : (0 : ℂ) ∈ leftDomain L := by
    change ‖(0 : ℂ)‖ < ‖L‖ ∧ (0 : ℂ).re < L.re
    simpa using And.intro (hre.trans_le (Complex.re_le_norm L)) hre
  have hC : C.im < 0 := sectorT_im_neg hL hb hπ h0
  have hFn_pos (y : ℝ) (hy : y ∈ S) : 0 < 2 * C.im * (cornerKernel L ε y).im :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) hC)
      (cornerKernel_im_neg hL hb hπ hε hseam hy)
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show S.Nonempty from ⟨0, neg_nonpos.mpr hb.le, hb.le⟩) hF
  have hF₀ : 0 < F y₀ := div_pos (hFn_pos y₀ hy₀) (hFd y₀)
  refine ⟨F y₀ * L.im ^ sectorExponent L,
    mul_pos hF₀ (Real.rpow_pos_of_pos hb _), ?_⟩
  intro y hy
  have hyS : y ∈ S := abs_le.mp hy.le
  have hd : 0 ≤ L.im - |y| := sub_nonneg.mpr hy.le
  have hMinus : 0 ≤ L.im - y := sub_nonneg.mpr hyS.2
  have hPlus : 0 ≤ L.im + y := by linarith [hyS.1]
  let d := (L.im - y) ^ sectorExponent L * (L.im + y) ^ sectorExponent L
  have hd₀ : 0 ≤ d := mul_nonneg (Real.rpow_nonneg hMinus _) (Real.rpow_nonneg hPlus _)
  have hdist : L.im ^ sectorExponent L * (L.im - |y|) ^ sectorExponent L ≤ d := by
    dsimp only [d]
    rw [← Real.mul_rpow hb.le hd, ← Real.mul_rpow hMinus hPlus]
    exact Real.rpow_le_rpow (mul_nonneg hb.le hd)
      (by nlinarith [sq_abs y, mul_nonneg (abs_nonneg y) hd]) hν.le
  have hQne : Q y ≠ 0 := sectorMap_den_ne_zero hL hre hb hπ (subset_closure (hseam y hy))
  have hQpos := Complex.normSq_pos.mpr hQne
  have hgap : (1 - ‖sectorMap L (seam L ε y)‖ ^ 2) / 2 =
      (2 * C.im * (cornerKernel L ε y).im * d) / normSq (Q y) := by
    have heq := normSq_corner_gap (A y) (B y) C
    change normSq (Q y) - normSq (A y - C * B y) = 4 * C.im * (A y * conj (B y)).im at heq
    have hK : (A y * conj (B y)).im = d * (cornerKernel L ε y).im :=
      sectorNumerator_seam_mul_conj_im hb hπ ε hyS
    rw [hK] at heq
    rw [← Complex.normSq_eq_norm_sq]
    change (1 - normSq ((A y - C * B y) / Q y)) / 2 = _
    rw [Complex.normSq_div, one_sub_div hQpos.ne', heq]
    ring
  have hnorm : (2 * C.im * (cornerKernel L ε y).im * d) / normSq (Q y) ≤
      1 - ‖sectorMap L (seam L ε y)‖ := by
    rw [← hgap]
    nlinarith [sq_nonneg (1 - ‖sectorMap L (seam L ε y)‖)]
  have hreplace : F y * d ≤ (2 * C.im * (cornerKernel L ε y).im * d) / normSq (Q y) := by
    dsimp only [F]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg (hFn_pos y hyS).le hd₀) hQpos (by linarith)
  have h := calc
    (F y₀ * L.im ^ sectorExponent L) * (L.im - |y|) ^ sectorExponent L
        ≤ F y₀ * d := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hdist hF₀.le
    _ ≤ F y * d := mul_le_mul_of_nonneg_right (hmin hyS) hd₀
    _ ≤ 1 - ‖sectorMap L (seam L ε y)‖ := hreplace.trans hnorm
  linarith

/-- Away from the endpoints of the seam, the residual decays at the corner scale. -/
theorem residual_schwarz_sector_exp {L : ℂ} (hL : Complex.exp L = L) (hre : 0 < L.re)
    (hb : 0 < L.im) (hπ : L.im < Real.pi / 2) {ε : ℝ} (hε : 0 < ε)
    (hseam : ∀ y : ℝ, |y| < L.im → seam L ε y ∈ leftDomain L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : Polynomial ℂ) (n : ℕ), JuliaSystem p n →
      ∀ y : ℝ, |y| < L.im →
        ‖residual p.eval (seam L ε y)‖ ≤ (1 + Real.exp ‖L‖) * circleMax p ‖L‖ *
          Real.exp (-(c * (n : ℝ)) * (L.im - |y|) ^ sectorExponent L) := by
  obtain ⟨c, hc, hgap⟩ := sectorMap_seam_gap hL hre hb hπ hε hseam
  refine ⟨c, hc, ?_⟩
  intro p n h y hy
  have hM : 0 ≤ circleMax p ‖L‖ := by
    apply Real.sSup_nonneg
    rintro _ ⟨w, _, rfl⟩
    exact norm_nonneg (p.eval w)
  refine (residual_schwarz_sector hL hre hb hπ h (hseam y hy)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht := pow_le_pow_left₀ (norm_nonneg _) ((hgap y hy).trans (Real.one_sub_le_exp_neg _)) n
  rw [← Real.exp_nat_mul] at ht
  convert ht using 2
  ring

end
end FiniteJulia
