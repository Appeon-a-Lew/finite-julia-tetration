import FiniteJulia.Constants.FixedPoint

open Filter Set
open scoped Topology

namespace FiniteJulia

noncomputable section

/-- A parabolic seam connecting the fixed point to its conjugate. -/
def seam (L : ℂ) (ε y : ℝ) : ℂ :=
  ((L.re - ε * (1 - y ^ 2 / L.im ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I

@[simp] theorem seam_re (L : ℂ) (ε y : ℝ) :
    (seam L ε y).re = L.re - ε * (1 - y ^ 2 / L.im ^ 2) := by
  simp only [seam, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

@[simp] theorem seam_im (L : ℂ) (ε y : ℝ) : (seam L ε y).im = y := by
  simp only [seam, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, mul_one, zero_mul, add_zero, zero_add]

@[simp] theorem seam_tip_pos {L : ℂ} (him : 0 < L.im) (ε : ℝ) :
    seam L ε L.im = L := by
  exact Complex.ext (by simp [him.ne']) (seam_im ..)

@[simp] theorem seam_tip_neg {L : ℂ} (him : 0 < L.im) (ε : ℝ) :
    seam L ε (-L.im) = starRingEnd ℂ L := by
  exact Complex.ext (by simp [him.ne']) (by simp)

@[simp] theorem seam_exp_tip_pos {L : ℂ} (hL : Complex.exp L = L) (him : 0 < L.im) (ε : ℝ) :
    Complex.exp (seam L ε L.im) = L := by rw [seam_tip_pos him, hL]

@[simp] theorem seam_exp_tip_neg {L : ℂ} (hL : Complex.exp L = L) (him : 0 < L.im) (ε : ℝ) :
    Complex.exp (seam L ε (-L.im)) = starRingEnd ℂ L := by
  rw [seam_tip_neg him, Complex.exp_conj, hL]

private theorem seam_fraction {b y : ℝ} (hb : 0 < b) (hy : |y| ≤ b) :
    (b - |y|) / b ≤ 1 - y ^ 2 / b ^ 2 ∧ 1 - y ^ 2 / b ^ 2 ≤ 1 := by
  refine ⟨?_, by linarith [div_nonneg (sq_nonneg y) (sq_nonneg b)]⟩
  have hprod := mul_nonneg (sub_nonneg.mpr hy) (abs_nonneg y)
  calc
    (b - |y|) / b = ((b - |y|) * b) / b ^ 2 := by field_simp
    _ ≤ (b ^ 2 - y ^ 2) / b ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [sq_abs y]) (sq_nonneg b)
    _ = 1 - y ^ 2 / b ^ 2 := by rw [sub_div, div_self (pow_ne_zero _ hb.ne')]

private theorem exp_fixedPoint_norm {L : ℂ} (hL : Complex.exp L = L) :
    Real.exp L.re = ‖L‖ :=
  (Complex.norm_exp L).symm.trans (congrArg norm hL)

private theorem exp_fixedPoint_re {L : ℂ} (hL : Complex.exp L = L) :
    Real.exp L.re * Real.cos L.im = L.re :=
  (Complex.exp_re (x := L)).symm.trans (congrArg Complex.re hL)

/-- The seam and its image under the exponential have norm gaps at least
linear in the distance of the seam parameter to either endpoint. -/
theorem seam_boundary_gap {L : ℂ} (hL : Complex.exp L = L) (him : 0 < L.im)
    {ε : ℝ} (hε : 0 < ε) (hεa : ε < L.re) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, |y| ≤ L.im →
      c * (L.im - |y|) ≤ ‖L‖ - ‖seam L ε y‖ ∧
      c * (L.im - |y|) ≤ ‖L‖ - ‖Complex.exp (seam L ε y)‖ := by
  have hR : 0 < ‖L‖ := (abs_pos.mpr him.ne').trans_le (Complex.abs_im_le_norm L)
  let c₁ := L.im / (2 * ‖L‖)
  let c₂ := Real.exp (L.re - ε) * ε / L.im
  refine ⟨min c₁ c₂, lt_min (by dsimp [c₁]; positivity) (by dsimp [c₂]; positivity), ?_⟩
  intro y hy
  have hby := sub_nonneg.mpr hy
  obtain ⟨hfrac, hfrac'⟩ := seam_fraction him hy
  have hδ : 0 ≤ 1 - y ^ 2 / L.im ^ 2 := (div_nonneg hby him.le).trans hfrac
  have hlow : L.re - ε ≤ (seam L ε y).re := by
    rw [seam_re]
    linarith [mul_le_mul_of_nonneg_left hfrac' hε.le]
  have hhigh : (seam L ε y).re ≤ L.re := by
    rw [seam_re]
    linarith [mul_nonneg hε.le hδ]
  have hseamPos : 0 ≤ (seam L ε y).re := (sub_nonneg.mpr hεa.le).trans hlow
  have hsquare := pow_le_pow_left₀ hseamPos hhigh 2
  have hsqL := Complex.sq_norm_sub_sq_re L
  have hsqS := Complex.sq_norm_sub_sq_re (seam L ε y)
  rw [seam_im] at hsqS
  have hsqGap : L.im * (L.im - |y|) ≤ ‖L‖ ^ 2 - ‖seam L ε y‖ ^ 2 :=
    by nlinarith [sq_abs y, mul_nonneg hby (abs_nonneg y)]
  have hnorm : ‖seam L ε y‖ ≤ ‖L‖ := by
    by_contra! h
    nlinarith [pow_lt_pow_left₀ h (norm_nonneg L) (by decide : 2 ≠ 0), mul_nonneg him.le hby]
  have hgap : c₁ * (L.im - |y|) ≤ ‖L‖ - ‖seam L ε y‖ := by
    dsimp [c₁]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ ‖L‖ ^ 2 - ‖seam L ε y‖ ^ 2 := hsqGap
      _ = (‖L‖ + ‖seam L ε y‖) * (‖L‖ - ‖seam L ε y‖) := by ring
      _ ≤ _ := by
        rw [mul_comm (‖L‖ - ‖seam L ε y‖)]
        exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hnorm)
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hby).trans hgap,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hby).trans ?_⟩
  rw [← exp_fixedPoint_norm hL, Complex.norm_exp]
  have hreal : ε * ((L.im - |y|) / L.im) ≤ L.re - (seam L ε y).re := by
    rw [seam_re, sub_sub_cancel]
    exact mul_le_mul_of_nonneg_left hfrac hε.le
  have hExp := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (L.re - (seam L ε y).re)) (Real.exp_pos (seam L ε y).re).le
  rw [← Real.exp_add, add_sub_cancel] at hExp
  calc
    c₂ * (L.im - |y|) = Real.exp (L.re - ε) * (ε * ((L.im - |y|) / L.im)) := by
      unfold c₂
      ring
    _ ≤ Real.exp (seam L ε y).re * (L.re - (seam L ε y).re) :=
      mul_le_mul (Real.exp_le_exp.mpr hlow) hreal
        (mul_nonneg hε.le (div_nonneg hby him.le)) (Real.exp_pos _).le
    _ ≤ _ := by linarith [hExp]

private theorem cos_sub_cos_lower {b y : ℝ} (hb : 0 < b) (hpi : b < Real.pi / 2)
    (hy : |y| ≤ b) :
    2 * b ^ 2 / Real.pi ^ 2 * (1 - y ^ 2 / b ^ 2) ≤ Real.cos y - Real.cos b := by
  have hs₁ := Real.mul_le_sin (x := (b + |y|) / 2) (by linarith [abs_nonneg y])
    (by linarith)
  have hs₂ := Real.mul_le_sin (x := (b - |y|) / 2) (by linarith)
    (by linarith [abs_nonneg y, Real.pi_pos])
  have hnonneg : 0 ≤ 2 / Real.pi * ((b - |y|) / 2) :=
    mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)
      (div_nonneg (sub_nonneg.mpr hy) (by norm_num))
  have hsnonneg : 0 ≤ Real.sin ((b + |y|) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_nonneg y]) (by linarith [Real.pi_pos])
  calc
    _ = 2 * ((2 / Real.pi * ((b + |y|) / 2)) * (2 / Real.pi * ((b - |y|) / 2))) := by
      field_simp
      nlinarith [sq_abs y]
    _ ≤ 2 * (Real.sin ((b + |y|) / 2) * Real.sin ((b - |y|) / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hs₁ hs₂ hnonneg hsnonneg) (by norm_num)
    _ = Real.cos y - Real.cos b := by
      rw [← Real.cos_abs y, Real.cos_sub_cos,
        show (|y| - b) / 2 = -((b - |y|) / 2) by ring, Real.sin_neg, add_comm |y| b]
      ring

/-- For sufficiently small positive displacement, the open seam is in the left
domain and its exponential image is strictly on the right inside the norm ball. -/
theorem seam_eventually {L : ℂ} (hL : Complex.exp L = L) (him : 0 < L.im)
    (hpi : L.im < Real.pi / 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < L.re ∧ ∀ y : ℝ, |y| < L.im →
      seam L ε y ∈ leftDomain L ∧ ‖Complex.exp (seam L ε y)‖ < ‖L‖ ∧
      L.re < (Complex.exp (seam L ε y)).re := by
  have ha := (fixedPoint_bounds hL him hpi).1
  let k := 2 * L.im ^ 2 / Real.pi ^ 2
  have hk : 0 < k := by dsimp [k]; positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min ha hk)] with ε hε
  have hεa := hε.2.trans_le (min_le_left _ _)
  have hεk := hε.2.trans_le (min_le_right _ _)
  obtain ⟨c, hc, hgap⟩ := seam_boundary_gap hL him hε.1 hεa
  refine ⟨hε.1, hεa, ?_⟩
  intro y hy
  have h₀ := mul_pos hc (sub_pos.mpr hy)
  have h₁ := (hgap y hy.le).1
  have h₂ := (hgap y hy.le).2
  have hδ : 0 < 1 - y ^ 2 / L.im ^ 2 :=
    (div_pos (sub_pos.mpr hy) him).trans_le (seam_fraction him hy.le).1
  refine ⟨⟨sub_pos.mp (h₀.trans_le h₁), ?_⟩, sub_pos.mp (h₀.trans_le h₂), ?_⟩
  · rw [seam_re]
    linarith [mul_pos hε.1 hδ]
  · let t := ε * (1 - y ^ 2 / L.im ^ 2)
    have ht : 0 ≤ t := (mul_pos hε.1 hδ).le
    have hcy := Real.cos_pos_of_mem_Ioo (abs_lt.mp (hy.trans hpi))
    have hprod := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) hcy.le
    have hlt : Real.cos L.im < Real.cos y - t := by
      have hcos : k * (1 - y ^ 2 / L.im ^ 2) ≤ Real.cos y - Real.cos L.im :=
        cos_sub_cos_lower him hpi hy.le
      have hmul := mul_lt_mul_of_pos_right hεk hδ
      change t < k * (1 - y ^ 2 / L.im ^ 2) at hmul
      linarith
    have hcos : Real.cos y - t ≤ Real.exp (-t) * Real.cos y :=
      (by nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one y) ht] :
        Real.cos y - t ≤ (-t + 1) * Real.cos y).trans hprod
    rw [← exp_fixedPoint_re hL, Complex.exp_re, seam_re, seam_im, sub_eq_add_neg, Real.exp_add,
      mul_assoc]
    exact mul_lt_mul_of_pos_left (hlt.trans_le hcos) (Real.exp_pos _)

/-- The exponential image of the seam is a graph over its imaginary coordinate. -/
theorem seam_exp_im_strictMonoOn {L : ℂ} (him : 0 < L.im) (hpi : L.im < Real.pi / 2)
    {ε : ℝ} (hε : 0 ≤ ε) :
    StrictMonoOn (fun y : ℝ => (Complex.exp (seam L ε y)).im) (Icc (-L.im) L.im) := by
  have hfn : (fun y : ℝ => (Complex.exp (seam L ε y)).im) =
      (fun y : ℝ => Real.exp (L.re - ε * (1 - y ^ 2 / L.im ^ 2)) * Real.sin y) := by
    funext y
    rw [Complex.exp_im, seam_re, seam_im]
  rw [hfn]
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
  · fun_prop
  · intro y hy
    have hy' := interior_subset hy
    have hcy := Real.cos_pos_of_mem_Ioo
      ⟨(neg_lt_neg hpi).trans_le hy'.1, hy'.2.trans_lt hpi⟩
    have hsin : 0 ≤ y * Real.sin y := by
      rcases le_or_gt 0 y with h | h
      · exact mul_nonneg h (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [hy'.2, Real.pi_pos]))
      · exact mul_nonneg_of_nonpos_of_nonpos h.le
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le h.le (by linarith [hy'.1, Real.pi_pos]))
    have hderiv : HasDerivAt (fun t : ℝ => L.re - ε * (1 - t ^ 2 / L.im ^ 2))
        (ε * (2 * y / L.im ^ 2)) y := by
      convert (hasDerivAt_const y L.re).sub ((hasDerivAt_const y ε).mul
        ((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).pow 2).div_const (L.im ^ 2))))
        using 1
      simp [div_eq_mul_inv]
    have hd := (hderiv.exp.mul (Real.hasDerivAt_sin y)).deriv
    change 0 < deriv ((fun t : ℝ => Real.exp (L.re - ε * (1 - t ^ 2 / L.im ^ 2))) * Real.sin) y
    rw [hd]
    have hmul : 0 ≤ (Real.exp (L.re - ε * (1 - y ^ 2 / L.im ^ 2)) *
        (ε * (2 * y / L.im ^ 2))) * Real.sin y := by
      calc
        _ = (Real.exp (L.re - ε * (1 - y ^ 2 / L.im ^ 2)) * ε * 2 / L.im ^ 2) *
            (y * Real.sin y) := by ring
        _ ≥ 0 := mul_nonneg (by positivity) hsin
    exact add_pos_of_nonneg_of_pos hmul (mul_pos (Real.exp_pos _) hcy)

end

end FiniteJulia
