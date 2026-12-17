import FiniteJulia.Strip.ClosedPrimitive
import FiniteJulia.Strip.StripEnd
import FiniteJulia.Strip.StripMap
import FiniteJulia.Strip.AngleSeam

/-! Integrating and normalizing the strip angle to obtain a strip map. -/

open Complex Filter Set Topology

namespace FiniteJulia

private theorem exp_angle_bounds {z : ℂ} (hlo : -(1 / 4 : ℝ) ≤ z.im) (hhi : z.im ≤ 0) :
    0 < (exp z).re ∧ (exp z).im ≤ 0 ∧ -(0.26 : ℝ) * (exp z).re ≤ (exp z).im := by
  have hAbs : |z.im| ≤ (1 / 4 : ℝ) := abs_le.mpr ⟨hlo, by linarith⟩
  have hAbsHalf : |z.im / 2| ≤ (1 / 8 : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsinSq : Real.sin (z.im / 2) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans hAbsHalf) _
  have hCos : (31 / 32 : ℝ) ≤ Real.cos z.im := by
    conv_rhs => rw [show z.im = 2 * (z.im / 2) by ring, Real.cos_two_mul']
    nlinarith only [hsinSq, Real.sin_sq_add_cos_sq (z.im / 2)]
  have hSin₀ : Real.sin z.im ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le hhi (by linarith [Real.pi_gt_three])
  have hSin₁ : -(1 / 4 : ℝ) ≤ Real.sin z.im :=
    (abs_le.mp (Real.abs_sin_le_abs.trans hAbs)).1
  rw [Complex.exp_re, Complex.exp_im]
  refine ⟨mul_pos (Real.exp_pos _) (by linarith),
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hSin₀, ?_⟩
  rw [mul_left_comm (-(0.26 : ℝ))]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

private theorem hasDerivAt_vertical {F : ℂ → ℂ} {a : ℂ} {y : ℝ}
    (h : HasDerivAt F a (atHeight 0 y)) :
    HasDerivAt (fun u : ℝ => (F (atHeight 0 u)).re) (-a.im) y ∧
      HasDerivAt (fun u : ℝ => (F (atHeight 0 u)).im) a.re y := by
  have hh : HasDerivAt (fun u : ℂ => F (u * I)) (a * I) (y : ℂ) := by
    have h' : HasDerivAt F a ((y : ℂ) * I) := by simpa [atHeight] using h
    simpa only [Function.comp_apply, id_eq, one_mul] using
      h'.comp (y : ℂ) ((hasDerivAt_id (y : ℂ)).mul_const I)
  have hh' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hh.comp_ofReal
  exact ⟨by simpa only [atHeight, ofReal_zero, zero_add, Complex.mul_I_re] using hh.real_of_complex,
    by simpa only [atHeight, ofReal_zero, zero_add, Complex.imCLM_apply, Complex.mul_I_im] using hh'⟩

/-- Integrating the exponential of a matched strip angle and normalizing its
seam jump yields a normalized strip map. -/
theorem UpperFixed.integrate_strip_angle {L : ℂ} (h : UpperFixed L) {σ : ℂ → ℂ}
    (hol : AnalyticOnNhd ℂ σ (closedStrip L))
    (hb : ∀ z ∈ closedStrip L, -(1 / 4 : ℝ) ≤ (σ z).im ∧ (σ z).im ≤ 0)
    (hedge : ∀ z ∈ closedStrip L, z.re = 0 → (σ z).im = 0)
    (hseam : ∀ x : ℝ, x ≤ 0 → ∀ᶠ w in 𝓝 (x : ℂ),
      σ (w + (stripWidth L : ℂ) * I) = σ (seamC L.im w) + log (deriv (seamC L.im) w))
    {A : ℂ} (hlim : Tendsto σ (stripEnd L) (𝓝 A)) : ∃ F, StripMap L F := by
  have ha : AnalyticOnNhd ℂ (fun z => exp (σ z)) (closedStrip L) := fun z hz => (hol z hz).cexp
  obtain ⟨P, hP, hPd⟩ := h.closed_strip_primitive ha
  have hPder (z : ℂ) (hz : z ∈ closedStrip L) : HasDerivAt P (exp (σ z)) z :=
    hPd z hz ▸ (hP z hz).differentiableAt.hasDerivAt
  let W := stripWidth L
  let d := (W : ℂ) * I
  let J := Icc (0 : ℝ) W
  have hW : 0 < W := h.stripWidth_pos
  have h0J : 0 ∈ J := ⟨le_rfl, hW.le⟩
  have hWJ : W ∈ J := ⟨hW.le, le_rfl⟩
  have hVert (y : ℝ) (hy : y ∈ J) : atHeight 0 y ∈ closedStrip L := by
    simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im] using
      And.intro (le_rfl : (0 : ℝ) ≤ 0) hy
  let Rv (y : ℝ) := (P (atHeight 0 y)).re
  let Iv (y : ℝ) := (P (atHeight 0 y)).im
  have hRv (y : ℝ) (hy : y ∈ J) : HasDerivAt Rv 0 y := by
    have hd := (hasDerivAt_vertical (hPder _ (hVert y hy))).1
    simpa only [Complex.exp_im, hedge _ (hVert y hy) (atHeight_re 0 y), Real.sin_zero, mul_zero, neg_zero]
      using hd
  have hIv (y : ℝ) (hy : y ∈ J) : HasDerivAt Iv (exp (σ (atHeight 0 y))).re y :=
    (hasDerivAt_vertical (hPder _ (hVert y hy))).2
  have hRvConst (y : ℝ) (hy : y ∈ J) : Rv y = Rv 0 := by
    have hn := (convex_Icc (0 : ℝ) W).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hRv u hu).hasDerivWithinAt) (fun _ _ => by simp : ∀ u ∈ J, ‖(0 : ℝ)‖ ≤ 0)
      h0J hy
    simp only [zero_mul] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  have hIvMono : StrictMonoOn Iv J := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) W)
      (fun y hy => (hIv y hy).continuousAt.continuousWithinAt)
    intro y hy
    have hy' := interior_subset hy
    rw [(hIv y hy').deriv]
    exact (exp_angle_bounds (hb _ (hVert y hy')).1 (hb _ (hVert y hy')).2).1
  have hPre (z : ℂ) (hz : z ∈ closedStrip L) (hzR : z.re = 0) : (P z).re = (P 0).re := by
    have hz' : atHeight 0 z.im = z := by rw [← hzR, atHeight_re_im]
    have hr := hRvConst z.im hz.2
    change (P (atHeight 0 z.im)).re = (P (atHeight 0 0)).re at hr
    rw [hz'] at hr
    simpa [atHeight] using hr
  let C := (P d).im - (P 0).im
  have hC : 0 < C := by
    have hi := hIvMono h0J hWJ hW
    exact sub_pos.mpr (by simpa only [Iv, atHeight, d, ofReal_zero, zero_mul, zero_add] using hi)
  have hdS : d ∈ closedStrip L := by simpa only [atHeight, d, ofReal_zero, zero_add] using hVert W hWJ
  have hJump : P d - P 0 = (C : ℂ) * I := by
    apply Complex.ext
    · rw [sub_re, hPre d hdS (by simp [d, mul_re]), sub_self, mul_I_re, ofReal_im, neg_zero]
    · simp [C]
  let k := 2 * Real.pi / C
  have hk : 0 < k := by dsimp [k]; positivity
  let F (z : ℂ) := (k : ℂ) * (P z - P 0)
  have hFd (z : ℂ) (hz : z ∈ closedStrip L) : deriv F z = (k : ℂ) * exp (σ z) :=
    (((hPder z hz).sub_const (P 0)).const_mul (k : ℂ)).deriv
  have hFbdd (z : ℂ) (hz : z ∈ closedStrip L) :
      0 < (deriv F z).re ∧ (deriv F z).im ≤ 0 ∧ -(0.26 : ℝ) * (deriv F z).re ≤ (deriv F z).im := by
    obtain ⟨hpos, hneg, htilt⟩ := exp_angle_bounds (hb z hz).1 (hb z hz).2
    rw [hFd z hz]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    refine ⟨mul_pos hk hpos, mul_nonpos_of_nonneg_of_nonpos hk.le hneg, ?_⟩
    rw [mul_left_comm (-(0.26 : ℝ))]
    exact mul_le_mul_of_nonneg_left htilt hk.le
  refine ⟨F, ⟨fun z hz => (analyticAt_const.fun_mul ((hP z hz).fun_sub analyticAt_const)),
    fun z hz => (hFbdd z hz).1, fun z hz => (hFbdd z hz).2.1, fun z hz => (hFbdd z hz).2.2,
    ?_, ?_, ?_⟩⟩
  · intro z hz hzR
    simp [F, Complex.mul_re, hPre z hz hzR]
  · intro x hx
    filter_upwards [h.primitive_strip_seam hP hol hPd hseam x hx] with w hw
    change (k : ℂ) * (P (w + d) - P 0) = (k : ℂ) * (P (seamC L.im w) - P 0) + 2 * (Real.pi : ℂ) * I
    have hscale : (k : ℂ) * (P d - P 0) = 2 * (Real.pi : ℂ) * I := by
      rw [hJump, ← mul_assoc, ← ofReal_mul, show k * C = 2 * Real.pi from div_mul_cancel₀ _ hC.ne']
      push_cast
      rfl
    rw [← hscale, hw]
    ring
  · have hAt := (continuous_im.continuousAt.tendsto.comp hlim).comp
      (stripEnd_horizontal (L := L) (y := 0) le_rfl hW.le)
    have hS : ∀ᶠ x : ℝ in atBot, atHeight x 0 ∈ closedStrip L := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im] using
        And.intro hx.le (And.intro (le_rfl : (0 : ℝ) ≤ 0) hW.le)
    have hlo : -(1 / 4 : ℝ) ≤ A.im := ge_of_tendsto hAt (hS.mono fun z hz => (hb _ hz).1)
    have hhi : A.im ≤ 0 := le_of_tendsto hAt (hS.mono fun z hz => (hb _ hz).2)
    have hpos : 0 < ((k : ℂ) * exp A).re := by
      simpa [Complex.mul_re] using mul_pos hk (exp_angle_bounds hlo hhi).1
    refine ⟨(k : ℂ) * exp A, hpos, ?_⟩
    apply ((Complex.continuous_exp.continuousAt.tendsto.comp hlim).const_mul (k : ℂ)).congr'
    exact eventually_stripEnd.mpr ⟨0, fun z hr hi hw => (hFd z ⟨hr.le, hi, hw⟩).symm⟩

end FiniteJulia
