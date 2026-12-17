import FiniteJulia.Estimates.EndBounds
import FiniteJulia.Kneser.LogDynamics
import FiniteJulia.Estimates.Wedge

open Complex Filter MeasureTheory Metric Set
open scoped Interval Topology

namespace FiniteJulia

/-- The portion of the norm disk in the open upper half-plane. -/
def upperDisk (L : ℂ) : Set ℂ := disk L ∩ upperPlane

/-- An open half-ball centered on the real axis. -/
def upperHalfBall (a r : ℝ) : Set ℂ := ball (a : ℂ) r ∩ upperPlane

private theorem convex_upperPlane : Convex ℝ upperPlane :=
  convex_halfSpace_gt ⟨Complex.add_im, Complex.smul_im⟩ 0

private theorem disk_eq_ball (L : ℂ) : disk L = ball 0 ‖L‖ := by
  ext z
  exact mem_ball_zero_iff.symm

theorem isExactOn_of_horizontal_paths {U : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (a b : ℝ)
    (hv : ∀ z ∈ U, ∀ y ∈ [[b, z.im]], (a : ℂ) + y * I ∈ U)
    (hh : ∀ z ∈ U, ∀ x ∈ [[a, z.re]], (x : ℂ) + z.im * I ∈ U) :
    IsExactOn f U := by
  let d := (b : ℂ) * I
  let f₀ (w : ℂ) := f (w + d)
  let G (w : ℂ) := horizontalPrimitive a f₀ (w - d)
  refine ⟨G, ?_⟩
  intro z hz
  let u := z - d
  have huRe : u.re = z.re := by simp [u, d, Complex.sub_re]
  have huIm : u.im = z.im - b := by simp [u, d, Complex.sub_im]
  have hfCont : ContinuousOn f U := fun w hw => (hf w hw).continuousAt.continuousWithinAt
  have hv' : IntervalIntegrable (fun y : ℝ => f₀ ((a : ℂ) + y * I)) volume 0 u.im := by
    have hp : MapsTo (fun y : ℝ => (a : ℂ) + y * I + d) [[0, u.im]] U := by
      intro y hy
      have hy' : y + b ∈ [[b, z.im]] := by
        rw [huIm, mem_uIcc] at hy
        rw [mem_uIcc]
        rcases hy with h | h
        · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
        · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
      have he : (a : ℂ) + y * I + d = (a : ℂ) + ((y + b : ℝ) : ℂ) * I := by
        simp only [d, Complex.ofReal_add]
        ring
      change (a : ℂ) + y * I + d ∈ U
      rw [he]
      exact hv z hz _ hy'
    exact (hfCont.comp (by fun_prop) hp).intervalIntegrable
  have hh' : ∀ x ∈ [[a, u.re]], AnalyticAt ℂ f₀ ((x : ℂ) + u.im * I) := by
    intro x hx
    have he : (x : ℂ) + u.im * I + d = (x : ℂ) + z.im * I := by
      rw [huIm, Complex.ofReal_sub]
      dsimp [d]
      ring
    have hloc := hf _ (he ▸ hh z hz x (huRe ▸ hx))
    exact AnalyticAt.comp' (f := fun w : ℂ => w + d) (g := f)
      hloc (analyticAt_id.add analyticAt_const)
  have hdu := hasDerivAt_horizontalPrimitive hv' hh'
  have hdz := hdu.comp z ((hasDerivAt_id z).sub_const d)
  simpa only [f₀, u, sub_add_cancel, sub_zero, mul_one] using hdz

/-- Holomorphic functions on the open upper half-plane have primitives. -/
theorem isExactOn_upperPlane {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f upperPlane) :
    IsExactOn f upperPlane := by
  refine isExactOn_of_horizontal_paths hf 0 1 ?_ ?_
  · intro z hz y hy
    have hzpos : 0 < z.im := hz
    change 0 < (((0 : ℝ) : ℂ) + y * I).im
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    rcases mem_uIcc.mp hy with h | h
    · exact zero_lt_one.trans_le h.1
    · exact hzpos.trans_le h.1
  · intro z hz x _
    change 0 < ((x : ℂ) + z.im * I).im
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
      using (show 0 < z.im from hz)

private theorem real_center_vertical_mem {a r y : ℝ} (hy₀ : 0 < y) (hyr : y < r) :
    (a : ℂ) + y * I ∈ upperHalfBall a r := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_pos hy₀]
    exact hyr
  · change 0 < ((a : ℂ) + y * I).im
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]

/-- Holomorphic functions on an upper half-ball with real center have primitives. -/
theorem isExactOn_upperHalfBall {a r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (upperHalfBall a r)) : IsExactOn f (upperHalfBall a r) := by
  refine isExactOn_of_horizontal_paths hf a (r / 2) ?_ ?_
  · intro z hz y hy
    have hz₀ : 0 < z.im := hz.2
    have hzi := (Complex.abs_im_le_norm (z - (a : ℂ))).trans_lt
      (by simpa only [mem_ball, dist_eq_norm] using hz.1)
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hz₀] at hzi
    rcases mem_uIcc.mp hy with h | h
    · exact real_center_vertical_mem ((half_pos hr).trans_le h.1) (h.2.trans_lt hzi)
    · exact real_center_vertical_mem (hz₀.trans_le h.1) (h.2.trans_lt (half_lt_self hr))
  · intro z hz x hx
    have hxsq : (x - a) ^ 2 ≤ (z.re - a) ^ 2 := by
      have hxa : |x - a| ≤ |z.re - a| := by
        simpa only [Real.dist_eq, abs_sub_comm a x, abs_sub_comm a z.re] using
          Real.dist_left_le_of_mem_uIcc hx
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x - a)) hxa 2
    have hnorm : ‖(x : ℂ) + z.im * I - a‖ ≤ ‖z - a‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
      apply Real.sqrt_le_sqrt
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, zero_add,
        neg_zero, add_zero, sub_zero]
      linarith
    refine ⟨mem_ball.mpr (hnorm.trans_lt (by simpa only [dist_eq_norm] using mem_ball.mp hz.1)), ?_⟩
    change 0 < ((x : ℂ) + z.im * I).im
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
      using (show 0 < z.im from hz.2)

private theorem exists_analytic_log_of_primitive {U : Set ℂ} {f : ℂ → ℂ}
    (ho : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    (ha : AnalyticOnNhd ℂ f U) (hn : ∀ z ∈ U, f z ≠ 0)
    (hprim : IsExactOn (fun z => deriv f z / f z) U) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ z ∈ U, Complex.exp (g z) = f z := by
  obtain ⟨P, hP⟩ := hprim
  obtain ⟨z₀, hz₀⟩ := hne
  let E (z : ℂ) := Complex.exp (-P z) * f z
  have hE (z : ℂ) (hz : z ∈ U) : HasDerivAt E 0 z := by
    have hh := ((hP z hz).neg.cexp).mul (ha z hz).differentiableAt.hasDerivAt
    have he : Complex.exp (-P z) * -(deriv f z / f z) * f z +
        Complex.exp (-P z) * deriv f z = 0 := by
      rw [mul_neg, neg_mul, mul_assoc, div_mul_cancel₀ _ (hn z hz), neg_add_cancel]
    change HasDerivAt E (Complex.exp (-P z) * -(deriv f z / f z) * f z +
      Complex.exp (-P z) * deriv f z) z at hh
    rw [he] at hh
    exact hh
  have hEconst (z : ℂ) (hz : z ∈ U) : E z = E z₀ := by
    have hb := hc.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun w hw => (hE w hw).hasDerivWithinAt) (fun _ _ => by simp) hz₀ hz
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by simpa only [zero_mul] using hb) (norm_nonneg _)))
  have hE₀ : E z₀ ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (hn z₀ hz₀)
  have hd : DifferentiableOn ℂ P U := fun z hz => (hP z hz).differentiableAt.differentiableWithinAt
  refine ⟨fun z => P z + Complex.log (E z₀), ?_, ?_⟩
  · intro z hz
    exact (hd.analyticAt (ho.mem_nhds hz)).add analyticAt_const
  · intro z hz
    rw [Complex.exp_add, Complex.exp_log hE₀, ← hEconst z hz]
    change Complex.exp (P z) * (Complex.exp (-P z) * f z) = f z
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

private theorem log_deriv_ratio_analytic {U : Set ℂ} {f : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ f U) (hn : ∀ z ∈ U, f z ≠ 0) :
    AnalyticOnNhd ℂ (fun z => deriv f z / f z) U :=
  fun z hz => (ha z hz).deriv.fun_div (ha z hz) (hn z hz)

/-- A nonvanishing holomorphic function on the open upper half-plane has an analytic logarithm. -/
theorem exists_analytic_log_upperPlane {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f upperPlane)
    (hn : ∀ z ∈ upperPlane, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g upperPlane ∧ ∀ z ∈ upperPlane, Complex.exp (g z) = f z :=
  exists_analytic_log_of_primitive isOpen_upperPlane convex_upperPlane
    ⟨I, by simp [upperPlane]⟩ ha hn (isExactOn_upperPlane (log_deriv_ratio_analytic ha hn))

/-- A nonvanishing holomorphic function on a real-centered upper half-ball has an analytic logarithm. -/
theorem exists_analytic_log_upperHalfBall {a r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ f (upperHalfBall a r)) (hn : ∀ z ∈ upperHalfBall a r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (upperHalfBall a r) ∧
      ∀ z ∈ upperHalfBall a r, Complex.exp (g z) = f z :=
  exists_analytic_log_of_primitive (isOpen_ball.inter isOpen_upperPlane)
    ((convex_ball (a : ℂ) r).inter convex_upperPlane)
    ⟨(a : ℂ) + (r / 2 : ℝ) * I, real_center_vertical_mem (half_pos hr) (half_lt_self hr)⟩
    ha hn (isExactOn_upperHalfBall hr (log_deriv_ratio_analytic ha hn))

theorem UpperFixed.exists_analytic_log_upperDisk {L : ℂ} (h : UpperFixed L) {f : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ f (upperDisk L)) (hn : ∀ z ∈ upperDisk L, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (upperDisk L) ∧ ∀ z ∈ upperDisk L, Complex.exp (g z) = f z := by
  have he : upperDisk L = upperHalfBall 0 ‖L‖ := by
    rw [upperDisk, upperHalfBall, disk_eq_ball, ofReal_zero]
  rw [he] at ha hn ⊢
  exact exists_analytic_log_upperHalfBall (zero_lt_one.trans h.one_lt) ha hn

theorem UpperFixed.exists_analytic_log_disk {L : ℂ} (h : UpperFixed L) {f : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ f (disk L)) (hn : ∀ z ∈ disk L, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (disk L) ∧ ∀ z ∈ disk L, Complex.exp (g z) = f z := by
  rw [disk_eq_ball] at ha hn ⊢
  have hq := log_deriv_ratio_analytic ha hn
  exact exists_analytic_log_of_primitive isOpen_ball (convex_ball 0 ‖L‖)
    ⟨0, mem_ball_self (zero_lt_one.trans h.one_lt)⟩ ha hn hq.differentiableOn.isExactOn_ball

end FiniteJulia
