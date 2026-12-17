import FiniteJulia.Kneser.KoenigsField
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

open Complex Filter Metric Set Topology

namespace FiniteJulia

/-- A holomorphic extension of the field across zero would force a second
upper-half-plane zero, one period above the fixed point. -/
theorem origin_obstruction {L : ℂ} (h : UpperFixed L) {G : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ G upperPlane) (hg0 : G L = 0)
    (huniq : ∀ z ∈ upperPlane, G z = 0 → z = L)
    (hlog : ∀ z ∈ upperPlane, G z = z * G (Complex.log z))
    {F : ℂ → ℂ} {d : ℝ} (hd : 0 < d) (hF : AnalyticOnNhd ℂ F (ball 0 d))
    (he : ∀ z ∈ ball (0 : ℂ) d ∩ upperPlane, G z = F z) : False := by
  let D : Set ℂ := upperPlane ∩ {z : ℂ | z.re < Real.log d}
  have hUconv : Convex ℝ upperPlane := convex_halfSpace_im_gt 0
  have hDconv : Convex ℝ D := hUconv.inter (convex_halfSpace_re_lt (Real.log d))
  have hDo : IsOpen D := isOpen_upperPlane.inter (isOpen_lt continuous_re continuous_const)
  have hExp (z : ℂ) (hz : z ∈ D) : exp z ∈ ball (0 : ℂ) d := by
    rw [mem_ball_zero_iff, norm_exp]
    exact (Real.lt_log_iff_exp_lt hd).mp hz.2
  let z₀ : ℂ := ((Real.log d - 1 : ℝ) : ℂ) + I
  have hz₀ : z₀ ∈ D := by simp [D, z₀, upperPlane]
  have hπ : z₀.im < Real.pi := by simpa [z₀] using (show 1 < Real.pi by linarith [Real.pi_gt_three])
  have hcomp : AnalyticOnNhd ℂ (fun z => F (exp z)) D :=
    fun z hz => (hF _ (hExp z hz)).comp' analyticAt_cexp
  have hprod : AnalyticOnNhd ℂ (fun z => exp z * G z) D :=
    fun z hz => analyticAt_cexp.fun_mul (hg z hz.1)
  have hrel : EqOn (fun z => F (exp z)) (fun z => exp z * G z) D := by
    apply hcomp.eqOn_of_preconnected_of_eventuallyEq hprod hDconv.isPreconnected hz₀
    filter_upwards [hDo.eventually_mem hz₀,
      (isOpen_lt continuous_im continuous_const).eventually_mem hπ] with z hz hzi
    have hzpos : 0 < z.im := hz.1
    have hzExp : exp z ∈ upperPlane := by
      change 0 < (exp z).im
      rw [exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hzpos hzi)
    change F (exp z) = exp z * G z
    rw [← he _ ⟨hExp z hz, hzExp⟩, hlog _ hzExp,
      log_exp (by linarith [Real.pi_pos]) hzi.le]
  let T : ℂ := 2 * (Real.pi : ℂ) * I
  have hTre : T.re = 0 := by simp [T, Complex.mul_re, Complex.mul_im]
  have hTim : T.im = 2 * Real.pi := by simp [T, Complex.mul_re, Complex.mul_im]
  have hshift (z : ℂ) (hz : z ∈ upperPlane) : z + T ∈ upperPlane := by
    change 0 < (z + T).im
    rw [Complex.add_im, hTim]
    exact add_pos hz Real.two_pi_pos
  have hperiod (z : ℂ) (hz : z ∈ D) : G (z + T) = G z := by
    have hzT : z + T ∈ D := by
      refine ⟨hshift z hz.1, ?_⟩
      change (z + T).re < Real.log d
      simpa only [Complex.add_re, hTre, add_zero] using hz.2
    have hrel' := hrel hzT
    change F (exp (z + T)) = exp (z + T) * G (z + T) at hrel'
    rw [Complex.exp_periodic z] at hrel'
    exact mul_left_cancel₀ (exp_ne_zero z) (hrel'.symm.trans (hrel hz))
  have hgshift : AnalyticOnNhd ℂ (fun z => G (z + T)) upperPlane := by
    intro z hz
    have ht : AnalyticAt ℂ (fun w : ℂ => w + T) z := analyticAt_id.fun_add analyticAt_const
    exact (hg _ (hshift z hz)).comp' (f := fun w : ℂ => w + T) ht
  have hglob : EqOn (fun z => G (z + T)) G upperPlane := by
    apply hgshift.eqOn_of_preconnected_of_eventuallyEq hg hUconv.isPreconnected hz₀.1
    exact (hDo.eventually_mem hz₀).mono hperiod
  have hzero : G (L + T) = 0 := (hglob h.pos).trans hg0
  have him := congrArg Complex.im (huniq (L + T) (hshift L h.pos) hzero)
  rw [Complex.add_im, hTim] at him
  linarith [Real.pi_pos]

/-- A germ normalized to one at zero cannot be any scalar multiple of the
upper-half-plane field on the upper part of its disk of analyticity. -/
theorem field_origin_contradiction {L : ℂ} (h : UpperFixed L) {G : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ G upperPlane) (hg0 : G L = 0)
    (huniq : ∀ z ∈ upperPlane, G z = 0 → z = L)
    (hlog : ∀ z ∈ upperPlane, G z = z * G (Complex.log z))
    {F : ℂ → ℂ} {d : ℝ} (hd : 0 < d) (hF : AnalyticOnNhd ℂ F (ball 0 d)) (hF0 : F 0 = 1)
    {c : ℂ} (he : ∀ z ∈ ball (0 : ℂ) d ∩ upperPlane, F z = c * G z) : False := by
  by_cases hc : c = 0
  · let z₀ : ℂ := ((d / 2 : ℝ) : ℂ) * I
    have hz₀ : z₀ ∈ ball (0 : ℂ) d ∩ upperPlane := by
      constructor
      · rw [mem_ball_zero_iff, show z₀ = _ from rfl, norm_mul, norm_I, mul_one,
          norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hd)]
        exact half_lt_self hd
      · simpa [z₀, upperPlane, Complex.mul_im] using half_pos hd
    have hzero : EqOn F (fun _ => 0) (ball 0 d) := by
      apply hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected hz₀.1
      exact ((isOpen_ball.inter isOpen_upperPlane).eventually_mem hz₀).mono fun z hz => by
        rw [he z hz, hc, zero_mul]
    exact one_ne_zero (hF0.symm.trans (hzero (mem_ball_self hd)))
  · apply origin_obstruction h hg hg0 huniq hlog hd
      (F := fun z => c⁻¹ * F z) (fun z hz => analyticAt_const.fun_mul (hF z hz))
    intro z hz
    rw [he z hz, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end FiniteJulia
