import FiniteJulia.Euler.EulerJets
import FiniteJulia.Euler.EulerCauchy

/-! Laplace test functions in a sector. The angular margin bounds both
the function and a weighted derivative after the Euler change of variable. -/

namespace FiniteJulia
open Complex Metric
open scoped Real
noncomputable section

private theorem sector_angle {a θ x : ℝ} {t w : ℂ}
    (ha : 0 < a) (hx : 0 < x) (hθ : θ + a * (π / 2) < π / 2)
    (ht : |t.arg| ≤ θ) (hw : ‖w‖ < 1) :
    Real.cos (θ + a * (π / 2)) * ‖t * (x * sectorPower a w)‖ ≤
      (t * (x * sectorPower a w)).re := by
  let y := (t.arg:ℂ)*I + a * log (1-w)
  have hy : |y.im| ≤ θ + a * (π / 2) := by
    have hr : 0 < (1-w).re := by rw [sub_re,one_re]; linarith [re_le_norm w]
    have hs := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hr)
    have hy' : y.im = t.arg + a * (1-w).arg := by simp [y, mul_im, log_im]
    rw [hy']
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos ha]
    exact add_le_add ht (mul_le_mul_of_nonneg_left hs.le ha.le)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos] :
    θ + a * (π / 2) ≤ π) hy
  rw [Real.cos_abs] at hc
  have he : t * (x * sectorPower a w) = ((‖t‖ * x:ℝ) : ℂ) * exp y := by
    rw [show exp y = _ from exp_add _ _,ofReal_mul]
    unfold sectorPower
    nth_rw 1 [← norm_mul_exp_arg_mul_I t]
    ring
  rw [he, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖t‖ * x),
    norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_re, ← mul_assoc (‖t‖ * x) (Real.exp y.re) (Real.cos y.im),
    mul_comm (Real.cos _)]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

def laplaceTest (d t z : ℂ) : ℂ := d * exp (-(t*z))

theorem laplaceTest_diff (d t : ℂ) : Differentiable ℂ (laplaceTest d t) := by
  unfold laplaceTest
  fun_prop

private theorem sector_laplace_deriv {a x : ℝ} {t w d : ℂ} (hw : ‖w‖ < 1) :
    (1 - w) * deriv (fun u => laplaceTest d t (x * sectorPower a u)) w =
      laplaceTest d t (x * sectorPower a w) * a * (t * (x * sectorPower a w)) := by
  have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr (by intro h; rw [← h,norm_one] at hw; exact lt_irrefl _ hw)
  have hd := (((((sectorPower_deriv (a := a) hw).const_mul (x:ℂ)).const_mul t).neg).cexp).const_mul d
  refine (congrArg ((1-w) * ·) hd.deriv).trans ?_
  simp only [laplaceTest,Pi.neg_apply]
  field_simp

theorem eulerApply_laplace {a θ : ℝ} (ha : 0 < a) (hθ0 : 0 ≤ θ)
    (hθ : θ + a * (π / 2) < π / 2) {t d : ℂ} (ht : |t.arg| ≤ θ) (hd : ‖d‖ ≤ 1)
    {E : List ℕ} (he : EulerSpaced a E) {x : ℝ} (hx : 0 < x) :
    |eulerApply E (fun y : ℝ => (laplaceTest d t y).re) x| ≤
      32 * (1 + a / Real.cos (θ + a * (π / 2))) := by
  let c := Real.cos (θ + a * (π / 2))
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by
    linarith [Real.pi_pos, mul_pos ha Real.pi_pos], hθ⟩
  let g (w : ℂ) := laplaceTest d t (x * sectorPower a w)
  have hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1) := by
    intro w hw
    exact ((laplaceTest_diff d t).analyticAt _).comp
      ((analyticAt_const (v := (x:ℂ))).fun_mul (sectorPower_holo (mem_ball_zero_iff.mp hw)))
  have hg' (w : ℂ) (hw : ‖w‖ < 1) :
      ‖g w‖ ≤ 1 ∧ ‖(1-w)*deriv g w‖ ≤ a / c := by
    let u := t * (x * sectorPower a w)
    have hu : c * ‖u‖ ≤ u.re := sector_angle ha hx hθ ht hw
    have hu0 : 0 ≤ u.re := (by positivity : 0 ≤ c * ‖u‖).trans hu
    have hgu : ‖g w‖ ≤ (Real.exp u.re)⁻¹ := by
      change ‖d * exp (-u)‖ ≤ _
      rw [norm_mul, norm_exp, neg_re, Real.exp_neg]
      exact mul_le_of_le_one_left (by positivity) hd
    refine ⟨hgu.trans (inv_le_one_of_one_le₀ (Real.one_le_exp_iff.mpr hu0)), ?_⟩
    unfold g
    rw [sector_laplace_deriv hw, norm_mul, norm_mul, norm_real,Real.norm_eq_abs,abs_of_pos ha]
    change ‖g w‖ * a * ‖u‖ ≤ a / c
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgu ha.le) (norm_nonneg u)).trans
    rw [inv_mul_eq_div, div_mul_eq_mul_div,div_le_div_iff₀ (Real.exp_pos _) hc]
    have hh := hu.trans (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
    nlinarith [mul_le_mul_of_nonneg_left hh ha.le]
  apply eulerApply_of_jets ha he (laplaceTest_diff d t)
  intro m _
  exact euler_cauchy_bound (B := 1+a/c) (by positivity) hg
    (fun w hw => (hg' w hw).1.trans (le_add_of_nonneg_right (by positivity)))
    (fun w hw => (hg' w hw).2.trans (le_add_of_nonneg_left zero_le_one)) m

end
end FiniteJulia
