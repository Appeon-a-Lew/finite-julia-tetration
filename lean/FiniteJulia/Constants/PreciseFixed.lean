import FiniteJulia.Constants.SharpFixedPoint
import FiniteJulia.Kneser.LogDynamics

/-! A rational enclosure using a single small exponential Taylor polynomial
and the contraction of the principal logarithm above height 4/3. -/

namespace FiniteJulia
open Complex Set
noncomputable section

private def shift : ℂ := ⟨0.318131505204764, -0.233560625364207⟩
private def trial : ℂ := shift + (Real.pi : ℂ) / 2 * I
private def partialExp : ℂ := ∑ m ∈ Finset.range 11, shift ^ m / m.factorial

private theorem trial_re : trial.re = 0.318131505204764 := by
  simp [trial,shift,mul_re]
private theorem trial_im : trial.im = Real.pi / 2 - 0.233560625364207 := by
  simp [trial,shift,mul_im]; ring

set_option maxHeartbeats 3000000 in
private theorem partial_bounds :
    |partialExp.re - 1.337235701430689| < 0.00000000001 ∧
    |partialExp.im + 0.318131505204764| < 0.00000000001 := by
  norm_num [partialExp,shift,Finset.sum_range_succ,Nat.factorial,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,pow_succ,
    ← Complex.ofReal_natCast]

private theorem taylor_error : ‖exp shift - partialExp‖ < 0.00000000001 := by
  have hn : ‖shift‖ ≤ 0.4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    norm_num [Complex.sq_norm, Complex.normSq_apply, shift]
  have hh := Complex.exp_bound (n := 11) (hn.trans (by norm_num : (0.4:ℝ) ≤ 1)) (by decide)
  apply hh.trans_lt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 11)
    (by positivity))
  norm_num [Nat.factorial]

private theorem trial_error : ‖exp trial - trial‖ < 0.00000000004 := by
  have h : exp trial = exp shift * I := by rw [trial,exp_add,exp_pi_div_two_mul_I]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (partialExp * I) _).trans_lt
  rw [h, ← sub_mul, norm_mul, norm_I, mul_one]
  have hres := Complex.norm_le_abs_re_add_abs_im (partialExp * I - trial)
  rw [sub_re,sub_im,mul_I_re,mul_I_im,trial_re,trial_im] at hres
  have hreal : |-partialExp.im - 0.318131505204764| < 0.00000000001 := by
    rw [← neg_add', abs_neg]
    exact partial_bounds.2
  have himag : |partialExp.re - (Real.pi / 2 - 0.233560625364207)| < 0.000000000011 := by
    have ht := abs_lt.mp partial_bounds.1
    rw [abs_lt]
    constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
  linarith [taylor_error]

/-- On the indicated half-plane, an approximate fixed point has an
a posteriori error bounded by three times its residual. -/
theorem UpperFixed.error_of_exp {L : ℂ} (hL : UpperFixed L) {w : ℂ}
    (hw : -Real.pi < w.im) (hw' : w.im ≤ Real.pi)
    (he : 4 / 3 ≤ (exp w).im) : ‖w - L‖ ≤ 3 * ‖exp w - w‖ := by
  let S := {z : ℂ | 4 / 3 ≤ z.im}
  have hs : Convex ℝ S := convex_halfSpace_ge ⟨Complex.add_im,Complex.smul_im⟩ _
  have hl : L ∈ S := by show 4 / 3 ≤ L.im; linarith [hL.im_bounds.1]
  have hp (z : ℂ) (hz : z ∈ S) : 0 < z.im :=
    (show (0:ℝ) < 4 / 3 by norm_num).trans_le hz
  have hb (z : ℂ) (hz : z ∈ S) : ‖z⁻¹‖ ≤ 3 / 4 := by
    rw [norm_inv, inv_le_comm₀ ((hp z hz).trans_le (im_le_norm _)) (by norm_num)]
    norm_num
    exact le_trans hz (im_le_norm z)
  have hd := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.log)
    (f' := fun w : ℂ => w⁻¹) (fun z hz =>
      (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inr (hp z hz).ne'))).hasDerivWithinAt)
    hb hl (show exp w ∈ S from he)
  rw [hL.log_fixed, Complex.log_exp hw hw'] at hd
  linarith [norm_sub_le_norm_sub_add_norm_sub (exp w) w L]

theorem UpperFixed.precise_bounds {L : ℂ} (hL : UpperFixed L) :
    0.318131505 < L.re ∧ L.re < 0.318131506 ∧
    1.337235701 < L.im ∧ L.im < 1.337235702 := by
  have h := (Complex.abs_im_le_norm _).trans_lt trial_error
  rw [sub_im, trial_im, abs_lt] at h
  have he := hL.error_of_exp (w := trial)
    (by rw [trial_im]; linarith [Real.pi_gt_d6]) (by rw [trial_im]; linarith [Real.pi_gt_d6])
    (by linarith [Real.pi_gt_d6])
  have hR := abs_le.mp ((Complex.abs_re_le_norm _).trans he)
  have hI := abs_le.mp ((Complex.abs_im_le_norm _).trans he)
  rw [sub_re, trial_re] at hR
  rw [sub_im, trial_im] at hI
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [trial_error,Real.pi_gt_d20,Real.pi_lt_d20]

end
end FiniteJulia
