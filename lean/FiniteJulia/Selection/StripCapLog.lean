import FiniteJulia.Winding.StripBaseLog
import FiniteJulia.Constants.PreciseFixed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The principal logarithm of the right cap stays inside the disk,
with equality at the upper fixed point. -/

namespace FiniteJulia

open Complex Set

private theorem arctan_lt_self_pos {x : ℝ} (hx : 0 < x) : Real.arctan x < x := by
  obtain ⟨s, hs, hEq⟩ := exists_hasDerivAt_eq_slope Real.arctan
    (fun y => 1 / (1 + y^2)) hx
    (fun _ _ => Real.continuous_arctan.continuousWithinAt)
    (fun y _ => Real.hasDerivAt_arctan y)
  rw [Real.arctan_zero, sub_zero, sub_zero] at hEq
  apply (div_lt_one hx).mp
  rw [← hEq]
  apply (div_lt_one (by positivity : 0 < 1 + s^2)).mpr
  linarith only [pow_pos hs.1 2]

private theorem arg_eq_atan_of_pos_re {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have harg := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← tan_arg, Real.arctan_tan harg.1 harg.2]

private theorem log_vertical_sq {a s : ℝ} (ha : 0 < a) :
    ‖log ((a : ℂ) + ((a * s : ℝ) : ℂ) * I)‖^2 =
      (Real.log a + Real.log (1 + s^2) / 2)^2 + (Real.arctan s)^2 := by
  let z := (a : ℂ) + ((a * s : ℝ) : ℂ) * I
  have hre : z.re = a := by simp [z]
  have him : z.im = a * s := by simp [z]
  have hnorm : ‖z‖ = a * Real.sqrt (1 + s^2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.sq_norm, normSq_apply, hre, him, mul_pow,
      Real.sq_sqrt (by positivity)]
    ring
  have harg : z.arg = Real.arctan s := by
    rw [arg_eq_atan_of_pos_re (hre ▸ ha), hre, him, mul_comm, mul_div_cancel_right₀ _ ha.ne']
  rw [show (a : ℂ) + ((a * s : ℝ) : ℂ) * I = z from rfl, Complex.sq_norm, normSq_apply,
    log_re, log_im, harg, hnorm, Real.log_mul ha.ne' (Real.sqrt_ne_zero'.mpr (by positivity)),
    Real.log_sqrt (by positivity)]
  ring

private theorem vertical_log_max {a S : ℝ} (ha : 0 < a)
    {s : ℝ} (hs : 0 ≤ s) (hsS : s < S)
    (hend : ‖log ((a : ℂ) + ((a * 0 : ℝ) : ℂ) * I)‖ <
      ‖log ((a : ℂ) + ((a * S : ℝ) : ℂ) * I)‖) :
    ‖log ((a : ℂ) + ((a * s : ℝ) : ℂ) * I)‖ <
      ‖log ((a : ℂ) + ((a * S : ℝ) : ℂ) * I)‖ := by
  let A (t : ℝ) := Real.log a + Real.log (1 + t^2) / 2
  let B (t : ℝ) := A t + Real.arctan t / t
  let Q (t : ℝ) := (A t)^2 + (Real.arctan t)^2
  have hA (t : ℝ) : HasDerivAt A (t / (1 + t^2)) t := by
    have h₁ : HasDerivAt (fun w : ℝ => 1 + w^2) (2 * t) t := by
      convert ((hasDerivAt_id t).pow 2).const_add 1 using 1
      simp
    have h₂ := ((h₁.log (by positivity)).div_const 2).const_add (Real.log a)
    convert h₂ using 1
    ring
  have hB (t : ℝ) (ht : 0 < t) : HasDerivAt B ((t - Real.arctan t) / t^2) t := by
    have he := (hA t).add ((Real.hasDerivAt_arctan t).div (hasDerivAt_id t) ht.ne')
    convert he using 1
    simp only [id_eq, mul_one]
    field_simp [ht.ne', (by positivity : 0 < 1 + t^2).ne']
    ring
  have hBmono : StrictMonoOn B (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    · exact fun t ht => (hB t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hB t ht).deriv]
      exact div_pos (sub_pos.mpr (arctan_lt_self_pos ht)) (pow_pos ht _)
  have hQ (t : ℝ) : HasDerivAt Q
      (2 * (t / (1 + t^2)) * A t + 2 * (1 / (1 + t^2)) * Real.arctan t) t := by
    convert ((hA t).pow 2).add ((Real.hasDerivAt_arctan t).pow 2) using 1
    push_cast
    ring
  have hQ' (t : ℝ) (ht : 0 < t) :
      HasDerivAt Q ((2 * t / (1 + t^2)) * B t) t := by
    convert hQ t using 1
    dsimp [B]
    field_simp [ht.ne', (by positivity : 0 < 1 + t^2).ne']
  have hnorm (t : ℝ) : ‖log ((a : ℂ) + ((a * t : ℝ) : ℂ) * I)‖^2 = Q t :=
    log_vertical_sq ha
  have hendQ : Q 0 < Q S := by
    rw [← hnorm, ← hnorm]
    exact pow_lt_pow_left₀ hend (norm_nonneg _) (by decide)
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [hnorm, hnorm]
  rcases hs.eq_or_lt with rfl | hsp
  · exact hendQ
  by_cases hsgn : B s ≤ 0
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope Q
      (fun t => (2 * t / (1 + t^2)) * B t) hsp
      (fun t _ => (hQ t).continuousAt.continuousWithinAt) (fun t ht => hQ' t ht.1)
    have hneg := (hBmono ht.1 hsp ht.2).le.trans hsgn
    have ht₀ : 0 < t := ht.1
    have hD := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * t / (1 + t^2)) hneg
    rw [he, sub_zero] at hD
    exact (sub_nonpos.mp ((div_nonpos_iff.mp hD).resolve_left
      (fun h => hsp.not_ge h.2)).1).trans_lt hendQ
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope Q
      (fun t => (2 * t / (1 + t^2)) * B t) hsS
      (fun t _ => (hQ t).continuousAt.continuousWithinAt)
      (fun t ht => hQ' t (hsp.trans ht.1))
    have hpos := (lt_of_not_ge hsgn).trans (hBmono hsp (hsp.trans ht.1) ht.1)
    have ht₀ : 0 < t := hsp.trans ht.1
    have hD := mul_pos (by positivity : 0 < 2 * t / (1 + t^2)) hpos
    rw [he] at hD
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hsS)).mp hD)

theorem UpperFixed.exp_neg_norm_lt_re {L : ℂ} (hL : UpperFixed L) :
    Real.exp (-‖L‖) < L.re := by
  have hA : (1.336 : ℝ) ≤ ‖L‖ := hL.im_bounds.1.le.trans (im_le_norm L)
  have hB : (0.318 : ℝ) < L.re := by linarith only [hL.precise_bounds.1]
  have he : 1 / (0.318 : ℝ) < Real.exp ‖L‖ := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1.336 : ℝ)) (by norm_num) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    exact (by linarith only [hsum] : 1 / (0.318 : ℝ) < Real.exp 1.336).trans_le
      (Real.exp_le_exp.mpr hA)
  rw [Real.exp_neg, ← one_div]
  have h := one_div_lt_one_div_of_lt (by norm_num : 0 < 1 / (0.318 : ℝ)) he
  exact (h.trans_eq (by norm_num)).trans hB

theorem UpperFixed.log_norm_lt_of_right_cap {L z : ℂ} (hL : UpperFixed L) (hz : ‖z‖ ≤ ‖L‖)
    (hre : L.re ≤ z.re) (him : 0 ≤ z.im) (hne : z ≠ L) : ‖log z‖ < ‖L‖ := by
  let a := L.re
  let b := L.im
  let y := Real.sqrt (‖z‖^2 - a^2)
  let w := (a : ℂ) + (y : ℂ) * I
  let S := b / a
  have ha : 0 < a := hL.re_pos
  have haR : a ≤ ‖z‖ := hre.trans (re_le_norm _)
  have hsq : 0 ≤ ‖z‖^2 - a^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ ha.le haR 2)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hyy : y^2 = ‖z‖^2 - a^2 := Real.sq_sqrt hsq
  have hwre : w.re = a := by simp [w]
  have hwim : w.im = y := by simp [w]
  have hnorm : ‖w‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, normSq_apply, hwre, hwim, ← pow_two y, hyy]
    ring
  have hargs : 0 ≤ z.arg ∧ 0 ≤ w.arg :=
    ⟨arg_nonneg_iff.mpr him, arg_nonneg_iff.mpr (hwim.symm ▸ hy)⟩
  have hcos : Real.cos w.arg ≤ Real.cos z.arg := by
    rw [cos_arg (by intro h; rw [h, zero_re] at hwre; exact ha.ne' hwre.symm),
      cos_arg (by intro h; rw [h, zero_re] at hre; exact ha.not_ge hre), hnorm, hwre]
    exact div_le_div_of_nonneg_right hre (norm_nonneg _)
  have harg : z.arg ≤ w.arg := by
    by_contra! h
    exact hcos.not_gt (Real.cos_lt_cos_of_nonneg_of_le_pi hargs.2 (arg_le_pi _) h)
  have hnorm_le : ‖log z‖ ≤ ‖log w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm, normSq_apply, log_re, log_im, hnorm]
    simpa only [pow_two] using add_le_add_left (pow_le_pow_left₀ hargs.1 harg 2)
      (Real.log ‖z‖ * Real.log ‖z‖)
  rcases hz.lt_or_eq with hl | he
  · apply hnorm_le.trans_lt
    have hyb : y < b := by
      apply lt_of_pow_lt_pow_left₀ 2 hL.pos.le
      rw [hyy]
      have hR := pow_lt_pow_left₀ hl (norm_nonneg _) (by decide : 2 ≠ 0)
      rw [Complex.sq_norm L, normSq_apply] at hR
      dsimp only [a, b]
      linarith only [hR]
    have hendL : (a : ℂ) + ((a * S : ℝ) : ℂ) * I = L := by
      have hS' : a * S = b := by dsimp [S]; field_simp
      apply Complex.ext <;> simp [hS', a, b]
    have hww : (a : ℂ) + ((a * (y / a) : ℝ) : ℂ) * I = w := by
      have he' : a * (y / a) = y := by field_simp
      simp only [w, he']
    have ha1 : a < 1 := by linarith only [hL.precise_bounds.2.1]
    have hlog₀ : Real.log a < 0 := Real.log_neg ha ha1
    have hlog₁ : -‖L‖ < Real.log a := (Real.lt_log_iff_exp_lt ha).mpr hL.exp_neg_norm_lt_re
    have hend : ‖log ((a : ℂ) + ((a * 0 : ℝ) : ℂ) * I)‖ <
        ‖log ((a : ℂ) + ((a * S : ℝ) : ℂ) * I)‖ := by
      rw [hendL, hL.log_fixed]
      simp only [mul_zero, ofReal_zero, zero_mul, add_zero, ← ofReal_log ha.le, norm_real,
        Real.norm_eq_abs, abs_of_neg hlog₀]
      linarith only [hlog₁]
    have h := vertical_log_max ha (div_nonneg hy ha.le)
      ((div_lt_div_iff_of_pos_right ha).mpr hyb) hend
    rwa [hendL, hL.log_fixed, hww] at h
  · have hr : a < z.re := by
      by_contra! heq
      have hr' := hre.antisymm heq
      have him' : z.im = b := by
        apply (sq_eq_sq₀ him hL.pos.le).mp
        have h := congrArg (· ^ 2) he
        change ‖z‖^2 = ‖L‖^2 at h
        simp only [Complex.sq_norm, normSq_apply, ← hr'] at h
        linarith only [h]
      exact hne (Complex.ext hr'.symm him')
    have harg' : z.arg < L.im := by
      by_contra! hh
      have h := Real.cos_le_cos_of_nonneg_of_le_pi hL.pos.le (arg_le_pi z) hh
      have hargL : L.arg = L.im := (log_im L).symm.trans (congrArg Complex.im hL.log_fixed)
      have hL₀ : L ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hL.one_lt)
      rw [← hargL, cos_arg hL₀, cos_arg (by
        intro h; rw [h, zero_re] at hr; exact ha.not_gt hr), he] at h
      exact hr.not_ge ((div_le_div_iff_of_pos_right (zero_lt_one.trans hL.one_lt)).mp h)
    have hre' : (log z).re = L.re := by rw [log_re, he, ← log_re L, hL.log_fixed]
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    simp only [Complex.sq_norm, normSq_apply, hre', log_im]
    simpa only [pow_two] using add_lt_add_left (pow_lt_pow_left₀ harg' hargs.1 (by decide : 2 ≠ 0))
      (L.re * L.re)

end FiniteJulia
