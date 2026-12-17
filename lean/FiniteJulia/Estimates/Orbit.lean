import FiniteJulia.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Filter Set
open scoped Topology

namespace FiniteJulia

def leftDomain (L : ℂ) : Set ℂ := {z | ‖z‖ < ‖L‖ ∧ z.re < L.re}

private theorem log_norm_sub_le {c : ℝ} (hc : 0 < c) {S : Set ℂ} (hS : Convex ℝ S)
    (hIm : ∀ w ∈ S, c ≤ |w.im|) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    ‖Complex.log y - Complex.log x‖ ≤ c⁻¹ * ‖y - x‖ := by
  refine hS.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun w : ℂ => w⁻¹)
    (fun w hw => (Complex.hasDerivAt_log ?_).hasDerivWithinAt) ?_ hx hy
  · exact Complex.mem_slitPlane_iff.mpr (Or.inr (abs_pos.mp (hc.trans_le (hIm w hw))))
  · intro w hw
    rw [norm_inv]
    exact inv_anti₀ hc ((hIm w hw).trans (Complex.abs_im_le_norm w))

private theorem log_exp_of_norm_lt_pi_div_two {w : ℂ} (hw : ‖w‖ < Real.pi / 2) :
    Complex.log (Complex.exp w) = w := by
  have h := (Complex.abs_im_le_norm w).trans_lt hw
  exact Complex.log_exp (by linarith [neg_abs_le w.im, Real.pi_pos])
    (by linarith [le_abs_self w.im, Real.pi_pos])

private theorem not_forall_iterates_mem_leftDomain {L z : ℂ}
    (hL : Complex.exp L = L) (hre : 0 < L.re) (hcos : L.re < Real.cos 1)
    (him : 0 < L.im) (hR : ‖L‖ < Real.pi / 2) :
    ¬ ∀ n : ℕ, Complex.exp^[n] z ∈ leftDomain L := by
  intro horbit
  let u (n : ℕ) : ℂ := Complex.exp^[n] z
  let c : ℝ := Real.arccos L.re
  have hstep (n : ℕ) : u (n + 1) = Complex.exp (u n) :=
    Function.iterate_succ_apply' Complex.exp n z
  have hu (n : ℕ) : ‖u n‖ < ‖L‖ ∧ (u n).re < L.re := horbit n
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  have ha : L.re ≤ 1 := (hcos.trans_le (Real.cos_le_one 1)).le
  have hc : 1 < c := by
    have h := Real.arccos_lt_arccos (by linarith : -1 ≤ L.re) hcos (Real.cos_le_one 1)
    rwa [Real.arccos_cos zero_le_one hpi] at h
  have hcp : 0 < c := zero_lt_one.trans hc
  have hIm (n : ℕ) : |(u n).im| < Real.pi / 2 :=
    (Complex.abs_im_le_norm _).trans_lt ((hu n).1.trans hR)
  have hRe (n : ℕ) : 0 < (u (n + 1)).re := by
    rw [hstep, Complex.exp_re]
    have h := abs_lt.mp (hIm n)
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo h)
  have hlarge {t : ℝ} (ht : 0 ≤ t) (htpi : t ≤ Real.pi) (h : Real.cos t < L.re) :
      c < t := by
    have h' := Real.arccos_lt_arccos (Real.neg_one_le_cos t) h ha
    rwa [Real.arccos_cos ht htpi] at h'
  have hLlarge : c < L.im := by
    apply hlarge him.le
    · linarith [Complex.abs_im_le_norm L, le_abs_self L.im, Real.pi_pos]
    · have h : Real.exp L.re * Real.cos L.im = L.re :=
        (Complex.exp_re (x := L)).symm.trans (congrArg Complex.re hL)
      have hpos : 0 < Real.cos L.im := pos_of_mul_pos_right (h.symm ▸ hre) (Real.exp_pos _).le
      linarith [mul_lt_mul_of_pos_right (Real.one_lt_exp_iff.mpr hre) hpos]
  have hularge (n : ℕ) : c < |(u (n + 1)).im| := by
    apply hlarge (abs_nonneg _)
    · linarith [hIm (n + 1), Real.pi_pos]
    · rw [Real.cos_abs]
      have h := (hu (n + 2)).2
      rw [hstep (n + 1), Complex.exp_re] at h
      have hpos : 0 < Real.cos (u (n + 1)).im :=
        Real.cos_pos_of_mem_Ioo (abs_lt.mp (hIm (n + 1)))
      have hexp : 1 ≤ Real.exp (u (n + 1)).re := Real.one_le_exp (hRe n).le
      linarith [mul_le_mul_of_nonneg_right hexp hpos.le]
  have logStep (n : ℕ) : Complex.log (u (n + 1)) = u n := by
    rw [hstep]
    exact log_exp_of_norm_lt_pi_div_two ((hu n).1.trans hR)
  -- Pull back the bounded distance to the fixed point through the principal logarithm.
  have contract {P : ℂ} (hP : Complex.exp P = P) (hPn : ‖P‖ = ‖L‖)
      {S : Set ℂ} (hS : Convex ℝ S) (hSim : ∀ w ∈ S, c ≤ |w.im|)
      (hPS : P ∈ S) (huS : ∀ n : ℕ, u (n + 1) ∈ S) : False := by
    have hlogP : Complex.log P = P := by
      have h := log_exp_of_norm_lt_pi_div_two (w := P) (hPn ▸ hR)
      rwa [hP] at h
    have hcon (n : ℕ) : ‖u (n + 1) - P‖ ≤ c⁻¹ * ‖u (n + 2) - P‖ := by
      have h := log_norm_sub_le hcp hS hSim hPS (huS (n + 1))
      rwa [hlogP, logStep (n + 1)] at h
    have hpull (n : ℕ) : ‖u 1 - P‖ ≤ c⁻¹ ^ n * ‖u (n + 1) - P‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        calc
          ‖u 1 - P‖ ≤ c⁻¹ ^ n * ‖u (n + 1) - P‖ := ih
          _ ≤ c⁻¹ ^ n * (c⁻¹ * ‖u (n + 2) - P‖) :=
            mul_le_mul_of_nonneg_left (hcon n) (by positivity)
          _ = _ := by rw [pow_succ, mul_assoc]
    have hbound (n : ℕ) : ‖u 1 - P‖ ≤ c⁻¹ ^ n * (2 * ‖L‖) := by
      refine (hpull n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith [norm_sub_le (u (n + 1)) P, (hu (n + 1)).1]
    have hlim : Tendsto (fun n : ℕ => c⁻¹ ^ n * (2 * ‖L‖)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hcp.le)
          (inv_lt_one_of_one_lt₀ hc)).mul_const (2 * ‖L‖)
    have heq : u 1 = P :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
        (ge_of_tendsto' hlim hbound) (norm_nonneg _)))
    exact (lt_irrefl ‖L‖) (by simpa only [heq, hPn] using (hu 1).1)
  -- The sign of the imaginary part keeps the orbit in one of the two half-planes.
  by_cases hsign : 0 < (u 1).im
  · have hsignAll (n : ℕ) : 0 < (u (n + 1)).im := by
      induction n with
      | zero => exact hsign
      | succ n ih =>
        rw [hstep (n + 1), Complex.exp_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ih
          (by linarith [le_abs_self (u (n + 1)).im, hIm (n + 1), Real.pi_pos]))
    refine contract hL rfl (S := {w : ℂ | c ≤ w.im})
      (convex_halfSpace_ge ⟨Complex.add_im, Complex.smul_im⟩ c) ?_ ?_ ?_
    · exact fun w hw => hw.trans (le_abs_self w.im)
    · exact hLlarge.le
    · intro n
      change c ≤ (u (n + 1)).im
      simpa only [abs_of_pos (hsignAll n)] using (hularge n).le
  · have hsignAll (n : ℕ) : (u (n + 1)).im < 0 := by
      induction n with
      | zero =>
        have h := (hularge 0).trans' hcp
        exact lt_of_le_of_ne (le_of_not_gt hsign) (abs_pos.mp h)
      | succ n ih =>
        rw [hstep (n + 1), Complex.exp_im]
        exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt ih
          (by linarith [neg_abs_le (u (n + 1)).im, hIm (n + 1), Real.pi_pos]))
    have hP : Complex.exp (starRingEnd ℂ L) = starRingEnd ℂ L := by
      rw [Complex.exp_conj, hL]
    refine contract hP (Complex.norm_conj L) (S := {w : ℂ | w.im ≤ -c})
      (convex_halfSpace_le ⟨Complex.add_im, Complex.smul_im⟩ (-c)) ?_ ?_ ?_
    · intro w hw
      simpa only [neg_neg] using (neg_le_neg hw).trans (neg_le_abs w.im)
    · change (starRingEnd ℂ L).im ≤ -c
      simpa only [Complex.conj_im, neg_le_neg_iff] using hLlarge.le
    · intro n
      change (u (n + 1)).im ≤ -c
      rw [le_neg]
      simpa only [abs_of_neg (hsignAll n)] using (hularge n).le

/-- An exponential orbit starting inside the fixed point's norm ball reaches
the right-hand portion of that ball in finitely many steps. -/
theorem finiteOrbit {L : ℂ} (hL : Complex.exp L = L) (hre : 0 < L.re)
    (hcos : L.re < Real.cos 1) (him : 0 < L.im) (hR : ‖L‖ < Real.pi / 2)
    {z : ℂ} (hz : ‖z‖ < ‖L‖) :
    ∃ n : ℕ, ‖Complex.exp^[n] z‖ < ‖L‖ ∧ L.re ≤ (Complex.exp^[n] z).re ∧
      ∀ k < n, Complex.exp^[k] z ∈ leftDomain L := by
  classical
  have hex : ∃ n : ℕ, Complex.exp^[n] z ∉ leftDomain L :=
    not_forall.mp (not_forall_iterates_mem_leftDomain hL hre hcos him hR)
  let n := Nat.find hex
  have hn : Complex.exp^[n] z ∉ leftDomain L := Nat.find_spec hex
  have hprev (k : ℕ) (hk : k < n) : Complex.exp^[k] z ∈ leftDomain L :=
    not_not.mp (Nat.find_min hex hk)
  have hnorm (m : ℕ) (hm : m ≤ n) : ‖Complex.exp^[m] z‖ < ‖L‖ := by
    cases m with
    | zero => simpa using hz
    | succ k =>
      have h : (Complex.exp^[k] z).re < L.re := (hprev k (Nat.lt_of_succ_le hm)).2
      calc
        ‖Complex.exp^[k + 1] z‖ = Real.exp (Complex.exp^[k] z).re := by
          rw [Function.iterate_succ_apply', Complex.norm_exp]
        _ < Real.exp L.re := Real.exp_lt_exp.mpr h
        _ = ‖L‖ := by rw [← Complex.norm_exp, hL]
  refine ⟨n, hnorm n le_rfl, le_of_not_gt ?_, hprev⟩
  intro hre'
  exact hn ⟨hnorm n le_rfl, hre'⟩

end FiniteJulia
