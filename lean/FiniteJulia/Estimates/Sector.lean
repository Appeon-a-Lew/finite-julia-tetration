import FiniteJulia.Constants.Parameters
import FiniteJulia.Estimates.MaxSchwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Bornology Complex Filter Metric Set
open scoped ComplexConjugate Topology

namespace FiniteJulia
noncomputable section

def sectorNumerator (L z : ℂ) : ℂ :=
  Complex.exp ((-(Real.pi * sectorExponent L) : ℝ) * I) *
    (L - z) ^ (sectorExponent L : ℂ)

def sectorDenominator (L z : ℂ) : ℂ :=
  (conj L - z) ^ (sectorExponent L : ℂ)

/-- The half-plane coordinate away from the lower tip. -/
def sectorT (L z : ℂ) : ℂ := sectorNumerator L z / sectorDenominator L z

/-- The disk coordinate in homogeneous form, which is defined at both tips. -/
def sectorMap (L z : ℂ) : ℂ :=
  (sectorNumerator L z - sectorT L 0 * sectorDenominator L z) /
    (sectorNumerator L z - conj (sectorT L 0) * sectorDenominator L z)

private theorem isOpen_leftDomain (L : ℂ) : IsOpen (leftDomain L) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_re continuous_const)

private theorem leftDomain_closure_le {L z : ℂ} (hz : z ∈ closure (leftDomain L)) :
    ‖z‖ ≤ ‖L‖ ∧ z.re ≤ L.re := by
  refine closure_minimal ?_ ((isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_re continuous_const)) hz
  exact fun _ hw => ⟨hw.1.le, hw.2.le⟩

private theorem mem_leftDomain_zero {L : ℂ} (hre : 0 < L.re) : (0 : ℂ) ∈ leftDomain L := by
  have hnorm : 0 < ‖L‖ := hre.trans_le (re_le_norm L)
  simpa [leftDomain] using And.intro hnorm hre

theorem sectorExponent_pos {L : ℂ} (him : L.im < Real.pi / 2) :
    0 < sectorExponent L := by
  exact div_pos Real.pi_pos (by linarith [Real.pi_pos])

theorem sectorExponent_mul {L : ℂ} (him : L.im < Real.pi / 2) :
    sectorExponent L * (Real.pi - L.im) = Real.pi :=
  div_mul_cancel₀ _ (by linarith [Real.pi_pos])

private theorem sector_arg_L {L : ℂ} (hL : Complex.exp L = L)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) : L.arg = L.im := by
  have hlog : Complex.log (Complex.exp L) = L :=
    Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hL] at hlog
  exact (Complex.log_im L).symm.trans (congrArg Complex.im hlog)

private theorem arg_div_of_mem_Ioc {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hvπ : v.arg ≠ Real.pi) (harg : u.arg - v.arg ∈ Ioc (-Real.pi) Real.pi) :
    (u / v).arg = u.arg - v.arg := by
  rw [div_eq_mul_inv, Complex.arg_mul hu (inv_ne_zero hv), Complex.arg_inv, if_neg hvπ,
    sub_eq_add_neg]
  simpa only [Complex.arg_inv, if_neg hvπ, ← sub_eq_add_neg] using harg

private theorem arg_eq_zero_or_pi_of_im_zero {w : ℂ} (hw : w.im = 0) :
    w.arg = 0 ∨ w.arg = Real.pi := by
  rcases lt_or_ge w.re 0 with hr | hr
  · exact Or.inr (Complex.arg_eq_pi_iff.mpr ⟨hr, hw⟩)
  · exact Or.inl (Complex.arg_eq_zero_iff.mpr ⟨hr, hw⟩)

private theorem sector_quotient_im (L z : ℂ) :
    ((L - z) / (conj L - z)).im =
      2 * L.im * (L.re - z.re) / normSq (conj L - z) := by
  simp only [Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem sector_rotated_quotient_im (L z : ℂ) :
    (conj L * ((L - z) / (conj L - z))).im =
      L.im * (normSq L - normSq z) / normSq (conj L - z) := by
  rw [← mul_div_assoc]
  simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  conv_rhs => rw [Complex.normSq_apply L, Complex.normSq_apply z]
  ring

private theorem sector_angle_bounds {L z : ℂ} (hL : Complex.exp L = L)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) (hzN : ‖z‖ ≤ ‖L‖)
    (hzR : z.re ≤ L.re) (hu : L - z ≠ 0) (hv : conj L - z ≠ 0) :
    let θ := (L - z).arg - (conj L - z).arg
    L.im ≤ θ ∧ θ ≤ Real.pi ∧
      (‖z‖ < ‖L‖ → L.im < θ) ∧ (z.re < L.re → θ < Real.pi) ∧
      (‖z‖ = ‖L‖ → θ = L.im) ∧ (z.re = L.re → θ = Real.pi) := by
  let U := L - z
  let V := conj L - z
  let W := U / V
  let θ := U.arg - V.arg
  change L.im ≤ θ ∧ θ ≤ Real.pi ∧
    (‖z‖ < ‖L‖ → L.im < θ) ∧ (z.re < L.re → θ < Real.pi) ∧
    (‖z‖ = ‖L‖ → θ = L.im) ∧ (z.re = L.re → θ = Real.pi)
  have hUre : 0 ≤ U.re := by simpa [U, Complex.sub_re] using sub_nonneg.mpr hzR
  have hVre : 0 ≤ V.re := by simpa [V, Complex.sub_re] using sub_nonneg.mpr hzR
  have hUarg := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hUre)
  have hVarg := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hVre)
  have hθπ : θ ≤ Real.pi := by dsimp [θ]; linarith [hUarg.2, hVarg.1]
  have hθneg : -Real.pi < θ := by
    by_contra! h
    have hUeq : U.arg = -(Real.pi / 2) := by dsimp [θ] at h; linarith [hUarg.1, hVarg.2]
    have hVeq : V.arg = Real.pi / 2 := by dsimp [θ] at h; linarith [hUarg.1, hVarg.2]
    have hUi := (Complex.arg_eq_neg_pi_div_two_iff.mp hUeq).2
    have hVi := (Complex.arg_eq_pi_div_two_iff.mp hVeq).2
    simp only [U, V, Complex.sub_im, Complex.conj_im] at hUi hVi
    linarith
  have hWarg : W.arg = θ :=
    arg_div_of_mem_Ioc hu hv (by linarith [hVarg.2, Real.pi_pos]) ⟨hθneg, hθπ⟩
  have hWim := sector_quotient_im L z
  have hW₀ : 0 ≤ θ := by
    rw [← hWarg, Complex.arg_nonneg_iff]
    exact hWim.symm ▸ div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hzR))
      (Complex.normSq_nonneg V)
  have hLarg := sector_arg_L hL him himπ
  have hLcarg : (conj L).arg = -L.im := by
    rw [Complex.arg_conj, hLarg, if_neg (by linarith [Real.pi_pos])]
  have hrotArg : (conj L * W).arg = θ - L.im := by
    have hLne : conj L ≠ 0 := by
      intro heq
      have hi := congrArg Complex.im heq
      simp at hi
      linarith
    have hrange : (conj L).arg + W.arg ∈ Ioc (-Real.pi) Real.pi := by
      rw [hLcarg, hWarg]
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [Complex.arg_mul hLne (div_ne_zero hu hv) hrange, hLcarg, hWarg, sub_eq_add_neg, add_comm]
  have hrotIm := sector_rotated_quotient_im L z
  have hrotIm₀ : 0 ≤ (conj L * W).im := by
    change 0 ≤ (conj L * ((L - z) / (conj L - z))).im
    rw [hrotIm]
    apply div_nonneg (mul_nonneg him.le _) (Complex.normSq_nonneg V)
    rw [sub_nonneg, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hzN _
  have hθb : L.im ≤ θ := by
    have h := Complex.arg_nonneg_iff.mpr hrotIm₀
    rw [hrotArg] at h
    exact sub_nonneg.mp h
  refine ⟨hθb, hθπ, ?_, ?_, ?_, ?_⟩
  · intro hz
    refine lt_of_le_of_ne hθb ?_
    intro heq
    have hrotArg₀ : (conj L * W).arg = 0 := by rw [hrotArg, heq, sub_self]
    have hrotIm_eq := (Complex.arg_eq_zero_iff.mp hrotArg₀).2
    change (conj L * ((L - z) / (conj L - z))).im = 0 at hrotIm_eq
    rw [hrotIm, Complex.normSq_eq_norm_sq L, Complex.normSq_eq_norm_sq z] at hrotIm_eq
    exact (ne_of_gt (div_pos (mul_pos him (sub_pos.mpr
      (pow_lt_pow_left₀ hz (norm_nonneg _) (by decide)))) (Complex.normSq_pos.mpr hv))) hrotIm_eq
  · intro hz
    refine lt_of_le_of_ne hθπ ?_
    intro heq
    have hWim_eq := (Complex.arg_eq_pi_iff.mp (hWarg.trans heq)).2
    change ((L - z) / (conj L - z)).im = 0 at hWim_eq
    rw [hWim] at hWim_eq
    exact (ne_of_gt (div_pos (mul_pos (by positivity) (sub_pos.mpr hz))
      (Complex.normSq_pos.mpr hv))) hWim_eq
  · intro hz
    have hrotIm_eq : (conj L * W).im = 0 := by
      change (conj L * ((L - z) / (conj L - z))).im = 0
      rw [hrotIm, Complex.normSq_eq_norm_sq L, Complex.normSq_eq_norm_sq z, hz, sub_self,
        mul_zero, zero_div]
    rcases arg_eq_zero_or_pi_of_im_zero hrotIm_eq with h | h
    · rw [hrotArg] at h
      exact sub_eq_zero.mp h
    · rw [hrotArg] at h
      linarith
  · intro hz
    have him_eq : W.im = 0 := by
      change ((L - z) / (conj L - z)).im = 0
      rw [hWim, hz, sub_self, mul_zero, zero_div]
    rcases arg_eq_zero_or_pi_of_im_zero him_eq with h | h
    · rw [hWarg] at h
      linarith
    · exact hWarg.symm.trans h

private def sectorLog (L z : ℂ) : ℂ :=
  (Complex.log (L - z) - Complex.log (conj L - z) - (Real.pi : ℂ) * I) *
    (sectorExponent L : ℂ)

private theorem sectorT_eq_exp {L z : ℂ} (hu : L - z ≠ 0) (hv : conj L - z ≠ 0) :
    sectorT L z = Complex.exp (sectorLog L z) := by
  unfold sectorT sectorNumerator sectorDenominator sectorLog
  rw [Complex.cpow_def_of_ne_zero hu, Complex.cpow_def_of_ne_zero hv, ← Complex.exp_add,
    ← Complex.exp_sub]
  congr 1
  push_cast
  ring

private theorem sectorLog_im (L z : ℂ) :
    (sectorLog L z).im = sectorExponent L * ((L - z).arg - (conj L - z).arg - Real.pi) := by
  simp only [sectorLog, Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.log_im, mul_one, mul_zero, zero_add, add_zero]
  ring

private theorem sectorLog_im_mem {L z : ℂ} (hL : Complex.exp L = L)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) (hzN : ‖z‖ ≤ ‖L‖)
    (hzR : z.re ≤ L.re) (hu : L - z ≠ 0) (hv : conj L - z ≠ 0) :
    (sectorLog L z).im ∈ Icc (-Real.pi) 0 := by
  rcases sector_angle_bounds hL him himπ hzN hzR hu hv with ⟨hlo, hhi, _⟩
  have he := sectorExponent_pos himπ
  have heq := sectorExponent_mul himπ
  rw [sectorLog_im]
  constructor
  · calc
      -Real.pi = sectorExponent L * (L.im - Real.pi) := by linarith only [heq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right hlo _) he.le
  · exact mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr hhi)

private theorem sector_tips_ne {L z : ℂ} (hz : z ∈ leftDomain L) :
    L - z ≠ 0 ∧ conj L - z ≠ 0 := by
  constructor
  · intro heq
    have h := congrArg Complex.re (sub_eq_zero.mp heq)
    exact hz.2.ne h.symm
  · intro heq
    have h := congrArg Complex.re (sub_eq_zero.mp heq)
    rw [Complex.conj_re] at h
    exact hz.2.ne h.symm

private theorem sectorLog_im_mem_interior {L z : ℂ} (hL : Complex.exp L = L)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) (hz : z ∈ leftDomain L) :
    (sectorLog L z).im ∈ Ioo (-Real.pi) 0 := by
  obtain ⟨hu, hv⟩ := sector_tips_ne hz
  rcases sector_angle_bounds hL him himπ hz.1.le hz.2.le hu hv with ⟨_, _, hlo, hhi, _⟩
  have he := sectorExponent_pos himπ
  have heq := sectorExponent_mul himπ
  rw [sectorLog_im]
  constructor
  · calc
      -Real.pi = sectorExponent L * (L.im - Real.pi) := by linarith only [heq]
      _ < _ := mul_lt_mul_of_pos_left (sub_lt_sub_right (hlo hz.1) _) he
  · exact mul_neg_of_pos_of_neg he (sub_neg.mpr (hhi hz.2))

theorem sectorT_im_neg {L z : ℂ} (hL : Complex.exp L = L)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) (hz : z ∈ leftDomain L) :
    (sectorT L z).im < 0 := by
  obtain ⟨hu, hv⟩ := sector_tips_ne hz
  obtain ⟨hlo, hhi⟩ := sectorLog_im_mem_interior hL him himπ hz
  rw [sectorT_eq_exp hu hv, Complex.exp_im]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt hhi hlo)

private theorem sectorT_im_nonpos {L z : ℂ} (hL : Complex.exp L = L)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) (hz : z ∈ closure (leftDomain L))
    (hu : L - z ≠ 0) (hv : conj L - z ≠ 0) : (sectorT L z).im ≤ 0 := by
  obtain ⟨hzN, hzR⟩ := leftDomain_closure_le hz
  obtain ⟨hlo, hhi⟩ := sectorLog_im_mem hL him himπ hzN hzR hu hv
  rw [sectorT_eq_exp hu hv, Complex.exp_im]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le hhi hlo)

theorem sectorT_im_eq_zero_of_frontier {L z : ℂ} (hL : Complex.exp L = L)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) (hz : z ∈ frontier (leftDomain L))
    (hu : L - z ≠ 0) (hv : conj L - z ≠ 0) : (sectorT L z).im = 0 := by
  obtain ⟨hzN, hzR⟩ := leftDomain_closure_le (frontier_subset_closure hz)
  have hout : z ∉ leftDomain L :=
    fun hin => hz.2 ((isOpen_leftDomain L).interior_eq.symm ▸ hin)
  rcases sector_angle_bounds hL him himπ hzN hzR hu hv with ⟨_, _, _, _, ha, hb⟩
  rcases hzN.eq_or_lt with hzN | hzN
  · have heq : (sectorLog L z).im = -Real.pi := by
      rw [sectorLog_im, ha hzN]
      linarith only [sectorExponent_mul himπ]
    rw [sectorT_eq_exp hu hv, Complex.exp_im, heq, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]
  · have hzReq : z.re = L.re := eq_of_le_of_not_lt hzR (fun hr => hout ⟨hzN, hr⟩)
    have heq : (sectorLog L z).im = 0 := by rw [sectorLog_im, hb hzReq, sub_self, mul_zero]
    rw [sectorT_eq_exp hu hv, Complex.exp_im, heq, Real.sin_zero, mul_zero]

theorem sectorMap_eq_mobius {L z : ℂ} (hz : sectorDenominator L z ≠ 0) :
    sectorMap L z = (sectorT L z - sectorT L 0) / (sectorT L z - conj (sectorT L 0)) := by
  unfold sectorMap
  change _ = (sectorNumerator L z / sectorDenominator L z - sectorT L 0) /
    (sectorNumerator L z / sectorDenominator L z - conj (sectorT L 0))
  rw [div_sub' hz, div_sub' hz, div_div_div_cancel_right₀ hz]
  ring

theorem sectorT_inv (L z : ℂ) :
    (sectorT L z)⁻¹ = sectorDenominator L z / sectorNumerator L z := by
  rw [sectorT, inv_div]

theorem sectorMap_eq_mobius_inv {L z : ℂ} (hz : sectorNumerator L z ≠ 0) :
    sectorMap L z = (1 - sectorT L 0 * (sectorT L z)⁻¹) /
      (1 - conj (sectorT L 0) * (sectorT L z)⁻¹) := by
  rw [sectorT_inv, ← div_self hz, ← mul_div_assoc, div_sub_div_same, ← mul_div_assoc,
    div_sub_div_same, div_div_div_cancel_right₀ hz]
  rfl

theorem sectorNumerator_ne_zero {L z : ℂ} (hz : L - z ≠ 0) :
    sectorNumerator L z ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.cpow_ne_zero_iff.mpr (Or.inl hz))

theorem sectorDenominator_ne_zero {L z : ℂ} (hz : conj L - z ≠ 0) :
    sectorDenominator L z ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl hz)

private theorem sector_two_tips_ne {L : ℂ} (him : 0 < L.im) : L ≠ conj L := by
  intro heq
  have h := congrArg Complex.im heq
  simp only [Complex.conj_im] at h
  linarith

private theorem sectorT_zero_im_neg {L : ℂ} (hL : Complex.exp L = L) (hre : 0 < L.re)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) : (sectorT L 0).im < 0 :=
  sectorT_im_neg hL him himπ (mem_leftDomain_zero hre)

private theorem sub_conj_ne_zero_of_im {w c : ℂ} (hw : w.im ≤ 0) (hc : c.im < 0) :
    w - conj c ≠ 0 := by
  intro heq
  have h := congrArg Complex.im (sub_eq_zero.mp heq)
  simp only [Complex.conj_im] at h
  linarith

theorem sectorMap_den_ne_zero {L z : ℂ} (hL : Complex.exp L = L) (hre : 0 < L.re)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) (hz : z ∈ closure (leftDomain L)) :
    sectorNumerator L z - conj (sectorT L 0) * sectorDenominator L z ≠ 0 := by
  have he : (sectorExponent L : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sectorExponent_pos himπ).ne'
  by_cases hv : conj L - z = 0
  · have hB : sectorDenominator L z = 0 := by
      rw [sectorDenominator, hv, Complex.zero_cpow he]
    simp only [hB, mul_zero, sub_zero]
    apply sectorNumerator_ne_zero
    rw [← sub_eq_zero.mp hv]
    exact sub_ne_zero.mpr (sector_two_tips_ne him)
  have hB := sectorDenominator_ne_zero hv
  have hIm : (sectorT L z).im ≤ 0 := by
    by_cases hu : L - z = 0
    · simp [sectorT, sectorNumerator, hu, Complex.zero_cpow he]
    · exact sectorT_im_nonpos hL him himπ hz hu hv
  have h := sub_conj_ne_zero_of_im hIm (sectorT_zero_im_neg hL hre him himπ)
  have hprod : (sectorT L z - conj (sectorT L 0)) * sectorDenominator L z ≠ 0 := mul_ne_zero h hB
  simpa only [sectorT, sub_mul, div_mul_cancel₀ _ hB] using hprod

theorem sectorMap_diffContOnCl {L : ℂ} (hL : Complex.exp L = L) (hre : 0 < L.re)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) :
    DiffContOnCl ℂ (sectorMap L) (leftDomain L) := by
  have hd (c : ℂ) {z : ℂ} (hr : 0 < (c - z).re) :
      DifferentiableAt ℂ (fun w => (c - w) ^ (sectorExponent L : ℂ)) z :=
    (differentiableAt_id.const_sub c).cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hr))
  have hc (c : ℂ) {z : ℂ} (hr : 0 ≤ (c - z).re) :
      ContinuousAt (fun w => (c - w) ^ (sectorExponent L : ℂ)) z :=
    (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hr)
      (by simpa only [Complex.ofReal_re] using sectorExponent_pos himπ)).comp
        (continuousAt_id.const_sub c)
  constructor
  · intro z hz
    have hr : 0 < L.re - z.re := sub_pos.mpr hz.2
    have hA : DifferentiableAt ℂ (sectorNumerator L) z :=
      (hd L (by simpa only [Complex.sub_re] using hr)).const_mul _
    have hB : DifferentiableAt ℂ (sectorDenominator L) z :=
      hd (conj L) (by simpa only [Complex.sub_re, Complex.conj_re] using hr)
    exact ((hA.sub (hB.const_mul _)).div (hA.sub (hB.const_mul _))
      (sectorMap_den_ne_zero hL hre him himπ (subset_closure hz))).differentiableWithinAt
  · intro z hz
    have hr : 0 ≤ L.re - z.re := sub_nonneg.mpr (leftDomain_closure_le hz).2
    have hA : ContinuousAt (sectorNumerator L) z :=
      continuousAt_const.mul (hc L (by simpa only [Complex.sub_re] using hr))
    have hB : ContinuousAt (sectorDenominator L) z :=
      hc (conj L) (by simpa only [Complex.sub_re, Complex.conj_re] using hr)
    exact ((hA.sub (continuousAt_const.mul hB)).div (hA.sub (continuousAt_const.mul hB))
      (sectorMap_den_ne_zero hL hre him himπ hz)).continuousWithinAt

theorem sectorMap_zero {L : ℂ} (hre : 0 < L.re) : sectorMap L 0 = 0 := by
  rw [sectorMap_eq_mobius (sectorDenominator_ne_zero (sector_tips_ne (mem_leftDomain_zero hre)).2),
    sub_self, zero_div]

private theorem sectorT_injOn {L : ℂ} (hL : Complex.exp L = L)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) :
    InjOn (sectorT L) (leftDomain L) := by
  intro z hz w hw heq
  obtain ⟨hzU, hzV⟩ := sector_tips_ne hz
  obtain ⟨hwU, hwV⟩ := sector_tips_ne hw
  have hzi := sectorLog_im_mem_interior hL him himπ hz
  have hwi := sectorLog_im_mem_interior hL him himπ hw
  rw [sectorT_eq_exp hzU hzV, sectorT_eq_exp hwU hwV] at heq
  have hlog := Complex.exp_inj_of_neg_pi_lt_of_le_pi hzi.1
    (hzi.2.le.trans Real.pi_pos.le) hwi.1 (hwi.2.le.trans Real.pi_pos.le) heq
  have hlog' : Complex.log (L - z) - Complex.log (conj L - z) - (Real.pi : ℂ) * I =
      Complex.log (L - w) - Complex.log (conj L - w) - (Real.pi : ℂ) * I :=
    mul_right_cancel₀ (ofReal_ne_zero.mpr (sectorExponent_pos himπ).ne') hlog
  have hlogs := sub_left_inj.mp hlog'
  have hdiv := congrArg Complex.exp hlogs
  simp only [Complex.exp_sub, Complex.exp_log hzU, Complex.exp_log hzV, Complex.exp_log hwU,
    Complex.exp_log hwV] at hdiv
  have hcross := (div_eq_div_iff hzV hwV).mp hdiv
  have hprod : (L - conj L) * (z - w) = 0 := by linear_combination hcross
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (sector_two_tips_ne him)))

theorem sectorMap_ne_zero {L z : ℂ} (hL : Complex.exp L = L) (hre : 0 < L.re)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) (hz : z ∈ leftDomain L) (hz₀ : z ≠ 0) :
    sectorMap L z ≠ 0 := by
  rw [sectorMap_eq_mobius (sectorDenominator_ne_zero (sector_tips_ne hz).2)]
  refine div_ne_zero (sub_ne_zero.mpr ?_)
    (sub_conj_ne_zero_of_im (sectorT_im_neg hL him himπ hz).le (sectorT_zero_im_neg hL hre him himπ))
  exact fun heq => hz₀ (sectorT_injOn hL him himπ hz (mem_leftDomain_zero hre) heq)

private theorem normSq_sub_conj_sub_normSq_sub (w c : ℂ) :
    normSq (w - conj c) - normSq (w - c) = 4 * w.im * c.im := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

theorem sectorMap_norm_lt_one {L z : ℂ} (hL : Complex.exp L = L) (hre : 0 < L.re)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) (hz : z ∈ leftDomain L) :
    ‖sectorMap L z‖ < 1 := by
  rw [sectorMap_eq_mobius (sectorDenominator_ne_zero (sector_tips_ne hz).2), norm_div,
    div_lt_one (norm_pos_iff.mpr (sub_conj_ne_zero_of_im (sectorT_im_neg hL him himπ hz).le
      (sectorT_zero_im_neg hL hre him himπ))), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← sub_pos,
    normSq_sub_conj_sub_normSq_sub]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) (sectorT_im_neg hL him himπ hz))
    (sectorT_zero_im_neg hL hre him himπ)

theorem sectorMap_norm_eq_one {L z : ℂ} (hL : Complex.exp L = L) (hre : 0 < L.re)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) (hz : z ∈ frontier (leftDomain L)) :
    ‖sectorMap L z‖ = 1 := by
  have he : (sectorExponent L : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sectorExponent_pos himπ).ne'
  by_cases hv : conj L - z = 0
  · have hA : sectorNumerator L z ≠ 0 := by
      apply sectorNumerator_ne_zero
      rw [← sub_eq_zero.mp hv]
      exact sub_ne_zero.mpr (sector_two_tips_ne him)
    simp [sectorMap_eq_mobius_inv hA, sectorT_inv, sectorDenominator, hv, Complex.zero_cpow he]
  have hIm : (sectorT L z).im = 0 := by
    by_cases hu : L - z = 0
    · simp [sectorT, sectorNumerator, hu, Complex.zero_cpow he]
    · exact sectorT_im_eq_zero_of_frontier hL him himπ hz hu hv
  rw [sectorMap_eq_mobius (sectorDenominator_ne_zero hv), norm_div,
    div_eq_one_iff_eq (norm_ne_zero_iff.mpr (sub_conj_ne_zero_of_im hIm.le
      (sectorT_zero_im_neg hL hre him himπ))), ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← sub_eq_zero]
  rw [← neg_sub, normSq_sub_conj_sub_normSq_sub, hIm, mul_zero, zero_mul, neg_zero]

private theorem sectorT_hasDerivAt_zero {L : ℂ} (hre : 0 < L.re) :
    HasDerivAt (sectorT L) (Complex.exp (sectorLog L 0) *
      ((-L⁻¹ + (conj L)⁻¹) * (sectorExponent L : ℂ))) 0 := by
  have hU : HasDerivAt (fun z => Complex.log (L - z)) (-L⁻¹) 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).const_sub L |>.clog
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hre)))
    simpa [div_eq_mul_inv] using h
  have hV : HasDerivAt (fun z => Complex.log (conj L - z)) (-(conj L)⁻¹) 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).const_sub (conj L) |>.clog
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hre)))
    simpa [div_eq_mul_inv] using h
  have h := ((hU.sub hV).sub_const ((Real.pi : ℂ) * I)).mul_const (sectorExponent L : ℂ)
  have h' : HasDerivAt (sectorLog L) ((-L⁻¹ + (conj L)⁻¹) * (sectorExponent L : ℂ)) 0 := by
    simpa only [sub_neg_eq_add] using h
  apply h'.cexp.congr_of_eventuallyEq
  filter_upwards [(isOpen_leftDomain L).mem_nhds (mem_leftDomain_zero hre)] with z hz
  exact sectorT_eq_exp (sector_tips_ne hz).1 (sector_tips_ne hz).2

theorem sectorMap_deriv_ne_zero {L : ℂ} (hL : Complex.exp L = L) (hre : 0 < L.re)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) : deriv (sectorMap L) 0 ≠ 0 := by
  have ht := sectorT_hasDerivAt_zero hre
  have hc := sectorT_zero_im_neg hL hre him himπ
  have hden := sub_conj_ne_zero_of_im hc.le hc
  have hq := (ht.sub_const (sectorT L 0)).div (ht.sub_const (conj (sectorT L 0))) hden
  have hm : sectorMap L =ᶠ[𝓝 (0 : ℂ)]
      fun z => (sectorT L z - sectorT L 0) / (sectorT L z - conj (sectorT L 0)) := by
    filter_upwards [(isOpen_leftDomain L).mem_nhds (mem_leftDomain_zero hre)] with z hz
    exact sectorMap_eq_mobius (sectorDenominator_ne_zero (sector_tips_ne hz).2)
  rw [(hq.congr_of_eventuallyEq hm).deriv, sub_self, zero_mul, sub_zero]
  apply div_ne_zero _ (pow_ne_zero _ hden)
  apply mul_ne_zero _ hden
  apply mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero _
    (ofReal_ne_zero.mpr (sectorExponent_pos himπ).ne'))
  rw [add_comm, ← sub_eq_add_neg]
  exact sub_ne_zero.mpr (inv_injective.ne (sector_two_tips_ne him).symm)

/-- The sector coordinate supplies the multiplicity bound on the left-hand disk segment. -/
theorem residual_schwarz_sector {L : ℂ} (hL : Complex.exp L = L) (hre : 0 < L.re)
    (him : 0 < L.im) (himπ : L.im < Real.pi / 2) {p : Polynomial ℂ} {n : ℕ}
    (h : JuliaSystem p n) {z : ℂ} (hz : z ∈ leftDomain L) :
    ‖residual p.eval z‖ ≤ (1 + Real.exp ‖L‖) * circleMax p ‖L‖ * ‖sectorMap L z‖ ^ n := by
  have hb : IsBounded (leftDomain L) := isBounded_ball.subset fun w hw =>
    mem_ball_zero_iff.mpr hw.1
  refine residual_schwarz_of_boundary h (isOpen_leftDomain L) hb (mem_leftDomain_zero hre)
    (sectorMap_diffContOnCl hL hre him himπ) (sectorMap_zero hre)
    (sectorMap_deriv_ne_zero hL hre him himπ) (fun _ => sectorMap_ne_zero hL hre him himπ)
    (fun _ => sectorMap_norm_eq_one hL hre him himπ) ?_ hz
  intro w hw
  obtain ⟨hwN, hwR⟩ := leftDomain_closure_le hw
  exact ⟨hwN, by rw [← hL, Complex.norm_exp, Complex.norm_exp]; exact Real.exp_le_exp.mpr hwR⟩

end
end FiniteJulia
