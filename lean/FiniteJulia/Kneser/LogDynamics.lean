import FiniteJulia.Kneser.AbelChart
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz

open Filter Function Metric Set
open scoped Topology

namespace FiniteJulia

/-- The open upper half-plane in the complex numbers. -/
def upperPlane : Set ℂ := {z | 0 < z.im}

theorem isOpen_upperPlane : IsOpen upperPlane := isOpen_lt continuous_const Complex.continuous_im

theorem log_mapsTo_upperPlane : MapsTo Complex.log upperPlane upperPlane := by
  intro z hz
  have hzpos : 0 < z.im := hz
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he, Complex.zero_im] at hzpos
    exact (lt_irrefl _) hzpos
  change 0 < (Complex.log z).im
  rw [Complex.log_im]
  have hs := Complex.sin_arg z
  have hp : 0 < Real.sin z.arg := hs ▸ div_pos hzpos (norm_pos_iff.mpr hz₀)
  by_contra! hn
  exact (not_lt_of_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le hn
    (Complex.neg_pi_lt_arg z).le)) hp

theorem log_im_lt_pi_of_mem_upperPlane {z : ℂ} (hz : z ∈ upperPlane) :
    (Complex.log z).im < Real.pi := by
  rw [Complex.log_im]
  exact Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt hz))

private noncomputable def cayleyAt (L z : ℂ) : ℂ := (z - L) / (z - starRingEnd ℂ L)

private noncomputable def uncayleyAt (L w : ℂ) : ℂ :=
  (L - w * starRingEnd ℂ L) / (1 - w)

private theorem cayley_denom_ne {L z : ℂ} (hL : UpperFixed L) (hz : z ∈ upperPlane) :
    z - starRingEnd ℂ L ≠ 0 := by
  intro he
  have hi := congrArg Complex.im (sub_eq_zero.mp he)
  rw [Complex.conj_im] at hi
  exact (not_lt_of_ge (hi ▸ (neg_nonpos.mpr hL.pos.le))) hz

private theorem disk_denom_ne {w : ℂ} (hw : w ∈ ball 0 1) : 1 - w ≠ 0 := by
  intro he
  have hw' := mem_ball_zero_iff.mp hw
  simp [← sub_eq_zero.mp he] at hw'

private theorem cayley_maps {L : ℂ} (h : UpperFixed L) :
    MapsTo (cayleyAt L) upperPlane (ball 0 1) := by
  intro z hz
  have hp₁ := Complex.sq_norm_sub_sq_re (z - L)
  have hp₂ := Complex.sq_norm_sub_sq_re (z - starRingEnd ℂ L)
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] at hp₁ hp₂
  have hsq : ‖z - L‖ ^ 2 < ‖z - starRingEnd ℂ L‖ ^ 2 := by
    nlinarith [mul_pos (show 0 < z.im from hz) h.pos]
  rw [mem_ball_zero_iff, cayleyAt, norm_div, div_lt_one
    (norm_pos_iff.mpr (cayley_denom_ne h hz))]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

private theorem uncayley_maps {L : ℂ} (h : UpperFixed L) :
    MapsTo (uncayleyAt L) (ball 0 1) upperPlane := by
  intro w hw
  have hwSq : ‖w‖ ^ 2 < 1 := by
    simpa only [one_pow] using
      pow_lt_pow_left₀ (mem_ball_zero_iff.mp hw) (norm_nonneg _) (by decide : 2 ≠ 0)
  have he : (uncayleyAt L w).im =
      L.im * (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w) := by
    rw [uncayleyAt, Complex.div_im, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.normSq_apply, Complex.sub_im, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, zero_sub]
    ring
  change 0 < (uncayleyAt L w).im
  rw [he]
  exact div_pos (mul_pos h.pos (sub_pos.mpr hwSq)) (Complex.normSq_pos.mpr (disk_denom_ne hw))

private theorem uncayley_cayley {L z : ℂ} (h : UpperFixed L) (hz : z ∈ upperPlane) :
    uncayleyAt L (cayleyAt L z) = z := by
  have hd := cayley_denom_ne h hz
  have hd' := disk_denom_ne (cayley_maps h hz)
  rw [uncayleyAt]
  apply (div_eq_iff hd').mpr
  unfold cayleyAt
  field_simp
  ring

private theorem cayley_uncayley {L w : ℂ} (h : UpperFixed L) (hw : w ∈ ball 0 1) :
    cayleyAt L (uncayleyAt L w) = w := by
  have hd := disk_denom_ne hw
  have hd' := cayley_denom_ne h (uncayley_maps h hw)
  rw [cayleyAt]
  apply (div_eq_iff hd').mpr
  unfold uncayleyAt
  field_simp
  ring

private theorem cayley_continuousAt {L z : ℂ} (h : UpperFixed L) (hz : z ∈ upperPlane) :
    ContinuousAt (cayleyAt L) z :=
  (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
    (cayley_denom_ne h hz)

private theorem cayley_differentiableAt {L z : ℂ} (h : UpperFixed L) (hz : z ∈ upperPlane) :
    DifferentiableAt ℂ (cayleyAt L) z :=
  (differentiableAt_id.sub_const L).div (differentiableAt_id.sub_const _)
    (cayley_denom_ne h hz)

private theorem uncayley_differentiableAt {L w : ℂ} (hw : w ∈ ball 0 1) :
    DifferentiableAt ℂ (uncayleyAt L) w :=
  ((differentiableAt_const L).sub (differentiableAt_id.mul_const _)).div
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) (disk_denom_ne hw)

theorem UpperFixed.log_fixed {L : ℂ} (h : UpperFixed L) : Complex.log L = L := by
  have he := Complex.log_exp (show -Real.pi < L.im by linarith [h.pos, Real.pi_pos])
    (show L.im ≤ Real.pi by linarith [h.lt, Real.pi_pos])
  rwa [h.fixed] at he

private noncomputable def diskLog (L w : ℂ) : ℂ :=
  cayleyAt L (Complex.log (uncayleyAt L w))

private theorem diskLog_maps {L : ℂ} (h : UpperFixed L) :
    MapsTo (diskLog L) (ball 0 1) (ball 0 1) :=
  (cayley_maps h).comp (log_mapsTo_upperPlane.comp (uncayley_maps h))

private theorem diskLog_differentiable {L : ℂ} (h : UpperFixed L) :
    DifferentiableOn ℂ (diskLog L) (ball 0 1) := by
  intro w hw
  have hw' := uncayley_maps h hw
  have hslit : uncayleyAt L w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hw'))
  exact ((cayley_differentiableAt h (log_mapsTo_upperPlane hw')).comp w
    ((Complex.differentiableAt_log hslit).comp w (uncayley_differentiableAt hw))).differentiableWithinAt

private theorem diskLog_zero {L : ℂ} (h : UpperFixed L) : diskLog L 0 = 0 := by
  simp [diskLog, uncayleyAt, cayleyAt, h.log_fixed]

private theorem diskLog_conj {L z : ℂ} (h : UpperFixed L) (hz : z ∈ upperPlane) :
    diskLog L (cayleyAt L z) = cayleyAt L (Complex.log z) := by
  rw [diskLog, uncayley_cayley h hz]

private theorem diskLog_slope_lt_one {L w : ℂ} (h : UpperFixed L) (hw : w ∈ ball 0 1) :
    ‖dslope (diskLog L) 0 w‖ < 1 := by
  have hmaps : MapsTo (diskLog L) (ball 0 1) (ball (diskLog L 0) 1) := by
    rw [diskLog_zero h]
    exact diskLog_maps h
  have hle := Complex.norm_dslope_le_div_of_mapsTo_ball (diskLog_differentiable h) hmaps hw
  rw [div_self one_ne_zero] at hle
  by_contra! hn
  have he : ‖dslope (diskLog L) 0 w‖ = 1 := le_antisymm hle hn
  have haff := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div
    (diskLog_differentiable h) hmaps hw (by rw [he, div_self one_ne_zero])
  -- Equality would make the disk map a rotation, although the log-image omits Z.
  let Z : ℂ := ((Real.pi + 1 : ℝ) : ℂ) * Complex.I
  have hZ : Z ∈ upperPlane := by
    change 0 < Z.im
    simp [Z, Complex.mul_im]
    positivity
  let v := cayleyAt L Z / dslope (diskLog L) 0 w
  have hv : v ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, show v = _ by rfl, norm_div, he, div_one]
    exact mem_ball_zero_iff.mp (cayley_maps h hZ)
  have hne : dslope (diskLog L) 0 w ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  have hhit : diskLog L v = cayleyAt L Z := by
    have hh := haff hv
    simp only [diskLog_zero h, sub_zero, zero_add, smul_eq_mul] at hh
    exact hh.trans (div_mul_cancel₀ _ hne)
  have hzEq : Complex.log (uncayleyAt L v) = Z := by
    have hh := congrArg (uncayleyAt L) hhit
    change uncayleyAt L (cayleyAt L (Complex.log (uncayleyAt L v))) = _ at hh
    rwa [uncayley_cayley h (log_mapsTo_upperPlane (uncayley_maps h hv)),
      uncayley_cayley h hZ] at hh
  have him := log_im_lt_pi_of_mem_upperPlane (uncayley_maps h hv)
  rw [hzEq] at him
  norm_num [Z, Complex.mul_im] at him

private theorem diskLog_tendsto {L w : ℂ} (h : UpperFixed L) (hw : w ∈ ball 0 1) :
    Tendsto (fun n : ℕ => (diskLog L)^[n] w) atTop (𝓝 0) := by
  let K := closedBall (0 : ℂ) ‖w‖
  have hwK : w ∈ K := mem_closedBall_zero_iff.mpr le_rfl
  have hK : K ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball (mem_ball_zero_iff.mp hw)
  have hd := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr
    (diskLog_differentiable h)
  obtain ⟨v, hv, hvmax⟩ := (isCompact_closedBall (0 : ℂ) ‖w‖).exists_isMaxOn
    ⟨w, hwK⟩ (hd.continuousOn.norm.mono hK)
  let q := ‖dslope (diskLog L) 0 v‖
  have hq : q < 1 := diskLog_slope_lt_one h (hK hv)
  have hstep (x : ℂ) (hx : x ∈ K) : ‖diskLog L x‖ ≤ q * ‖x‖ := by
    have he := sub_smul_dslope (diskLog L) 0 x
    rw [sub_zero, diskLog_zero h, sub_zero, smul_eq_mul] at he
    rw [← he, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hvmax hx) (norm_nonneg _)
  have hKmap : MapsTo (diskLog L) K K := by
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    exact (hstep x hx).trans
      ((mul_le_of_le_one_left (norm_nonneg x) hq.le).trans (mem_closedBall_zero_iff.mp hx))
  have hit (n : ℕ) : ‖(diskLog L)^[n] w‖ ≤ q ^ n * ‖w‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hstep _ (hKmap.iterate n hwK)).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  apply squeeze_zero_norm' (Eventually.of_forall hit)
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).mul_const ‖w‖

/-- Every principal-logarithm orbit in the open upper half-plane tends to the upper fixed point. -/
theorem UpperFixed.tendsto_log_iterate {L z : ℂ} (h : UpperFixed L) (hz : z ∈ upperPlane) :
    Tendsto (fun n : ℕ => Complex.log^[n] z) atTop (𝓝 L) := by
  have hc (n : ℕ) : (diskLog L)^[n] (cayleyAt L z) = cayleyAt L (Complex.log^[n] z) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        diskLog_conj h (log_mapsTo_upperPlane.iterate n hz)]
  have hi : ContinuousAt (uncayleyAt L) 0 :=
    (uncayley_differentiableAt (mem_ball_self (x := (0 : ℂ)) zero_lt_one)).continuousAt
  have ht := hi.tendsto.comp (diskLog_tendsto h (cayley_maps h hz))
  have he (n : ℕ) : uncayleyAt L ((diskLog L)^[n] (cayleyAt L z)) = Complex.log^[n] z := by
    rw [hc, uncayley_cayley h (log_mapsTo_upperPlane.iterate n hz)]
  change Tendsto (fun n => uncayleyAt L ((diskLog L)^[n] (cayleyAt L z))) atTop
    (𝓝 (uncayleyAt L 0)) at ht
  rw [show (fun n => uncayleyAt L ((diskLog L)^[n] (cayleyAt L z))) =
    (fun n => Complex.log^[n] z) from funext he] at ht
  simpa [uncayleyAt] using ht

/-- The logarithm has arbitrarily small open invariant neighborhoods of its upper fixed point. -/
theorem UpperFixed.exists_log_invariant_open {L : ℂ} (h : UpperFixed L) {V : Set ℂ}
    (hV : V ∈ 𝓝 L) :
    ∃ U : Set ℂ, IsOpen U ∧ L ∈ U ∧ U ⊆ V ∩ upperPlane ∧ MapsTo Complex.log U U := by
  have hi : ContinuousAt (uncayleyAt L) 0 :=
    (uncayley_differentiableAt (mem_ball_self (x := (0 : ℂ)) zero_lt_one)).continuousAt
  have hv : uncayleyAt L ⁻¹' V ∈ 𝓝 0 := hi.preimage_mem_nhds (by
    simpa only [uncayleyAt, zero_mul, sub_zero, div_one] using hV)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hv
  let ρ := min r 1
  have hρ : 0 < ρ := lt_min hr zero_lt_one
  let U := upperPlane ∩ cayleyAt L ⁻¹' ball 0 ρ
  have hcont : ContinuousOn (cayleyAt L) upperPlane :=
    fun z hz => (cayley_continuousAt h hz).continuousWithinAt
  refine ⟨U, hcont.isOpen_inter_preimage isOpen_upperPlane isOpen_ball, ?_, ?_, ?_⟩
  · exact ⟨h.pos, by simp [cayleyAt, hρ]⟩
  · intro z hz
    refine ⟨?_, hz.1⟩
    have he : cayleyAt L z ∈ ball 0 r := ball_subset_ball (min_le_left _ _) hz.2
    have hh := hrV he
    change uncayleyAt L (cayleyAt L z) ∈ V at hh
    simpa only [uncayley_cayley h hz.1] using hh
  · intro z hz
    have hzU : z ∈ upperPlane := hz.1
    have he : cayleyAt L z ∈ ball 0 ρ := hz.2
    have he' := mem_ball_zero_iff.mp he
    have hUnit : ‖cayleyAt L z‖ < 1 := he'.trans_le (min_le_right _ _)
    have hbound : ‖diskLog L (cayleyAt L z)‖ ≤ ‖cayleyAt L z‖ :=
      Complex.norm_le_norm_of_mapsTo_ball_self (diskLog_differentiable h)
        (diskLog_maps h) (diskLog_zero h) hUnit
    have hnext : cayleyAt L (Complex.log z) ∈ ball 0 ρ := by
      rw [← diskLog_conj h hzU, mem_ball_zero_iff]
      exact hbound.trans_lt he'
    exact ⟨log_mapsTo_upperPlane hzU, hnext⟩

/-- The divided slope of the logarithm at the upper fixed point points strictly downward. -/
theorem UpperFixed.log_slope_im_neg {L z : ℂ} (h : UpperFixed L) (hz : z ∈ upperPlane) :
    (dslope Complex.log L z).im < 0 := by
  have hInv {w : ℂ} (hw : w ∈ upperPlane) : w⁻¹.im < 0 := by
    have hwne : w ≠ 0 := Complex.slitPlane_ne_zero
      (Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt (show 0 < w.im from hw))))
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (show 0 < w.im from hw)) (Complex.normSq_pos.mpr hwne)
  rcases eq_or_ne z L with rfl | hne
  · rw [dslope_same, (Complex.hasDerivAt_log
      (Complex.mem_slitPlane_iff.mpr (Or.inr h.pos.ne'))).deriv]
    exact hInv h.pos
  let p (t : ℂ) := L + t * (z - L)
  let G (t : ℂ) := Complex.log (p t) / (z - L)
  let g (t : ℝ) := (G t).im
  have hP {t : ℝ} (ht : t ∈ Icc 0 1) : p t ∈ upperPlane := by
    have hConv : Convex ℝ upperPlane :=
      convex_halfSpace_gt ⟨Complex.add_im, Complex.smul_im⟩ 0
    have hp := hConv (show L ∈ upperPlane from h.pos) hz
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel (1 : ℝ) t)
    have he : (1 - t) • L + t • z = p t := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, p]
      ring
    rwa [he] at hp
  have hder (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt g ((p t)⁻¹.im) t := by
    have hs : p t ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (Or.inr (ne_of_gt (show 0 < (p t).im from hP ht)))
    have hp : HasDerivAt p (z - L) (t : ℂ) := by
      simpa only [one_mul] using ((hasDerivAt_id (t : ℂ)).mul_const (z - L)).const_add L
    have hh := ((Complex.hasDerivAt_log hs).comp (t : ℂ) hp).div_const (z - L)
    have hG : HasDerivAt G (p t)⁻¹ (t : ℂ) := by
      simpa only [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)] using hh
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hG.comp_ofReal
  have hmono : StrictAntiOn g (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [(hder t (interior_subset ht)).deriv]
    exact hInv (hP (interior_subset ht))
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hNeg : g 1 - g 0 < 0 :=
    sub_neg.mpr (hmono (left_mem_Icc.mpr h01) (right_mem_Icc.mpr h01) zero_lt_one)
  have hp1 : p 1 = z := by dsimp [p]; ring
  have hp0 : p 0 = L := by simp [p]
  rw [dslope_of_ne _ hne, slope_def_module, smul_eq_mul, ← div_eq_inv_mul]
  change ((Complex.log z - Complex.log L) / (z - L)).im < 0
  rw [sub_div, Complex.sub_im]
  simpa only [g, G, Complex.ofReal_one, Complex.ofReal_zero, hp1, hp0] using hNeg

/-- The principal logarithm contracts the radius measured in the Cayley
coordinate centered at its fixed point in the upper half-plane. -/
theorem UpperFixed.cayley_log_norm_le {L z : ℂ} (h : UpperFixed L) (hz : z ∈ upperPlane) :
    ‖(Complex.log z - L) / (Complex.log z - starRingEnd ℂ L)‖ ≤
      ‖(z - L) / (z - starRingEnd ℂ L)‖ := by
  change ‖cayleyAt L (Complex.log z)‖ ≤ ‖cayleyAt L z‖
  rw [← diskLog_conj h hz]
  have hUnit : cayleyAt L z ∈ ball (0 : ℂ) 1 := cayley_maps h hz
  exact Complex.norm_le_norm_of_mapsTo_ball_self (diskLog_differentiable h)
    (diskLog_maps h) (diskLog_zero h) (mem_ball_zero_iff.mp hUnit)

end FiniteJulia
