import FiniteJulia.Kneser.AnalyticLog
import FiniteJulia.Estimates.StripDescent

open Complex Filter Function Set
open scoped Topology

namespace FiniteJulia

noncomputable section

/-- The cylinder evaluated with a specified logarithm of the displacement from the fixed point. -/
def liftedCylinder (L : ℂ) (g : ℂ → ℂ) (z t : ℂ) : ℂ :=
  stripExp L (g z + t)

/-- Lift one step of the principal logarithm using its divided slope at the fixed point. -/
def logLiftStep (L : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.log p.1, p.2 + Complex.log (dslope Complex.log L p.1))

structure AngularLift (L : ℂ) (χ g : ℂ → ℂ) : Prop extends UpperFixed L where
  inj : InjOn χ upperPlane
  step : ∀ z ∈ upperPlane, g (Complex.log z) = g z - L - Complex.log (dslope Complex.log L z)
  factor : ∀ z ∈ upperPlane, Complex.exp (g z) * (z - L) = χ z

@[simp] theorem logLiftStep_iterate_fst (L : ℂ) (n : ℕ) (p : ℂ × ℂ) :
    ((logLiftStep L)^[n] p).1 = Complex.log^[n] p.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change Complex.log (((logLiftStep L)^[n] p).1) = _
    rw [ih]

theorem logLiftStep_iterate_snd (L : ℂ) (n : ℕ) (p : ℂ × ℂ) :
    ((logLiftStep L)^[n] p).2 =
      p.2 + ∑ k ∈ Finset.range n, Complex.log (dslope Complex.log L (Complex.log^[k] p.1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    change ((logLiftStep L)^[n] p).2 +
      Complex.log (dslope Complex.log L ((logLiftStep L)^[n] p).1) = _
    rw [ih, logLiftStep_iterate_fst, add_assoc]

private def validLogLift (L : ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ upperPlane ∧ Complex.exp p.2 = p.1 - L}

private theorem logLiftStep_maps {L : ℂ} (h : UpperFixed L) :
    MapsTo (logLiftStep L) (validLogLift L) (validLogLift L) := by
  intro p hp
  have hne : dslope Complex.log L p.1 ≠ 0 := by
    intro he
    have him := h.log_slope_im_neg hp.1
    rw [he, Complex.zero_im] at him
    exact (lt_irrefl _) him
  refine ⟨log_mapsTo_upperPlane hp.1, ?_⟩
  change Complex.exp (p.2 + Complex.log (dslope Complex.log L p.1)) = Complex.log p.1 - L
  rw [Complex.exp_add, Complex.exp_log hne, hp.2]
  simpa only [smul_eq_mul, h.log_fixed] using sub_smul_dslope Complex.log L p.1

private theorem logLiftStep_im_decreases {L : ℂ} (h : UpperFixed L) {p : ℂ × ℂ}
    (hp : p.1 ∈ upperPlane) : ((logLiftStep L) p).2.im < p.2.im := by
  change (p.2 + Complex.log (dslope Complex.log L p.1)).im < p.2.im
  rw [Complex.add_im, Complex.log_im]
  linarith [Complex.arg_neg_iff.mpr (h.log_slope_im_neg hp)]

private theorem logLiftStep_im_antitone {L : ℂ} (h : UpperFixed L) {p : ℂ × ℂ}
    (hp : p.1 ∈ upperPlane) : Antitone (fun n : ℕ => ((logLiftStep L)^[n] p).2.im) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Function.iterate_succ_apply']
  exact (logLiftStep_im_decreases h (by
    rw [logLiftStep_iterate_fst]
    exact log_mapsTo_upperPlane.iterate n hp)).le

private theorem AngularLift.iterate_linear {L : ℂ} {χ g : ℂ → ℂ} (h : AngularLift L χ g)
    (n : ℕ) {p : ℂ × ℂ} (hp : p.1 ∈ upperPlane) :
    g ((logLiftStep L)^[n] p).1 + ((logLiftStep L)^[n] p).2 =
      g p.1 + p.2 - (n : ℂ) * L := by
  induction n with
  | zero => simp
  | succ n ih =>
    let q := (logLiftStep L)^[n] p
    have hq : q.1 ∈ upperPlane := by
      change ((logLiftStep L)^[n] p).1 ∈ upperPlane
      rw [logLiftStep_iterate_fst]
      exact log_mapsTo_upperPlane.iterate n hp
    rw [Function.iterate_succ_apply']
    change g (Complex.log q.1) + (q.2 + Complex.log (dslope Complex.log L q.1)) = _
    rw [h.step _ hq]
    calc
      _ = (g q.1 + q.2) - L := by ring
      _ = _ := by
        change g ((logLiftStep L)^[n] p).1 + ((logLiftStep L)^[n] p).2 - L = _
        rw [ih, Nat.cast_succ]
        ring

private theorem AngularLift.eq_iterate_of_linear {L : ℂ} {χ g : ℂ → ℂ}
    (h : AngularLift L χ g) (n : ℕ) {p q : ℂ × ℂ}
    (hp : p ∈ validLogLift L) (hq : q ∈ validLogLift L)
    (he : g q.1 + q.2 = g p.1 + p.2 - (n : ℂ) * L) :
    (logLiftStep L)^[n] p = q := by
  have hpn := (logLiftStep_maps h.toUpperFixed).iterate n hp
  have hlin := (h.iterate_linear n hp.1).trans he.symm
  have hx := congrArg Complex.exp hlin
  simp only [Complex.exp_add, hpn.2, hq.2, h.factor _ hpn.1, h.factor _ hq.1] at hx
  have hPoint := h.inj hpn.1 hq.1 hx
  apply Prod.ext hPoint
  rw [hPoint] at hlin
  exact add_left_cancel hlin

/-- Equal cylinder values come from a collision along one of the two lifted orbits. -/
theorem AngularLift.liftedCylinder_eq_orbits {L z w t s : ℂ} {χ g : ℂ → ℂ}
    (h : AngularLift L χ g) (hz : z ∈ upperPlane) (hw : w ∈ upperPlane)
    (ht : Complex.exp t = z - L) (hs : Complex.exp s = w - L)
    (he : liftedCylinder L g z t = liftedCylinder L g w s) :
    (∃ n : ℕ, (logLiftStep L)^[n] (z, t) = (w, s)) ∨
    (∃ n : ℕ, (logLiftStep L)^[n] (w, s) = (z, t)) := by
  have hL : L ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h.toUpperFixed.one_lt)
  have hκL : stripFrequency L * L = 2 * (Real.pi : ℂ) * I := div_mul_cancel₀ _ hL
  have hκ : stripFrequency L ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))
      I_ne_zero) hL
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hLin : g z + t = g w + s + (k : ℂ) * L := by
    apply mul_left_cancel₀ hκ
    rw [hk, ← hκL]
    ring
  have hp : (z, t) ∈ validLogLift L := ⟨hz, ht⟩
  have hq : (w, s) ∈ validLogLift L := ⟨hw, hs⟩
  cases k with
  | ofNat n =>
    refine Or.inl ⟨n, h.eq_iterate_of_linear n hp hq ?_⟩
    change g w + s = g z + t - (n : ℂ) * L
    push_cast at hLin
    linear_combination -hLin
  | negSucc n =>
    refine Or.inr ⟨n + 1, h.eq_iterate_of_linear (n + 1) hq hp ?_⟩
    change g z + t = g w + s - ((n + 1 : ℕ) : ℂ) * L
    push_cast at hLin ⊢
    linear_combination hLin

private theorem rightCap_im_lt {L z : ℂ} (h : UpperFixed L)
    (hz : z ∈ upperDisk L) (hre : L.re ≤ z.re) : z.im < L.im := by
  have hn : ‖z‖ < ‖L‖ := hz.1
  have hsq : z.im ^ 2 < L.im ^ 2 := by
    linarith [Complex.sq_norm_sub_sq_re z, Complex.sq_norm_sub_sq_re L,
      pow_lt_pow_left₀ hn (norm_nonneg _) (by decide : 2 ≠ 0),
      pow_le_pow_left₀ h.re_pos.le hre 2]
  exact lt_of_pow_lt_pow_left₀ 2 h.pos.le hsq

private theorem rightCap_principal_angle {L z : ℂ} (h : UpperFixed L)
    (hz : z ∈ upperDisk L) (hre : L.re ≤ z.re) :
    -(Real.pi / 2) ≤ (Complex.log (z - L)).im ∧ (Complex.log (z - L)).im ≤ 0 := by
  rw [Complex.log_im]
  have h₁ := Complex.abs_arg_le_pi_div_two_iff.mpr
    (show 0 ≤ (z - L).re by rw [Complex.sub_re]; linarith)
  have h₂ := Complex.arg_neg_iff.mpr
    (show (z - L).im < 0 by rw [Complex.sub_im]; linarith [rightCap_im_lt h hz hre])
  exact ⟨(abs_le.mp h₁).1, h₂.le⟩

private theorem rightCap_principal_lift {L z : ℂ} (hz : z ∈ upperDisk L) :
    (z, Complex.log (z - L)) ∈ validLogLift L := by
  have hr : ‖z‖ < ‖L‖ := hz.1
  have hn : z - L ≠ 0 := sub_ne_zero.mpr (fun h => (lt_irrefl ‖L‖) (h ▸ hr))
  exact ⟨hz.2, Complex.exp_log hn⟩

private theorem rightCap_after_first_step {L z : ℂ} (h : UpperFixed L)
    (hz : z ∈ upperDisk L) (hre : L.re ≤ z.re) :
    ((logLiftStep L) (z, Complex.log (z - L))).2.im < -(Real.pi / 2) := by
  let p := (z, Complex.log (z - L))
  have hp := rightCap_principal_lift hz
  have hnext := logLiftStep_maps h hp
  have ha := (logLiftStep_im_decreases h hp.1).trans_le (rightCap_principal_angle h hz hre).2
  have hlog : (Complex.log z).re < L.re := by
    have hpos : 0 < ‖z‖ := (abs_pos.mpr (ne_of_gt (show 0 < z.im from hz.2))).trans_le
      (Complex.abs_im_le_norm z)
    have hn : ‖z‖ < ‖L‖ := hz.1
    calc
      (Complex.log z).re = Real.log ‖z‖ := Complex.log_re _
      _ < Real.log ‖L‖ := Real.log_lt_log hpos hn
      _ = L.re := (Complex.log_re L).symm.trans (congrArg Complex.re h.log_fixed)
  change ((logLiftStep L) p).2.im < -(Real.pi / 2)
  by_contra! hArg
  have hcos : 0 ≤ Real.cos ((logLiftStep L p).2).im :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le hArg (by linarith [ha, Real.pi_pos])
  have hpos : 0 ≤ (Complex.exp ((logLiftStep L p).2)).re := by
    rw [Complex.exp_re]
    exact mul_nonneg (Real.exp_pos _).le hcos
  rw [hnext.2, Complex.sub_re] at hpos
  exact (not_lt_of_ge hpos) (sub_neg.mpr hlog)

private theorem rightCap_late_angle {L z : ℂ} (h : UpperFixed L)
    (hz : z ∈ upperDisk L) (hre : L.re ≤ z.re) {n : ℕ} (hn : 0 < n) :
    ((logLiftStep L)^[n] (z, Complex.log (z - L))).2.im < -(Real.pi / 2) := by
  have he := logLiftStep_im_antitone (p := (z, Complex.log (z - L))) h hz.2 hn
  exact he.trans_lt (by simpa only [Function.iterate_one] using rightCap_after_first_step h hz hre)

/-- The principal lifted cylinder is injective on the upper right portion of the norm disk. -/
theorem AngularLift.liftedCylinder_injOn_cap {L : ℂ} {χ g : ℂ → ℂ} (h : AngularLift L χ g) :
    InjOn (fun z => liftedCylinder L g z (Complex.log (z - L)))
      {z | z ∈ upperDisk L ∧ L.re ≤ z.re} := by
  intro z hz w hw he
  have hp := rightCap_principal_lift hz.1
  have hq := rightCap_principal_lift hw.1
  rcases h.liftedCylinder_eq_orbits hp.1 hq.1 hp.2 hq.2 he with ⟨n, hn⟩ | ⟨n, hn⟩
  · by_cases hzero : n = 0
    · exact congrArg Prod.fst (by simpa only [hzero, Function.iterate_zero_apply] using hn :
        (z, Complex.log (z - L)) = (w, Complex.log (w - L)))
    · have hlt := rightCap_late_angle h.toUpperFixed hz.1 hz.2 (Nat.pos_of_ne_zero hzero)
      rw [hn] at hlt
      exact ((not_lt_of_ge (rightCap_principal_angle h.toUpperFixed hw.1 hw.2).1) hlt).elim
  · by_cases hzero : n = 0
    · exact (congrArg Prod.fst (by simpa only [hzero, Function.iterate_zero_apply] using hn :
        (w, Complex.log (w - L)) = (z, Complex.log (z - L)))).symm
    · have hlt := rightCap_late_angle h.toUpperFixed hw.1 hw.2 (Nat.pos_of_ne_zero hzero)
      rw [hn] at hlt
      exact ((not_lt_of_ge (rightCap_principal_angle h.toUpperFixed hz.1 hz.2).1) hlt).elim

/-- A lift at height above π with angle below the cap angles cannot meet the cap image. -/
theorem AngularLift.liftedCylinder_ne_cap {L z t w : ℂ} {χ g : ℂ → ℂ}
    (h : AngularLift L χ g) (hz : Real.pi < z.im) (ht : t.im < -(Real.pi / 2))
    (htExp : Complex.exp t = z - L) (hw : w ∈ upperDisk L) (hre : L.re ≤ w.re) :
    liftedCylinder L g z t ≠ liftedCylinder L g w (Complex.log (w - L)) := by
  intro he
  have hzU : z ∈ upperPlane := Real.pi_pos.trans hz
  have hq := rightCap_principal_lift hw
  rcases h.liftedCylinder_eq_orbits hzU hq.1 htExp hq.2 he with ⟨n, hn⟩ | ⟨n, hn⟩
  · have ha := logLiftStep_im_antitone (p := (z, t)) h.toUpperFixed hzU (Nat.zero_le n)
    simp only [hn, Function.iterate_zero_apply] at ha
    exact (not_lt_of_ge ((rightCap_principal_angle h.toUpperFixed hw hre).1.trans ha)) ht
  · have hn' := congrArg Prod.fst hn
    rw [logLiftStep_iterate_fst] at hn'
    change Complex.log^[n] w = z at hn'
    cases n with
    | zero =>
      rw [Function.iterate_zero_apply] at hn'
      have him := rightCap_im_lt h.toUpperFixed hw hre
      rw [hn'] at him
      linarith [h.lt, Real.pi_pos]
    | succ n =>
      rw [Function.iterate_succ_apply'] at hn'
      have him := log_im_lt_pi_of_mem_upperPlane (log_mapsTo_upperPlane.iterate n hw.2)
      rw [hn'] at him
      exact (not_lt_of_ge him.le) hz

/-- Subtracting one full turn from the principal lift gives an omitted value above height π. -/
theorem AngularLift.shiftedLogCylinder_ne_cap {L z w : ℂ} {χ g : ℂ → ℂ}
    (h : AngularLift L χ g) (hz : Real.pi < z.im) (hw : w ∈ upperDisk L) (hre : L.re ≤ w.re) :
    liftedCylinder L g z (Complex.log (z - L) - 2 * (Real.pi : ℂ) * I) ≠
      liftedCylinder L g w (Complex.log (w - L)) := by
  have hne : z - L ≠ 0 := sub_ne_zero.mpr (fun e => by
    rw [e] at hz
    linarith [h.lt, Real.pi_pos])
  apply h.liftedCylinder_ne_cap hz _ _ hw hre
  · rw [Complex.sub_im, Complex.log_im]
    have he : (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi := by
      simp [Complex.mul_im, Complex.mul_re]
    rw [he]
    linarith [Complex.arg_le_pi (z - L), Real.pi_pos]
  · rw [Complex.exp_sub, Complex.exp_log hne, Complex.exp_two_pi_mul_I, div_one]

end

end FiniteJulia
