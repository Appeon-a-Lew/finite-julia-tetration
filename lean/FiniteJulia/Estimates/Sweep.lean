import FiniteJulia.Estimates.Cut

open Filter Set
open scoped Topology

namespace FiniteJulia

/-- The horizontal segments from a vertical line to the given curve. -/
def sweep (a b : ℝ) (γ : ℝ → ℂ) (z : ℂ) : Prop :=
  ∃ y : ℝ, |y| < b ∧ z.im = (γ y).im ∧ z.re ∈ uIcc a (γ y).re

def sweptCap (L : ℂ) (ε : ℝ) : Set ℂ :=
  {z | sweep L.re L.im (seam L ε) z ∨ sweep L.re L.im (Complex.exp ∘ seam L ε) z}

theorem seam_mem_sweptCap {L : ℂ} (ε : ℝ) {y : ℝ} (hy : |y| < L.im) :
    seam L ε y ∈ sweptCap L ε :=
  Or.inl ⟨y, hy, rfl, right_mem_uIcc⟩

theorem seam_exp_mem_sweptCap {L : ℂ} (ε : ℝ) {y : ℝ} (hy : |y| < L.im) :
    Complex.exp (seam L ε y) ∈ sweptCap L ε :=
  Or.inr ⟨y, hy, rfl, right_mem_uIcc⟩

def betweenSides (L : ℂ) (ε : ℝ) (x : ℂ) : Prop :=
  |x.im| < L.im ∧
    (∀ y : ℝ, |y| < L.im → x.im = (seam L ε y).im → (seam L ε y).re < x.re) ∧
    (∀ y : ℝ, |y| < L.im →
      x.im = (Complex.exp (seam L ε y)).im → x.re < (Complex.exp (seam L ε y)).re)

private theorem continuous_seam (L : ℂ) (ε : ℝ) : Continuous (seam L ε) := by
  unfold seam
  fun_prop

private theorem seam_real_lower {L : ℂ} {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) :
    L.re - ε ≤ (seam L ε y).re := by
  rw [seam_re]
  linarith [mul_nonneg hε (div_nonneg (sq_nonneg y) (sq_nonneg L.im))]

private theorem exp_re_fixedPoint_norm {L : ℂ} (hL : Complex.exp L = L) :
    Real.exp L.re = ‖L‖ :=
  (Complex.norm_exp L).symm.trans (congrArg norm hL)

private theorem im_sq_lt {s b : ℝ} (h : |s| < b) : s ^ 2 < b ^ 2 := by
  rw [← sq_abs s]
  exact pow_lt_pow_left₀ h (abs_nonneg s) (by decide)

private theorem norm_lt_of_horizontal_segment {L t z : ℂ}
    (ha : 0 ≤ L.re) (ht : 0 ≤ t.re) (him : z.im = t.im)
    (hz : z.re ∈ uIcc L.re t.re) (htnorm : ‖t‖ < ‖L‖) (htim : |t.im| < L.im) :
    ‖z‖ < ‖L‖ := by
  have hzSq := Complex.sq_norm_sub_sq_re z
  rw [him] at hzSq
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg L)
  rcases mem_uIcc.mp hz with h | h
  · linarith [pow_le_pow_left₀ (ha.trans h.1) h.2 2,
      pow_lt_pow_left₀ htnorm (norm_nonneg t) (by decide : 2 ≠ 0),
      Complex.sq_norm_sub_sq_re t]
  · linarith [pow_le_pow_left₀ (ht.trans h.1) h.2 2,
      im_sq_lt htim, Complex.sq_norm_sub_sq_re L]

private theorem im_lt_of_norm_lt_of_re_ge {L x : ℂ} (ha : 0 ≤ L.re)
    (him : 0 < L.im) (hx : ‖x‖ < ‖L‖) (hre : L.re ≤ x.re) :
    |x.im| < L.im := by
  have h : x.im ^ 2 < L.im ^ 2 := by
    linarith [pow_lt_pow_left₀ hx (norm_nonneg x) (by decide : 2 ≠ 0),
      pow_le_pow_left₀ ha hre 2, Complex.sq_norm_sub_sq_re x, Complex.sq_norm_sub_sq_re L]
  rw [← sq_abs x.im] at h
  exact lt_of_pow_lt_pow_left₀ 2 him.le h

private theorem seam_exp_im_lt {L : ℂ} (hL : Complex.exp L = L) (him : 0 < L.im)
    (hpi : L.im < Real.pi / 2) {ε y : ℝ} (hε : 0 ≤ ε) (hy : |y| < L.im) :
    |(Complex.exp (seam L ε y)).im| < L.im := by
  have hb : -L.im ≤ L.im := by linarith
  have hm := seam_exp_im_strictMonoOn him hpi hε
  have hy' := abs_lt.mp hy
  have hyI : y ∈ Icc (-L.im) L.im := ⟨hy'.1.le, hy'.2.le⟩
  have hl := hm (left_mem_Icc.mpr hb) hyI hy'.1
  have hr := hm hyI (right_mem_Icc.mpr hb) hy'.2
  exact abs_lt.mpr ⟨by simpa [seam_exp_tip_neg hL him] using hl,
    by simpa [seam_exp_tip_pos hL him] using hr⟩

private theorem seam_exp_im_surj {L : ℂ} (hL : Complex.exp L = L) (him : 0 < L.im)
    {ε s : ℝ} (hs : |s| < L.im) :
    ∃ y : ℝ, |y| < L.im ∧ (Complex.exp (seam L ε y)).im = s := by
  have hγ := Complex.continuous_im.comp (Complex.continuous_exp.comp (continuous_seam L ε))
  have h₁ : (Complex.exp (seam L ε (-L.im))).im = -L.im :=
    by rw [seam_exp_tip_neg hL him, Complex.conj_im]
  have h₂ : (Complex.exp (seam L ε L.im)).im = L.im := by rw [seam_exp_tip_pos hL him]
  have hs' := abs_lt.mp hs
  have hrange : s ∈ Icc (Complex.exp (seam L ε (-L.im))).im
      (Complex.exp (seam L ε L.im)).im := by rw [h₁, h₂]; exact ⟨hs'.1.le, hs'.2.le⟩
  obtain ⟨y, hy, heq⟩ := intermediate_value_Icc (show -L.im ≤ L.im by linarith)
    hγ.continuousOn hrange
  change (Complex.exp (seam L ε y)).im = s at heq
  have hy₁ : -L.im < y := lt_of_le_of_ne hy.1 (by
    intro he; rw [← he, h₁] at heq; exact hs'.1.ne heq)
  have hy₂ : y < L.im := lt_of_le_of_ne hy.2 (by
    intro he; rw [he, h₂] at heq; exact hs'.2.ne heq.symm)
  exact ⟨y, abs_lt.mpr ⟨hy₁, hy₂⟩, heq⟩

private theorem sweptCap_point {L : ℂ} (hL : Complex.exp L = L) (him : 0 < L.im)
    (hpi : L.im < Real.pi / 2) {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε < L.re)
    (hside : ∀ y : ℝ, |y| < L.im → seam L ε y ∈ leftDomain L ∧
      ‖Complex.exp (seam L ε y)‖ < ‖L‖ ∧ L.re < (Complex.exp (seam L ε y)).re)
    {z : ℂ} (hz : z ∈ sweptCap L ε) :
    ‖z‖ < ‖L‖ ∧ |z.im| < L.im ∧ L.re - ε ≤ z.re ∧
      (z.re < L.re → ‖Complex.exp z‖ < ‖L‖ ∧ L.re < (Complex.exp z).re) := by
  have ha : 0 ≤ L.re := hε.trans hεa.le
  rcases hz with ⟨y, hy, hi, hr⟩ | ⟨y, hy, hi, hr⟩
  · obtain ⟨hleft, hnorm, hright⟩ := hside y hy
    have hz₁ : (seam L ε y).re ≤ z.re := by
      have hr' := hr
      rw [uIcc_comm, uIcc_of_le hleft.2.le] at hr'
      exact hr'.1
    have hzi : z.im = y := hi.trans (seam_im ..)
    refine ⟨norm_lt_of_horizontal_segment ha ((sub_nonneg.mpr hεa.le).trans
      (seam_real_lower hε y)) hi hr hleft.1 (by simpa using hy),
      hzi ▸ hy, (seam_real_lower hε y).trans hz₁, ?_⟩
    intro hzr
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_exp, ← exp_re_fixedPoint_norm hL]
      exact Real.exp_lt_exp.mpr hzr
    · have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.mp (hy.trans hpi))
      rw [Complex.exp_re, hzi]
      rw [Complex.exp_re, seam_im] at hright
      exact hright.trans_le (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz₁) hcos.le)
  · change z.im = (Complex.exp (seam L ε y)).im at hi
    change z.re ∈ uIcc L.re (Complex.exp (seam L ε y)).re at hr
    obtain ⟨_, hnorm, hright⟩ := hside y hy
    have hIm := seam_exp_im_lt hL him hpi hε hy
    have hz₁ : L.re ≤ z.re := by
      have hr' := hr
      rw [uIcc_of_le hright.le] at hr'
      exact hr'.1
    refine ⟨norm_lt_of_horizontal_segment ha (ha.trans hright.le) hi hr hnorm hIm,
      hi ▸ hIm, (sub_le_self _ hε).trans hz₁, fun h => (not_lt_of_ge hz₁ h).elim⟩

/-- The swept cap is in the open norm ball between the tip heights. Its left
portion maps under the exponential into the ball strictly to the right. -/
theorem sweptCap_eventually {L : ℂ} (hL : Complex.exp L = L) (him : 0 < L.im)
    (hpi : L.im < Real.pi / 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ sweptCap L ε, ‖z‖ < ‖L‖ ∧ |z.im| < L.im ∧
      (z.re < L.re → ‖Complex.exp z‖ < ‖L‖ ∧ L.re < (Complex.exp z).re) := by
  filter_upwards [seam_eventually hL him hpi] with ε hε z hz
  obtain ⟨h₁, h₂, _, h₃⟩ := sweptCap_point hL him hpi hε.1.le hε.2.1 hε.2.2 hz
  exact ⟨h₁, h₂, h₃⟩

private def closedSweep (a b : ℝ) (γ : ℝ → ℂ) : Set ℂ :=
  {z | ∃ y ∈ Icc (-b) b, z.im = (γ y).im ∧ z.re ∈ uIcc a (γ y).re}

private def sweptCapClosed (L : ℂ) (ε : ℝ) : Set ℂ :=
  closedSweep L.re L.im (seam L ε) ∪ closedSweep L.re L.im (Complex.exp ∘ seam L ε)

private theorem closedSweep_isCompact {a b : ℝ} {γ : ℝ → ℂ} (hγ : Continuous γ) :
    IsCompact (closedSweep a b γ) := by
  let F (p : ℝ × ℝ) : ℂ := ⟨(1 - p.2) * a + p.2 * (γ p.1).re, (γ p.1).im⟩
  have hF : Continuous F := by
    exact Complex.equivRealProdCLM.symm.continuous.comp <|
      (((continuous_const.sub continuous_snd).mul continuous_const).add
        (continuous_snd.mul (Complex.continuous_re.comp (hγ.comp continuous_fst)))).prodMk
      (Complex.continuous_im.comp (hγ.comp continuous_fst))
  have hsegment (q : ℝ) : uIcc a q = (fun t : ℝ => (1 - t) * a + t * q) '' Icc 0 1 := by
    rw [← segment_eq_uIcc, segment_eq_image]
    rfl
  have hset : F '' (Icc (-b) b ×ˢ Icc 0 1) = closedSweep a b γ := by
    ext z
    constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      exact ⟨y, hy, rfl, (hsegment _).symm ▸ ⟨t, ht, rfl⟩⟩
    · rintro ⟨y, hy, him, hre⟩
      obtain ⟨t, ht, he⟩ := hsegment _ ▸ hre
      exact ⟨(y, t), ⟨hy, ht⟩, Complex.ext he him.symm⟩
  rw [← hset]
  exact (isCompact_Icc.prod isCompact_Icc).image hF

private theorem sweptCapClosed_isCompact (L : ℂ) (ε : ℝ) : IsCompact (sweptCapClosed L ε) :=
  (closedSweep_isCompact (continuous_seam L ε)).union
    (closedSweep_isCompact (Complex.continuous_exp.comp (continuous_seam L ε)))

private theorem sweptCap_subset_closed (L : ℂ) (ε : ℝ) : sweptCap L ε ⊆ sweptCapClosed L ε := by
  intro z hz
  rcases hz with ⟨y, hy, hi, hr⟩ | ⟨y, hy, hi, hr⟩
  · exact Or.inl ⟨y, abs_le.mp hy.le, hi, hr⟩
  · exact Or.inr ⟨y, abs_le.mp hy.le, hi, hr⟩

private theorem closure_sweptCap_subset_closed (L : ℂ) (ε : ℝ) :
    closure (sweptCap L ε) ⊆ sweptCapClosed L ε :=
  closure_minimal (sweptCap_subset_closed L ε) (sweptCapClosed_isCompact L ε).isClosed

theorem isCompact_closure_sweptCap (L : ℂ) (ε : ℝ) : IsCompact (closure (sweptCap L ε)) :=
  (sweptCapClosed_isCompact L ε).of_isClosed_subset isClosed_closure
    (closure_sweptCap_subset_closed L ε)

private theorem closedSweep_mem_or_tip {L : ℂ} {γ : ℝ → ℂ}
    (h₁ : γ (-L.im) = starRingEnd ℂ L) (h₂ : γ L.im = L) {z : ℂ}
    (hz : z ∈ closedSweep L.re L.im γ) :
    sweep L.re L.im γ z ∨ z = L ∨ z = starRingEnd ℂ L := by
  obtain ⟨y, hy, hi, hr⟩ := hz
  by_cases hy' : |y| < L.im
  · exact Or.inl ⟨y, hy', hi, hr⟩
  · have heq : |y| = L.im := le_antisymm (abs_le.mpr hy) (le_of_not_gt hy')
    by_cases hn : y < 0
    · have hy' : y = -L.im := by rw [abs_of_neg hn] at heq; linarith
      rw [hy', h₁] at hi hr
      exact Or.inr (Or.inr (Complex.ext (by simpa using hr) hi))
    · have hy' : y = L.im := by rwa [abs_of_nonneg (le_of_not_gt hn)] at heq
      rw [hy', h₂] at hi hr
      exact Or.inr (Or.inl (Complex.ext (by simpa using hr) hi))

/-- The endpoints are the only possible new points in the closure of the swept cap. -/
theorem closure_sweptCap_subset {L : ℂ} (hL : Complex.exp L = L) (him : 0 < L.im) (ε : ℝ) :
    closure (sweptCap L ε) ⊆ sweptCap L ε ∪ {L, starRingEnd ℂ L} := by
  intro z hz
  rcases closure_sweptCap_subset_closed L ε hz with h | h
  · rcases closedSweep_mem_or_tip (seam_tip_neg him ε) (seam_tip_pos him ε) h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (by simp [h])
    · exact Or.inr (by simp [h])
  · rcases closedSweep_mem_or_tip (seam_exp_tip_neg hL him ε) (seam_exp_tip_pos hL him ε)
      h with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (by simp [h])
    · exact Or.inr (by simp [h])

private theorem exp_inj_of_norm_lt_half_pi {z w : ℂ} (hz : ‖z‖ < Real.pi / 2)
    (hw : ‖w‖ < Real.pi / 2) (h : Complex.exp z = Complex.exp w) : z = w := by
  have hz' := abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt hz)
  have hw' := abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt hw)
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hz'.1, Real.pi_pos])
    (by linarith [hz'.2, Real.pi_pos]) (by linarith [hw'.1, Real.pi_pos])
    (by linarith [hw'.2, Real.pi_pos]) h

private theorem exp_notMem_sweep_closed {L x : ℂ} (hL : Complex.exp L = L)
    (hR : ‖L‖ < Real.pi / 2) (hx : ‖x‖ < ‖L‖) (hxr : L.re ≤ x.re)
    {γ : ℝ → ℂ} (h₁ : γ (-L.im) = starRingEnd ℂ L) (h₂ : γ L.im = L)
    (hγ : ∀ z, sweep L.re L.im γ z → ‖z‖ < ‖L‖) :
    Complex.exp x ∉ closedSweep L.re L.im γ := by
  intro h
  rcases closedSweep_mem_or_tip h₁ h₂ h with hs | he | he
  · have hnorm := hγ _ hs
    rw [Complex.norm_exp, ← exp_re_fixedPoint_norm hL] at hnorm
    exact (not_lt_of_ge hxr) (Real.exp_lt_exp.mp hnorm)
  · have heq := exp_inj_of_norm_lt_half_pi (hx.trans hR) hR (he.trans hL.symm)
    exact (lt_irrefl ‖L‖) (by simpa only [heq] using hx)
  · have hconj : Complex.exp (starRingEnd ℂ L) = starRingEnd ℂ L := by
      rw [Complex.exp_conj, hL]
    have hnorm : ‖starRingEnd ℂ L‖ < Real.pi / 2 := by rwa [Complex.norm_conj]
    have heq := exp_inj_of_norm_lt_half_pi (hx.trans hR) hnorm (he.trans hconj.symm)
    exact (lt_irrefl ‖L‖) (by simpa only [heq, Complex.norm_conj] using hx)

/-- Points in the right portion of the open norm ball have neighborhoods
between the two sides of the cap, disjoint from its image and inverse image
under the exponential map. -/
theorem sweptCap_near_right {L x : ℂ} (hL : Complex.exp L = L)
    (him : 0 < L.im) (hpi : L.im < Real.pi / 2) (hx : ‖x‖ < ‖L‖) (hxr : L.re ≤ x.re) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝 x,
      betweenSides L ε w ∧ w ∈ sweptCap L ε ∧ Complex.exp w ∉ sweptCap L ε ∧
      (∀ z ∈ sweptCap L ε, Complex.exp z ≠ w) := by
  obtain ⟨ha, _, hR⟩ := fixedPoint_bounds hL him hpi
  have hxi := im_lt_of_norm_lt_of_re_ge ha.le him hx hxr
  have hcont : Continuous (fun t : ℝ => Real.exp (L.re - t)) := by fun_prop
  have hεx : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖x‖ < Real.exp (L.re - ε) :=
    continuousAt_const.eventually_lt hcont.continuousAt
      (by simpa only [sub_zero, exp_re_fixedPoint_norm hL] using hx)
  filter_upwards [seam_eventually hL him hpi, hεx.filter_mono nhdsWithin_le_nhds] with ε hε hεx
  obtain ⟨hεpos, hεa, hside⟩ := hε
  have hop : IsOpen ((sweptCapClosed L ε)ᶜ) :=
    (sweptCapClosed_isCompact L ε).isClosed.isOpen_compl
  have hexp₁ := exp_notMem_sweep_closed hL hR hx hxr (seam_tip_neg him ε) (seam_tip_pos him ε)
    (fun _ hz => (sweptCap_point hL him hpi hεpos.le hεa hside (Or.inl hz)).1)
  have hexp₂ := exp_notMem_sweep_closed hL hR hx hxr (seam_exp_tip_neg hL him ε)
    (seam_exp_tip_pos hL him ε)
    (fun _ hz => (sweptCap_point hL him hpi hεpos.le hεa hside (Or.inr hz)).1)
  have hexp := Complex.continuous_exp.continuousAt.eventually_mem
    (hop.mem_nhds (show Complex.exp x ∈ _ from fun h => h.elim hexp₁ hexp₂))
  have habs : ∀ᶠ w in 𝓝 x, |w.im| < L.im :=
    Complex.continuous_im.abs.continuousAt.eventually_lt continuousAt_const hxi
  have hleft : Continuous (fun w : ℂ => (seam L ε w.im).re) :=
    Complex.continuous_re.comp ((continuous_seam L ε).comp Complex.continuous_im)
  have hre : ∀ᶠ w in 𝓝 x, (seam L ε w.im).re < w.re :=
    hleft.continuousAt.eventually_lt Complex.continuous_re.continuousAt
      ((hside x.im hxi).1.2.trans_le hxr)
  have hnorm : ∀ᶠ w in 𝓝 x, ‖w‖ < Real.exp (L.re - ε) :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hεx
  filter_upwards [hexp, habs, hre, hnorm] with w hwExp hwIm hwLeft hwNorm
  have hwRight (y : ℝ) (hy : |y| < L.im) (hi : w.im = (Complex.exp (seam L ε y)).im) :
      w.re < (Complex.exp (seam L ε y)).re := by
    have hγnorm : ‖w‖ < ‖Complex.exp (seam L ε y)‖ := by
      rw [Complex.norm_exp]
      exact hwNorm.trans_le (Real.exp_le_exp.mpr (seam_real_lower hεpos.le y))
    have hsq : w.re ^ 2 < (Complex.exp (seam L ε y)).re ^ 2 := by
      have h := Complex.sq_norm_sub_sq_re w
      rw [hi] at h
      linarith [h, Complex.sq_norm_sub_sq_re (Complex.exp (seam L ε y)),
        pow_lt_pow_left₀ hγnorm (norm_nonneg w) (by decide : 2 ≠ 0)]
    exact lt_of_pow_lt_pow_left₀ 2 (ha.le.trans (hside y hy).2.2.le) hsq
  refine ⟨⟨hwIm, ?_, hwRight⟩, ?_, ?_, ?_⟩
  · intro y _ hi
    rw [seam_im] at hi
    rwa [← hi]
  · by_cases hw : w.re ≤ L.re
    · exact Or.inl ⟨w.im, hwIm, (seam_im ..).symm, mem_uIcc_of_ge hwLeft.le hw⟩
    · obtain ⟨y, hy, hi⟩ := seam_exp_im_surj (ε := ε) hL him hwIm
      exact Or.inr ⟨y, hy, hi.symm, mem_uIcc_of_le (le_of_not_ge hw) (hwRight y hy hi.symm).le⟩
  · exact fun hz => hwExp (sweptCap_subset_closed L ε hz)
  · intro z hz heq
    have hLower := (sweptCap_point hL him hpi hεpos.le hεa hside hz).2.2.1
    rw [← heq, Complex.norm_exp] at hwNorm
    exact (not_lt_of_ge (Real.exp_le_exp.mpr hLower)) hwNorm

theorem sweptCap_near_one {L : ℂ} (hL : Complex.exp L = L) (him : 0 < L.im)
    (hpi : L.im < Real.pi / 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝 (1 : ℂ),
      betweenSides L ε w ∧ w ∈ sweptCap L ε ∧ Complex.exp w ∉ sweptCap L ε ∧
      (∀ z ∈ sweptCap L ε, Complex.exp z ≠ w) := by
  obtain ⟨ha, hacos, _⟩ := fixedPoint_bounds hL him hpi
  apply sweptCap_near_right hL him hpi
  · rw [norm_one, ← exp_re_fixedPoint_norm hL]
    exact Real.one_lt_exp_iff.mpr ha
  · simpa only [Complex.one_re] using hacos.le.trans (Real.cos_le_one _)

end FiniteJulia
