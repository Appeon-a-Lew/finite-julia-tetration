import FiniteJulia.Strip.StripLinearization
import FiniteJulia.Strip.StripSlices

open Complex Filter Metric Set Topology

namespace FiniteJulia

noncomputable section

/-- The frequency that turns the straightened period into one full turn. -/
def stripGamma (L : ℂ) : ℂ := 2 * (Real.pi : ℂ) * I / stripPeriod L

/-- The corrected logarithm in the straightened strip coordinate. -/
def straightLog (g : ℂ → ℂ) (u : ℂ) : ℂ := u + g (exp u)

theorem UpperFixed.stripGamma_re_pos {L : ℂ} (h : UpperFixed L) : 0 < (stripGamma L).re := by
  have hi : (stripPeriod L).im = stripWidth L := by simp [stripPeriod, Complex.mul_im]
  have hne : stripPeriod L ≠ 0 := by
    intro he
    rw [he, Complex.zero_im] at hi
    exact h.stripWidth_pos.ne' hi.symm
  have hre : (2 * (Real.pi : ℂ) * I).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
  have him : (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi := by simp [Complex.mul_re, Complex.mul_im]
  rw [stripGamma, Complex.div_re, hi, hre, him, zero_mul, zero_div, zero_add]
  exact div_pos (mul_pos Real.two_pi_pos h.stripWidth_pos) (normSq_pos.mpr hne)

private theorem exp_tail {Q : ℂ → Prop} (hQ : ∀ᶠ t in 𝓝 (0 : ℂ), Q t) :
    ∃ c : ℝ, ∀ z : ℂ, z.re < c → Q (exp z) := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hQ
  refine ⟨Real.log r, fun z hz => hb ?_⟩
  rw [mem_ball_zero_iff, norm_exp]
  exact (Real.lt_log_iff_exp_lt hr).mp hz

/-- Both errors tend uniformly to zero as the real part tends to minus infinity,
with no restriction on the imaginary part. -/
theorem straightLog_tail {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ∀ z : ℂ, z.re < c → AnalyticAt ℂ (straightLog g) z ∧
      ‖straightLog g z - z‖ < ε ∧ ‖deriv (straightLog g) z - 1‖ < ε := by
  have hgnear : ∀ᶠ t in 𝓝 (0 : ℂ), ‖g t‖ < ε :=
    hg.continuousAt.norm.eventually_lt continuousAt_const (by simpa only [hg₀, norm_zero] using hε)
  have hdcont : ContinuousAt (fun t : ℂ => deriv g t * t) 0 :=
    hg.deriv.continuousAt.mul continuousAt_id
  have hdnear : ∀ᶠ t in 𝓝 (0 : ℂ), ‖deriv g t * t‖ < ε :=
    hdcont.norm.eventually_lt continuousAt_const (by simpa only [mul_zero, norm_zero] using hε)
  obtain ⟨c, hc⟩ := exp_tail (hg.eventually_analyticAt.and (hgnear.and hdnear))
  refine ⟨c, fun z hz => ?_⟩
  obtain ⟨hgz, hsmall, hdsmall⟩ := hc z hz
  have hder : HasDerivAt (straightLog g) (1 + deriv g (exp z) * exp z) z :=
    (hasDerivAt_id z).add (hgz.differentiableAt.hasDerivAt.comp z (Complex.hasDerivAt_exp z))
  refine ⟨analyticAt_id.fun_add (hgz.comp analyticAt_cexp), ?_, ?_⟩
  · simpa [straightLog] using hsmall
  · simpa [hder.deriv] using hdsmall

private theorem straightLog_re_error {L : ℂ} {g : ℂ → ℂ} {z : ℂ}
    (hz₀ : 0 ≤ z.im) (hz₁ : z.im ≤ stripWidth L) (hclose : ‖straightLog g z - z‖ ≤ 1) :
    |(stripGamma L * straightLog g z).re - (stripGamma L).re * z.re| ≤
      |(stripGamma L).im| * stripWidth L + ‖stripGamma L‖ := by
  let Γ := stripGamma L
  let e := straightLog g z - z
  have he : (Γ * straightLog g z).re - Γ.re * z.re = -(Γ.im * z.im) + (Γ * e).re := by
    simp [e, mul_sub, Complex.sub_re, Complex.mul_re]
    ring
  have him : |-(Γ.im * z.im)| ≤ |Γ.im| * stripWidth L := by
    rw [abs_neg, abs_mul, abs_of_nonneg hz₀]
    exact mul_le_mul_of_nonneg_left hz₁ (abs_nonneg _)
  have herr : |(Γ * e).re| ≤ ‖Γ‖ :=
    (abs_re_le_norm _).trans (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hclose)
  rw [show stripGamma L = Γ from rfl, he]
  exact (abs_add_le _ _).trans (add_le_add him herr)

theorem UpperFixed.straightLog_re_lt {L : ℂ} (h : UpperFixed L) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 0) (t : ℝ) :
    ∃ c : ℝ, ∀ z : ℂ, z.re < c → 0 ≤ z.im → z.im ≤ stripWidth L →
      (stripGamma L * straightLog g z).re < t := by
  obtain ⟨d, hd⟩ := straightLog_tail hg hg₀ zero_lt_one
  let Γ := stripGamma L
  let B := |Γ.im| * stripWidth L + ‖Γ‖
  refine ⟨min d ((t - B) / Γ.re), fun z hz hz₀ hz₁ => ?_⟩
  have hbound := (abs_le.mp (straightLog_re_error hz₀ hz₁
    (hd z (hz.trans_le (min_le_left _ _))).2.1.le)).2
  have hlinear := (lt_div_iff₀ h.stripGamma_re_pos).mp (hz.trans_le (min_le_right _ _))
  change z.re * Γ.re < t - B at hlinear
  change (Γ * straightLog g z).re - Γ.re * z.re ≤ B at hbound
  linarith only [hlinear, hbound]

theorem UpperFixed.straightLog_levels {L : ℂ} (h : UpperFixed L) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 0) (c₀ : ℝ) :
    ∃ c t : ℝ, c < c₀ ∧ StripLevels L (fun u => stripGamma L * straightLog g u) c t ∧
      ∀ z : ℂ, z.re ≤ c → AnalyticAt ℂ (straightLog g) z ∧
        ‖deriv (straightLog g) z - 1‖ < 1 / 2 := by
  let Γ := stripGamma L
  let F (z : ℂ) := Γ * straightLog g z
  have hΓ : 0 < Γ.re := h.stripGamma_re_pos
  have hΓnorm : 0 < ‖Γ‖ := hΓ.trans_le (re_le_norm _)
  let ε := min (1 / 2 : ℝ) (Γ.re / (2 * ‖Γ‖))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨d, hd⟩ := straightLog_tail hg hg₀ hε
  let c := min c₀ d - 1
  have hc₀ : c < c₀ := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  have hcd : c < d := (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
  have htail (z : ℂ) (hz : z.re ≤ c) := hd z (hz.trans_lt hcd)
  have hsmall (z : ℂ) (hz : z.re ≤ c) : ‖deriv (straightLog g) z - 1‖ < 1 / 2 :=
    (htail z hz).2.2.trans_le (min_le_left _ _)
  let B := |Γ.im| * stripWidth L + ‖Γ‖
  refine ⟨c, Γ.re * c - B, hc₀, ?_, fun z hz => ⟨(htail z hz).1, hsmall z hz⟩⟩
  have hZF (z : ℂ) (hz : z.re ≤ c) : AnalyticAt ℂ F z :=
    analyticAt_const.fun_mul (htail z hz).1
  refine ⟨fun x y hx _ _ => hZF _ (by simpa only [atHeight_re] using hx), ?_, ?_, ?_⟩
  · intro x y hx _ _
    let z := atHeight x y
    have hz : z.re ≤ c := by simpa only [z, atHeight_re] using hx
    have hdiff : HasDerivAt F (Γ * deriv (straightLog g) z) z :=
      ((htail z hz).1.differentiableAt.hasDerivAt).const_mul Γ
    have herr : ‖Γ * (deriv (straightLog g) z - 1)‖ < Γ.re / 2 := by
      have hclose := (htail z hz).2.2.trans_le (min_le_right _ _)
      have hprod := (lt_div_iff₀ (mul_pos zero_lt_two hΓnorm)).mp hclose
      rw [norm_mul]
      nlinarith only [hprod]
    have hreal := (abs_re_le_norm _).trans_lt herr
    rw [mul_sub, Complex.sub_re, mul_one] at hreal
    change 0 < (deriv F z).re
    rw [hdiff.deriv]
    linarith only [(abs_lt.mp hreal).1, hΓ]
  · intro y hy₀ hy₁
    let z := atHeight c y
    have hz : z.re ≤ c := by simp [z]
    have hnorm : ‖straightLog g z - z‖ ≤ 1 :=
      (htail z hz).2.1.le.trans ((min_le_left _ _).trans (by norm_num))
    have hreal := (abs_le.mp (straightLog_re_error
      (by simpa only [z, atHeight_im] using hy₀) (by simpa only [z, atHeight_im] using hy₁)
      hnorm)).1
    change -B ≤ (F z).re - Γ.re * z.re at hreal
    rw [show z.re = c by simp [z]] at hreal
    change Γ.re * c - B ≤ (F z).re
    linarith only [hreal]
  · intro y hy₀ hy₁
    apply tendsto_atBot.mpr
    intro t
    obtain ⟨a, ha⟩ := h.straightLog_re_lt hg hg₀ t
    filter_upwards [eventually_lt_atBot a] with x hx
    exact (ha (atHeight x y) (by simpa only [atHeight_re] using hx)
      (by simpa only [atHeight_im] using hy₀) (by simpa only [atHeight_im] using hy₁)).le

/-- Far enough to the left, the principal logarithms of the derivatives add
across the seam. The equality holds on a neighborhood of each real seam point. -/
theorem UpperFixed.straightLog_log_deriv_seam {L : ℂ} (h : UpperFixed L) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 0) {c₀ : ℝ}
    (hstraight : ∀ x : ℝ, x < c₀ → ∀ᶠ w in 𝓝 (x : ℂ),
      straightLog g (w + (stripWidth L : ℂ) * I) =
        straightLog g (seamC L.im w) + stripPeriod L) :
    ∃ c : ℝ, ∀ x : ℝ, x < c → ∀ᶠ w in 𝓝 (x : ℂ),
      log (deriv (straightLog g) (w + (stripWidth L : ℂ) * I)) =
        log (deriv (straightLog g) (seamC L.im w)) + log (deriv (seamC L.im) w) := by
  let Z := straightLog g
  let J (w : ℂ) := w + (stripWidth L : ℂ) * I
  let E := seamC L.im
  obtain ⟨d, hd⟩ := straightLog_tail hg hg₀ (show (0 : ℝ) < 1 / 2 by norm_num)
  have hZ (z : ℂ) (hz : z.re < d) : AnalyticAt ℂ Z z ∧ 0 < (deriv Z z).re := by
    obtain ⟨ha, _, he⟩ := hd z hz
    refine ⟨ha, ?_⟩
    have hr := (abs_re_le_norm (deriv Z z - 1)).trans_lt he
    rw [Complex.sub_re, Complex.one_re] at hr
    linarith only [(abs_lt.mp hr).1]
  obtain ⟨a, ha⟩ := eventually_atBot.mp
    (h.seamT_sub_tendsto.eventually (gt_mem_nhds (lt_add_one L.re)))
  let c := min c₀ (min d (min a (d - (L.re + 1))))
  refine ⟨c, fun x hx => ?_⟩
  simp only [c, lt_min_iff] at hx
  have hJx : (J (x : ℂ)).re < d := by simpa [J, Complex.mul_re] using hx.2.1
  have hEx : (E (x : ℂ)).re < d := by
    have ht := ha x hx.2.2.1.le
    change seamT L.im x - x < L.re + 1 at ht
    simp only [E, h.seamC_ofReal, Complex.ofReal_re]
    linarith only [ht, hx.2.2.2]
  have hE : AnalyticAt ℂ E (x : ℂ) := h.seamC_analyticAt x
  have hJ : Continuous J := continuous_id.add continuous_const
  have hJnear : ∀ᶠ w in 𝓝 (x : ℂ), (J w).re < d :=
    (continuous_re.comp hJ).continuousAt.eventually (gt_mem_nhds hJx)
  have hEnear : ∀ᶠ w in 𝓝 (x : ℂ), (E w).re < d :=
    (continuous_re.continuousAt.comp hE.continuousAt).eventually (gt_mem_nhds hEx)
  have hb : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  have hEpos : 0 < (deriv E (x : ℂ)).re := by
    simpa only [E, h.seamC_deriv_ofReal, Complex.ofReal_re] using seamT_deriv_pos h.pos hb x
  have hEslit : deriv E (x : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hEpos)
  have hEarg : (log (deriv E (x : ℂ))).im = 0 := h.seamAngle_ofReal x
  have hZEpos := (hZ (E (x : ℂ)) hEx).2
  have hZEslit : deriv Z (E (x : ℂ)) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hZEpos)
  have hDEnear : ∀ᶠ w in 𝓝 (x : ℂ), deriv E w ∈ slitPlane :=
    hE.deriv.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hEslit)
  let A (w : ℂ) := (log (deriv Z (E w))).im + (log (deriv E w)).im
  have hZlog : AnalyticAt ℂ (fun z => log (deriv Z z)) (E (x : ℂ)) :=
    (analyticAt_clog hZEslit).comp' (hZ _ hEx).1.deriv
  have hElog : AnalyticAt ℂ (fun w => log (deriv E w)) (x : ℂ) :=
    (analyticAt_clog hEslit).comp' hE.deriv
  have hA : ContinuousAt A (x : ℂ) :=
    (continuous_im.continuousAt.comp (hZlog.comp hE).continuousAt).add
      (continuous_im.continuousAt.comp hElog.continuousAt)
  have hA₀ : -Real.pi < A (x : ℂ) := by
    simp only [A, hEarg, add_zero]
    exact Complex.neg_pi_lt_log_im _
  have hA₁ : A (x : ℂ) < Real.pi := by
    simp only [A, hEarg, add_zero]
    rw [Complex.log_im]
    exact Complex.arg_lt_pi_iff.mpr (Or.inl hZEpos.le)
  have hAnear : ∀ᶠ w in 𝓝 (x : ℂ), -Real.pi < A w ∧ A w < Real.pi :=
    (continuousAt_const.eventually_lt hA hA₀).and
      (hA.eventually_lt continuousAt_const hA₁)
  have heq : (fun w => Z (J w)) =ᶠ[𝓝 (x : ℂ)] (fun w => Z (E w) + stripPeriod L) :=
    hstraight x hx.1
  filter_upwards [heq.eventuallyEq_nhds, hJnear, hEnear, hE.eventually_analyticAt,
    hDEnear, hAnear] with w hwEq hwJ hwE hwEa hwEd hwA
  have hD1 : HasDerivAt (fun t => Z (J t)) (deriv Z (J w)) w := by
    simpa only [mul_one] using
      ((hZ _ hwJ).1.differentiableAt.hasDerivAt.comp w ((hasDerivAt_id w).add_const _))
  have hD2 : HasDerivAt (fun t => Z (E t) + stripPeriod L)
      (deriv Z (E w) * deriv E w) w :=
    ((hZ _ hwE).1.differentiableAt.hasDerivAt.comp w hwEa.differentiableAt.hasDerivAt).add_const _
  change log (deriv Z (J w)) = log (deriv Z (E w)) + log (deriv E w)
  rw [← hD1.deriv, hwEq.deriv_eq, hD2.deriv]
  have hZn : deriv Z (E w) ≠ 0 := slitPlane_ne_zero
    (mem_slitPlane_iff.mpr (Or.inl (hZ _ hwE).2))
  apply Complex.log_mul hZn (slitPlane_ne_zero hwEd)
  simpa only [mem_Ioc, ← Complex.log_im] using And.intro hwA.1 hwA.2.le

end

end FiniteJulia
