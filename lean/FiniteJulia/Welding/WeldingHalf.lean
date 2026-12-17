import FiniteJulia.Welding.WeldingLift

/-! Analytic germs and boundary values for the two half-plane welding charts. -/

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

private theorem welding_unit_im_pos {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    0 < (weldingUnit δ).im := by
  rw [weldingUnit_im]
  exact Real.sin_pos_of_pos_of_lt_pi hδ hπ

private theorem welding_conj_im_neg {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    (conj (weldingUnit δ)).im < 0 := by
  rw [conj_im]
  exact neg_lt_zero.mpr (welding_unit_im_pos hδ hπ)

private theorem welding_conj_sq_ne_one {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    conj (weldingUnit δ) ^ 2 ≠ 1 := by
  intro h
  have hi := welding_conj_im_neg hδ hπ
  rcases sq_eq_one_iff.mp h with h | h
  · rw [h, one_im] at hi
    exact (lt_irrefl _ hi)
  · rw [h, neg_im, one_im, neg_zero] at hi
    exact (lt_irrefl _ hi)

theorem weldingMobius_ne_conj {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {p : ℂ}
    (hp : 0 ≤ p.im) : weldingMobius δ p ≠ conj (weldingUnit δ) := by
  have hden : p - conj (weldingUnit δ) ≠ 0 := by
    intro hn
    rw [sub_eq_zero.mp hn] at hp
    exact (welding_conj_im_neg hδ hπ).not_ge hp
  intro he
  have he' := (div_eq_iff hden).mp he
  exact welding_conj_sq_ne_one hδ hπ (by linear_combination he')

private theorem welding_norm_le_one {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {p : ℂ}
    (hp : 0 ≤ p.im) : ‖weldingMobius δ p‖ ≤ 1 := by
  rcases hp.lt_or_eq with hp | hp
  · exact (weldingMobius_norm_lt_one hδ hπ hp).le
  · exact (weldingMobius_norm_eq_one hδ hπ hp.symm).le

private theorem log_upper_unique {a b : ℂ} (ha : 0 ≤ a.im ∧ a.im ≤ Real.pi)
    (hb : 0 ≤ b.im ∧ b.im ≤ Real.pi) (he : exp a = exp b) : a = b := by
  rw [← log_exp (by linarith [Real.pi_pos] : -Real.pi < a.im) ha.2,
    ← log_exp (by linarith [Real.pi_pos] : -Real.pi < b.im) hb.2, he]

private theorem log_lower_unique {a b : ℂ} (ha : -Real.pi ≤ a.im ∧ a.im ≤ 0)
    (hb : -Real.pi ≤ b.im ∧ b.im ≤ 0) (he : exp a = exp b) : a = b := by
  apply neg_injective
  apply log_upper_unique
  · simp only [neg_im]
    constructor <;> linarith [ha.1, ha.2]
  · simp only [neg_im]
    constructor <;> linarith [hb.1, hb.2]
  · rw [exp_neg, exp_neg, he]

private theorem log_re_of_exp_eq {q z : ℂ} (h : exp q = z) : q.re = Real.log ‖z‖ := by
  rw [← h, norm_exp, Real.log_exp]

private theorem upper_log_value {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {p : ℂ}
    (hp : 0 ≤ p.im) (hp₀ : p ≠ weldingUnit δ) (hn : ‖p‖ ≤ 1) :
    exp (weldingLogUpper δ p p) = weldingMobius δ p ∧
      0 ≤ (weldingLogUpper δ p p).im ∧ (weldingLogUpper δ p p).im ≤ Real.pi :=
  let he := (weldingMobius_logs hδ hπ hp hp₀).2.2.self_of_nhds
  ⟨he.1, he.2.2.1 hn⟩

private theorem lower_log_value {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {p : ℂ}
    (hp : 0 ≤ p.im) (hp₀ : p ≠ weldingUnit δ) (hn : 1 ≤ ‖p‖) :
    exp (weldingLogLower δ p p) = weldingMobius δ p ∧
      -Real.pi ≤ (weldingLogLower δ p p).im ∧ (weldingLogLower δ p p).im ≤ 0 :=
  let he := (weldingMobius_logs hδ hπ hp hp₀).2.2.self_of_nhds
  ⟨he.2.1, he.2.2.2 hn⟩

theorem upper_log_band {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {p : ℂ}
    (hp : 0 ≤ p.im) (hp₀ : p ≠ weldingUnit δ) (hn : ‖p‖ ≤ 1) :
    weldingLogUpper δ p p ∈ leftBand ∧ weldingLogUpper δ p p ≠ liftPole δ := by
  obtain ⟨he, hlo, hhi⟩ := upper_log_value hδ hπ hp hp₀ hn
  have hr := log_re_of_exp_eq he
  refine ⟨⟨hr ▸ Real.log_nonpos (norm_nonneg _) (welding_norm_le_one hδ hπ hp),
    by linarith [Real.pi_pos], hhi⟩, ?_⟩
  intro he'
  rw [he', liftPole, mul_I_im, neg_re, ofReal_re] at hlo
  linarith

theorem lower_log_band {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {p : ℂ}
    (hp : 0 ≤ p.im) (hp₀ : p ≠ weldingUnit δ) (hn : 1 ≤ ‖p‖) :
    weldingLogLower δ p p ∈ leftBand ∧ weldingLogLower δ p p ≠ liftPole δ := by
  obtain ⟨he, hlo, hhi⟩ := lower_log_value hδ hπ hp hp₀ hn
  have hr := log_re_of_exp_eq he
  refine ⟨⟨hr ▸ Real.log_nonpos (norm_nonneg _) (welding_norm_le_one hδ hπ hp),
    hlo, by linarith [Real.pi_pos]⟩, ?_⟩
  intro he'
  rw [he', liftPole, ← weldingUnit_conj] at he
  exact weldingMobius_ne_conj hδ hπ hp he.symm

/-- The two diagonal logarithms agree locally with their branches based at a
fixed point, on the respective sides of the seam. -/
theorem weldingLogs_diagonal {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {p : ℂ}
    (hp : 0 ≤ p.im) (hp₀ : p ≠ weldingUnit δ) :
    ∀ᶠ w in 𝓝 p, w ≠ weldingUnit δ ∧ (0 ≤ w.im →
      (‖w‖ ≤ 1 → weldingLogUpper δ w w = weldingLogUpper δ p w) ∧
      (1 ≤ ‖w‖ → weldingLogLower δ w w = weldingLogLower δ p w)) := by
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hp₀,
    (weldingMobius_logs hδ hπ hp hp₀).2.2] with w hw hlog
  refine ⟨hw, fun hwi => ⟨?_, ?_⟩⟩
  · intro hn
    obtain ⟨he, hband⟩ := upper_log_value hδ hπ hwi hw hn
    exact log_upper_unique hband (hlog.2.2.1 hn) (he.trans hlog.1.symm)
  · intro hn
    obtain ⟨he, hband⟩ := lower_log_value hδ hπ hwi hw hn
    exact log_lower_unique hband (hlog.2.2.2 hn) (he.trans hlog.2.1.symm)

namespace WeldingLift

variable {L : ℂ} {δ : ℝ} {Z : ℂ → ℂ} (h : WeldingLift L δ Z)
include h

theorem upper_germ {p : ℂ} (hp : 0 ≤ p.im) (hp₀ : p ≠ weldingUnit δ) (hn : ‖p‖ ≤ 1) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f p ∧ ∀ᶠ w in 𝓝 p,
      0 ≤ w.im → ‖w‖ ≤ 1 → liftUpper δ Z L w = f w := by
  obtain ⟨hq, hq₀⟩ := upper_log_band h.pos h.lt hp hp₀ hn
  obtain ⟨f, hf, he⟩ := h.hol _ hq hq₀
  have hu := (weldingMobius_logs h.pos h.lt hp hp₀).1
  refine ⟨f ∘ weldingLogUpper δ p, hf.comp hu, ?_⟩
  filter_upwards [hu.continuousAt.tendsto.eventually he,
    weldingLogs_diagonal h.pos h.lt hp hp₀] with w hw hwd hwi hnorm
  have heq := (hwd.2 hwi).1 hnorm
  have hr := (upper_log_band h.pos h.lt hwi hwd.1 hnorm).1.1
  rw [heq] at hr
  rw [liftUpper, if_neg hwd.1, heq]
  exact hw hr

theorem lower_germ {p : ℂ} (hp : 0 ≤ p.im) (hp₀ : p ≠ weldingUnit δ) (hn : 1 ≤ ‖p‖) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f p ∧ ∀ᶠ w in 𝓝 p,
      0 ≤ w.im → 1 ≤ ‖w‖ → liftLower δ Z L w = f w := by
  obtain ⟨hq, hq₀⟩ := lower_log_band h.pos h.lt hp hp₀ hn
  obtain ⟨f, hf, he⟩ := h.hol _ hq hq₀
  have hl := (weldingMobius_logs h.pos h.lt hp hp₀).2.1
  refine ⟨f ∘ weldingLogLower δ p, hf.comp hl, ?_⟩
  filter_upwards [hl.continuousAt.tendsto.eventually he,
    weldingLogs_diagonal h.pos h.lt hp hp₀] with w hw hwd hwi hnorm
  have heq := (hwd.2 hwi).2 hnorm
  have hr := (lower_log_band h.pos h.lt hwi hwd.1 hnorm).1.1
  rw [heq] at hr
  rw [liftLower, if_neg hwd.1, heq]
  exact hw hr

theorem upper_real {p : ℂ} (hp : p.im = 0) (hn : ‖p‖ ≤ 1) :
    (liftUpper δ Z L p).im = 0 := by
  have hp₀ : p ≠ weldingUnit δ := by
    rintro rfl
    exact (welding_unit_im_pos h.pos h.lt).ne' hp
  rw [liftUpper, if_neg hp₀]
  apply h.real _ (upper_log_band h.pos h.lt hp.ge hp₀ hn).1
  rw [log_re_of_exp_eq (upper_log_value h.pos h.lt hp.ge hp₀ hn).1,
    weldingMobius_norm_eq_one h.pos h.lt hp, Real.log_one]

theorem lower_real {p : ℂ} (hp : p.im = 0) (hn : 1 ≤ ‖p‖) :
    (liftLower δ Z L p).im = 0 := by
  have hp₀ : p ≠ weldingUnit δ := by
    rintro rfl
    exact (welding_unit_im_pos h.pos h.lt).ne' hp
  rw [liftLower, if_neg hp₀]
  apply h.real _ (lower_log_band h.pos h.lt hp.ge hp₀ hn).1
  rw [log_re_of_exp_eq (lower_log_value h.pos h.lt hp.ge hp₀ hn).1,
    weldingMobius_norm_eq_one h.pos h.lt hp, Real.log_one]

theorem upper_tip :
    ContinuousWithinAt (liftUpper δ Z L) {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 1} (weldingUnit δ) := by
  change Tendsto _ _ (𝓝 (liftUpper δ Z L (weldingUnit δ)))
  rw [liftUpper, if_pos rfl]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A, hA⟩ := h.tip ε hε
  have hu := welding_unit_im_pos h.pos h.lt
  have hm := (weldingMobius_analyticAt h.pos h.lt hu.le).continuousAt.tendsto
  have hz : ∀ᶠ w in 𝓝 (weldingUnit δ), ‖weldingMobius δ w‖ < Real.exp A := by
    have ht := (continuous_norm.continuousAt.tendsto.comp hm)
    rw [weldingMobius_at_unit, norm_zero] at ht
    exact ht.eventually (gt_mem_nhds (Real.exp_pos _))
  apply (eventually_nhdsWithin_iff.mpr ?_)
  filter_upwards [hz] with w hw hws
  by_cases hw₀ : w = weldingUnit δ
  · subst w
    simpa [liftUpper] using hε
  rw [liftUpper, if_neg hw₀, dist_eq_norm]
  apply hA _ (upper_log_band h.pos h.lt hws.1 hw₀ hws.2).1
  rw [log_re_of_exp_eq (upper_log_value h.pos h.lt hws.1 hw₀ hws.2).1]
  exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr
    ((weldingMobius_eq_zero_iff h.pos h.lt hws.1).not.mpr hw₀))).mpr hw

theorem lower_tip :
    ContinuousWithinAt (liftLower δ Z L) {w : ℂ | 0 ≤ w.im ∧ 1 ≤ ‖w‖} (weldingUnit δ) := by
  change Tendsto _ _ (𝓝 (liftLower δ Z L (weldingUnit δ)))
  rw [liftLower, if_pos rfl]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A, hA⟩ := h.tip ε hε
  have hu := welding_unit_im_pos h.pos h.lt
  have hm := (weldingMobius_analyticAt h.pos h.lt hu.le).continuousAt.tendsto
  have hz : ∀ᶠ w in 𝓝 (weldingUnit δ), ‖weldingMobius δ w‖ < Real.exp A := by
    have ht := (continuous_norm.continuousAt.tendsto.comp hm)
    rw [weldingMobius_at_unit, norm_zero] at ht
    exact ht.eventually (gt_mem_nhds (Real.exp_pos _))
  apply (eventually_nhdsWithin_iff.mpr ?_)
  filter_upwards [hz] with w hw hws
  by_cases hw₀ : w = weldingUnit δ
  · subst w
    simpa [liftLower] using hε
  rw [liftLower, if_neg hw₀, dist_eq_norm]
  apply hA _ (lower_log_band h.pos h.lt hws.1 hw₀ hws.2).1
  rw [log_re_of_exp_eq (lower_log_value h.pos h.lt hws.1 hw₀ hws.2).1]
  exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr
    ((weldingMobius_eq_zero_iff h.pos h.lt hws.1).not.mpr hw₀))).mpr hw

theorem upper_zero : liftUpper δ Z L 0 = 0 := by
  have h0 : (0 : ℂ) ≠ weldingUnit δ := by
    intro he
    have him := welding_unit_im_pos h.pos h.lt
    rw [← he, zero_im] at him
    exact lt_irrefl _ him
  rw [liftUpper, if_neg h0]
  obtain ⟨he, hb⟩ := upper_log_value h.pos h.lt (p := 0) (by simp) h0 (by simp)
  have hq : weldingLogUpper δ 0 0 = liftZero δ := by
    apply log_upper_unique hb
    · simpa only [liftZero, mul_I_im, ofReal_re] using ⟨h.pos.le, h.lt.le⟩
    · rw [he, weldingMobius_at_zero]
      rfl
  rw [hq, h.zero]

private theorem upper_log_openBand {p : ℂ} (hp : 0 < p.im) (hn : ‖p‖ < 1) :
    weldingLogUpper δ p p ∈ openUpperBand := by
  have hp₀ : p ≠ weldingUnit δ := by
    rintro rfl
    exact (lt_irrefl _) ((weldingUnit_norm δ).symm ▸ hn)
  obtain ⟨he, hl, hh⟩ := upper_log_value h.pos h.lt hp.le hp₀ hn.le
  have him : 0 < (weldingMobius δ p).im := by
    rw [weldingMobius_im]
    apply div_pos
    · exact mul_pos (Real.sin_pos_of_pos_of_lt_pi h.pos h.lt)
        (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hn (by decide)))
    · apply normSq_pos.mpr
      intro he'
      exact (welding_conj_im_neg h.pos h.lt).not_ge ((sub_eq_zero.mp he') ▸ hp.le)
  have hs : 0 < Real.sin (weldingLogUpper δ p p).im := by
    rw [← he, exp_im] at him
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp him
  have hj := (weldingMobius_eq_zero_iff h.pos h.lt hp.le).not.mpr hp₀
  refine ⟨?_, lt_of_le_of_ne hl ?_, lt_of_le_of_ne hh ?_⟩
  · rw [log_re_of_exp_eq he]
    exact Real.log_neg (norm_pos_iff.mpr hj) (weldingMobius_norm_lt_one h.pos h.lt hp)
  · intro hz
    rw [← hz, Real.sin_zero] at hs
    exact lt_irrefl _ hs
  · intro hz
    rw [hz, Real.sin_pi] at hs
    exact lt_irrefl _ hs

omit h in
private theorem exists_weldingMobius_preimage {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    {v : ℂ} (hv : 0 < v.im) (hvn : ‖v‖ < 1) :
    ∃ w : ℂ, 0 < w.im ∧ ‖w‖ < 1 ∧ weldingMobius δ w = v := by
  let c := conj (weldingUnit δ)
  have hc : c.im < 0 := welding_conj_im_neg hδ hπ
  have hcv : c - v ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at hc
    exact hc.not_ge hv.le
  let w := (1 - c * v) / (c - v)
  have hwc_eq : w - c = (1 - c ^ 2) / (c - v) := by
    dsimp only [w]
    field_simp
    ring
  have hwc : w - c ≠ 0 :=
    hwc_eq ▸ div_ne_zero (sub_ne_zero.mpr (welding_conj_sq_ne_one hδ hπ).symm) hcv
  have hJ : weldingMobius δ w = v := by
    change (c * w - 1) / (w - c) = v
    rw [div_eq_iff hwc]
    dsimp only [w]
    field_simp
    ring
  have hwi : 0 < w.im := by
    have hnd := (div_lt_one (norm_pos_iff.mpr hwc)).mp
      (weldingMobius_norm δ w ▸ hJ ▸ hvn)
    have hsq := pow_lt_pow_left₀ hnd (norm_nonneg _) (by decide : 2 ≠ 0)
    have he : ‖w - c‖ ^ 2 - ‖w - weldingUnit δ‖ ^ 2 = 4 * w.im * Real.sin δ := by
      simp only [c, Complex.sq_norm, normSq_apply, sub_re, sub_im, conj_re, conj_im, weldingUnit_im]
      ring
    have hh : 0 < 4 * w.im * Real.sin δ := he ▸ sub_pos.mpr hsq
    have hh' := (mul_pos_iff_of_pos_right (Real.sin_pos_of_pos_of_lt_pi hδ hπ)).mp hh
    linarith
  have hwn : ‖w‖ < 1 := by
    rw [← hJ, weldingMobius_im] at hv
    have hh := (div_pos_iff_of_pos_right (normSq_pos.mpr hwc)).mp hv
    have hh' := (mul_pos_iff_of_pos_left (Real.sin_pos_of_pos_of_lt_pi hδ hπ)).mp hh
    apply lt_of_pow_lt_pow_left₀ 2 (zero_le_one : (0 : ℝ) ≤ 1)
    linarith
  exact ⟨w, hwi, hwn, hJ⟩

/-- An open-band point can be lifted to the upper unit disk while
retaining its exact exponential coordinate. -/
theorem upper_preimage {q : ℂ} (hq : q ∈ openUpperBand) :
    ∃ w : ℂ, 0 < w.im ∧ ‖w‖ < 1 ∧ weldingMobius δ w = exp q ∧ liftUpper δ Z L w = Z q := by
  have hqi : 0 < (exp q).im := by
    rw [exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2)
  have hqn : ‖exp q‖ < 1 := by rw [norm_exp]; exact Real.exp_lt_one_iff.mpr hq.1
  obtain ⟨w, hw, hwn, hJ⟩ := exists_weldingMobius_preimage h.pos h.lt hqi hqn
  have hw₀ : w ≠ weldingUnit δ := by
    rintro rfl
    rw [weldingUnit_norm] at hwn
    exact lt_irrefl _ hwn
  obtain ⟨he, hband⟩ := upper_log_value h.pos h.lt hw.le hw₀ hwn.le
  have hq' : weldingLogUpper δ w w = q :=
    log_upper_unique hband ⟨hq.2.1.le, hq.2.2.le⟩ (he.trans hJ)
  exact ⟨w, hw, hwn, hJ, by rw [liftUpper, if_neg hw₀, hq']⟩

theorem upper_image :
    liftUpper δ Z L '' {w : ℂ | 0 < w.im ∧ ‖w‖ < 1} = Z '' openUpperBand := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hwn⟩, rfl⟩
    have hw₀ : w ≠ weldingUnit δ := by
      rintro rfl
      rw [weldingUnit_norm] at hwn
      exact lt_irrefl _ hwn
    exact ⟨_, upper_log_openBand h hw hwn, by rw [liftUpper, if_neg hw₀]⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨w, hw, hwn, _, he⟩ := h.upper_preimage hq
    exact ⟨w, ⟨hw, hwn⟩, he⟩

omit h in
private theorem exp_log_norm_of_real {z : ℂ} (hi : z.im = 0) (hr : 0 < z.re) :
    exp (Real.log ‖z‖ : ℂ) = z := by
  have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hi])
  have hn : ‖z‖ = z.re := calc
    ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm he.symm
    _ = z.re := Complex.norm_of_nonneg hr.le
  rw [← ofReal_exp, hn, Real.exp_log hr, he]

theorem seam_pos {p : ℂ} (hp : 0 ≤ p.im) (hn : ‖p‖ = 1)
    (hj : 0 < (weldingMobius δ p).re) :
    ∃ x : ℝ, x ≤ 0 ∧ liftUpper δ Z L p = Z (x : ℂ) ∧
      liftLower δ Z L p = liftUpper δ Z L p := by
  have hp₀ : p ≠ weldingUnit δ := by
    rintro rfl
    rw [weldingMobius_at_unit, zero_re] at hj
    exact lt_irrefl _ hj
  let x := Real.log ‖weldingMobius δ p‖
  have hjim : (weldingMobius δ p).im = 0 := by
    rw [weldingMobius_im, hn, one_pow, sub_self, mul_zero, zero_div]
  have hx : exp (x : ℂ) = weldingMobius δ p := exp_log_norm_of_real hjim hj
  obtain ⟨heU, hU⟩ := upper_log_value h.pos h.lt hp hp₀ hn.le
  obtain ⟨heL, hL⟩ := lower_log_value h.pos h.lt hp hp₀ hn.ge
  have hU' : weldingLogUpper δ p p = (x : ℂ) :=
    log_upper_unique hU (by simp [Real.pi_pos.le]) (heU.trans hx.symm)
  have hL' : weldingLogLower δ p p = (x : ℂ) :=
    log_lower_unique hL (by simp [Real.pi_pos.le]) (heL.trans hx.symm)
  refine ⟨x, Real.log_nonpos (norm_nonneg _) (welding_norm_le_one h.pos h.lt hp), ?_, ?_⟩
  · rw [liftUpper, if_neg hp₀, hU']
  · rw [liftLower, liftUpper, if_neg hp₀, if_neg hp₀, hL', hU']

theorem seam_neg {p : ℂ} (hp : 0 ≤ p.im) (hn : ‖p‖ = 1)
    (hj : (weldingMobius δ p).re < 0) :
    ∃ x : ℝ, x ≤ 0 ∧ liftUpper δ Z L p = Z ((x : ℂ) + (Real.pi : ℂ) * I) ∧
      liftLower δ Z L p = exp (liftUpper δ Z L p) := by
  have hp₀ : p ≠ weldingUnit δ := by
    rintro rfl
    rw [weldingMobius_at_unit, zero_re] at hj
    exact lt_irrefl _ hj
  let x := Real.log ‖weldingMobius δ p‖
  have hjim : (weldingMobius δ p).im = 0 := by
    rw [weldingMobius_im, hn, one_pow, sub_self, mul_zero, zero_div]
  have hx : exp (x : ℂ) = -weldingMobius δ p := by
    have hh := exp_log_norm_of_real (z := -weldingMobius δ p)
      (by rw [neg_im, hjim, neg_zero]) (by rw [neg_re]; exact neg_pos.mpr hj)
    simpa only [norm_neg, x] using hh
  have hxU : exp ((x : ℂ) + (Real.pi : ℂ) * I) = weldingMobius δ p := by
    rw [exp_add, hx, exp_pi_mul_I, mul_neg_one, neg_neg]
  have hxL : exp ((x : ℂ) - (Real.pi : ℂ) * I) = weldingMobius δ p := by
    rw [exp_sub, hx, exp_pi_mul_I, div_neg_eq_neg_div, div_one, neg_neg]
  obtain ⟨heU, hU⟩ := upper_log_value h.pos h.lt hp hp₀ hn.le
  obtain ⟨heL, hL⟩ := lower_log_value h.pos h.lt hp hp₀ hn.ge
  have hU' : weldingLogUpper δ p p = (x : ℂ) + (Real.pi : ℂ) * I :=
    log_upper_unique hU (by simp [Real.pi_pos.le]) (heU.trans hxU.symm)
  have hL' : weldingLogLower δ p p = (x : ℂ) - (Real.pi : ℂ) * I :=
    log_lower_unique hL (by simp [Real.pi_pos.le]) (heL.trans hxL.symm)
  have hx₀ : x ≤ 0 := Real.log_nonpos (norm_nonneg _) (welding_norm_le_one h.pos h.lt hp)
  refine ⟨x, hx₀, ?_, ?_⟩
  · rw [liftUpper, if_neg hp₀, hU']
  · rw [liftLower, liftUpper, if_neg hp₀, if_neg hp₀, hL', hU']
    exact h.seam _ hx₀

/-- Away from the tip, the same one of the two seam identities holds along a
whole relative neighborhood in the closed upper arc. -/
theorem seam_eventually {p : ℂ} (hp : 0 ≤ p.im) (hp₀ : p ≠ weldingUnit δ) (hn : ‖p‖ = 1) :
    (∀ᶠ w in 𝓝 p, 0 ≤ w.im → ‖w‖ = 1 →
      ∃ x : ℝ, x ≤ 0 ∧ liftUpper δ Z L w = Z (x : ℂ) ∧
        liftLower δ Z L w = liftUpper δ Z L w) ∨
    (∀ᶠ w in 𝓝 p, 0 ≤ w.im → ‖w‖ = 1 →
      ∃ x : ℝ, x ≤ 0 ∧ liftUpper δ Z L w = Z ((x : ℂ) + (Real.pi : ℂ) * I) ∧
        liftLower δ Z L w = exp (liftUpper δ Z L w)) := by
  have hj0 : weldingMobius δ p ≠ 0 := (weldingMobius_eq_zero_iff h.pos h.lt hp).not.mpr hp₀
  have him : (weldingMobius δ p).im = 0 := by
    rw [weldingMobius_im, hn, one_pow, sub_self, mul_zero, zero_div]
  have hre : (weldingMobius δ p).re ≠ 0 := fun hh => hj0 (Complex.ext (by simpa) (by simpa))
  have hc : ContinuousAt (fun w => (weldingMobius δ w).re) p :=
    continuous_re.continuousAt.comp (weldingMobius_analyticAt h.pos h.lt hp).continuousAt
  rcases hre.lt_or_gt with hn | hp'
  · right
    filter_upwards [hc.eventually (gt_mem_nhds hn)] with w hw hwi hwn
    exact h.seam_neg hwi hwn hw
  · left
    filter_upwards [hc.eventually (lt_mem_nhds hp')] with w hw hwi hwn
    exact h.seam_pos hwi hwn hw

end WeldingLift
end FiniteJulia
