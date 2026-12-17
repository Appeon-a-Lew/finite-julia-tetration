import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Reflection of a half-plane chart across its real boundary. -/

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

noncomputable def mirrored (A : ℂ → ℂ) (w : ℂ) : ℂ :=
  if 0 ≤ w.im then A w else conj (A (conj w))

theorem mirrored_of_nonneg {A : ℂ → ℂ} {p : ℂ} (hp : 0 ≤ p.im) :
    mirrored A p = A p := if_pos hp

theorem mirrored_of_neg {A : ℂ → ℂ} {p : ℂ} (hp : p.im < 0) :
    mirrored A p = conj (A (conj p)) := if_neg hp.not_ge

private theorem analyticAt_reflected {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f (conj p)) :
    AnalyticAt ℂ (fun w => conj (f (conj w))) p := by
  apply analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(continuous_conj.continuousAt (x := p)).tendsto.eventually
    hf.eventually_analyticAt] with w hw
  simpa only [Function.comp_apply, conj_conj] using hw.differentiableAt.conj_conj

private theorem frequently_real_norm_side {Q : ℂ → Prop}
    (hQ : (Q = fun w => ‖w‖ ≤ 1) ∨ (Q = fun w => 1 ≤ ‖w‖))
    {p : ℂ} (hp : p.im = 0) (hQp : Q p) :
    ∃ᶠ w in 𝓝[≠] p, w.im = 0 ∧ Q w := by
  obtain ⟨r, rfl⟩ := conj_eq_iff_real.mp (conj_eq_iff_im.mpr hp)
  have hright (hR : ∀ᶠ t : ℝ in 𝓝[>] r, Q (t : ℂ)) :
      ∃ᶠ w in 𝓝[≠] (r : ℂ), w.im = 0 ∧ Q w := by
    have ht : Tendsto ofReal (𝓝[>] r) (𝓝[≠] (r : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.continuousWithinAt, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin (s := Ioi r)] with t ht
      exact fun he => ht.ne' (ofReal_injective he)
    exact ht.frequently (hR.mono (fun _ h => ⟨ofReal_im _, h⟩)).frequently
  have hleft (hL : ∀ᶠ t : ℝ in 𝓝[<] r, Q (t : ℂ)) :
      ∃ᶠ w in 𝓝[≠] (r : ℂ), w.im = 0 ∧ Q w := by
    have ht : Tendsto ofReal (𝓝[<] r) (𝓝[≠] (r : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.continuousWithinAt, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin (s := Iio r)] with t ht
      exact fun he => ht.ne (ofReal_injective he)
    exact ht.frequently (hL.mono (fun _ h => ⟨ofReal_im _, h⟩)).frequently
  rcases hQ with rfl | rfl
  · rw [Complex.norm_real, Real.norm_eq_abs] at hQp
    obtain ⟨hr₀, hr₁⟩ := abs_le.mp hQp
    rcases hr₁.lt_or_eq with hr | rfl
    · apply hright
      filter_upwards [eventually_mem_nhdsWithin (s := Ioi r),
        nhdsWithin_le_nhds (Iio_mem_nhds hr)] with t ht ht'
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨hr₀.trans ht.le, ht'.le⟩
    · apply hleft
      filter_upwards [eventually_mem_nhdsWithin (s := Iio (1 : ℝ)),
        nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with t ht ht'
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨ht'.le, ht.le⟩
  · rw [Complex.norm_real, Real.norm_eq_abs] at hQp
    by_cases hr : 0 ≤ r
    · rw [abs_of_nonneg hr] at hQp
      apply hright
      filter_upwards [eventually_mem_nhdsWithin (s := Ioi r)] with t ht
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr.trans ht.le)]
      exact hQp.trans ht.le
    · have hr' : r < 0 := lt_of_not_ge hr
      rw [abs_of_neg hr'] at hQp
      apply hleft
      filter_upwards [eventually_mem_nhdsWithin (s := Iio r)] with t ht
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (ht.trans hr')]
      exact hQp.trans (neg_le_neg ht.le)

theorem mirrored_extension {A : ℂ → ℂ} {u : ℂ} {Q : ℂ → Prop}
    (hu : 0 < u.im) (hQ : (Q = fun w => ‖w‖ ≤ 1) ∨ (Q = fun w => 1 ≤ ‖w‖))
    (hr : ∀ {p : ℂ}, p.im = 0 → Q p → (A p).im = 0)
    (ht : ContinuousWithinAt A {w : ℂ | 0 ≤ w.im ∧ Q w} u)
    (hg : ∀ {p : ℂ}, 0 ≤ p.im → p ≠ u → Q p →
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f p ∧ ∀ᶠ w in 𝓝 p, 0 ≤ w.im → Q w → A w = f w) :
    (∀ w : ℂ, Q w → mirrored A (conj w) = conj (mirrored A w)) ∧
      ContinuousOn (mirrored A) {w | Q w} ∧
      ∀ p : ℂ, Q p → p ≠ u → p ≠ conj u →
        ∃ f : ℂ → ℂ, AnalyticAt ℂ f p ∧ ∀ᶠ w in 𝓝 p, Q w → mirrored A w = f w := by
  have hQc (w : ℂ) : Q (conj w) ↔ Q w := by
    rcases hQ with rfl | rfl <;> simp only [Complex.norm_conj]
  have him_conj {w : ℂ} (hw : w.im ≤ 0) : 0 ≤ (conj w).im := by
    rw [conj_im]
    exact neg_nonneg.mpr hw
  have him_conj' {w : ℂ} (hw : 0 < w.im) : (conj w).im < 0 := by
    rw [conj_im]
    exact neg_lt_zero.mpr hw
  have hSymm (w : ℂ) (hw : Q w) : mirrored A (conj w) = conj (mirrored A w) := by
    rcases lt_trichotomy w.im 0 with hn | he | hp
    · rw [mirrored_of_nonneg (him_conj hn.le), mirrored_of_neg hn, conj_conj]
    · rw [conj_eq_iff_im.mpr he, mirrored_of_nonneg he.ge, conj_eq_iff_im.mpr (hr he hw)]
    · rw [mirrored_of_neg (him_conj' hp), mirrored_of_nonneg hp.le, conj_conj]
  have hpos_near {p : ℂ} (hp : 0 < p.im) : ∀ᶠ w in 𝓝 p, 0 < w.im :=
    continuous_im.continuousAt.tendsto.eventually (lt_mem_nhds hp)
  have hneg_near {p : ℂ} (hp : p.im < 0) : ∀ᶠ w in 𝓝 p, w.im < 0 :=
    continuous_im.continuousAt.tendsto.eventually (gt_mem_nhds hp)
  have hgerm (p : ℂ) (hp : Q p) (hpu : p ≠ u) (hpuc : p ≠ conj u) :
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f p ∧ ∀ᶠ w in 𝓝 p, Q w → mirrored A w = f w := by
    rcases lt_trichotomy p.im 0 with hn | he | hpos
    · have hp' : conj p ≠ u := by
        intro he
        exact hpuc (by rw [← he, conj_conj])
      obtain ⟨f, hf, hfe⟩ := hg (him_conj hn.le) hp' ((hQc p).mpr hp)
      refine ⟨fun w => conj (f (conj w)), analyticAt_reflected hf, ?_⟩
      filter_upwards [hneg_near hn, (continuous_conj.continuousAt (x := p)).tendsto.eventually hfe]
        with w hwn hwg hw
      rw [mirrored_of_neg hwn, hwg (him_conj hwn.le) ((hQc w).mpr hw)]
    · obtain ⟨f, hf, hfe⟩ := hg he.ge hpu hp
      have hp' := conj_eq_iff_im.mpr he
      have hfc : AnalyticAt ℂ (fun w => conj (f (conj w))) p :=
        analyticAt_reflected (hp'.symm ▸ hf)
      have hfreq := frequently_real_norm_side hQ he hp
      have hsym : ∀ᶠ w in 𝓝 p, f w = conj (f (conj w)) := by
        apply (hf.frequently_eq_iff_eventually_eq hfc).mp
        refine (hfreq.and_eventually (hfe.filter_mono nhdsWithin_le_nhds)).mono ?_
        rintro w ⟨⟨hw, hQw⟩, hgew⟩
        rw [conj_eq_iff_im.mpr hw, ← hgew hw.ge hQw, conj_eq_iff_im.mpr (hr hw hQw)]
      have hfe' : ∀ᶠ w in 𝓝 p, 0 ≤ (conj w).im → Q (conj w) → A (conj w) = f (conj w) := by
        have hfeConj : ∀ᶠ w in 𝓝 (conj p), 0 ≤ w.im → Q w → A w = f w := by rwa [hp']
        exact (continuous_conj.continuousAt (x := p)).tendsto.eventually hfeConj
      refine ⟨f, hf, ?_⟩
      filter_upwards [hfe, hfe', hsym] with w hf₁ hf₂ hh hw
      by_cases hw₀ : 0 ≤ w.im
      · rw [mirrored_of_nonneg hw₀, hf₁ hw₀ hw]
      · have hwn := lt_of_not_ge hw₀
        rw [mirrored_of_neg hwn, hf₂ (him_conj hwn.le) ((hQc w).mpr hw), ← hh]
    · obtain ⟨f, hf, hfe⟩ := hg hpos.le hpu hp
      refine ⟨f, hf, ?_⟩
      filter_upwards [hfe, hpos_near hpos] with w hw hwp hwQ
      rw [mirrored_of_nonneg hwp.le, hw hwp.le hwQ]
  refine ⟨hSymm, ?_, hgerm⟩
  let D := {w | Q w}
  have hucont : ContinuousWithinAt (mirrored A) D u := by
    have hsub : {w : ℂ | 0 ≤ w.im ∧ Q w} ∈ 𝓝[D] u := by
      filter_upwards [(hpos_near hu).filter_mono nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin (s := D)] with w hw hDw
      exact ⟨hw.le, hDw⟩
    apply (ht.mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq _ (mirrored_of_nonneg hu.le)
    exact ((hpos_near hu).filter_mono nhdsWithin_le_nhds).mono fun _ hw =>
      mirrored_of_nonneg hw.le
  intro p hp
  by_cases hpu : p = u
  · subst p
    exact hucont
  by_cases hpuc : p = conj u
  · subst p
    have hmap : MapsTo conj D D := fun w hw => (hQc w).mpr hw
    have hcomp : ContinuousWithinAt (mirrored A ∘ conj) D (conj u) :=
      hucont.comp_of_eq continuous_conj.continuousWithinAt hmap (conj_conj u)
    have hcomp' : ContinuousWithinAt (conj ∘ mirrored A ∘ conj) D (conj u) :=
      continuous_conj.continuousAt.comp_continuousWithinAt hcomp
    have heq (w : ℂ) (hw : Q w) : mirrored A w = (conj ∘ mirrored A ∘ conj) w := by
      simp only [Function.comp_apply, hSymm w hw, conj_conj]
    exact hcomp'.congr heq (heq _ hp)
  obtain ⟨f, hf, hfe⟩ := hgerm p hp hpu hpuc
  exact hf.continuousAt.continuousWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_iff.mpr hfe) (hfe.self_of_nhds hp)

end FiniteJulia
