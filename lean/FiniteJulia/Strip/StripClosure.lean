import FiniteJulia.Strip.ClosedStrip
import FiniteJulia.Strip.StripHarmonic
import FiniteJulia.Strip.StripEdge
import FiniteJulia.Kneser.WeakReflection

/-! Reflection at the vertical strip edge and at the two endpoints of the seam. -/

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

private def leftHalf : Set ℂ := {z | z.re < 0}

private theorem tendstoWithin_of_continuousAt {f : ℂ → ℂ} {p : ℂ} {D E : Set ℂ}
    (hc : ContinuousAt f p) (he : ∀ᶠ w in 𝓝[D] p, f w ∈ E) :
    Tendsto f (𝓝[D] p) (𝓝[E] (f p)) :=
  tendsto_nhdsWithin_iff.mpr ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, he⟩

/-- Rotate a left half-ball to an upper half-ball and reflect the imaginary part. -/
private theorem rotated_reflection {f : ℂ → ℂ} {p : ℂ} {r : ℝ} (hp : p.re = 0) (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ f (ball p r ∩ leftHalf))
    (hl : ∀ q ∈ ball p r, q.re = 0 → Tendsto (fun w => (f w).im) (𝓝[leftHalf] q) (𝓝 0)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F p ∧ F =ᶠ[𝓝[leftHalf] p] f := by
  let T (w : ℂ) := p + I * w
  let U (w : ℂ) := -I * (w - p)
  let g (w : ℂ) := f (T w) * -I
  have hTre (w : ℂ) : (T w).re = -w.im := by simp [T, hp, mul_re]
  have hTdist (w : ℂ) : dist (T w) p = ‖w‖ := by
    rw [dist_eq_norm]
    simp [T]
  have hTa (w : ℂ) : AnalyticAt ℂ T w :=
    analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)
  have hga : AnalyticOnNhd ℂ g (upperHalfBall 0 r) := by
    intro w hw
    have hw₁ : ‖w‖ < r := mem_ball_zero_iff.mp (by simpa only [ofReal_zero] using hw.1)
    have hw₂ : 0 < w.im := hw.2
    have hTw : T w ∈ ball p r ∩ leftHalf := by
      refine ⟨mem_ball.mpr ((hTdist w).trans_lt hw₁), ?_⟩
      change (T w).re < 0
      rw [hTre]
      exact neg_lt_zero.mpr hw₂
    exact ((ha _ hTw).comp' (hTa w)).fun_mul analyticAt_const
  have hgl : ∀ x : ℝ, |x - 0| < r → Tendsto (fun w => (g w).re)
      (𝓝[upperPlane] (x : ℂ)) (𝓝 0) := by
    intro x hx
    have hTx : T (x : ℂ) ∈ ball p r := by
      rw [mem_ball, hTdist, norm_real, Real.norm_eq_abs]
      simpa only [sub_zero] using hx
    have hTxre : (T (x : ℂ)).re = 0 := by rw [hTre, ofReal_im, neg_zero]
    have ht : Tendsto T (𝓝[upperPlane] (x : ℂ)) (𝓝[leftHalf] (T (x : ℂ))) := by
      apply tendstoWithin_of_continuousAt (hTa _).continuousAt
      filter_upwards [self_mem_nhdsWithin] with w hw
      change 0 < w.im at hw
      change (T w).re < 0
      rw [hTre]
      exact neg_lt_zero.mpr hw
    simpa only [g, Function.comp_apply, mul_re, neg_re, neg_im, I_re, I_im, neg_zero, mul_zero,
      neg_one_mul, mul_neg_one, zero_sub, neg_neg] using (hl _ hTx hTxre).comp ht
  obtain ⟨G, hGa, hGe⟩ := weak_schwarzReflection hr hga hgl
  have hUa : AnalyticAt ℂ U p :=
    analyticAt_const.fun_mul (analyticAt_id.fun_sub analyticAt_const)
  have hU₀ : U p = (0 : ℂ) := by simp [U]
  have hTU (w : ℂ) : T (U w) = w := by
    dsimp only [T, U]
    rw [← mul_assoc I, mul_neg, I_mul_I, neg_neg, one_mul, add_sub_cancel]
  have hUt : Tendsto U (𝓝[leftHalf] p) (𝓝[upperPlane] (0 : ℂ)) := by
    rw [← hU₀]
    apply tendstoWithin_of_continuousAt hUa.continuousAt
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hwr : w.re < 0 := hw
    have hUim : (U w).im = -w.re := by simp [U, mul_im, sub_re, hp]
    change 0 < (U w).im
    rw [hUim]
    exact neg_pos.mpr hwr
  have hG' : AnalyticAt ℂ G (U p) := by rw [hU₀]; simpa only [ofReal_zero] using hGa
  refine ⟨fun w => G (U w) * I, (hG'.comp' hUa).fun_mul analyticAt_const, ?_⟩
  change ∀ᶠ w in 𝓝[leftHalf] p, G (U w) * I = f w
  filter_upwards [hUt.eventually hGe] with w hw
  rw [hw]
  change f (T (U w)) * -I * I = f w
  rw [hTU, mul_assoc, neg_mul, I_mul_I, neg_neg, mul_one]

private theorem angle_limit_left {L : ℂ} (h : UpperFixed L) {σ : ℂ → ℂ}
    (he : ∀ z ∈ angleStrip L, (σ z).im = stripAngle h z) {p : ℂ}
    (hp : p.re = 0) (hpi : 0 < p.im) (hpw : p.im < stripWidth L) :
    Tendsto (fun z => (σ z).im) (𝓝[leftHalf] p) (𝓝 0) := by
  have hQ : IsOpen {z : ℂ | 0 < z.im ∧ z.im < stripWidth L} :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have hstrip : ∀ᶠ z in 𝓝[leftHalf] p, z ∈ angleStrip L := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hQ.mem_nhds ⟨hpi, hpw⟩)] with z hz hzi
    exact ⟨hz, hzi⟩
  have hmono : 𝓝[leftHalf] p ≤ 𝓝[angleStrip L] p :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hstrip)
  have ht : Tendsto (stripAngle h) (𝓝[angleStrip L] p) (𝓝 0) :=
    stripAtlas_edge h (strip_seed h) (angleSeed_lower L) hp hpi hpw
  exact (ht.mono_left hmono).congr' (hstrip.mono fun z hz => (he z hz).symm)

private theorem ordinary_edge_patch {L : ℂ} (h : UpperFixed L) {σ : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ σ (angleStrip L))
    (he : ∀ z ∈ angleStrip L, (σ z).im = stripAngle h z) {p : ℂ}
    (hp : p.re = 0) (hpi : 0 < p.im) (hpw : p.im < stripWidth L) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F p ∧ F =ᶠ[𝓝[angleStrip L] p] σ := by
  have hQ : IsOpen {z : ℂ | 0 < z.im ∧ z.im < stripWidth L} :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (hQ.mem_nhds ⟨hpi, hpw⟩)
  obtain ⟨F, hF, hFe⟩ := rotated_reflection hp hr
    (ha.mono fun _ hz => ⟨hz.2, hB hz.1⟩) (fun q hq hqre =>
      angle_limit_left h he hqre (hB hq).1 (hB hq).2)
  exact ⟨F, hF, hFe.filter_mono (nhdsWithin_mono _ fun _ hz => hz.1)⟩

private theorem seamC_zero {L : ℂ} (h : UpperFixed L) : seamC L.im 0 = 0 := by
  simpa only [seamT_zero, ofReal_zero] using h.seamC_ofReal 0

private theorem seam_imag_axis {L : ℂ} (h : UpperFixed L) :
    ∀ᶠ z : ℂ in 𝓝 0, z.re = 0 → (seamC L.im z).re = 0 ∧ seamAngle L z = 0 := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (h.seamC_neg_conj.and (by
      simpa only [ofReal_zero] using (h.seamC_analyticAt 0).eventually_analyticAt))
  obtain ⟨s, hs⟩ := h.seamPatch 0 le_rfl
  have hr₀ : 0 < min r s := lt_min hr hs.pos
  filter_upwards [ball_mem_nhds (0 : ℂ) hr₀] with z hz hzre
  have hzr := ball_subset_ball (min_le_left r s) hz
  have hzs := ball_subset_ball (min_le_right r s) hz
  have hzero (v : ℂ) (hv : v ∈ ball (0 : ℂ) r) (hvre : v.re = 0) :
      (seamC L.im v).re = 0 := by
    have hfix : -conj v = v := by apply Complex.ext <;> simp [hvre]
    have hh := congrArg Complex.re (hb hv).1
    rw [hfix, neg_re, conj_re] at hh
    linarith
  refine ⟨hzero z hzr hzre, ?_⟩
  let T (t : ℝ) : ℂ := (t : ℂ) * I
  have hTz : T z.im = z := by apply Complex.ext <;> simp [T, hzre, mul_re, mul_im]
  have hTc : Continuous T := by dsimp [T]; fun_prop
  -- The seam map takes the imaginary axis to itself, so its derivative there is real.
  have hR : (fun t : ℝ => (seamC L.im (T t)).re) =ᶠ[𝓝 z.im] (fun _ => 0) := by
    have hTmem : ∀ᶠ t in 𝓝 z.im, T t ∈ ball (0 : ℂ) r :=
      hTc.continuousAt.eventually_mem (by rw [hTz]; exact isOpen_ball.mem_nhds hzr)
    exact hTmem.mono fun t ht => hzero _ ht (by simp [T, mul_re])
  have hderT : HasDerivAt (fun w : ℂ => w * I) I (z.im : ℂ) := by
    simpa only [one_mul] using (hasDerivAt_id (z.im : ℂ)).mul_const I
  have hda : HasDerivAt (seamC L.im) (deriv (seamC L.im) z) ((z.im : ℂ) * I) := by
    change HasDerivAt (seamC L.im) (deriv (seamC L.im) z) (T z.im)
    rw [hTz]
    exact (hb hzr).2.differentiableAt.hasDerivAt
  have hdc : HasDerivAt (fun t : ℝ => seamC L.im (T t))
      (deriv (seamC L.im) z * I) z.im := by
    have hdc' := hda.comp (h := fun w : ℂ => w * I) (z.im : ℂ) hderT
    exact hdc'.comp_ofReal
  have hdreal : HasDerivAt (fun t : ℝ => (seamC L.im (T t)).re)
      ((deriv (seamC L.im) z * I).re) z.im :=
    reCLM.hasFDerivAt.comp_hasDerivAt _ hdc
  have hdi := hdreal.deriv
  rw [hR.deriv_eq, deriv_const, mul_I_re] at hdi
  have hi : (deriv (seamC L.im) z).im = 0 := by linarith
  have hdpos : 0 < (deriv (seamC L.im) z).re :=
    (mem_slitPlane_iff.mp (hs.der z (by simpa only [ofReal_zero] using hzs))).resolve_right
      (by simp [hi])
  have heq : ((deriv (seamC L.im) z).re : ℂ) = deriv (seamC L.im) z :=
    Complex.ext (ofReal_re _) (by simp [hi])
  rw [seamAngle, ← heq, ← ofReal_log hdpos.le, ofReal_im]

private theorem nhdsWithin_neg_im_neBot {z : ℂ} (hz : z.im = 0) :
    NeBot (𝓝[{w : ℂ | w.im < 0}] z) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  have hT : Continuous (fun t : ℝ => z + (t : ℂ) * I) := by fun_prop
  have hlim : Tendsto (fun t : ℝ => z + (t : ℂ) * I) (𝓝[<] (0 : ℝ)) (𝓝 z) := by
    simpa only [ofReal_zero, zero_mul, add_zero] using
      (hT.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
  apply mem_closure_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with t ht
  simpa only [add_im, hz, mul_I_im, ofReal_re, zero_add] using ht

private noncomputable def seamExpression (L : ℂ) (σ : ℂ → ℂ) (C : ℝ) (z : ℂ) : ℂ :=
  if z.im ≤ 0 then σ (z + (stripWidth L : ℂ) * I)
  else σ (seamC L.im z) + log (deriv (seamC L.im) z) + (C : ℂ)

/-- At the seam endpoint, the joined holomorphic germ has the same vertical
boundary limit from either adjacent strip region. -/
private theorem seam_left_extension {L : ℂ} (h : UpperFixed L) {σ : ℂ → ℂ} {C : ℝ}
    (ha : AnalyticOnNhd ℂ σ (edgedStrip L))
    (he : ∀ z ∈ angleStrip L, (σ z).im = stripAngle h z)
    (hj : ∀ x : ℝ, x < 0 → ∀ᶠ w in 𝓝 (x : ℂ),
      σ (w + (stripWidth L : ℂ) * I) =
        σ (seamC L.im w) + log (deriv (seamC L.im) w) + (C : ℂ)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ (F 0).im = 0 ∧
      F =ᶠ[𝓝[leftHalf] (0 : ℂ)] seamExpression L σ C := by
  let d := (stripWidth L : ℂ) * I
  let S := seamC L.im
  let J (z : ℂ) := log (deriv S z)
  let H := seamExpression L σ C
  have hd := h.stripWidth_pos
  have hdre : d.re = 0 := by simp [d]
  have hdim : d.im = stripWidth L := by simp [d]
  obtain ⟨r, hr⟩ := h.seamPatch 0 le_rfl
  have hr' : SeamPatch L 0 r := by simpa only [ofReal_zero] using hr
  have hmemR : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) r := ball_mem_nhds (0 : ℂ) hr.pos
  obtain ⟨r', hp, hball⟩ := Metric.mem_nhds_iff.mp (hmemR.and (seam_imag_axis h))
  have hpB {z : ℂ} (hz : z ∈ ball (0 : ℂ) r') : z ∈ ball (0 : ℂ) r := (hball hz).1
  have hT (z : ℂ) (hz : z ∈ ball (0 : ℂ) r') (hzn : z.im ≤ 0) :
      0 < (z + d).im ∧ (z + d).im ≤ stripWidth L := by
    have hsmall := (hr'.small z (hpB hz)).1
    rw [add_im, hdim]
    exact ⟨by linarith [(abs_lt.mp hsmall).1], by linarith⟩
  have hTstrict (z : ℂ) (hz : z ∈ ball (0 : ℂ) r') (hzn : z.im < 0) :
      0 < (z + d).im ∧ (z + d).im < stripWidth L :=
    ⟨(hT z hz hzn.le).1, by rw [add_im, hdim]; linarith⟩
  have hB (z : ℂ) (hz : z ∈ ball (0 : ℂ) r') (hzp : 0 < z.im) :
      0 < (S z).im ∧ (S z).im < stripWidth L :=
    ⟨(hr'.im_pos z (hpB hz)).mpr hzp,
      (le_abs_self _).trans_lt ((hr'.small z (hpB hz)).2.trans (by linarith))⟩
  have hTopMem {z : ℂ} (hz : z ∈ ball (0 : ℂ) r') (hzr : z.re < 0) (hzn : z.im ≤ 0) :
      z + d ∈ edgedStrip L :=
    ⟨by rw [add_re, hdre, add_zero]; exact hzr, (hT z hz hzn).1.le, (hT z hz hzn).2⟩
  have hBotMem {z : ℂ} (hz : z ∈ ball (0 : ℂ) r') (hzr : z.re < 0) (hzp : 0 < z.im) :
      S z ∈ angleStrip L :=
    ⟨(hr'.re_neg z (hpB hz)).mpr hzr, hB z hz hzp⟩
  have hJa (z : ℂ) (hz : z ∈ ball (0 : ℂ) r') : AnalyticAt ℂ J z :=
    (analyticAt_clog (hr'.der z (hpB hz))).comp' (hr'.hol z (hpB hz)).deriv
  have hTop (z : ℂ) (hz : z ∈ ball (0 : ℂ) r') (hzr : z.re < 0) (hzn : z.im ≤ 0) :
      AnalyticAt ℂ (fun w => σ (w + d)) z :=
    (ha _ (hTopMem hz hzr hzn)).comp' (f := fun w : ℂ => w + d)
      (analyticAt_id.fun_add analyticAt_const)
  have hBot (z : ℂ) (hz : z ∈ ball (0 : ℂ) r') (hzr : z.re < 0) (hzp : 0 < z.im) :
      AnalyticAt ℂ (fun w => σ (S w) + J w + (C : ℂ)) z :=
    (((ha _ (angleStrip_subset_edgedStrip L (hBotMem hz hzr hzp))).comp'
      (hr'.hol z (hpB hz))).fun_add (hJa z hz)).fun_add analyticAt_const
  have hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) r' ∩ leftHalf) := by
    intro z hz
    have hzr : z.re < 0 := hz.2
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · apply (hTop z hz.1 hzr hneg.le).congr
      filter_upwards [(isOpen_lt continuous_im continuous_const).eventually_mem hneg] with w hw
      have hwi : w.im ≤ 0 := (show w.im < 0 from hw).le
      exact (if_pos hwi).symm
    · have hzreal : (z.re : ℂ) = z := Complex.ext rfl (by simp [hzero])
      have hje : ∀ᶠ w in 𝓝 z, σ (w + d) = σ (S w) + J w + (C : ℂ) :=
        hzreal ▸ hj z.re hzr
      apply (hTop z hz.1 hzr hzero.le).congr
      filter_upwards [hje] with w hw
      change σ (w + d) = if w.im ≤ 0 then σ (w + d) else σ (S w) + J w + (C : ℂ)
      split_ifs
      · rfl
      · exact hw
    · apply (hBot z hz.1 hzr hpos).congr
      filter_upwards [(isOpen_lt continuous_const continuous_im).eventually_mem hpos] with w hw
      have hwi : ¬w.im ≤ 0 := not_le.mpr (show 0 < w.im from hw)
      exact (if_neg hwi).symm
  have hHe (z : ℂ) (hz : z ∈ ball (0 : ℂ) r') (hzr : z.re < 0) :
      (H z).im = joinAcross L (stripAngle h) z := by
    rcases lt_trichotomy z.im 0 with hn | hzero | hp'
    · have hmem : z + d ∈ angleStrip L :=
        ⟨(hTopMem hz hzr hn.le).1, hTstrict z hz hn⟩
      simpa only [H, seamExpression, joinAcross, if_pos hn.le] using he _ hmem
    · let V : Set ℂ := {w | w.im < 0}
      haveI : NeBot (𝓝[V] z) := nhdsWithin_neg_im_neBot hzero
      have hzreal : (z.re : ℂ) = z := Complex.ext rfl (by simp [hzero])
      have hjz : RealPartAt (joinAcross L (stripAngle h)) z := hzreal ▸ stripAngle_seam h z.re hzr
      have hlimJ := hjz.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := V))
      have hlimTop : Tendsto (fun w => (σ (w + d)).im) (𝓝[V] z) (𝓝 ((σ (z + d)).im)) :=
        ((hTop z hz hzr hzero.le).continuousAt |> continuous_im.continuousAt.comp).tendsto.mono_left
          nhdsWithin_le_nhds
      have hloc : ∀ᶠ w in 𝓝[V] z, (σ (w + d)).im = joinAcross L (stripAngle h) w := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_ball.inter (isOpen_lt continuous_re continuous_const)).mem_nhds
            (show z ∈ ball (0 : ℂ) r' ∩ leftHalf from ⟨hz, hzr⟩))] with w hw hwb
        have hwi : w.im < 0 := hw
        have hwD : w + d ∈ angleStrip L :=
          ⟨(hTopMem hwb.1 hwb.2 hwi.le).1, hTstrict w hwb.1 hwi⟩
        simpa only [joinAcross, if_pos hwi.le] using he _ hwD
      simpa only [H, seamExpression, if_pos hzero.le] using
        tendsto_nhds_unique hlimTop (hlimJ.congr' (hloc.mono fun _ hw => hw.symm))
    · have hnot : ¬z.im ≤ 0 := not_le.mpr hp'
      change (if z.im ≤ 0 then σ (z + d) else σ (S z) + J z + (C : ℂ)).im =
        joinAcross L (stripAngle h) z
      rw [if_neg hnot, add_im, ofReal_im, add_zero, add_im, he _ (hBotMem hz hzr hp'),
        joinAcross, if_neg hnot]
      rfl
  have hH₀ : Tendsto (fun w => (H w).im) (𝓝[leftHalf] (0 : ℂ)) (𝓝 0) := by
    let s : {s : ℝ × ℝ // SeamPatch L (s.1 : ℂ) s.2} := ⟨(0, r), hr⟩
    have hh := stripAtlas_seam_edge h (strip_seed h) (angleSeed_lower L) hr'
    have hmem : ∀ᶠ w in 𝓝[leftHalf] (0 : ℂ), w ∈ (stripAtlas h).domain (some s) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds (0 : ℂ) hp)] with w hw hwb
      exact ⟨by simpa only [ofReal_zero] using hpB hwb, hw⟩
    have hmono : 𝓝[leftHalf] (0 : ℂ) ≤ 𝓝[(stripAtlas h).domain (some s)] (0 : ℂ) :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem)
    apply (hh.mono_left hmono).congr'
    filter_upwards [self_mem_nhdsWithin, hmem,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hp)] with w hw hws hwb
    exact (stripAtlas_view h (stripAtlas h).solution s w hws).trans (hHe w hwb hw).symm
  have hHL (q : ℂ) (hq : q ∈ ball (0 : ℂ) r') (hqr : q.re = 0) :
      Tendsto (fun w => (H w).im) (𝓝[leftHalf] q) (𝓝 0) := by
    rcases lt_trichotomy q.im 0 with hn | hzero | hp'
    · have hqre : (q + d).re = 0 := by rw [add_re, hqr, hdre, add_zero]
      have hlim := angle_limit_left h he hqre (hTstrict q hq hn).1 (hTstrict q hq hn).2
      have ht : Tendsto (fun w : ℂ => w + d) (𝓝[leftHalf] q) (𝓝[leftHalf] (q + d)) := by
        apply tendstoWithin_of_continuousAt (continuousAt_id.add continuousAt_const)
        filter_upwards [self_mem_nhdsWithin] with w hw
        change (w + d).re < 0
        rw [add_re, hdre, add_zero]
        exact hw
      apply (hlim.comp ht).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_im continuous_const).mem_nhds hn)] with w hw
      exact congrArg Complex.im (if_pos (show w.im < 0 from hw).le).symm
    · have heq : q = 0 := Complex.ext (by simpa using hqr) (by simpa using hzero)
      exact heq.symm ▸ hH₀
    · have hqS := (hball hq).2 hqr
      have hlim := angle_limit_left h he hqS.1 (hB q hq hp').1 (hB q hq hp').2
      have ht : Tendsto S (𝓝[leftHalf] q) (𝓝[leftHalf] (S q)) := by
        apply tendstoWithin_of_continuousAt (hr'.hol q (hpB hq)).continuousAt
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hq)] with w hw hwb
        exact (hr'.re_neg w (hpB hwb)).mpr hw
      have hlimJ : Tendsto (fun w => (J w).im) (𝓝[leftHalf] q) (𝓝 0) := by
        have hJq : (J q).im = 0 := hqS.2
        have ht := (continuous_im.continuousAt.comp (hJa q hq).continuousAt).tendsto
        rw [← hJq]
        exact (show Tendsto (fun w => (J w).im) (𝓝 q) (𝓝 ((J q).im)) from ht).mono_left
          nhdsWithin_le_nhds
      have hsum := (hlim.comp ht).add hlimJ
      rw [add_zero] at hsum
      apply hsum.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_im).mem_nhds hp')] with w hw
      change (σ (S w)).im + (J w).im = (seamExpression L σ C w).im
      rw [seamExpression, if_neg (not_le.mpr (show 0 < w.im from hw)), add_im, add_im,
        ofReal_im, add_zero]
  obtain ⟨F, hF, hFe⟩ := rotated_reflection zero_re hp hHa hHL
  have hF₀ := (continuous_im.continuousAt.comp hF.continuousAt).tendsto.mono_left
    (nhdsWithin_le_nhds (s := leftHalf))
  haveI : NeBot (𝓝[leftHalf] (0 : ℂ)) := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa only [ofReal_zero] using (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
    apply mem_closure_iff_nhdsWithin_neBot.mp
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [leftHalf, mem_setOf_eq, ofReal_re] using hx
  exact ⟨F, hF, tendsto_nhds_unique hF₀ (hH₀.congr' (hFe.mono fun w hw =>
    (congrArg Complex.im hw).symm)), hFe⟩

/-- Translation and the inverse seam map recover the two strip corner germs. -/
private theorem corner_patches {L : ℂ} (h : UpperFixed L) {σ : ℂ → ℂ} {C : ℝ}
    (ha : AnalyticOnNhd ℂ σ (edgedStrip L))
    (he : ∀ z ∈ angleStrip L, (σ z).im = stripAngle h z)
    (hj : ∀ x : ℝ, x < 0 → ∀ᶠ w in 𝓝 (x : ℂ),
      σ (w + (stripWidth L : ℂ) * I) =
        σ (seamC L.im w) + log (deriv (seamC L.im) w) + (C : ℂ)) :
    ∃ A B : ℂ → ℂ,
      AnalyticAt ℂ A ((stripWidth L : ℂ) * I) ∧ AnalyticAt ℂ B 0 ∧
      (A ((stripWidth L : ℂ) * I)).im = 0 ∧ (B 0).im = 0 ∧
      A =ᶠ[𝓝[angleStrip L] ((stripWidth L : ℂ) * I)] σ ∧ B =ᶠ[𝓝[angleStrip L] (0 : ℂ)] σ := by
  let d := (stripWidth L : ℂ) * I
  let S := seamC L.im
  let J (w : ℂ) := log (deriv S w)
  have hdre : d.re = 0 := by simp [d]
  have hdim : d.im = stripWidth L := by simp [d]
  have hS₀ : S 0 = 0 := seamC_zero h
  obtain ⟨F, hF, hF₀, hFe⟩ := seam_left_extension h ha he hj
  obtain ⟨r, hp⟩ := h.seamPatch 0 le_rfl
  have hp' : SeamPatch L 0 r := by simpa only [ofReal_zero] using hp
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hp'.pos
  have hSa : AnalyticAt ℂ S 0 := hp'.hol 0 h0
  have hJ : AnalyticAt ℂ J 0 := (analyticAt_clog (hp'.der 0 h0)).comp' hSa.deriv
  have hJ₀ : (J 0).im = 0 := by simpa only [ofReal_zero] using h.seamAngle_ofReal 0
  obtain ⟨ψ, hψ, hψ₀, _, hψR⟩ :=
    analytic_local_inverse_of_deriv_ne hSa (slitPlane_ne_zero (hp'.der 0 h0))
  rw [hS₀] at hψ hψ₀ hψR
  let A (z : ℂ) := F (z - d)
  let B (z : ℂ) := F (ψ z) - J (ψ z) - (C : ℂ)
  have hA : AnalyticAt ℂ A d := by
    have hf : AnalyticAt ℂ F (d - d) := by simpa only [sub_self] using hF
    exact hf.comp' (f := fun z : ℂ => z - d) (analyticAt_id.fun_sub analyticAt_const)
  have hB : AnalyticAt ℂ B 0 := by
    have hf : AnalyticAt ℂ F (ψ 0) := hψ₀.symm ▸ hF
    have hj : AnalyticAt ℂ J (ψ 0) := hψ₀.symm ▸ hJ
    exact ((hf.comp' hψ).fun_sub (hj.comp' hψ)).fun_sub analyticAt_const
  refine ⟨A, B, hA, hB, ?_, ?_, ?_, ?_⟩
  · change (A d).im = 0
    simpa only [A, sub_self] using hF₀
  · simp only [B, hψ₀, sub_im, ofReal_im, hF₀, hJ₀, sub_zero]
  · have htm : Tendsto (fun w : ℂ => w - d) (𝓝[angleStrip L] d) (𝓝[leftHalf] (0 : ℂ)) := by
      have heq : d - d = (0 : ℂ) := sub_self d
      rw [← heq]
      apply tendstoWithin_of_continuousAt (continuousAt_id.sub continuousAt_const)
      filter_upwards [self_mem_nhdsWithin] with w hw
      change (w - d).re < 0
      rw [sub_re, hdre, sub_zero]
      exact hw.1
    filter_upwards [htm.eventually hFe, self_mem_nhdsWithin] with w hw hwD
    have him : (w - d).im ≤ 0 := by rw [sub_im, hdim]; exact sub_nonpos.mpr hwD.2.2.le
    change F (w - d) = σ w
    rw [hw, seamExpression, if_pos him, sub_add_cancel]
  · have hψmem : ∀ᶠ w in 𝓝 (0 : ℂ), ψ w ∈ ball (0 : ℂ) r :=
      hψ.continuousAt.eventually_mem (by rw [hψ₀]; exact ball_mem_nhds 0 hp'.pos)
    have hgood : ∀ᶠ w in 𝓝[angleStrip L] (0 : ℂ),
        S (ψ w) = w ∧ (ψ w).re < 0 ∧ 0 < (ψ w).im := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hψmem, hψR.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with w hw hwe hwD
      have hwr : (S (ψ w)).re < 0 := by rw [hwe]; exact hwD.1
      have hwi : 0 < (S (ψ w)).im := by rw [hwe]; exact hwD.2.1
      exact ⟨hwe, (hp'.re_neg _ hw).mp hwr, (hp'.im_pos _ hw).mp hwi⟩
    have hψt : Tendsto ψ (𝓝[angleStrip L] (0 : ℂ)) (𝓝[leftHalf] (0 : ℂ)) := by
      have ht := tendstoWithin_of_continuousAt (E := leftHalf) hψ.continuousAt
        (hgood.mono fun _ hw => hw.2.1)
      simpa only [hψ₀] using ht
    filter_upwards [hψt.eventually hFe, hgood] with w hw hwg
    change F (ψ w) - J (ψ w) - (C : ℂ) = σ w
    rw [hw, seamExpression, if_neg (not_le.mpr hwg.2.2), show seamC L.im (ψ w) = w from hwg.1]
    change σ w + J (ψ w) + (C : ℂ) - J (ψ w) - (C : ℂ) = σ w
    ring

/-- The strip angle has a holomorphic primitive on a neighborhood of the
closed strip with zero imaginary part on the vertical boundary. The continued
seam identity holds at the vertical boundary as well. -/
theorem UpperFixed.closed_strip_angle {L : ℂ} (h : UpperFixed L) :
    ∃ (σ : ℂ → ℂ) (C : ℝ), AnalyticOnNhd ℂ σ (closedStrip L) ∧
      (∀ z ∈ closedStrip L, -(1 / 4 : ℝ) ≤ (σ z).im ∧ (σ z).im ≤ 0) ∧
      (∀ z ∈ closedStrip L, z.re = 0 → (σ z).im = 0) ∧
      (∀ x : ℝ, x ≤ 0 → ∀ᶠ w in 𝓝 (x : ℂ),
        σ (w + (stripWidth L : ℂ) * I) =
          σ (seamC L.im w) + log (deriv (seamC L.im) w) + (C : ℂ)) := by
  obtain ⟨f, hfa, hfe⟩ := h.angle_primitive (stripAngle_harmonic h)
  obtain ⟨g, C, hge, hga, hgj⟩ := h.strip_extension hfa hfe (stripAngle_seam h)
  have hgim (z : ℂ) (hz : z ∈ angleStrip L) : (g z).im = stripAngle h z := by rw [hge hz, hfe z hz]
  let d := (stripWidth L : ℂ) * I
  have hdre : d.re = 0 := by simp [d]
  have hdim : d.im = stripWidth L := by simp [d]
  have hcl : closedStrip L ⊆ closure (angleStrip L) := by rw [closure_angleStrip h]
  obtain ⟨A, B, hAa, hBa, hA₀, hB₀, hAe, hBe⟩ := corner_patches h hga hgim hgj
  have hlocal (p : ℂ) (hp : p ∈ closedStrip L) :
      ∃ F : ℂ → ℂ, AnalyticAt ℂ F p ∧ F =ᶠ[𝓝[angleStrip L] p] g := by
    by_cases hp₁ : p.re < 0
    · exact ⟨g, hga p ⟨hp₁, hp.2⟩, EventuallyEq.rfl⟩
    have hpre : p.re = 0 := le_antisymm hp.1 (le_of_not_gt hp₁)
    by_cases hbottom : p.im = 0
    · have hzero : p = 0 := Complex.ext (by simpa using hpre) (by simpa using hbottom)
      rw [hzero]
      exact ⟨B, hBa, hBe⟩
    by_cases htop : p.im = stripWidth L
    · have hpd : p = d := Complex.ext (hpre.trans hdre.symm) (htop.trans hdim.symm)
      rw [hpd]
      exact ⟨A, hAa, hAe⟩
    exact ordinary_edge_patch h (hga.mono (angleStrip_subset_edgedStrip L)) hgim hpre
      (lt_of_le_of_ne hp.2.1 (Ne.symm hbottom)) (lt_of_le_of_ne hp.2.2 htop)
  obtain ⟨σ, hsa, hse⟩ := analytic_extension_on_convex (angleStrip_open L) (closedStrip_convex L)
    (angleStrip_subset_closedStrip L) hcl hlocal
  have hSuc (z : ℂ) (hz : z ∈ closedStrip L) :
      Tendsto (fun z => (σ z).im) (𝓝[angleStrip L] z) (𝓝 ((σ z).im)) :=
    ((continuous_im.continuousAt.comp (hsa z hz).continuousAt).tendsto :
      Tendsto (fun w => (σ w).im) (𝓝 z) (𝓝 ((σ z).im))).mono_left nhdsWithin_le_nhds
  have hsim (z : ℂ) (hz : z ∈ angleStrip L) : (σ z).im = stripAngle h z := by rw [hse hz, hgim z hz]
  have hzero : (0 : ℂ) ∈ closedStrip L := ⟨zero_re.le, zero_im.ge, by rw [zero_im]; exact h.stripWidth_pos.le⟩
  have hdcl : d ∈ closedStrip L :=
    ⟨hdre.le, hdim.symm ▸ h.stripWidth_pos.le, hdim.le⟩
  have hse' (p : ℂ) : g =ᶠ[𝓝[angleStrip L] p] σ := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hse hw).symm
  have hs₀ : (σ 0).im = 0 := by
    have hb := analytic_germs_agree_of_within (angleStrip_open L) (hcl hzero) hBa (hsa 0 hzero)
      (hBe.trans (hse' 0))
    rw [← hb.self_of_nhds, hB₀]
  have hsd : (σ d).im = 0 := by
    have hb := analytic_germs_agree_of_within (angleStrip_open L) (hcl hdcl) hAa (hsa d hdcl)
      (hAe.trans (hse' d))
    rw [← hb.self_of_nhds, hA₀]
  refine ⟨σ, C, hsa, ?_, ?_, ?_⟩
  · intro z hz
    haveI : NeBot (𝓝[angleStrip L] z) := mem_closure_iff_nhdsWithin_neBot.mp (hcl hz)
    apply isClosed_Icc.mem_of_tendsto (hSuc z hz)
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hsim w hw]
    exact stripAngle_bounds h w
  · intro z hz hzre
    by_cases hb : z.im = 0
    · have hz₀ : z = 0 := Complex.ext (by simpa using hzre) (by simpa using hb)
      rwa [hz₀]
    by_cases ht : z.im = stripWidth L
    · have hzd : z = d := Complex.ext (hzre.trans hdre.symm) (ht.trans hdim.symm)
      rwa [hzd]
    haveI : NeBot (𝓝[angleStrip L] z) := mem_closure_iff_nhdsWithin_neBot.mp (hcl hz)
    have hlim : Tendsto (stripAngle h) (𝓝[angleStrip L] z) (𝓝 0) :=
      stripAtlas_edge h (strip_seed h) (angleSeed_lower L) hzre
        (lt_of_le_of_ne hz.2.1 (Ne.symm hb)) (lt_of_le_of_ne hz.2.2 ht)
    exact tendsto_nhds_unique (hSuc z hz) (hlim.congr' (eventually_of_mem self_mem_nhdsWithin
      fun w hw => (hsim w hw).symm))
  · let S := seamC L.im
    let J (w : ℂ) := log (deriv S w)
    let F (w : ℂ) := σ (w + d)
    let G (w : ℂ) := σ (S w) + J w + (C : ℂ)
    have hnegative (x : ℝ) (hx : x < 0) : F =ᶠ[𝓝 (x : ℂ)] G := by
      have htop : (x : ℂ) + d ∈ edgedStrip L := by
        change ((x : ℂ) + d).re < 0 ∧ 0 ≤ ((x : ℂ) + d).im ∧ ((x : ℂ) + d).im ≤ stripWidth L
        rw [add_re, add_im, ofReal_re, ofReal_im, hdre, hdim, add_zero, zero_add]
        exact ⟨hx, h.stripWidth_pos.le, le_rfl⟩
      have hπ : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
      have hval : seamT L.im x < 0 := by simpa only [seamT_zero] using seamT_strictMono h.pos hπ hx
      have hbot : S (x : ℂ) ∈ edgedStrip L := by
        change seamC L.im (x : ℂ) ∈ edgedStrip L
        rw [h.seamC_ofReal]
        exact ⟨by simpa only [ofReal_re] using hval, by rw [ofReal_im], by
          rw [ofReal_im]; exact h.stripWidth_pos.le⟩
      have hag (p : ℂ) (hp : p ∈ edgedStrip L) : g =ᶠ[𝓝 p] σ := by
        have hpc := edgedStrip_subset_closedStrip L hp
        exact analytic_germs_agree_of_within (angleStrip_open L) (hcl hpc) (hga p hp)
          (hsa p hpc) (hse' p)
      have hT : Tendsto (fun w : ℂ => w + d) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) + d)) :=
        (continuousAt_id.add continuousAt_const).tendsto
      have hS : Tendsto S (𝓝 (x : ℂ)) (𝓝 (S (x : ℂ))) := (h.seamC_analyticAt x).continuousAt.tendsto
      filter_upwards [hT.eventually (hag _ htop), hS.eventually (hag _ hbot), hgj x hx]
        with w hwT hwS hwJ
      change σ (w + d) = σ (S w) + J w + (C : ℂ)
      rw [← hwT, ← hwS]
      exact hwJ
    intro x hx
    rcases hx.lt_or_eq with hx | rfl
    · exact hnegative x hx
    have hS₀ : S 0 = 0 := seamC_zero h
    have hS : AnalyticAt ℂ S 0 := by simpa only [ofReal_zero] using h.seamC_analyticAt 0
    have hJ₀ : deriv S 0 ∈ slitPlane := by
      obtain ⟨r, hp⟩ := h.seamPatch 0 le_rfl
      exact hp.der 0 (by simpa only [ofReal_zero] using mem_ball_self hp.pos)
    have hJa : AnalyticAt ℂ J 0 := (analyticAt_clog hJ₀).comp' hS.deriv
    have hFa : AnalyticAt ℂ F 0 := by
      have hA : AnalyticAt ℂ σ ((0 : ℂ) + d) := by simpa only [zero_add] using hsa d hdcl
      exact hA.comp' (f := fun w : ℂ => w + d) (analyticAt_id.fun_add analyticAt_const)
    have hGa : AnalyticAt ℂ G 0 := by
      have hB : AnalyticAt ℂ σ (S 0) := hS₀.symm ▸ hsa 0 hzero
      exact (((hB.comp' hS).fun_add hJa).fun_add analyticAt_const)
    rw [ofReal_zero]
    apply (hFa.frequently_eq_iff_eventually_eq hGa).mp
    have hmap : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa only [ofReal_zero] using (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ofReal_ne_zero.mpr (ne_of_lt ht)
    apply hmap.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hnegative t ht).self_of_nhds

end FiniteJulia
