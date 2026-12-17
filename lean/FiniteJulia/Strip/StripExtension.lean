import FiniteJulia.Strip.StripPrimitive
import FiniteJulia.Strip.SeamBarrier
import FiniteJulia.Strip.StripSeamLimit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.LocallyConstant.Basic

open AffineMap Complex Filter Metric Set Topology

namespace FiniteJulia

/-- The left-open strip together with its two horizontal edges. -/
def edgedStrip (L : ℂ) : Set ℂ := {z | z.re < 0 ∧ 0 ≤ z.im ∧ z.im ≤ stripWidth L}

/-- The strip with its horizontal edges is convex. -/
theorem edgedStrip_convex (L : ℂ) : Convex ℝ (edgedStrip L) :=
  (convex_halfSpace_lt ⟨Complex.add_re, Complex.smul_re⟩ 0).inter
    ((convex_halfSpace_ge ⟨Complex.add_im, Complex.smul_im⟩ 0).inter
      (convex_halfSpace_le ⟨Complex.add_im, Complex.smul_im⟩ (stripWidth L)))

/-- Every interior strip point lies in the strip with its horizontal edges. -/
theorem angleStrip_subset_edgedStrip (L : ℂ) : angleStrip L ⊆ edgedStrip L :=
  fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩

/-- Both horizontal edges are approached from the interior of the strip. -/
theorem edgedStrip_subset_closure {L : ℂ} (h : UpperFixed L) :
    edgedStrip L ⊆ closure (angleStrip L) := by
  intro z hz
  let w : ℂ := (z.re : ℂ) + ((stripWidth L / 2 : ℝ) : ℂ) * I
  have hw : w ∈ angleStrip L := by
    simpa only [angleStrip, w, mem_setOf_eq, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero,
      add_zero, add_im, mul_I_im, zero_add] using
      (show z.re < 0 ∧ 0 < stripWidth L / 2 ∧ stripWidth L / 2 < stripWidth L from
        ⟨hz.1, half_pos h.stripWidth_pos, half_lt_self h.stripWidth_pos⟩)
  have hlim : Tendsto (lineMap z w : ℝ → ℂ) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have ht : Continuous (lineMap z w : ℝ → ℂ) := by
      change Continuous (fun t : ℝ => lineMap z w t)
      simp only [lineMap_apply_module]
      fun_prop
    simpa only [lineMap_apply_zero] using (ht.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply mem_closure_of_tendsto hlim
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [ht₀, ht₁] with t ht ht'
  have h₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht'.le
  rw [lineMap_apply_module]
  simp only [angleStrip, mem_setOf_eq, add_re, add_im, smul_re, smul_im]
  exact ⟨add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos h₀ hz.1.le)
    (mul_neg_of_pos_of_neg ht hw.1),
    add_pos_of_nonneg_of_pos (mul_nonneg h₀ hz.2.1) (mul_pos ht hw.2.1),
    by
      have hle := mul_le_mul_of_nonneg_left hz.2.2 h₀
      have hlt := mul_lt_mul_of_pos_left hw.2.2 ht
      simpa only [smul_eq_mul] using (show (1 - t) * z.im + t * w.im < stripWidth L by nlinarith)⟩

private theorem ball_overlap_in_convex {S : Set ℂ} (hS : Convex ℝ S)
    {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hov : (ball p r ∩ ball q s).Nonempty) :
    ∃ m ∈ S, m ∈ ball p r ∩ ball q s := by
  let t := r / (r + s)
  have hsum : 0 < r + s := add_pos hr hs
  have ht : 0 < t := div_pos hr hsum
  have ht' : t < 1 := (div_lt_one hsum).mpr (by linarith)
  have hd := dist_lt_add_of_nonempty_ball_inter_ball hov
  let m := lineMap p q t
  have hm : m ∈ S := by
    change lineMap p q t ∈ S
    rw [lineMap_apply_module]
    exact hS hp hq (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
  refine ⟨m, hm, ?_, ?_⟩
  · change dist (lineMap p q t) p < r
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht]
    calc
      _ < t * (r + s) := mul_lt_mul_of_pos_left hd ht
      _ = r := div_mul_cancel₀ r hsum.ne'
  · change dist (lineMap p q t) q < s
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht')]
    calc
      _ < (1 - t) * (r + s) := mul_lt_mul_of_pos_left hd (sub_pos.mpr ht')
      _ = s := by dsimp [t]; field_simp; ring

/-- Analytic germs at a point of the closure of an open set agree if their
restrictions to that set agree near the point. -/
theorem analytic_germs_agree_of_within {D : Set ℂ} (ho : IsOpen D)
    {p : ℂ} (hp : p ∈ closure D) {F G : ℂ → ℂ}
    (hF : AnalyticAt ℂ F p) (hG : AnalyticAt ℂ G p) (he : F =ᶠ[𝓝[D] p] G) :
    F =ᶠ[𝓝 p] G := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (hF.eventually_analyticAt.and (hG.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp he)))
  have hFa : AnalyticOnNhd ℂ F (ball p r) := fun _ hw => (hb hw).1
  have hGa : AnalyticOnNhd ℂ G (ball p r) := fun _ hw => (hb hw).2.1
  obtain ⟨q, hqB, hqD⟩ := mem_closure_iff_nhds.mp hp _ (ball_mem_nhds p hr)
  have heq : F =ᶠ[𝓝 q] G := by
    filter_upwards [isOpen_ball.eventually_mem hqB, ho.eventually_mem hqD] with w hwB hwD
    exact (hb hwB).2.2 hwD
  exact eventually_of_mem (ball_mem_nhds p hr)
    (hFa.eqOn_of_preconnected_of_eventuallyEq hGa (convex_ball p r).isPreconnected hqB heq)

/-- Local analytic extensions from an open set to a convex subset of its
closure patch to a single analytic extension. -/
theorem analytic_extension_on_convex {D S : Set ℂ} (ho : IsOpen D) (hc : Convex ℝ S)
    (hsub : D ⊆ S) (hcl : S ⊆ closure D) {F : ℂ → ℂ}
    (hp : ∀ p ∈ S, ∃ G : ℂ → ℂ, AnalyticAt ℂ G p ∧ G =ᶠ[𝓝[D] p] F) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G S ∧ EqOn G F D := by
  classical
  have hB (p : S) : ∃ G : ℂ → ℂ, ∃ r : ℝ, 0 < r ∧
      AnalyticOnNhd ℂ G (ball (p : ℂ) r) ∧ EqOn G F (ball (p : ℂ) r ∩ D) := by
    obtain ⟨G, hGa, hGe⟩ := hp p p.property
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (hGa.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp hGe))
    exact ⟨G, r, hr, fun _ hw => (hball hw).1, fun _ hw => (hball hw.1).2 hw.2⟩
  choose f r hr hf he using hB
  have hover {p q : S} {w : ℂ} (hpw : w ∈ ball (p : ℂ) (r p))
      (hqw : w ∈ ball (q : ℂ) (r q)) : f p w = f q w := by
    let V := ball (p : ℂ) (r p) ∩ ball (q : ℂ) (r q)
    have hV : IsOpen V := isOpen_ball.inter isOpen_ball
    obtain ⟨v, hvS, hv⟩ := ball_overlap_in_convex hc p.property q.property (hr p) (hr q)
      ⟨w, hpw, hqw⟩
    obtain ⟨b, hbV, hbD⟩ := mem_closure_iff_nhds.mp (hcl hvS) V (hV.mem_nhds hv)
    have hEq : f p =ᶠ[𝓝 b] f q := by
      filter_upwards [hV.eventually_mem hbV, ho.eventually_mem hbD] with z hzV hzD
      exact (he p ⟨hzV.1, hzD⟩).trans (he q ⟨hzV.2, hzD⟩).symm
    exact (hf p |>.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (hf q |>.mono inter_subset_right)
      (((convex_ball _ _).inter (convex_ball _ _)).isPreconnected) hbV hEq ⟨hpw, hqw⟩
  let G (w : ℂ) := if hw : ∃ p : S, w ∈ ball (p : ℂ) (r p) then f (Classical.choose hw) w else 0
  have hG {p : S} {w : ℂ} (hw : w ∈ ball (p : ℂ) (r p)) : G w = f p w := by
    have he : ∃ q : S, w ∈ ball (q : ℂ) (r q) := ⟨p, hw⟩
    dsimp only [G]
    rw [dif_pos he]
    exact hover (Classical.choose_spec he) hw
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    let p : S := ⟨z, hz⟩
    have hfg : f p =ᶠ[𝓝 z] G := by
      refine eventually_of_mem (ball_mem_nhds z (hr p)) ?_
      intro w hw
      exact (hG (p := p) hw).symm
    exact (hf p _ (mem_ball_self (hr p))).congr hfg
  · intro z hz
    let p : S := ⟨z, hsub hz⟩
    have hzB : z ∈ ball (p : ℂ) (r p) := mem_ball_self (hr p)
    exact (hG hzB).trans (he p ⟨hzB, hz⟩)

/-- Every negative real point occurs as a value of the negative real seam. -/
theorem seamT_onto_negative {L : ℂ} (h : UpperFixed L) {y : ℝ} (hy : y < 0) :
    ∃ x < 0, seamT L.im x = y := by
  have ha : ∀ᶠ x : ℝ in atBot, seamT L.im x - x < L.re + 1 :=
    h.seamT_sub_tendsto.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨a, ha, ha'⟩ := (ha.and (eventually_lt_atBot (min 0 (y - (L.re + 1))))).exists
  have ha₀ : a < 0 := ha'.trans_le (min_le_left _ _)
  have hav : seamT L.im a < y := by linarith [ha'.trans_le (min_le_right 0 (y - (L.re + 1)))]
  have hπ : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  have hcont : ContinuousOn (seamT L.im) (Icc a 0) := fun x _ =>
    (seamT_analyticAt h.pos hπ.le x).continuousAt.continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc ha₀.le hcont
    (show y ∈ Icc (seamT L.im a) (seamT L.im 0) from ⟨hav.le, by rw [seamT_zero]; exact hy.le⟩)
  refine ⟨x, lt_of_le_of_ne hx.2 ?_, he⟩
  rintro rfl
  rw [seamT_zero] at he
  exact hy.ne he.symm

/-- A holomorphic function with nonzero derivative has a holomorphic local
inverse at the corresponding value. -/
theorem analytic_local_inverse_of_deriv_ne {f : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hd : deriv f p ≠ 0) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ (f p) ∧ ψ (f p) = p ∧
      (∀ᶠ w in 𝓝 p, ψ (f w) = w) ∧ (∀ᶠ w in 𝓝 (f p), f (ψ w) = w) := by
  have hf' : HasStrictDerivAt f (deriv f p) p := hf.hasStrictFDerivAt.hasStrictDerivAt
  have hD := hf'.hasStrictFDerivAt_equiv hd
  let e := hD.toOpenPartialHomeomorph f
  have hsrc : p ∈ e.source := hD.mem_toOpenPartialHomeomorph_source
  have han : AnalyticAt ℂ e.symm (f p) :=
    e.analyticAt_symm' hsrc hf hD.hasFDerivAt.fderiv
  have hinv := hD.eventually_left_inverse
  exact ⟨e.symm, han, hinv.self_of_nhds, hinv, hD.eventually_right_inverse⟩

private theorem exists_eq_add_real_of_im_eq {D : Set ℂ}
    (ho : IsOpen D) (hc : IsPreconnected D) (hne : D.Nonempty) {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F D) (hG : AnalyticOnNhd ℂ G D)
    (he : ∀ z ∈ D, (F z).im = (G z).im) :
    ∃ c : ℝ, EqOn F (fun z => G z + (c : ℂ)) D := by
  obtain ⟨c, hce⟩ := exists_eq_add_of_im_eq ho hc hF hG he
  obtain ⟨z, hz⟩ := hne
  have hh := congrArg Complex.im (hce hz)
  change (F z).im = (G z + c).im at hh
  rw [add_im, he z hz] at hh
  have hci : c.im = 0 := by linarith
  have hcr : (c.re : ℂ) = c := by apply Complex.ext <;> simp [hci]
  exact ⟨c.re, hcr.symm ▸ hce⟩

private theorem half_ball_nonempty (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (ball (x : ℂ) r ∩ {z : ℂ | 0 < z.im}).Nonempty ∧
      (ball (x : ℂ) r ∩ {z : ℂ | z.im < 0}).Nonempty := by
  have hm (a : ℝ) (ha : |a| < r) : (x : ℂ) + (a : ℂ) * I ∈ ball (x : ℂ) r := by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
      norm_real, Real.norm_eq_abs]
  constructor
  · refine ⟨(x : ℂ) + ((r / 2 : ℝ) : ℂ) * I, hm _ (by rw [abs_of_pos (half_pos hr)]; linarith), ?_⟩
    simpa only [mem_setOf_eq, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using half_pos hr
  · refine ⟨(x : ℂ) + ((-(r / 2) : ℝ) : ℂ) * I, hm _ (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith), ?_⟩
    simpa only [mem_setOf_eq, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using
      neg_lt_zero.mpr (half_pos hr)

private theorem local_seam_extension {L : ℂ} (h : UpperFixed L) {θ : ℂ → ℝ} {σ : ℂ → ℂ}
    (hs : AnalyticOnNhd ℂ σ (angleStrip L)) (he : ∀ z ∈ angleStrip L, (σ z).im = θ z)
    (x : ℝ) (hx : x < 0) (hj : RealPartAt (joinAcross L θ) (x : ℂ)) :
    ∃ (A B : ℂ → ℂ) (c : ℝ),
      AnalyticAt ℂ A ((x : ℂ) + (stripWidth L : ℂ) * I) ∧
      AnalyticAt ℂ B (seamC L.im (x : ℂ)) ∧
      A =ᶠ[𝓝[angleStrip L] ((x : ℂ) + (stripWidth L : ℂ) * I)] σ ∧
      B =ᶠ[𝓝[angleStrip L] (seamC L.im (x : ℂ))] σ ∧
      (∀ᶠ w in 𝓝 (x : ℂ), A (w + (stripWidth L : ℂ) * I) =
        B (seamC L.im w) + log (deriv (seamC L.im) w) + (c : ℂ)) := by
  let S := seamC L.im
  let d := (stripWidth L : ℂ) * I
  let J (z : ℂ) := log (deriv S z)
  have hd : 0 < stripWidth L := h.stripWidth_pos
  obtain ⟨r₀, hpatch⟩ := h.seamPatch x hx.le
  obtain ⟨G, hG, hGim⟩ := hj
  let H (w : ℂ) := G w * I
  have hRe : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), z.re < 0 :=
    continuous_re.continuousAt.eventually (gt_mem_nhds (by simpa only [ofReal_re] using hx))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((eventually_of_mem (ball_mem_nhds (x : ℂ) hpatch.pos) fun _ hz => hz).and
      (hRe.and (hG.eventually_analyticAt.and hGim)))
  have hball₀ {z : ℂ} (hz : z ∈ ball (x : ℂ) r) : z ∈ ball (x : ℂ) r₀ := (hball hz).1
  have hh : AnalyticOnNhd ℂ H (ball (x : ℂ) r) := fun _ hz =>
    (hball hz).2.2.1.fun_mul analyticAt_const
  have hHim {z : ℂ} (hz : z ∈ ball (x : ℂ) r) : (H z).im = joinAcross L θ z := by
    simpa only [H, mul_I_im] using (hball hz).2.2.2
  let Vlower := ball (x : ℂ) r ∩ {z : ℂ | z.im < 0}
  let Vupper := ball (x : ℂ) r ∩ {z : ℂ | 0 < z.im}
  have hVlower : IsOpen Vlower := isOpen_ball.inter (isOpen_lt continuous_im continuous_const)
  have hVupper : IsOpen Vupper := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hcolower : IsPreconnected Vlower :=
    ((convex_ball _ _).inter (convex_halfSpace_lt ⟨Complex.add_im, Complex.smul_im⟩ 0)).isPreconnected
  have hcoupper : IsPreconnected Vupper :=
    ((convex_ball _ _).inter (convex_halfSpace_gt ⟨Complex.add_im, Complex.smul_im⟩ 0)).isPreconnected
  have htop {z : ℂ} (hz : z ∈ Vlower) : z + d ∈ angleStrip L := by
    have hz₀ : z.im < 0 := hz.2
    have hz₁ := (hpatch.small z (hball₀ hz.1)).1
    change (z + d).re < 0 ∧ 0 < (z + d).im ∧ (z + d).im < stripWidth L
    simp only [d, add_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im, ofReal_re]
    exact ⟨(hball hz.1).2.1, by linarith [(abs_lt.mp hz₁).1], by linarith⟩
  have hbot {z : ℂ} (hz : z ∈ Vupper) : S z ∈ angleStrip L :=
    ⟨(hpatch.re_neg z (hball₀ hz.1)).mpr (hball hz.1).2.1,
      (hpatch.im_pos z (hball₀ hz.1)).mpr hz.2,
      (le_abs_self _).trans_lt ((hpatch.small z (hball₀ hz.1)).2.trans (by linarith))⟩
  have hJa (z : ℂ) (hz : z ∈ ball (x : ℂ) r) : AnalyticAt ℂ J z :=
    (analyticAt_clog (hpatch.der z (hball₀ hz))).comp'
      (hpatch.hol z (hball₀ hz)).deriv
  have hta : AnalyticOnNhd ℂ (fun z => σ (z + d)) Vlower :=
    fun _ hz => (hs _ (htop hz)).comp' (f := fun w : ℂ => w + d)
      (analyticAt_id.fun_add analyticAt_const)
  have hba : AnalyticOnNhd ℂ (fun z => σ (S z) + J z) Vupper := fun z hz =>
    ((hs _ (hbot hz)).comp' (hpatch.hol z (hball₀ hz.1))).fun_add (hJa z hz.1)
  obtain ⟨cT, hcT⟩ := exists_eq_add_real_of_im_eq hVlower hcolower (half_ball_nonempty x hr).2
    hta (hh.mono inter_subset_left) (by
      intro z hz
      have hz₀ : z.im ≤ 0 := (show z.im < 0 from hz.2).le
      rw [he _ (htop hz), hHim hz.1, joinAcross, if_pos hz₀])
  obtain ⟨cB, hcB⟩ := exists_eq_add_real_of_im_eq hVupper hcoupper (half_ball_nonempty x hr).1
    hba (hh.mono inter_subset_left) (by
      intro z hz
      have hz₀ : ¬ z.im ≤ 0 := not_le.mpr (show 0 < z.im from hz.2)
      rw [add_im, he _ (hbot hz), hHim hz.1, joinAcross, if_neg hz₀]
      rfl)
  have hxB := mem_ball_self (x := (x : ℂ)) hr
  have hS : AnalyticAt ℂ S (x : ℂ) := hpatch.hol _ (hball₀ hxB)
  have hS₀ : deriv S (x : ℂ) ≠ 0 := slitPlane_ne_zero (hpatch.der _ (hball₀ hxB))
  obtain ⟨ψ, hψ, hψ₀, hψL, hψR⟩ := analytic_local_inverse_of_deriv_ne hS hS₀
  let A (w : ℂ) := H (w - d) + (cT : ℂ)
  let B (w : ℂ) := H (ψ w) + (cB : ℂ) - J (ψ w)
  have hTshift : ((x : ℂ) + d) - d = x := add_sub_cancel_right _ _
  have hTana : AnalyticAt ℂ A ((x : ℂ) + d) := by
    have hHshift : AnalyticAt ℂ H (((x : ℂ) + d) - d) := hTshift.symm ▸ hh _ hxB
    have hsub : AnalyticAt ℂ (fun w : ℂ => w - d) ((x : ℂ) + d) :=
      analyticAt_id.fun_sub analyticAt_const
    exact (hHshift.comp' (f := fun w : ℂ => w - d) hsub).fun_add analyticAt_const
  have hBana : AnalyticAt ℂ B (S (x : ℂ)) := by
    have hHψ : AnalyticAt ℂ H (ψ (S (x : ℂ))) := hψ₀.symm ▸ hh _ hxB
    have hJψ : AnalyticAt ℂ J (ψ (S (x : ℂ))) := hψ₀.symm ▸ hJa _ hxB
    exact ((hHψ.comp' hψ).fun_add analyticAt_const).fun_sub (hJψ.comp' hψ)
  refine ⟨A, B, cT - cB, hTana, hBana, ?_, ?_, ?_⟩
  · change ∀ᶠ w in 𝓝[angleStrip L] ((x : ℂ) + d), A w = σ w
    apply eventually_nhdsWithin_iff.mpr
    have hTc : ContinuousAt (fun w : ℂ => w - d) ((x : ℂ) + d) :=
      continuousAt_id.sub continuousAt_const
    have hTmem : ∀ᶠ w in 𝓝 ((x : ℂ) + d), w - d ∈ ball (x : ℂ) r :=
      hTc.eventually_mem (by simpa only [hTshift] using ball_mem_nhds (x : ℂ) hr)
    filter_upwards [hTmem] with w hw hwD
    have hw₀ : (w - d).im < 0 := by
      simp only [d, sub_im, mul_I_im, ofReal_re]
      exact sub_neg.mpr hwD.2.2
    have hT := (hcT (show w - d ∈ Vlower from ⟨hw, hw₀⟩)).symm
    change H (w - d) + (cT : ℂ) = σ (w - d + d) at hT
    simpa only [A, sub_add_cancel] using hT
  · change ∀ᶠ w in 𝓝[angleStrip L] (S (x : ℂ)), B w = σ w
    apply eventually_nhdsWithin_iff.mpr
    have hBmem : ∀ᶠ w in 𝓝 (S (x : ℂ)), ψ w ∈ ball (x : ℂ) r :=
      hψ.continuousAt.eventually_mem (by rw [hψ₀]; exact ball_mem_nhds (x : ℂ) hr)
    filter_upwards [hBmem, hψR] with w hw hwe hwD
    have hwp : 0 < w.im := hwD.2.1
    have hwe' : S (ψ w) = w := hwe
    have hspos : 0 < (S (ψ w)).im := by rw [hwe']; exact hwp
    have hpos : 0 < (ψ w).im := (hpatch.im_pos (ψ w) (hball₀ hw)).mp hspos
    have hB := (hcB (show ψ w ∈ Vupper from ⟨hw, hpos⟩)).symm
    change H (ψ w) + (cB : ℂ) = σ (S (ψ w)) + J (ψ w) at hB
    change H (ψ w) + (cB : ℂ) - J (ψ w) = σ w
    rw [hB, hwe', add_sub_cancel_right]
  · filter_upwards [hψL] with w hw
    change A (w + d) = B (S w) + J w + ((cT - cB : ℝ) : ℂ)
    dsimp only [A, B]
    rw [add_sub_cancel_right, hw, ofReal_sub]
    ring

/-- A harmonic seam match gives a single holomorphic continuation across both
strip edges. The logarithm of the transition derivative accounts for the jump
of the continued primitive up to a real additive constant. -/
theorem UpperFixed.strip_extension {L : ℂ} (h : UpperFixed L) {θ : ℂ → ℝ} {σ : ℂ → ℂ}
    (hs : AnalyticOnNhd ℂ σ (angleStrip L)) (he : ∀ z ∈ angleStrip L, (σ z).im = θ z)
    (hglue : ∀ x : ℝ, x < 0 → RealPartAt (joinAcross L θ) (x : ℂ)) :
    ∃ (σ' : ℂ → ℂ) (C : ℝ), EqOn σ' σ (angleStrip L) ∧
      AnalyticOnNhd ℂ σ' (edgedStrip L) ∧
      (∀ x : ℝ, x < 0 → ∀ᶠ w in 𝓝 (x : ℂ),
        σ' (w + (stripWidth L : ℂ) * I) =
          σ' (seamC L.im w) + log (deriv (seamC L.im) w) + (C : ℂ)) := by
  let d := (stripWidth L : ℂ) * I
  have hπ : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  have htop (x : ℝ) (hx : x < 0) : (x : ℂ) + d ∈ edgedStrip L := by
    simpa only [edgedStrip, mem_setOf_eq, d, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero,
      add_zero, add_im, mul_I_im, zero_add] using
      (show x < 0 ∧ 0 ≤ stripWidth L ∧ stripWidth L ≤ stripWidth L from
        ⟨hx, h.stripWidth_pos.le, le_rfl⟩)
  have hbot (x : ℝ) (hx : x < 0) : seamC L.im (x : ℂ) ∈ edgedStrip L := by
    have hh : seamT L.im x < 0 := by simpa only [seamT_zero] using seamT_strictMono h.pos hπ hx
    simpa only [h.seamC_ofReal, edgedStrip, mem_setOf_eq, ofReal_re, ofReal_im] using
      (show seamT L.im x < 0 ∧ (0 : ℝ) ≤ 0 ∧ 0 ≤ stripWidth L from
        ⟨hh, le_rfl, h.stripWidth_pos.le⟩)
  have hlocal (p : ℂ) (hp : p ∈ edgedStrip L) :
      ∃ F : ℂ → ℂ, AnalyticAt ℂ F p ∧ F =ᶠ[𝓝[angleStrip L] p] σ := by
    by_cases hb : p.im = 0
    · obtain ⟨x, hx, hreal⟩ := seamT_onto_negative h hp.1
      have hcp : seamC L.im (x : ℂ) = p := by
        rw [h.seamC_ofReal, hreal]
        apply Complex.ext <;> simp [hb]
      obtain ⟨_, B, _, _, hB, _, heB, _⟩ := local_seam_extension h hs he x hx (hglue x hx)
      exact ⟨B, hcp ▸ hB, hcp ▸ heB⟩
    by_cases ht : p.im = stripWidth L
    · have hcp : (p.re : ℂ) + d = p := by
        apply Complex.ext <;> simp [ht, d]
      obtain ⟨A, _, _, hA, _, heA, _, _⟩ :=
        local_seam_extension h hs he p.re hp.1 (hglue p.re hp.1)
      exact ⟨A, hcp ▸ hA, hcp ▸ heA⟩
    exact ⟨σ, hs p ⟨hp.1, lt_of_le_of_ne hp.2.1 (Ne.symm hb), lt_of_le_of_ne hp.2.2 ht⟩,
      EventuallyEq.rfl⟩
  obtain ⟨σ', hsa, hse⟩ := analytic_extension_on_convex (angleStrip_open L) (edgedStrip_convex L)
    (angleStrip_subset_edgedStrip L) (edgedStrip_subset_closure h) hlocal
  let E (w : ℂ) := σ' (w + d) - σ' (seamC L.im w) - log (deriv (seamC L.im) w)
  have hconst (x : ℝ) (hx : x < 0) : ∃ c : ℝ, ∀ᶠ w in 𝓝 (x : ℂ), E w = (c : ℂ) := by
    obtain ⟨A, B, c, hA, hB, hAe, hBe, hE⟩ := local_seam_extension h hs he x hx (hglue x hx)
    have hTA := analytic_germs_agree_of_within (angleStrip_open L)
      (edgedStrip_subset_closure h (htop x hx)) hA (hsa _ (htop x hx))
      (hAe.trans (eventually_of_mem self_mem_nhdsWithin fun w hw => (hse hw).symm))
    have hBA := analytic_germs_agree_of_within (angleStrip_open L)
      (edgedStrip_subset_closure h (hbot x hx)) hB (hsa _ (hbot x hx))
      (hBe.trans (eventually_of_mem self_mem_nhdsWithin fun w hw => (hse hw).symm))
    have hTend : Tendsto (fun w : ℂ => w + d) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) + d)) :=
      (continuousAt_id.add continuousAt_const).tendsto
    have hBend := (h.seamC_analyticAt x).continuousAt.tendsto
    refine ⟨c, ?_⟩
    filter_upwards [hTend.eventually hTA, hBend.eventually hBA, hE] with w hTw hBw hEw
    change σ' (w + d) - σ' (seamC L.im w) - log (deriv (seamC L.im) w) = (c : ℂ)
    rw [← hTw, ← hBw, hEw]
    ring
  let K (x : Iio (0 : ℝ)) := (E (x : ℝ)).re
  have hK : IsLocallyConstant K := by
    apply (IsLocallyConstant.iff_eventually_eq K).mpr
    intro x
    obtain ⟨c, hc⟩ := hconst (x : ℝ) x.property
    have hlim : Tendsto (fun y : Iio (0 : ℝ) => ((y : ℝ) : ℂ)) (𝓝 x) (𝓝 ((x : ℝ) : ℂ)) :=
      (continuous_ofReal.comp continuous_subtype_val).continuousAt.tendsto
    filter_upwards [hlim.eventually hc] with y hy
    change (E (y : ℝ)).re = (E (x : ℝ)).re
    rw [hy, hc.self_of_nhds]
  letI : PreconnectedSpace (Iio (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Iio (0 : ℝ)).isPreconnected
  obtain ⟨C, hKC⟩ := hK.exists_eq_const
  refine ⟨σ', C, hse, hsa, ?_⟩
  intro x hx
  obtain ⟨c, hc⟩ := hconst x hx
  have hC : c = C := by
    have hh := congrFun hKC (⟨x, hx⟩ : Iio (0 : ℝ))
    change (E (x : ℂ)).re = C at hh
    rwa [hc.self_of_nhds, ofReal_re] at hh
  filter_upwards [hc] with w hw
  change σ' (w + d) = σ' (seamC L.im w) + log (deriv (seamC L.im) w) + (C : ℂ)
  change σ' (w + d) - σ' (seamC L.im w) - log (deriv (seamC L.im) w) = (c : ℂ) at hw
  rw [← hC]
  linear_combination hw

end FiniteJulia
