import FiniteJulia.Strip.StripCoding
import FiniteJulia.Strip.PerronAtlas
import FiniteJulia.Strip.StripPrimitive
import FiniteJulia.Strip.SeamBarrier
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

open Complex Filter Metric Set Topology

namespace FiniteJulia

noncomputable section

private abbrev StripIndex (L : ℂ) :=
  Option {s : ℝ × ℝ // SeamPatch L (s.1 : ℂ) s.2}

private def stripChartDomain (L : ℂ) : StripIndex L → Set ℂ
  | none => angleStrip L
  | some s => ball (s.val.1 : ℂ) s.val.2 ∩ {z | z.re < 0}

private def stripChartProject (L : ℂ) : StripIndex L → ℂ → ℂ
  | none => id
  | some _ => seamProject L

private def stripChartOffset (L : ℂ) : StripIndex L → ℂ → ℝ
  | none => fun _ => 0
  | some _ => joinAcross L (fun _ => 0)

private theorem stripChart_height {L : ℂ} (h : UpperFixed L) {i : StripIndex L} {z : ℂ}
    (hz : z ∈ stripChartDomain L i) :
    0 ≤ (stripChartProject L i z).im ∧ (stripChartProject L i z).im < stripWidth L := by
  cases i with
  | none => exact ⟨hz.2.1.le, hz.2.2⟩
  | some s =>
    have hh := s.property.project h hz.1
    exact ⟨hh.1, hh.2.1⟩

private theorem stripChart_germs {L : ℂ} (h : UpperFixed L) {i : StripIndex L} {z : ℂ}
    (hz : z ∈ stripChartDomain L i) (hn : (stripChartProject L i z).im ≠ 0) :
    AnalyticAt ℂ (stripChartProject L i) z ∧
      deriv (stripChartProject L i) z ≠ 0 ∧ RealPartAt (stripChartOffset L i) z := by
  cases i with
  | none =>
    exact ⟨analyticAt_id, by simp [stripChartProject], realPartAt_const 0 z⟩
  | some s =>
    change AnalyticAt ℂ (seamProject L) z ∧ deriv (seamProject L) z ≠ 0 ∧
      RealPartAt (joinAcross L (fun _ => 0)) z
    have hball : z ∈ ball (s.val.1 : ℂ) s.val.2 := hz.1
    have hne : z.im ≠ 0 := fun he => hn ((s.property.seamProject_im_zero_iff h hball).mpr he)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hnear : ∀ᶠ w in 𝓝 z, w.im < 0 :=
        continuous_im.continuousAt.eventually_lt continuousAt_const hneg
      let shift (w : ℂ) := w + (stripWidth L : ℂ) * I
      have he : shift =ᶠ[𝓝 z] seamProject L :=
        hnear.mono fun w hw => by simp only [seamProject, if_pos hw, shift]
      have ha : AnalyticAt ℂ shift z := analyticAt_id.fun_add analyticAt_const
      have hd : HasDerivAt shift 1 z := (hasDerivAt_id z).add_const _
      refine ⟨ha.congr he, by rw [← he.deriv_eq, hd.deriv]; exact one_ne_zero, ?_⟩
      exact (realPartAt_const 0 z).congr
        (hnear.mono fun _ hw => by simp only [joinAcross, if_pos hw.le])
    · have hnear : ∀ᶠ w in 𝓝 z, 0 < w.im :=
        continuousAt_const.eventually_lt continuous_im.continuousAt hpos
      have he : seamC L.im =ᶠ[𝓝 z] seamProject L :=
        hnear.mono fun _ hw => by simp only [seamProject, if_neg (not_lt_of_gt hw)]
      have hd := s.property.der z hball
      refine ⟨(s.property.hol z hball).congr he,
        by rw [← he.deriv_eq]; exact slitPlane_ne_zero hd, ?_⟩
      have hlog : AnalyticAt ℂ (fun w => log (deriv (seamC L.im) w)) z :=
        (analyticAt_clog hd).comp' (s.property.hol z hball).deriv
      have ha : RealPartAt (seamAngle L) z := by
        refine ⟨fun w => -(log (deriv (seamC L.im) w) * I),
          (hlog.fun_mul analyticAt_const).neg, Eventually.of_forall fun w => ?_⟩
        simp only [neg_re, mul_I_re, neg_neg, seamAngle]
      exact ha.congr (hnear.mono fun _ hw => by
        simp only [joinAcross, if_neg (not_le.mpr hw), zero_add])

private theorem analytic_inverse {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hd : deriv f x ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f x) ∧ g (f x) = x ∧ ∀ᶠ w in 𝓝 (f x), f (g w) = w := by
  have hs : HasStrictDerivAt f (deriv f x) x := by
    obtain ⟨q, hq⟩ := hf
    rw [hq.deriv]
    exact hq.hasStrictDerivAt
  have hstrict := hs.hasStrictFDerivAt_equiv hd
  let e := hstrict.toOpenPartialHomeomorph f
  have he : x ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  exact ⟨e.symm, e.analyticAt_symm' he hf hstrict.hasFDerivAt.fderiv,
    hstrict.localInverse_apply_image, hstrict.eventually_right_inverse⟩

private theorem seamProject_eq_of_im_zero {L x y : ℂ} (h : UpperFixed L)
    (hx : x.im = 0) (hy : y.im = 0) (he : seamProject L x = seamProject L y) : x = y := by
  have hxr : (x.re : ℂ) = x := Complex.ext (by simp) (by simp [hx])
  have hyr : (y.re : ℂ) = y := Complex.ext (by simp) (by simp [hy])
  rw [seamProject, if_neg (by simp [hx]), seamProject, if_neg (by simp [hy])] at he
  rw [← hxr, ← hyr, h.seamC_ofReal, h.seamC_ofReal] at he
  have hre := congrArg Complex.re he
  have hπ : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  exact Complex.ext ((seamT_strictMono h.pos hπ).injective hre) (hx.trans hy.symm)

private theorem stripChart_change {L : ℂ} (h : UpperFixed L) (i j : StripIndex L)
    (x y : ℂ) (hx : x ∈ stripChartDomain L i) (hy : y ∈ stripChartDomain L j)
    (he : stripCode L (stripChartProject L i x) = stripCode L (stripChartProject L j y)) :
    ∃ (g : ℂ → ℂ) (a : ℂ → ℝ), AnalyticAt ℂ g y ∧ g y = x ∧ RealPartAt a y ∧
      ∀ᶠ t in 𝓝 y, stripCode L (stripChartProject L i (g t)) =
        stripCode L (stripChartProject L j t) ∧
        stripChartOffset L i (g t) + a t = stripChartOffset L j t := by
  have hproj := h.stripCode_inj (stripChart_height h hx) (stripChart_height h hy) he
  by_cases hx₀ : (stripChartProject L i x).im = 0
  · have hy₀ : (stripChartProject L j y).im = 0 := hproj ▸ hx₀
    cases i with
    | none => exact ((hx.2.1).ne' hx₀).elim
    | some s =>
      cases j with
      | none => exact ((hy.2.1).ne' hy₀).elim
      | some t =>
        have hxi := (s.property.seamProject_im_zero_iff h hx.1).mp hx₀
        have hyi := (t.property.seamProject_im_zero_iff h hy.1).mp hy₀
        have hxy := seamProject_eq_of_im_zero h hxi hyi hproj
        refine ⟨id, fun _ => 0, analyticAt_id, hxy.symm, realPartAt_const 0 y, ?_⟩
        exact Eventually.of_forall fun _ => ⟨rfl, add_zero _⟩
  · have hy₀ : (stripChartProject L j y).im ≠ 0 := hproj ▸ hx₀
    obtain ⟨hPi, hDi, hOi⟩ := stripChart_germs h hx hx₀
    obtain ⟨hPj, _, hOj⟩ := stripChart_germs h hy hy₀
    obtain ⟨q, hq, hqx, hqinv⟩ := analytic_inverse hPi hDi
    let g := q ∘ stripChartProject L j
    have hg : AnalyticAt ℂ g y :=
      (hproj ▸ hq).comp hPj
    have hgy : g y = x := by simpa only [g, Function.comp_apply, ← hproj] using hqx
    let a := stripChartOffset L j - stripChartOffset L i ∘ g
    have ha : RealPartAt a y := hOj.sub ((hgy.symm ▸ hOi).comp hg)
    refine ⟨g, a, hg, hgy, ha, ?_⟩
    have hinv : ∀ᶠ t in 𝓝 y, stripChartProject L i (g t) = stripChartProject L j t :=
      hPj.continuousAt.tendsto.eventually (hproj ▸ hqinv)
    exact hinv.mono fun t ht => ⟨congrArg (stripCode L) ht, by
      simp only [a, Pi.sub_apply, Function.comp_apply]
      abel⟩

/-- The ordinary strip and its seam charts, with the derivative angle as the
offset in each seam chart. -/
def stripAtlas {L : ℂ} (h : UpperFixed L) :
    PerronAtlas (Option {s : ℝ × ℝ // SeamPatch L (s.1 : ℂ) s.2}) (ℝ × ℂ) where
  domain := stripChartDomain L
  point i z := stripCode L (stripChartProject L i z)
  offset := stripChartOffset L
  op i := by
    cases i with
    | none => exact angleStrip_open L
    | some s => exact isOpen_ball.inter (isOpen_lt continuous_re continuous_const)
  cont i := by
    cases i with
    | none => exact h.stripCode_continuous.continuousOn
    | some s => exact (s.property.code_cont h).mono inter_subset_left
  inj i := by
    cases i with
    | none => exact h.stripCode_inj.mono (fun z hz => stripChart_height h (i := none) hz)
    | some s => exact (s.property.code_inj h).mono inter_subset_left
  change := stripChart_change h

theorem stripAtlas_point_left {L : ℂ} (h : UpperFixed L)
    (i : Option {s : ℝ × ℝ // SeamPatch L (s.1 : ℂ) s.2}) (z : ℂ)
    (hz : z ∈ (stripAtlas h).domain i) :
    ((stripAtlas h).point i z).1 < 0 := by
  have hh := stripChart_height h hz
  change (stripCode L (stripChartProject L i z)).1 < 0
  apply (h.stripCode_left hh.1 hh.2.le).mpr
  cases i with
  | none => exact hz.1
  | some s => exact ((s.property.project h hz.1).2.2).mpr hz.2

theorem stripAtlas_view {L : ℂ} (h : UpperFixed L) (u : ℝ × ℂ → ℝ)
    (s : {s : ℝ × ℝ // SeamPatch L (s.1 : ℂ) s.2}) (z : ℂ)
    (_hz : z ∈ (stripAtlas h).domain (some s)) :
    (stripAtlas h).view (some s) u z = joinAcross L (fun w => u (stripCode L w)) z := by
  change u (stripCode L (seamProject L z)) + joinAcross L (fun _ => 0) z = _
  rcases lt_trichotomy z.im 0 with hn | he | hp
  · simp only [seamProject, joinAcross, if_pos hn, if_pos hn.le, add_zero]
  · have hzreal : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [he])
    have hcode : stripCode L (z + (stripWidth L : ℂ) * I) = stripCode L (seamC L.im z) := by
      rw [← hzreal, h.seamC_ofReal, h.stripCode_top]
    simp only [seamProject, joinAcross, if_neg (not_lt_of_ge he.ge),
      if_pos he.le, add_zero, hcode]
  · simp only [seamProject, joinAcross, if_neg (not_lt_of_gt hp), if_neg (not_le.mpr hp), zero_add]

end

end FiniteJulia
