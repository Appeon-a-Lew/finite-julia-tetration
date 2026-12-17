import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Composition

/-! Local comparison with real parts of holomorphic functions.
The formulation by touching functions is preserved by upper envelopes
of two functions and by harmonic replacement on a disk. -/

namespace FiniteJulia
open Metric Set Filter Topology

/-- A germ that is the real part of an analytic function. -/
def RealPartAt (u : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticAt ℂ F z ∧ ∀ᶠ w in 𝓝 z, (F w).re = u w

/-- The local strong comparison property with harmonic test functions. -/
def LowerAt (u : ℂ → ℝ) (z : ℂ) : Prop :=
  ∀ v : ℂ → ℝ, RealPartAt v z → IsLocalMax (u - v) z →
    ∀ᶠ w in 𝓝 z, u w - v w = u z - v z

variable {u v g : ℂ → ℝ} {z : ℂ}

theorem realPartAt_const (c : ℝ) (x : ℂ) : RealPartAt (fun _ => c) x :=
  ⟨fun _ => c, analyticAt_const, Eventually.of_forall fun _ => rfl⟩

theorem RealPartAt.congr (hu : RealPartAt u z) (h : u =ᶠ[𝓝 z] v) : RealPartAt v z := by
  obtain ⟨F,hF,hf⟩ := hu
  exact ⟨F,hF,(hf.and h).mono fun _ hw => hw.1.trans hw.2⟩

theorem RealPartAt.continuousAt (hu : RealPartAt u z) : ContinuousAt u z := by
  obtain ⟨F,hF,hf⟩ := hu
  exact (Complex.continuous_re.continuousAt.comp hF.continuousAt).congr hf

theorem RealPartAt.sub (hu : RealPartAt u z) (hv : RealPartAt v z) :
    RealPartAt (u - v) z := by
  obtain ⟨F,hF,hf⟩ := hu
  obtain ⟨G,hG,hg⟩ := hv
  refine ⟨_,hF.sub hG,?_⟩
  filter_upwards [hf,hg] with w hw hw'
  exact congrArg₂ (· - ·) hw hw'

theorem RealPartAt.add (hu : RealPartAt u z) (hv : RealPartAt v z) :
    RealPartAt (u + v) z := by
  obtain ⟨F,hF,hf⟩ := hu
  obtain ⟨G,hG,hg⟩ := hv
  refine ⟨_,hF.add hG,?_⟩
  filter_upwards [hf,hg] with w hw hw'
  exact congrArg₂ (· + ·) hw hw'

theorem RealPartAt.neg (hu : RealPartAt u z) : RealPartAt (-u) z := by
  obtain ⟨F,hF,hf⟩ := hu
  refine ⟨_,hF.neg,?_⟩
  exact hf.mono fun _ h => congrArg Neg.neg h

theorem RealPartAt.comp {f : ℂ → ℂ} (hu : RealPartAt u (f z)) (hf : AnalyticAt ℂ f z) :
    RealPartAt (u ∘ f) z := by
  obtain ⟨F,hF,he⟩ := hu
  exact ⟨F ∘ f,hF.comp hf,hf.continuousAt.tendsto.eventually he⟩

theorem RealPartAt.lower (hu : RealPartAt u z) : LowerAt u z := by
  intro v hv hm
  obtain ⟨F,hF,he⟩ := hu.sub hv
  have hnorm : (Real.exp ∘ (u - v)) =ᶠ[𝓝 z] norm ∘ (Complex.exp ∘ F) := by
    filter_upwards [he] with w hw
    exact (congrArg Real.exp hw.symm).trans (Complex.norm_exp _).symm
  have hd := Complex.norm_eventually_eq_of_isLocalMax
    (hF.eventually_analyticAt.mono fun w hw =>
      (Complex.differentiableAt_exp.comp w hw.differentiableAt))
    ((hm.comp_mono Real.exp_monotone).congr hnorm)
  filter_upwards [hd,hnorm] with w hw hw'
  exact Real.exp_injective (hw'.trans (hw.trans hnorm.self_of_nhds.symm))

theorem LowerAt.touch (hu : LowerAt u z) (he : u z = v z)
    (hle : ∀ᶠ w in 𝓝 z, u w ≤ v w) : LowerAt v z := by
  intro g hg hm
  have hm' : IsLocalMax (u - g) z := by
    filter_upwards [hle,hm] with w hw hw'
    rw [Pi.sub_apply,Pi.sub_apply,he]
    exact (sub_le_sub_right hw _).trans hw'
  filter_upwards [hu g hg hm', hle, hm] with w hw hw' hw''
  rw [← he, ← hw]
  exact le_antisymm (by rw [hw,he]; exact hw'') (sub_le_sub_right hw' _)

theorem LowerAt.congr (hu : LowerAt u z) (h : u =ᶠ[𝓝 z] v) : LowerAt v z :=
  hu.touch h.self_of_nhds (h.mono fun _ he => he.le)

theorem LowerAt.max (hu : LowerAt u z) (hv : LowerAt v z) :
    LowerAt (fun w => max (u w) (v w)) z := by
  rcases le_total (v z) (u z) with h|h
  · exact hu.touch (max_eq_left h).symm (Eventually.of_forall fun _ => le_max_left _ _)
  · exact hv.touch (max_eq_right h).symm (Eventually.of_forall fun _ => le_max_right _ _)

theorem LowerAt.add (hu : LowerAt u z) (hv : RealPartAt v z) : LowerAt (u + v) z := by
  intro g hg hm
  have he (w : ℂ) : (u + v) w - g w = (u - (g - v)) w := by
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  have hm' : IsLocalMax (u - (g - v)) z := hm.congr (Eventually.of_forall he)
  filter_upwards [hu _ (hg.sub hv) hm'] with w hw
  rw [he, he z]
  exact hw

private theorem comparison_max {p : ℂ} {r : ℝ} {C : ℝ}
    (hc : ContinuousOn u (closedBall p r))
    (hl : ∀ z ∈ ball p r, IsLocalMax u z → ∀ᶠ w in 𝓝 z, u w = u z)
    (hb : ∀ z ∈ sphere p r, u z ≤ C) :
    ∀ x ∈ closedBall p r, u x ≤ C := by
  intro x hx
  obtain ⟨m, hm, hmax⟩ := (isCompact_closedBall p r).exists_isMaxOn ⟨x,hx⟩ hc
  let V := (fun w => (u w, w.re)) '' closedBall p r
  have hV : IsCompact V := (isCompact_closedBall p r).image_of_continuousOn
    (hc.prodMk Complex.continuous_re.continuousOn)
  have hA : IsCompact (V ∩ {v : ℝ × ℝ | v.1 = u m}) :=
    hV.inter_right (isClosed_eq continuous_fst continuous_const)
  obtain ⟨_,⟨⟨z,hz,rfl⟩,he⟩,hgreat⟩ := hA.exists_isMaxOn
    ⟨(u m,m.re),⟨m,hm,rfl⟩,rfl⟩ continuous_snd.continuousOn
  change u z = u m at he
  rcases (mem_closedBall.mp hz).eq_or_lt with hd|hd
  · exact (hmax hx).trans (he ▸ hb z (mem_sphere.mpr hd))
  have hin := isOpen_ball.mem_nhds (mem_ball.mpr hd)
  have hlocal : IsLocalMax u z := by
    filter_upwards [hin] with w hw
    exact (hmax (ball_subset_closedBall hw)).trans_eq he.symm
  have hle : ∀ᶠ w in 𝓝 z, w.re ≤ z.re := by
    filter_upwards [hl z (mem_ball.mpr hd) hlocal,hin] with w hw hw'
    exact hgreat (show (u w,w.re) ∈ V ∩ {v : ℝ × ℝ | v.1 = u m} from
      ⟨⟨w,ball_subset_closedBall hw',rfl⟩,hw.trans he⟩)
  have hreal : ∀ᶠ t in 𝓝 z.re, t ≤ z.re := by
    rw [← Complex.isOpenMap_re.map_nhds_eq Complex.continuous_re.continuousAt]
    exact hle
  obtain ⟨t, ht, ht'⟩ := ((hreal.filter_mono (nhdsWithin_le_nhds (s := Ioi z.re))).and
    eventually_mem_nhdsWithin).exists
  exact False.elim ((not_lt.mpr ht) ht')

/-- Comparison on a disk needs harmonicity of the test function only
in the open disk and continuity of the boundary values. -/
theorem lower_comparison {p : ℂ} {r : ℝ}
    (hc : ContinuousOn u (closedBall p r)) (hu : ∀ z ∈ ball p r, LowerAt u z)
    (hd : ContinuousOn v (closedBall p r)) (hv : ∀ z ∈ ball p r, RealPartAt v z)
    (hb : ∀ z ∈ sphere p r, u z ≤ v z) :
    ∀ x ∈ closedBall p r, u x ≤ v x := by
  intro x hx
  exact sub_nonpos.mp (comparison_max (u := u - v) (hc.sub hd)
    (fun z hz => hu z hz v (hv z hz)) (fun z hz => sub_nonpos.mpr (hb z hz)) x hx)

end FiniteJulia
