import FiniteJulia.Strip.StripSlices
import FiniteJulia.Strip.StripSeamLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.LocallyConstant.Basic

/-! Limits at the left end of the strip, uniformly in the height.
Limits of nonzero exponentials can be lifted without an ambiguity
depending on the point because each sufficiently far tail is connected. -/

namespace FiniteJulia
open Complex Metric Set Filter Topology
noncomputable section

variable {L : ℂ}

def stripEnd (L : ℂ) : Filter ℂ :=
  comap Complex.re atBot ⊓ 𝓟 {z : ℂ | 0 ≤ z.im ∧ z.im ≤ stripWidth L}

theorem eventually_stripEnd {q : ℂ → Prop} :
    (∀ᶠ z in stripEnd L, q z) ↔ ∃ c : ℝ, ∀ z : ℂ, z.re < c →
      0 ≤ z.im → z.im ≤ stripWidth L → q z := by
  rw [stripEnd,eventually_inf_principal,eventually_comap,eventually_atBot]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,fun z hx hy hz => hc _ hx.le z rfl ⟨hy,hz⟩⟩
  · rintro ⟨c,hc⟩
    refine ⟨c-1,?_⟩
    rintro x hx z rfl ⟨hy,hz⟩
    exact hc z (by linarith) hy hz

theorem stripEnd_left (L : ℂ) : Tendsto Complex.re (stripEnd L) atBot :=
  tendsto_atBot.mpr fun c => eventually_stripEnd.mpr ⟨c,fun _ hx _ _ => hx.le⟩

theorem stripEnd_horizontal {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ stripWidth L) :
    Tendsto (fun x => atHeight x y) atBot (stripEnd L) := by
  rw [stripEnd,tendsto_inf,tendsto_comap_iff,tendsto_principal]
  exact ⟨by simpa only [Function.comp_def,atHeight_re] using
    (tendsto_id : Tendsto (fun x : ℝ => x) atBot atBot),
    Eventually.of_forall fun x => by simp [hy,hy']⟩

theorem UpperFixed.stripEnd_seam (h : UpperFixed L) :
    Tendsto (fun x : ℝ => seamC L.im (x : ℂ)) atBot (stripEnd L) := by
  have ht : Tendsto (seamT L.im) atBot atBot := by
    simpa only [sub_add_cancel,id_eq] using h.seamT_sub_tendsto.add_atBot
      (tendsto_id : Tendsto (fun x : ℝ => x) atBot atBot)
  apply ((stripEnd_horizontal le_rfl h.stripWidth_pos.le).comp ht).congr'
  exact Eventually.of_forall fun x => by simp [atHeight,h.seamC_ofReal]

theorem stripEnd_exp (L : ℂ) : Tendsto Complex.exp (stripEnd L) (𝓝 0) :=
  Complex.tendsto_exp_comap_re_atBot.mono_left inf_le_left

private theorem constant_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℂ} (hf : Continuous f) {a : ℂ} (he : ∀ x, exp (f x) = a) :
    ∃ b, ∀ x, f x = b := by
  have hl : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro x
    have h0 : (f x - f x).im ∈ Ioo (-Real.pi) Real.pi := by
      simp [Real.pi_pos]
    have hn := (continuous_im.comp (hf.sub continuous_const)).continuousAt
      (x := x) |>.eventually (isOpen_Ioo.eventually_mem h0)
    filter_upwards [hn] with y hy
    have heq := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp ((he y).trans (he x).symm)
    have hlog := Complex.log_exp hy.1 hy.2.le
    rw [heq,Complex.log_one] at hlog
    exact sub_eq_zero.mp hlog.symm
  obtain ⟨b,hb⟩ := hl.exists_eq_const
  exact ⟨b,fun x => congrFun hb x⟩

theorem stripEnd_lift_exp {f : ℂ → ℂ} {a : ℂ}
    (hc : ∀ᶠ z in stripEnd L, ContinuousAt f z)
    (he : Tendsto (fun z => exp (f z)) (stripEnd L) (𝓝 a)) (ha : a ≠ 0) :
    ∃ b : ℂ, Tendsto f (stripEnd L) (𝓝 b) := by
  let R (z : ℂ) := exp (f z) / a
  have ht : Tendsto R (stripEnd L) (𝓝 1) := by
    simpa only [div_self ha] using he.div_const a
  have h1 : (1 : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simp))
  obtain ⟨c,hc'⟩ := eventually_stripEnd.mp (hc.and (ht.eventually (isOpen_slitPlane.eventually_mem h1)))
  let D := {z : ℂ | z.re < c ∧ 0 ≤ z.im ∧ z.im ≤ stripWidth L}
  have hD : Convex ℝ D := (convex_halfSpace_lt ⟨Complex.add_re,Complex.smul_re⟩ c).inter
    ((convex_halfSpace_ge ⟨Complex.add_im,Complex.smul_im⟩ 0).inter
      (convex_halfSpace_le ⟨Complex.add_im,Complex.smul_im⟩ (stripWidth L)))
  letI : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD.isPreconnected
  let g (z : ℂ) := f z - log (R z)
  have hg : ContinuousOn g D := by
    intro z hz
    obtain ⟨hf,hs⟩ := hc' z hz.1 hz.2.1 hz.2.2
    have hr : ContinuousAt R z := hf.cexp.div_const _
    exact (hf.sub ((analyticAt_clog hs).continuousAt.comp hr)).continuousWithinAt
  have hexp (z : D) : exp (g z) = a := by
    have hr : R z ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) ha
    rw [show g z = _ from rfl,exp_sub,exp_log hr]
    exact div_div_cancel₀ (exp_ne_zero _)
  obtain ⟨b,hb⟩ := constant_of_exp_eq hg.restrict hexp
  refine ⟨b,?_⟩
  have hh := (ht.clog h1).const_add b
  rw [Complex.log_one,add_zero] at hh
  apply hh.congr'
  apply eventually_stripEnd.mpr
  refine ⟨c,fun z hx hy hz => ?_⟩
  have heq : f z - log (R z) = b := hb ⟨z,hx,hy,hz⟩
  exact (sub_eq_iff_eq_add.mp heq).symm

/-- Two sides of a normalized strip end cannot differ by a fixed
nonzero jump when the function has a common limit there. -/
theorem UpperFixed.stripEnd_jump_zero (h : UpperFixed L) {f : ℂ → ℂ} {a k : ℂ}
    (ht : Tendsto f (stripEnd L) (𝓝 a))
    (hj : ∀ᶠ x : ℝ in atBot, f (atHeight x (stripWidth L)) = f (seamC L.im x) + k) :
    k = 0 := by
  have ht' := ht.comp (stripEnd_horizontal h.stripWidth_pos.le le_rfl)
  have hb := (ht.comp h.stripEnd_seam).add_const k
  exact (left_eq_add.mp (tendsto_nhds_unique (ht'.congr' hj) hb))

end
end FiniteJulia
