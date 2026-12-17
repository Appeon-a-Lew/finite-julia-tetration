import FiniteJulia.Selection.WeldingRealOrder
import FiniteJulia.Selection.WeldSets
import FiniteJulia.Selection.RegularLiftProof
import FiniteJulia.Selection.WeldingLiveContact

/-! On each regular point of the upper half disk, at least one of the two
Julia representatives belongs to the open core. Thus a limit field has a
single analytic trace, even at the parts of the circle where its original
representative need not itself be in the open core. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

abbrev weldRegular (u : ℂ) := weldClosed \ {u}

theorem weldTop_regular {u : ℂ} : weldTop u ⊆ weldRegular u :=
  fun _ h => ⟨⟨h.1.le,h.2.1⟩,h.2.2⟩

theorem interior_weldTop {u : ℂ} (hu : ‖u‖ = 1) : weldInterior ⊆ weldTop u :=
  fun _ h => ⟨h.1,h.2.le,fun he => h.2.ne (he ▸ hu)⟩

theorem weldClosed_closure : weldClosed ⊆ closure weldInterior := by
  intro w hw
  let f := fun t : ℝ => ((1-t : ℝ) : ℂ) * w + (t : ℂ) * I / 2
  have hf : Tendsto f (𝓝[>] 0) (𝓝 w) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f] using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply mem_closure_of_tendsto hf
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
  have h₀ : 0 < t := ht
  have h₁ : t < 1 := ht'
  constructor
  · simp only [f,add_im,div_ofNat_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,I_im,mul_one]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁.le) hw.1) (half_pos h₀)
  · apply (norm_add_le _ _).trans_lt
    rw [norm_mul,norm_div,norm_mul,norm_I,Complex.norm_of_nonneg h₀.le,
      Complex.norm_of_nonneg (sub_nonneg.mpr h₁.le),norm_ofNat,mul_one]
    linarith [mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.mpr h₁.le)]

theorem weldRegular_convex {u : ℂ} (hu : ‖u‖ = 1) : Convex ℝ (weldRegular u) := by
  have hc : Convex ℝ (closedBall (0 : ℂ) 1 \ {u}) := by
    apply convex_iff_openSegment_subset.mpr
    intro x hx y hy z hz
    by_cases h : x = y
    · subst y
      rw [openSegment_same,mem_singleton_iff] at hz
      exact hz ▸ hx
    · have hi := (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset hx.1 hy.1 h hz
      rw [interior_closedBall _ one_ne_zero] at hi
      exact ⟨ball_subset_closedBall hi, fun he => (mem_ball_zero_iff.mp hi).ne
        ((show z = u from he) ▸ hu)⟩
  have he : weldRegular u = {z : ℂ | 0 ≤ z.im} ∩ (closedBall (0 : ℂ) 1 \ {u}) := by
    ext z
    simp [weldRegular,weldClosed,and_assoc]
  rw [he]
  exact (convex_halfSpace_ge ⟨add_im,smul_im⟩ 0).inter hc

/-- Properties of a candidate subsequential limit in the interior charts. -/
structure CoreJulia (δ : ℝ) (X f : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ f (liveCore X)
  zero : f 0 = 1
  step : ∀ z ∈ X '' ball 0 1, f (exp z) = exp z * f z
  real : ∀ x : ℝ, (x : ℂ) ∈ liveCore X → (f x).im = 0
  weight : ∃ B : ℝ, ∀ w : ℂ, ‖w‖ < 1 → ‖edgePoly δ w‖ * ‖f (X w)‖ ^ 2 ≤ B

/-- Trace of the Julia field in the first coordinate. -/
structure WeldField (u : ℂ) (X f G : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ G (weldRegular u)
  base : ∀ w ∈ weldRegular u, X w ∈ liveCore X → G w = f (X w)
  next : ∀ w ∈ weldRegular u, exp (X w) ∈ liveCore X → exp (X w) * G w = f (exp (X w))
  real : ∀ w ∈ weldClosed, w.im = 0 → (G w).im = 0

variable {δ : ℝ} {Z X Y G f : ℂ → ℂ}
namespace LiftedCharts

theorem unit_pos (hc : LiftedCharts δ Z X Y) : 0 < (weldingUnit δ).im := by
  rw [weldingUnit_im]
  exact Real.sin_pos_of_pos_of_lt_pi hc.lift.pos hc.lift.lt

theorem regular_ne_conj (hc : LiftedCharts δ Z X Y) {w : ℂ}
    (hw : w ∈ weldClosed) : w ≠ conj (weldingUnit δ) := by
  intro he
  have hn := hw.1
  rw [he,conj_im] at hn
  linarith [hc.unit_pos]

theorem real_regular (hc : LiftedCharts δ Z X Y) {w : ℂ}
    (hw : w ∈ weldClosed) (hi : w.im = 0) : w ∈ weldRegular (weldingUnit δ) := by
  refine ⟨hw, fun he => ?_⟩
  rw [show w = weldingUnit δ from he] at hi
  exact hc.unit_pos.ne hi.symm

theorem X_real (hc : LiftedCharts δ Z X Y) {w : ℂ} (hw : w ∈ weldClosed)
    (hi : w.im = 0) : (X w).im = 0 := by
  have hh : conj w = w := Complex.ext (conj_re _) (by rw [conj_im,hi,neg_zero])
  have he := hc.xs _ hw.2
  rw [hh] at he
  have := congrArg im he
  rw [conj_im] at this
  linarith

theorem X_regular (hc : LiftedCharts δ Z X Y) (hR : RegularLift δ X Y)
    {w : ℂ} (hw : w ∈ weldRegular (weldingUnit δ)) : AnalyticAt ℂ X w ∧ deriv X w ≠ 0 :=
  hR.xin w hw.1.2 hw.2 (hc.regular_ne_conj hw.1)

theorem core_alternative {F : ℂ → ℂ} (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    {w : ℂ} (hw : w ∈ weldRegular (weldingUnit (stripLiftAngle upperFixedPoint F))) :
    X w ∈ liveCore X ∨ exp (X w) ∈ liveCore X := by
  rcases hw.1.2.lt_or_eq with hn|hn
  · exact Or.inl (Or.inl ⟨w,mem_ball_zero_iff.mpr hn,rfl⟩)
  rcases (hc.strict_match_circle h w hn hw.2 (hc.regular_ne_conj hw.1)).2 with he|he
  · exact Or.inr he.2
  · exact Or.inl he.2
end LiftedCharts

theorem WeldField.eq_interior {u : ℂ} (h : WeldField u X f G) (hu : ‖u‖ = 1)
    {w : ℂ} (hw : w ∈ weldInterior) : G w = f (X w) :=
  h.base w (weldTop_regular (interior_weldTop hu hw))
    (Or.inl ⟨w,mem_ball_zero_iff.mpr hw.2,rfl⟩)

theorem CoreJulia.exists_trace {F : ℂ → ℂ} (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    (hf : CoreJulia (stripLiftAngle upperFixedPoint F) X f) :
    ∃ G : ℂ → ℂ, WeldField (weldingUnit (stripLiftAngle upperFixedPoint F)) X f G := by
  let u := weldingUnit (stripLiftAngle upperFixedPoint F)
  have hu : ‖u‖ = 1 := weldingUnit_norm _
  have hsub : weldInterior ⊆ weldRegular u := (interior_weldTop hu).trans weldTop_regular
  have hcl : weldRegular u ⊆ closure weldInterior := fun _ hw => weldClosed_closure hw.1
  have hX (w : ℂ) (hw : w ∈ weldRegular u) := (hc.X_regular (hc.regular h) hw).1
  have hlocal (w : ℂ) (hw : w ∈ weldRegular u) :
      ∃ H : ℂ → ℂ, AnalyticAt ℂ H w ∧ H =ᶠ[𝓝[weldInterior] w] f ∘ X := by
    rcases hc.core_alternative h hw with he|he
    · exact ⟨f ∘ X, (hf.hol _ he).comp (hX _ hw), EventuallyEq.rfl⟩
    have heX := (hX _ hw).cexp
    refine ⟨fun z => f (exp (X z)) / exp (X z),
      ((hf.hol _ he).comp' (f := fun z => exp (X z)) heX).fun_div heX (exp_ne_zero _), ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    simp only [Function.comp_apply, hf.step (X z) ⟨z,mem_ball_zero_iff.mpr hz.2,rfl⟩,
      mul_div_cancel_left₀ _ (exp_ne_zero _)]
  obtain ⟨G,hG,hGf⟩ := analytic_extension_on_convex weldInterior_open
    (weldRegular_convex hu) hsub hcl hlocal
  have hb (w : ℂ) (hw : w ∈ weldRegular u) (he : X w ∈ liveCore X) : G w = f (X w) := by
    apply (analytic_germs_agree_of_within weldInterior_open (hcl hw) (hG w hw)
      ((hf.hol _ he).comp (hX _ hw)) _).eq_of_nhds
    exact eventually_mem_nhdsWithin.mono fun _ hz => hGf hz
  have hn (w : ℂ) (hw : w ∈ weldRegular u) (he : exp (X w) ∈ liveCore X) :
      exp (X w) * G w = f (exp (X w)) := by
    apply (analytic_germs_agree_of_within weldInterior_open (hcl hw)
      ((hX _ hw).cexp.fun_mul (hG w hw)) ((hf.hol _ he).comp' (f := fun z => exp (X z)) (hX _ hw).cexp) _).eq_of_nhds
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    rw [hGf hz,Function.comp_apply, hf.step (X z) ⟨z,mem_ball_zero_iff.mpr hz.2,rfl⟩]
    rfl
  refine ⟨G,hG,hb,hn,?_⟩
  intro w hw hi
  have hwr := hc.real_regular hw hi
  have hr := hc.X_real hw hi
  have hr' {z : ℂ} (hz : z.im = 0) (he : z ∈ liveCore X) : (f z).im = 0 := by
    have hh : (z.re : ℂ) = z := Complex.ext (ofReal_re _) (by rw [ofReal_im,hz])
    simpa only [hh] using hf.real z.re (hh.symm ▸ he)
  rcases hc.core_alternative h hwr with he|he
  · rw [hb w hwr he]
    exact hr' hr he
  · have hxe : (exp (X w)).im = 0 := by rw [exp_im,hr,Real.sin_zero,mul_zero]
    have hxf : (exp (X w)).re ≠ 0 := by
      rw [exp_re,hr,Real.cos_zero,mul_one]
      exact (Real.exp_pos _).ne'
    have hm := hr' hxe he
    rw [← hn w hwr he,mul_im,hxe,zero_mul,add_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left hxf

end
end FiniteJulia
