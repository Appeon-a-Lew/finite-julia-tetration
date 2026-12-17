import FiniteJulia.Selection.UpperTip
import FiniteJulia.Tip.EdgeCoreLimit
import FiniteJulia.Germs.IntervalIdentity

/-! The live-core uniqueness criterion identifies every subsequential limit
near the real interval. -/

namespace FiniteJulia
open Complex Filter Finset Metric Set Topology
open scoped ComplexConjugate
noncomputable section

private theorem juliaEval_im_zero (n : ℕ) (x : ℝ) : (juliaEval n (x : ℂ)).im = 0 := by
  apply conj_eq_iff_im.mp
  rw [juliaEval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1), map_sum]
  apply sum_congr rfl
  intro k _
  obtain ⟨q,hq⟩ := juliaPoly_rational n k
  simp only [hq,map_mul,map_pow,map_ratCast,conj_ofReal]

private theorem core_zero_nhds {δ : ℝ} {X Y : ℂ → ℂ}
    (hR : RegularLift δ X Y) (hX₀ : X 0 = 0) : liveCore X ∈ 𝓝 (0 : ℂ) := by
  have h₀ : (0 : ℂ) ≠ weldingUnit δ :=
    fun he => one_ne_zero ((weldingUnit_norm δ).symm.trans (he ▸ norm_zero))
  have h₁ : (0 : ℂ) ≠ conj (weldingUnit δ) := fun he =>
    one_ne_zero ((weldingUnit_norm δ).symm.trans ((norm_conj _).symm.trans (he ▸ norm_zero)))
  have hx := hR.xin 0 (by simp) h₀ h₁
  have himage : X '' ball 0 1 ∈ 𝓝 (X 0) :=
    map_nhds_of_analytic_regular hx.1 hx.2 (Filter.image_mem_map (ball_mem_nhds 0 zero_lt_one))
  rw [hX₀] at himage
  exact mem_of_superset himage subset_union_left

/-- Every ultrafilter limit of increasing degrees under the uniform weight
bound supplies an unnormalized Julia solution on the open welding core. -/
theorem core_ultrafilter_limit {δ : ℝ} {X Y : ℂ → ℂ}
    (hR : RegularLift δ X Y) (hX : DiffContOnCl ℂ X (ball 0 1)) (hX₀ : X 0 = 0)
    {l : Ultrafilter ℕ} {n : ℕ → ℕ} (hn : Tendsto n (l : Filter ℕ) atTop) {B : ℝ}
    (hB : 0 < B) (hb : ∀ n w, ‖w‖ ≤ 1 →
      ‖edgePoly δ w‖ * ‖juliaEval n (X w) / (B : ℂ)‖ ^ 2 ≤ 1 ∧
      ‖edgePoly δ w‖ * ‖juliaEval n (exp (X w)) / (B : ℂ)‖ ^ 2 ≤ 1) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (liveCore X) ∧ f 0 = 1 ∧
      (∀ z ∈ X '' ball (0 : ℂ) 1, f (exp z) = exp z * f z) ∧
      (∀ x : ℝ, (x : ℂ) ∈ liveCore X → (f x).im = 0) ∧
      (∃ C : ℝ, ∀ w : ℂ, ‖w‖ < 1 → ‖edgePoly δ w‖ * ‖f (X w)‖ ^ 2 ≤ C) ∧
      ∀ z ∈ liveCore X, Tendsto (fun i => juliaEval (n i) z) (l : Filter ℕ) (𝓝 (f z)) := by
  let p (i : ℕ) (z : ℂ) := juliaEval (n i) z / (B : ℂ)
  let G := germLim l p
  let f (z : ℂ) := (B : ℂ) * G z
  have hB₀ : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr hB.ne'
  have hh := core_germ_of_edge_weight (l := l) (n := n) (B := fun _ => B) hR
    (fun i w hw => hb (n i) w hw)
  have hG : AnalyticOnNhd ℂ G (liveCore X) := fun z hz => (hh z hz).analyticAt
  have ht (z : ℂ) (hz : z ∈ liveCore X) :
      Tendsto (fun i => juliaEval (n i) z) (l : Filter ℕ) (𝓝 (f z)) := by
    have he : Tendsto (fun i => p i z) (l : Filter ℕ) (𝓝 (G z)) := (hh z hz).tendsto_const
    apply (he.const_mul (B : ℂ)).congr'
    exact Eventually.of_forall fun i => by
      dsimp only [p]
      field_simp
  have h₀ : (0 : ℂ) ∈ liveCore X := Or.inl ⟨0,mem_ball_self zero_lt_one,hX₀⟩
  refine ⟨f, fun z hz => analyticAt_const.fun_mul (hG z hz), ?_, ?_, ?_, ?_, ht⟩
  · apply tendsto_nhds_unique (ht 0 h₀)
    simpa only [juliaEval,(juliaPoly_system _).2.1] using
      (tendsto_const_nhds : Tendsto (fun _ => (1 : ℂ)) (l : Filter ℕ) (𝓝 1))
  · intro z hz
    have hu : residual G z = 0 :=
      core_julia_of_edge_weight (l := l) (n := n) (B := fun _ => B) hR hX hX₀ hn
        (fun i w hw => hb (n i) w hw) z hz
    have hE : exp (-z) * G (exp z) = G z := sub_eq_zero.mp hu
    have hGz : G (exp z) = exp z * G z := by
      rw [← hE, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    simp only [f,hGz]
    ring
  · intro x hx
    exact tendsto_nhds_unique ((continuous_im.continuousAt.tendsto).comp (ht x hx))
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun i => (juliaEval_im_zero (n i) x).symm)))
  · refine ⟨B ^ 2, fun w hw => ?_⟩
    have hXw : X w ∈ liveCore X := Or.inl ⟨w,mem_ball_zero_iff.mpr hw,rfl⟩
    have htw := (ht (X w) hXw).norm.pow 2 |>.const_mul ‖edgePoly δ w‖
    apply le_of_tendsto htw
    apply Eventually.of_forall
    intro i
    have he := (hb (n i) w hw.le).1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB,div_pow,← mul_div_assoc,
      div_le_one (sq_pos_of_pos hB)] at he
    exact he

namespace LiftedCharts
variable {F X Y : ℂ → ℂ}
variable (hc : LiftedCharts (stripLiftAngle upperFixedPoint F)
  (stripLift upperFixedPoint F) X Y) (h : StripMap upperFixedPoint F)
include hc h

/-- Uniqueness of normalized Julia solutions on the live core fixes all
subsequential limits, yielding interval and coefficient convergence. -/
theorem convergence_of_core_unique
    (hu : ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (liveCore X) → f 0 = 1 →
      (∀ z ∈ X '' ball (0 : ℂ) 1, f (exp z) = exp z * f z) →
      (∀ x : ℝ, (x : ℂ) ∈ liveCore X → (f x).im = 0) →
      (∃ B : ℝ, ∀ w : ℂ, ‖w‖ < 1 →
        ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ * ‖f (X w)‖ ^ 2 ≤ B) →
      f =ᶠ[𝓝 (0 : ℂ)] P) :
    (∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ U) ∧ U ⊆ ball (0 : ℂ) R ∧
        TendstoLocallyUniformlyOn juliaEval P atTop U) ∧
    TendstoUniformlyOn (fun n (x : ℝ) => juliaEval n (x : ℂ)) (fun x => P (x : ℂ))
      atTop (Icc (0 : ℝ) 1) ∧
    (∀ j : ℕ, Tendsto (fun n => (juliaPoly n).coeff j) atTop
      (𝓝 (iteratedDeriv j P 0 / (j.factorial : ℂ)))) := by
  obtain ⟨B,hB,hbound⟩ := hc.uniform_edge_bound h
  have hR := hc.regular h
  obtain ⟨d,hd,V,hV,_,hVreal,_,_,hseq⟩ := julia_interval_subsequence
  let W := V ∩ ball (0 : ℂ) R
  let U := connectedComponentIn W (0 : ℂ)
  have hW : IsOpen W := hV.inter isOpen_ball
  have hU : IsOpen U := hW.connectedComponentIn
  have hUpre : IsPreconnected U := isPreconnected_connectedComponentIn
  have hUV : U ⊆ V := (connectedComponentIn_subset W 0).trans inter_subset_left
  have hUR : U ⊆ ball 0 R := (connectedComponentIn_subset W 0).trans inter_subset_right
  let S := Complex.ofReal '' Icc (0 : ℝ) 1
  have hS : IsPreconnected S :=
    (convex_Icc (0 : ℝ) 1).isPreconnected.image _ continuous_ofReal.continuousOn
  have hS0 : (0 : ℂ) ∈ S := ⟨0,⟨le_rfl,zero_le_one⟩,ofReal_zero⟩
  have hSW : S ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hVreal x hx.1 hx.2,mem_ball_zero_iff.mpr ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.trans_lt upperFixedPoint_spec.one_lt
  have hSU := hS.subset_connectedComponentIn hS0 hSW
  have hU₀ : (0 : ℂ) ∈ U := hSU hS0
  have hsubseq (v : ℕ → ℕ) (hv : StrictMono v) :
      ∃ u : ℕ → ℕ, StrictMono u ∧
        TendstoLocallyUniformlyOn (juliaEval ∘ v ∘ u) P atTop U := by
    obtain ⟨u,J,hu',hJ,hJa,_,_,_⟩ := hseq v hv
    let l := Ultrafilter.of (atTop : Filter ℕ)
    let n := v ∘ u
    have hn : Tendsto n (l : Filter ℕ) atTop :=
      ((hv.comp hu').tendsto_atTop).mono_left (Ultrafilter.of_le _)
    obtain ⟨f,hf,hf₀,hfJ,hfR,hfB,hlim⟩ :=
      core_ultrafilter_limit hR hc.inside hc.zero hn hB hbound
    have he := hu f hf hf₀ hfJ hfR hfB
    have hSame : J =ᶠ[𝓝 (0 : ℂ)] P := by
      filter_upwards [he,core_zero_nhds hR hc.zero,hV.eventually_mem (hUV hU₀)]
        with z hz hzD hzV
      have he₁ : Tendsto (fun i => juliaEval (n i) z) (l : Filter ℕ) (𝓝 (J z)) :=
        (hJ.tendsto_at hzV).mono_left (Ultrafilter.of_le _)
      exact (tendsto_nhds_unique he₁ (hlim z hzD)).trans hz
    have hEq : EqOn J P U := ((hJa.mono hUV).analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (P_analytic.mono hUR) hUpre hU₀ hSame
    exact ⟨u,hu',(hJ.mono hUV).congr_right hEq⟩
  have hlim : TendstoLocallyUniformlyOn juliaEval P atTop U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
    intro K hKU hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    by_contra hn
    have hfreq : ∃ᶠ n : ℕ in atTop, ¬ ∀ z ∈ K, dist (P z) (juliaEval n z) < ε := by
      simpa only [Filter.Frequently, not_not] using hn
    obtain ⟨v,hv,hbad⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨u,_,hgood⟩ := hsubseq v hv
    have hg := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hgood K hKU hK
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hg ε hε).exists
    exact hbad (u n) hn
  refine ⟨⟨U,hU,hUpre,fun x hx => hSU ⟨x,hx,rfl⟩,hUR,hlim⟩, ?_, ?_⟩
  · have hK : IsCompact S := isCompact_Icc.image continuous_ofReal
    have hUni := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim S hSU hK
    exact (hUni.comp Complex.ofReal).mono (fun x hx => ⟨x,hx,rfl⟩)
  · intro j
    obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hU₀)
    apply coeff_tendsto_of_uniformOn_compacts hr _ j
    intro K hK hKr
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim K (hKr.trans hrU) hK

end LiftedCharts
end
end FiniteJulia
