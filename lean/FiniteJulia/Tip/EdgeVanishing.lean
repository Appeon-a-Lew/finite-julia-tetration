import FiniteJulia.Tip.EdgeCoreLimit
import FiniteJulia.Germs.IntervalLimit
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! If the normalizing constants diverge, the limits on both open chart
images vanish by the real interval bound and the Julia equation. -/

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

theorem edge_normalization_of_weight {l : Ultrafilter ℕ} {δ : ℝ} {Z X Y : ℂ → ℂ}
    (hX : LiftedCharts δ Z X Y) (hR : RegularLift δ X Y)
    (hcontact : ∀ w : ℂ, ‖w‖ = 1 → w ≠ weldingUnit δ → w ≠ conj (weldingUnit δ) →
      ChartContact (liveCore X) X Y w)
    {n : ℕ → ℕ} {B : ℕ → ℝ} (hn : Tendsto n (l : Filter ℕ) atTop) (hB : Tendsto B (l : Filter ℕ) atTop)
    (hb : ∀ i w, ‖w‖ ≤ 1 →
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (X w) / (B i : ℂ)‖ ^ 2 ≤ 1 ∧
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (exp (X w)) / (B i : ℂ)‖ ^ 2 ≤ 1) :
    EdgeNormalization l δ Z X Y n B := by
  refine ⟨hX, hR, hcontact, hb, ?_⟩
  let p (i : ℕ) (z : ℂ) := juliaEval (n i) z / (B i : ℂ)
  let F := germLim l p
  let U := X '' ball (0 : ℂ) 1
  have hg := core_germ_of_edge_weight (l := l) hR hb
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨w, hw, rfl⟩
    have hw' := mem_ball_zero_iff.mp hw
    have hh := hR.xin w hw'.le (fun h => hw'.ne (h ▸ weldingUnit_norm δ))
      (fun h => hw'.ne (h ▸ (norm_conj _).trans (weldingUnit_norm δ)))
    exact map_nhds_of_analytic_regular hh.1 hh.2 (Filter.image_mem_map (isOpen_ball.mem_nhds hw))
  have hUpre : IsPreconnected U :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ hX.inside.differentiableOn.continuousOn
  have h0 : (0 : ℂ) ∈ U := ⟨0, mem_ball_self zero_lt_one, hX.zero⟩
  have hol : AnalyticOnNhd ℂ F U := fun z hz => (hg z (Or.inl hz)).analyticAt
  obtain ⟨C, hC⟩ := julia_interval_bounded
  have hreal (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hxu : (x : ℂ) ∈ U) : F x = 0 := by
    have htx : Tendsto (fun i => p i x) (l : Filter ℕ) (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hlim := (tendsto_inv_atTop_zero.comp hB).const_mul C
      rw [mul_zero] at hlim
      filter_upwards [hlim.eventually (gt_mem_nhds hε), hB.eventually_ge_atTop (0 : ℝ)] with i hi hi₀
      change dist (juliaEval (n i) x / (B i : ℂ)) 0 < ε
      rw [dist_zero_right, norm_div, Complex.norm_of_nonneg hi₀, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right (hC (n i) x hx hx') (inv_nonneg.mpr hi₀)).trans_lt hi
    exact tendsto_nhds_unique (hg _ (Or.inl hxu)).tendsto_const htx
  have hz₀ : Tendsto ofReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hz' : Tendsto ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz₀, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact ofReal_ne_zero.mpr (ne_of_gt ht)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := by
    apply hz'.frequently
    apply Eventually.frequently
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), hz₀.eventually_mem (hU.mem_nhds h0)]
      with t ht ht' hu
    exact hreal t (le_of_lt ht) ht'.le hu
  have hvan : EqOn F (fun _ => (0 : ℂ)) U :=
    hol.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hUpre h0 hfreq
  have hEq := core_julia_of_edge_weight hR hX.inside hX.zero hn hb
  intro z hz
  refine ⟨hg z hz, ?_⟩
  have hFz : F z = 0 := by
    rcases hz with hz | ⟨w, hw, rfl⟩
    · exact hvan hz
    · have hXz : X w ∈ U := ⟨w, hw, rfl⟩
      have he : residual F (X w) = 0 := hEq (X w) hXz
      rw [residual, hvan hXz, sub_zero, mul_eq_zero] at he
      exact he.resolve_left (exp_ne_zero _)
  have ht := (hg z hz).tendsto_const
  change Tendsto (fun i => p i z) (l : Filter ℕ) (𝓝 (F z)) at ht
  rwa [hFz] at ht

end FiniteJulia
