import FiniteJulia.Germs.IntervalLimit
import FiniteJulia.Kneser.Uniqueness

open Filter Metric Set Topology
open scoped Topology

namespace FiniteJulia

/-- Convergence on reciprocal integers identifies all local analytic limits
on a fixed connected open neighborhood of the real unit interval. -/
theorem interval_limit_of_samples
    (h : ∀ k : ℕ, Tendsto (fun n => juliaEval n (1 / ((k : ℂ) + 1))) atTop
      (𝓝 (P (1 / ((k : ℂ) + 1))))) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → (x : ℂ) ∈ U) ∧ U ⊆ Metric.ball 0 R ∧
      TendstoLocallyUniformlyOn juliaEval P atTop U := by
  obtain ⟨d, hd, V, hV, _, hReal, _, _, hseq⟩ := julia_interval_subsequence
  let W := V ∩ ball (0 : ℂ) R
  let U := connectedComponentIn W (0 : ℂ)
  have hW : IsOpen W := hV.inter isOpen_ball
  have hU : IsOpen U := hW.connectedComponentIn
  have hUpre : IsPreconnected U := isPreconnected_connectedComponentIn
  have hUV : U ⊆ V := (connectedComponentIn_subset W 0).trans inter_subset_left
  have hUR : U ⊆ ball (0 : ℂ) R := (connectedComponentIn_subset W 0).trans inter_subset_right
  let S := Complex.ofReal '' Icc (0 : ℝ) 1
  have hS : IsPreconnected S :=
    (convex_Icc (0 : ℝ) 1).isPreconnected.image _ Complex.continuous_ofReal.continuousOn
  have hS0 : (0 : ℂ) ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hSW : S ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hReal x hx.1 hx.2, mem_ball_zero_iff.mpr ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.trans_lt upperFixedPoint_spec.one_lt
  have hSU : S ⊆ U := hS.subset_connectedComponentIn hS0 hSW
  have hReU (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : (x : ℂ) ∈ U :=
    hSU ⟨x, ⟨hx, hx1⟩, rfl⟩
  let sample (k : ℕ) : ℂ := 1 / ((k : ℂ) + 1)
  have hsample (k : ℕ) : sample k ∈ U := by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hpos : 0 < (k : ℝ) + 1 := zero_lt_one.trans_le hk
    have hs := hReU (1 / ((k : ℝ) + 1)) (by positivity)
      ((div_le_one₀ hpos).mpr hk)
    simpa [sample] using hs
  have hsamp0 : Tendsto sample atTop (𝓝 (0 : ℂ)) := by
    simpa [sample, Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hsampWithin : Tendsto sample atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hsamp0, Eventually.of_forall fun k => ?_⟩
    have hne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
    simpa [sample] using (div_ne_zero (one_ne_zero : (1 : ℂ) ≠ 0) hne)
  have hsubseq (v : ℕ → ℕ) (hv : StrictMono v) :
      ∃ u : ℕ → ℕ, StrictMono u ∧
        TendstoLocallyUniformlyOn (juliaEval ∘ v ∘ u) P atTop U := by
    obtain ⟨u, F, hu, hF, hhol, _, _, _⟩ := hseq v hv
    have hFU := hF.mono hUV
    have he (k : ℕ) : F (sample k) = P (sample k) :=
      tendsto_nhds_unique (hFU.tendsto_at (hsample k)) ((h k).comp (hv.comp hu).tendsto_atTop)
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = P z :=
      hsampWithin.frequently (Frequently.of_forall he)
    have hEq : EqOn F P U :=
      ((hhol.mono hUV).analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
        (P_analytic.mono hUR) hUpre (hSU hS0) hfreq
    exact ⟨u, hu, hFU.congr_right hEq⟩
  refine ⟨U, hU, hUpre, hReU, hUR, ?_⟩
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
  intro K hKU hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hn
  have hfreq : ∃ᶠ n : ℕ in atTop, ¬ ∀ z ∈ K, dist (P z) (juliaEval n z) < ε := by
    simpa only [Filter.Frequently, not_not] using hn
  obtain ⟨v, hv, hbad⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨u, _, hgood⟩ := hsubseq v hv
  have hg := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hgood K hKU hK
  have hnear := Metric.tendstoUniformlyOn_iff.mp hg ε hε
  obtain ⟨n, hn⟩ := hnear.exists
  exact hbad (u n) hn

/-- Reciprocal-point convergence also fixes every Taylor coefficient of the
Julia polynomial sequence. -/
theorem coeff_limit_of_samples
    (h : ∀ k : ℕ, Tendsto (fun n => juliaEval n (1 / ((k : ℂ) + 1))) atTop
      (𝓝 (P (1 / ((k : ℂ) + 1))))) (j : ℕ) :
    Tendsto (fun n => (juliaPoly n).coeff j) atTop
      (𝓝 (iteratedDeriv j P 0 / (j.factorial : ℂ))) := by
  obtain ⟨U, hU, _, hReal, _, hlim⟩ := interval_limit_of_samples h
  have hzero : (0 : ℂ) ∈ U := by simpa using hReal 0 le_rfl zero_le_one
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzero)
  apply coeff_tendsto_of_uniformOn_compacts hr _ j
  intro K hK hKr
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim K (hKr.trans hrU) hK

end FiniteJulia
