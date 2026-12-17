import FiniteJulia.Strip.PerronComparison
import FiniteJulia.Kneser.Montel
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! A version of Perron's method local to one coordinate disk. A family
closed under harmonic majorization of any two members has a harmonic
envelope there. Exponentiation avoids estimates on harmonic conjugates. -/

namespace FiniteJulia
open Metric Set Filter Topology

private theorem bounded_exp_subsequence {V : Set ℂ} (ho : IsOpen V)
    {G : ℕ → ℂ → ℂ} (hG : ∀ n, AnalyticOnNhd ℂ (G n) V)
    {C : ℝ} (hC : ∀ n, ∀ z ∈ V, (G n z).re ≤ C) :
    ∃ (v : ℕ → ℕ) (F : ℂ → ℂ), StrictMono v ∧ AnalyticOnNhd ℂ F V ∧
      ∀ z ∈ V, Tendsto (fun n => Real.exp (G (v n) z).re) atTop (𝓝 ‖F z‖) := by
  let g (n : ℕ) := Complex.exp ∘ G n
  have hd (n : ℕ) : DifferentiableOn ℂ (g n) V :=
    fun z hz => (hG n z hz).cexp.differentiableAt.differentiableWithinAt
  have hb (n : ℕ) (z : ℂ) (hz : z ∈ V) : ‖g n z‖ ≤ Real.exp C := by
    rw [show g n z = Complex.exp (G n z) from rfl, Complex.norm_exp]
    exact Real.exp_le_exp.mpr (hC n z hz)
  obtain ⟨v,F,hv,hf,hF⟩ := montel_subsequence_of_locally_bounded ho hd
    (fun z hz => ⟨V,ho.mem_nhds hz,Real.exp C,hb⟩)
  refine ⟨v,F,hv,hF.analyticOnNhd ho,fun z hz => ?_⟩
  exact (hf.tendsto_at hz).norm.congr' (Eventually.of_forall fun n => Complex.norm_exp _)

private theorem exp_comparison_limit {p : ℂ} {r : ℝ} (hr : 0 < r)
    {G : ℕ → ℂ → ℂ} (hG : ∀ n, AnalyticOnNhd ℂ (G n) (ball p r))
    (hneg : ∀ n, ∀ z ∈ ball p r, (G n z).re ≤ 0)
    (hzero : Tendsto (fun n => (G n p).re) atTop (𝓝 0)) :
    ∃ v : ℕ → ℕ, StrictMono v ∧
      ∀ z ∈ ball p r, Tendsto (fun n => Real.exp (G (v n) z).re) atTop (𝓝 1) := by
  obtain ⟨v,F,hv,hF,ht⟩ := bounded_exp_subsequence isOpen_ball hG hneg
  have hmax : ‖F p‖ = 1 := by
    rw [← Real.exp_zero]
    exact tendsto_nhds_unique (ht p (mem_ball_self hr))
      (Real.continuous_exp.continuousAt.tendsto.comp (hzero.comp hv.tendsto_atTop))
  have hm : IsMaxOn (norm ∘ F) (ball p r) p := by
    intro z hz
    change ‖F z‖ ≤ ‖F p‖
    rw [hmax, ← Real.exp_zero]
    exact le_of_tendsto (ht z hz)
      (Eventually.of_forall fun n => Real.exp_le_exp.mpr (hneg _ _ hz))
  have he := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball p r).isPreconnected isOpen_ball hF.differentiableOn (mem_ball_self hr) hm
  refine ⟨v,hv,fun z hz => ?_⟩
  rw [← hmax, ← show ‖F z‖ = ‖F p‖ from he hz]
  exact ht z hz

theorem realPartAt_of_exp_eq_norm {u : ℂ → ℝ} {p : ℂ} {F : ℂ → ℂ}
    (ha : AnalyticAt ℂ F p) (he : ∀ᶠ z in 𝓝 p, Real.exp (u z) = ‖F z‖) :
    RealPartAt u p := by
  have hne : F p ≠ 0 := norm_ne_zero_iff.mp (he.self_of_nhds ▸ (Real.exp_pos _).ne')
  have hlog := (ha.div (analyticAt_const (v := F p)) hne).clog (by
    change F p / F p ∈ Complex.slitPlane
    rw [div_self hne]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))
  refine ⟨_,hlog.add (analyticAt_const (v := (u p : ℂ))),?_⟩
  filter_upwards [he] with z hz
  change (Complex.log (F z / F p) + (u p : ℂ)).re = u z
  rw [Complex.add_re, Complex.ofReal_re, Complex.log_re, norm_div, ← hz, ← he.self_of_nhds,
    ← Real.exp_sub, Real.log_exp, sub_add_cancel]

/-- A bounded family with pointwise suprema and pairwise harmonic
majorants in the family has a harmonic supremum near the center. -/
theorem perron_envelope {ι : Type*} [Nonempty ι] {f : ι → ℂ → ℝ} {u : ℂ → ℝ}
    {p : ℂ} {r : ℝ} (hr : 0 < r)
    (hSup : ∀ z ∈ ball p r, IsLUB (range fun i => f i z) (u z))
    {C : ℝ} (hC : ∀ z ∈ ball p r, u z ≤ C)
    (hraise : ∀ i j : ι, ∃ (k : ι) (F : ℂ → ℂ), AnalyticOnNhd ℂ F (ball p r) ∧
      ∀ z ∈ ball p r, f i z ≤ (F z).re ∧ f j z ≤ (F z).re ∧ (F z).re = f k z) :
    RealPartAt u p := by
  have hle (i : ι) (z : ℂ) (hz : z ∈ ball p r) : f i z ≤ u z :=
    (hSup z hz).1 (mem_range_self i)
  have hp := mem_ball_self (x := p) hr
  have hs := hSup p hp
  obtain ⟨a,_,hat,ham⟩ := exists_seq_tendsto_sSup (range_nonempty (fun i => f i p)) hs.bddAbove
  rw [hs.csSup_eq (range_nonempty _)] at hat
  choose i hi using ham
  choose j G hG hg using fun n => hraise (i n) (i n)
  have hbase (n : ℕ) (z : ℂ) (hz : z ∈ ball p r) : (G n z).re ≤ u z :=
    (hg n z hz).2.2.trans_le (hle _ z hz)
  have hcenter : Tendsto (fun n => (G n p).re) atTop (𝓝 (u p)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hat tendsto_const_nhds
      (fun n => (hi n).symm.trans_le (hg n p hp).1) (fun n => hbase n p hp)
  obtain ⟨v,F,hv,hF,hlim⟩ := bounded_exp_subsequence isOpen_ball hG
    (fun n z hz => (hbase n z hz).trans (hC z hz))
  apply realPartAt_of_exp_eq_norm (hF p hp)
  filter_upwards [ball_mem_nhds p hr] with z hz
  refine le_antisymm ?_ (le_of_tendsto (hlim z hz)
    (Eventually.of_forall fun n => Real.exp_le_exp.mpr (hbase _ _ hz)))
  have htest (k : ι) : Real.exp (f k z) ≤ ‖F z‖ := by
    choose l H hH hh using fun n => hraise (j (v n)) k
    let D (n : ℕ) := G (v n) - H n
    have hd (n : ℕ) : AnalyticOnNhd ℂ (D n) (ball p r) :=
      fun w hw => (hG _ w hw).sub (hH _ w hw)
    have hn (n : ℕ) (w : ℂ) (hw : w ∈ ball p r) : (D n w).re ≤ 0 :=
      sub_nonpos.mpr ((hg _ w hw).2.2.trans_le (hh n w hw).1)
    have hc : Tendsto (fun n => (D n p).re) atTop (𝓝 0) := by
      have hl := (hcenter.comp hv.tendsto_atTop).sub_const (u p)
      rw [sub_self] at hl
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
        (fun n => sub_le_sub_left ((hh n p hp).2.2.trans_le (hle _ _ hp)) _) (fun n => hn n p hp)
    obtain ⟨w,hw,ht⟩ := exp_comparison_limit hr hd hn hc
    have hm := (ht z hz).const_mul (Real.exp (f k z))
    rw [mul_one] at hm
    apply le_of_tendsto_of_tendsto hm ((hlim z hz).comp hw.tendsto_atTop)
    refine Eventually.of_forall fun n => ?_
    change Real.exp _ * Real.exp (D (w n) z).re ≤ Real.exp (G (v (w n)) z).re
    rw [← Real.exp_add, Real.exp_le_exp]
    change f k z + ((G (v (w n)) z).re - (H (w n) z).re) ≤ _
    linarith [(hh (w n) z hz).2.1]
  obtain ⟨k⟩ := ‹Nonempty ι›
  have hpos := (Real.exp_pos _).trans_le (htest k)
  rw [← Real.le_log_iff_exp_le hpos]
  apply (hSup z hz).2
  rintro _ ⟨i,rfl⟩
  exact (Real.le_log_iff_exp_le hpos).mpr (htest i)

end FiniteJulia
