import FiniteJulia.Tip.TipDisk

/-! Exclusion of peaks in the boundary layer. A bounded product of degree
and distance gives compactness across the exterior sector. No vanishing
of the residual on that sector is needed. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology
noncomputable section
namespace TipZoom
variable (t : TipZoom)

def size (i : ℕ) : ℝ := (t.n i : ℝ) * Real.exp (t.a i)

theorem size_nonneg (i : ℕ) : 0 ≤ t.size i := by unfold size; positivity

theorem power_bound {M : ℝ} (hm : ∀ᶠ i in t.filt, t.size i ≤ M) (v : ℂ) :
    ∀ᶠ p in t.near v, ‖t.power p.1 p.2‖ ≤
      Real.exp (9 / (2 * Real.sin t.δ) * M * Real.exp p.2.re) := by
  filter_upwards [tendsto_fst.eventually hm,t.near_chart v] with p hi hw
  have hδ := Real.sin_pos_of_pos_of_lt_pi hw.1.pos hw.1.lt
  rw [power, norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) hw.1.large_factor _).trans
  rw [← Real.exp_nat_mul, t.norm_s, Real.exp_le_exp]
  calc
    _ = 9 / (2 * Real.sin t.δ) * t.size p.1 * Real.exp p.2.re := by unfold size; ring
    _ ≤ _ := by gcongr

theorem H_mul {i : ℕ} {v : ℂ} (hw : t.power i v ≠ 0) :
    t.H i v * t.power i v = t.P i v := div_mul_cancel₀ _ hw

theorem C_mul {i : ℕ} {v : ℂ} (hw : t.power i v ≠ 0) :
    t.C i v * t.power i v = t.P i v - t.A i v * t.P i (v-fullTurn) := div_mul_cancel₀ _ hw

theorem near_up (v : ℂ) :
    Tendsto (fun p => (p.1,p.2+fullTurn)) (t.near v) (t.near (v+fullTurn)) :=
  tendsto_fst.prodMk (tendsto_snd.add_const _)

theorem near_down (v : ℂ) :
    Tendsto (fun p => (p.1,p.2-fullTurn)) (t.near v) (t.near (v-fullTurn)) :=
  tendsto_fst.prodMk (tendsto_snd.sub_const _)

theorem near_band {a b : ℝ} {v : ℂ} (hv : v.im ∈ Ioo a b) :
    ∀ᶠ p in t.near v, p.2.im ∈ Ioo a b :=
  (continuous_im.continuousAt.tendsto.comp tendsto_snd).eventually (isOpen_Ioo.mem_nhds hv)

theorem layer_band {M : ℝ} (hm : ∀ᶠ i in t.filt, t.size i ≤ M)
    {v : ℂ} (hv : v.im ∈ Ioo (-2 * Real.pi) Real.pi) : GermBound t.l t.Q v := by
  obtain ⟨c,h⟩ := t.control
  let f := fun z : ℂ => Real.exp (9 / (2 * Real.sin t.δ) * M * Real.exp z.re)
  have hf : Continuous f := by unfold f; fun_prop
  apply t.hold_Q
  apply GermBound.of_majorant (t.near_P_diff v)
    (b := fun z => tipEnv c z * max 1 (f z))
    (by unfold tipEnv; fun_prop)
  filter_upwards [t.near_band hv,h.inner v,h.outer v,(t.near_up v).eventually
    (h.inner (v+fullTurn)),t.power_bound hm v,t.near_power v] with p hy hi ho hj hb hw
  have he : 0 ≤ tipEnv c p.2 := mul_nonneg h.pos.le (Real.exp_pos _).le
  have hs := le_mul_of_one_le_right he (le_max_left (1 : ℝ) (f p.2))
  rcases le_total 0 p.2.im with hp | hp
  · exact (hi ⟨hp,hy.2.le⟩).1.trans hs
  rcases le_total (-Real.pi) p.2.im with hp' | hp'
  · rw [← t.H_mul hw.2, norm_mul]
    exact mul_le_mul (ho ⟨hp',hp⟩) (hb.trans (le_max_right _ _)) (norm_nonneg _) he
  have hi' : (p.2 + fullTurn).im ∈ Icc 0 Real.pi := by
    rw [add_im, fullTurn_im]
    constructor <;> linarith [hy.1]
  have hq : ‖t.P p.1 (p.2+fullTurn-fullTurn)‖ ≤ tipEnv c (p.2+fullTurn) := (hj hi').2.1
  rw [add_sub_cancel_right,tipEnv_add] at hq
  exact hq.trans hs


theorem layer_normal {M : ℝ} (hm : ∀ᶠ i in t.filt, t.size i ≤ M) (v : ℂ) :
    GermBound t.l t.Q v := by
  have ht : 0 < tipPeriod.im := by linarith [tipPeriod_width.1,Real.pi_pos]
  let a := (-Real.pi - tipPeriod.im) / 2
  obtain ⟨j,hj,_⟩ := existsUnique_add_zsmul_mem_Ico ht v.im a
  have hji : (v + j • tipPeriod).im ∈ Ioo (-2 * Real.pi) Real.pi := by
    rw [add_im, Complex.smul_im]
    have := tipPeriod_width.2
    have h₁ := hj.1
    have h₂ := hj.2
    dsimp only [a] at h₁ h₂
    constructor <;> linarith
  have hh := t.hold_period (t.layer_band hm hji)
    (fun i => ((t.Q_periodic i).zsmul j).neg)
  simpa using hh

/-- This covers positive finite limits of nᵢ exp(aᵢ), and also the finer
scales for which this product tends to zero. -/
theorem layer_vanish {M : ℝ} (hm : ∀ᶠ i in t.filt, t.size i ≤ M) (v : ℂ) :
    Tendsto (fun i => t.P i v) t.filt (𝓝 0) :=
  t.normal_vanish (t.layer_normal hm) v

end TipZoom
end
end FiniteJulia
