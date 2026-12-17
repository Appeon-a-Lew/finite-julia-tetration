import FiniteJulia.Selection.CoreTipDescent

/-! The local descent controls the Julia limit at every height of the raw
tip band. A shift by the difference period supplies the two ends of the band. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology
noncomputable section

private theorem stripExp_difference_add (q : ℂ) :
    stripExp tipDifferencePeriod (q + tipDifferencePeriod) = stripExp tipDifferencePeriod q := by
  have hn : tipDifferencePeriod ≠ 0 := fun he => by
    have h := tipDifferencePeriod_bounds.2.1
    rw [he,zero_im] at h
    norm_num at h
  unfold stripExp stripFrequency
  rw [mul_add, ← fullTurn, div_mul_cancel₀ _ hn, exp_add, exp_fullTurn, mul_one]

namespace TipForm
variable {δ : ℝ} {Z X Y f : ℂ → ℂ} (d : TipForm Z) (hc : LiftedCharts δ Z X Y)
include hc

/-- The descended Koenigs ratio has a single analytic germ along all
sufficiently far-left points of the original open band. -/
theorem raw_core_descent (hf : AnalyticOnNhd ℂ f (liveCore X))
    (hj : ∀ z ∈ X '' ball (0 : ℂ) 1, f (exp z) = exp z * f z) {B : ℝ}
    (hb : ∀ w : ℂ, ‖w‖ < 1 → ‖edgePoly δ w‖ * ‖f (X w)‖ ^ 2 ≤ B) :
    ∃ a : ℝ, ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ q ∈ openUpperBand, q.re < a →
        let v := q + d.corr (exp q)
        f (d.raw q) = d.flatField v * G (stripExp tipDifferencePeriod v) := by
  obtain ⟨a,G,hG,hGa⟩ := d.flat_core_descent hc hf hj hb
  obtain ⟨c,hstep⟩ := d.flat_step
  have hCorr : ∀ᶠ t in 𝓝 (0 : ℂ), ‖d.corr t‖ < 1/10 :=
    d.corr_hol.continuousAt.norm.eventually (gt_mem_nhds (by simp [d.corr_zero]))
  have hUnit : ∀ᶠ t in 𝓝 (0 : ℂ), d.g t ≠ 0 :=
    d.unitHol.continuousAt.eventually_ne d.unit
  obtain ⟨b,hb'⟩ := exp_left_eventually (hCorr.and hUnit)
  let D := tipDifferencePeriod
  let A := min b (min (d.A - 1) (min (a - 1) (c - 1)))
  refine ⟨A,G,hG,?_⟩
  intro q hq hqA
  obtain ⟨hqC,hqU⟩ := hb' q (hqA.trans_le (min_le_left _ _))
  let v := q + d.corr (exp q)
  have hflat : d.raw q = d.flat v := d.raw_flat hqU
  have hqc : q.re < d.A := (hqA.trans_le (min_le_of_right_le (min_le_left _ _))).trans
    (sub_lt_self _ zero_lt_one)
  have hraw : d.raw q ∈ X '' ball (0 : ℂ) 1 := by
    have he : Z q = d.raw q := d.chart _ ⟨hq.1.le,by linarith [hq.2.1,Real.pi_pos],hq.2.2.le⟩ hqc
    rw [← he]
    obtain ⟨w,hwi,hwn,_,he⟩ := hc.lift.upper_preimage hq
    exact ⟨w,mem_ball_zero_iff.mpr hwn,(hc.xu w hwi.le hwn.le).trans he⟩
  have hvI : -(1/10 : ℝ) < v.im ∧ v.im < Real.pi + 1/10 := by
    rw [show v.im = q.im + (d.corr (exp q)).im from add_im _ _]
    have h := abs_lt.mp ((abs_im_le_norm _).trans_lt hqC)
    exact ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩
  have hvR : v.re < q.re + 1/10 := by
    rw [show v.re = q.re + (d.corr (exp q)).re from add_re _ _]
    linarith [(abs_lt.mp ((abs_re_le_norm _).trans_lt hqC)).2]
  have hDa := tipDifferencePeriod_bounds
  have hva : v.re < a := by
    have h := hqA.trans_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
    linarith
  have hvc : v.re < c := by
    have h := hqA.trans_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
    linarith
  have hvc' : (v - D).re < c := by
    rw [sub_re]
    linarith [hDa.1.1]
  have hτ : ∀ u : ℂ, -(1/10 : ℝ) < u.im → u.im < Real.pi + 1/10 → |u.im| ≤ 4 := by
    intro u h₁ h₂
    apply abs_le.mpr
    constructor <;> linarith [Real.pi_lt_d6]
  have hgoal : f (d.flat v) = d.flatField v * G (stripExp D v) := by
    by_cases hv₀ : (1/4 : ℝ) < v.im
    · by_cases hv₁ : v.im < (1/4 : ℝ) + D.im + 1/2
      · exact (hGa v ⟨hva,hv₀,hv₁⟩).2
      · have hvs : v - D ∈ leftHalfStrip D a (1/4) (1/2) := by
          refine ⟨?_, ?_, ?_⟩
          · rw [sub_re]
            linarith [hDa.1.1]
          · rw [sub_im]
            linarith
          · rw [sub_im]
            linarith [hvI.2,hDa.2.1,Real.pi_lt_d6]
        have hvI' : |(v - D).im| ≤ 4 := by
          apply hτ
          · linarith [hvs.2.1]
          · rw [sub_im]
            linarith [hvI.2,hDa.2.1]
        obtain ⟨h₁,h₂⟩ := hstep (v - D) hvc' hvI'
        have hS := stripExp_difference_add (v - D)
        rw [sub_add_cancel] at h₁ h₂ hS
        obtain ⟨hm,hEq⟩ := hGa (v - D) hvs
        rw [h₁, hj _ hm, hEq, h₂, hS, mul_assoc]
    · have hvs : v + D ∈ leftHalfStrip D a (1/4) (1/2) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [add_re]
          have h := hqA.trans_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
          linarith [hDa.1.2]
        · rw [add_im]
          linarith [hvI.1,hDa.2.1]
        · rw [add_im]
          linarith
      obtain ⟨h₁,h₂⟩ := hstep v hvc (hτ v hvI.1 hvI.2)
      have hEq := (hGa (v + D) hvs).2
      have hV : d.flat v ∈ X '' ball (0 : ℂ) 1 := hflat ▸ hraw
      rw [h₁, hj _ hV, h₂, stripExp_difference_add, mul_assoc] at hEq
      exact mul_left_cancel₀ (exp_ne_zero _) hEq
  change f (d.raw q) = _
  rw [hflat]
  exact hgoal

/-- A live-core limit with the edge weight bound vanishes at least linearly
along the open welding band approaching the upper fixed point. -/
theorem core_tip_bounded (hf : AnalyticOnNhd ℂ f (liveCore X))
    (hj : ∀ z ∈ X '' ball (0 : ℂ) 1, f (exp z) = exp z * f z) {B : ℝ}
    (hb : ∀ w : ℂ, ‖w‖ < 1 → ‖edgePoly δ w‖ * ‖f (X w)‖ ^ 2 ≤ B) :
    ∃ A C : ℝ, 0 < C ∧ ∀ q ∈ openUpperBand, q.re < A →
      ‖f (d.raw q)‖ ≤ C * ‖d.raw q - upperFixedPoint‖ := by
  obtain ⟨a,G,hG,hGa⟩ := d.raw_core_descent hc hf hj hb
  let L := upperFixedPoint
  let D := tipDifferencePeriod
  let k := ‖deriv d.ψ 0‖ / 2
  let Cψ := ‖deriv d.ψ 0‖ + 1
  let CG := ‖G 0‖ + 1
  have hk : 0 < k := half_pos (norm_pos_iff.mpr d.reg)
  have hψsmall : ∀ᶠ t in 𝓝 (0 : ℂ), ‖deriv d.ψ t‖ ≤ Cψ ∧ k ≤ ‖dslope d.ψ 0 t‖ := by
    have h₁ := d.hol.deriv.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one ‖deriv d.ψ 0‖))
    have h₂ := (analyticAt_dslope d.hol 0).continuousAt.norm.eventually
      (le_mem_nhds (show k < ‖dslope d.ψ 0 0‖ by
        rw [dslope_same]
        exact half_lt_self (norm_pos_iff.mpr d.reg)))
    exact h₁.and h₂
  obtain ⟨b,hb'⟩ := d.flatInput_left_eventually hψsmall
  have hGsmall : ∀ᶠ t in 𝓝 (0 : ℂ), ‖G t‖ ≤ CG :=
    hG.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨c,hc'⟩ := exp_mul_left_eventually
    (show 0 < (stripFrequency D).re by linarith [tipDifference_frequency_re]) (H := 4) hGsmall
  have hdSmall : ∀ᶠ t in 𝓝 (0 : ℂ), ‖d.corr t‖ < 1/10 ∧ d.g t ≠ 0 :=
    (d.corr_hol.continuousAt.norm.eventually (gt_mem_nhds (by simp [d.corr_zero]))).and
      (d.unitHol.continuousAt.eventually_ne d.unit)
  obtain ⟨d₀,hd₀⟩ := exp_left_eventually hdSmall
  let A := min a (min d₀ (min (b - 1) (c - 1)))
  refine ⟨A, Cψ * CG / k, div_pos (by dsimp [Cψ, CG]; positivity) hk, ?_⟩
  intro q hq hqA
  obtain ⟨hqC,hqU⟩ := hd₀ q (hqA.trans_le (min_le_of_right_le (min_le_left _ _)))
  let v := q + d.corr (exp q)
  have hvi : |v.im| ≤ 4 := by
    rw [show v.im = q.im + (d.corr (exp q)).im from add_im _ _]
    have h := abs_lt.mp ((abs_im_le_norm _).trans_lt hqC)
    exact abs_le.mpr ⟨by linarith [hq.2.1],by linarith [hq.2.2,Real.pi_lt_d6]⟩
  have hvR : v.re < q.re + 1 := by
    rw [show v.re = q.re + (d.corr (exp q)).re from add_re _ _]
    linarith [(abs_lt.mp ((abs_re_le_norm _).trans_lt hqC)).2]
  have hvb : v.re < b := by
    have h := hqA.trans_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
    linarith
  have hvc : v.re < c := by
    have h := hqA.trans_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
    linarith
  obtain ⟨hψB,hsl⟩ := hb' v hvb hvi
  have hGB : ‖G (stripExp D v)‖ ≤ CG := hc' v hvc hvi
  have hEq := hGa q hq (hqA.trans_le (min_le_left _ _))
  have hform : d.raw q = d.ψ (d.flatInput v) := d.raw_flat hqU
  have hdist : ‖d.flatInput v‖ * k ≤ ‖d.raw q - L‖ := by
    rw [hform]
    have hfac : d.flatInput v * dslope d.ψ 0 (d.flatInput v) = d.ψ (d.flatInput v) - L := by
      simpa only [sub_zero, smul_eq_mul, d.base] using sub_smul_dslope d.ψ 0 (d.flatInput v)
    rw [← hfac,norm_mul]
    exact mul_le_mul_of_nonneg_left hsl (norm_nonneg _)
  rw [hEq, flatField, norm_mul, norm_mul]
  calc
    _ ≤ (‖d.flatInput v‖ * Cψ) * CG :=
      mul_le_mul (mul_le_mul_of_nonneg_left hψB (norm_nonneg _)) hGB (norm_nonneg _)
        (by dsimp [Cψ]; positivity)
    _ = (Cψ * CG / k) * (‖d.flatInput v‖ * k) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hdist (by dsimp [Cψ,CG]; positivity)

end TipForm
end
end FiniteJulia
