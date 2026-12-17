import FiniteJulia.Welding.StripLift
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Analytic descent through the exponential across the two edges of a band. -/

namespace FiniteJulia
open Complex Filter Set Topology

private theorem band_germs_agree {a x : ℝ} {f P Q : ℂ → ℂ}
    (hx : x < a) (hP : AnalyticAt ℂ P (atHeight x Real.pi))
    (hQ : AnalyticAt ℂ Q (atHeight x (-Real.pi)))
    (hPe : ∀ᶠ q in 𝓝 (atHeight x Real.pi), q ∈ leftBand → f q = P q)
    (hQe : ∀ᶠ q in 𝓝 (atHeight x (-Real.pi)), q ∈ leftBand → f q = Q q)
    (ha : a ≤ 0)
    (hs : ∀ t : ℝ, t < a → f (atHeight t (-Real.pi)) = f (atHeight t Real.pi)) :
    P =ᶠ[𝓝 (atHeight x Real.pi)] fun q => Q (q - fullTurn) := by
  have hshift : atHeight x Real.pi - fullTurn = atHeight x (-Real.pi) := by
    simp [atHeight, fullTurn]
    ring
  have hQa : AnalyticAt ℂ (fun q : ℂ => Q (q - fullTurn)) (atHeight x Real.pi) :=
    hQ.comp_of_eq (analyticAt_id.fun_sub analyticAt_const) hshift
  apply (hP.frequently_eq_iff_eventually_eq hQa).mp
  have ht (y : ℝ) : Tendsto (fun t : ℝ => atHeight t y) (𝓝 x) (𝓝 (atHeight x y)) :=
    (continuous_ofReal.add continuous_const).continuousAt.tendsto
  have htp : Tendsto (fun t : ℝ => atHeight t Real.pi) (𝓝[≠] x) (𝓝[≠] atHeight x Real.pi) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((ht _).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht h
    exact ht (by simpa only [mem_singleton_iff, atHeight_re] using congrArg Complex.re h)
  apply htp.frequently
  apply Eventually.frequently
  filter_upwards [(ht _).eventually hPe |>.filter_mono nhdsWithin_le_nhds,
    (ht _).eventually hQe |>.filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds hx).filter_mono nhdsWithin_le_nhds] with t htP htQ hta
  have ht₀ : t ≤ 0 := hta.le.trans ha
  have hp : atHeight t Real.pi ∈ leftBand := by
    simp [leftBand, ht₀, neg_le_self Real.pi_pos.le]
  have hm : atHeight t (-Real.pi) ∈ leftBand := by
    simp [leftBand, ht₀, neg_le_self Real.pi_pos.le]
  have hshift' : atHeight t Real.pi - fullTurn = atHeight t (-Real.pi) := by
    simp [atHeight, fullTurn]
    ring
  rw [hshift', ← htQ hm, ← htP hp, hs t hta]

/-- Matching analytic germs on the two edges make the principal-log
pullback holomorphic on the punctured disk. -/
theorem analytic_exp_band_descent {f : ℂ → ℂ} {a : ℝ} (ha : a ≤ 0)
    (hf : ∀ q ∈ leftBand, q.re < a → ∃ P : ℂ → ℂ, AnalyticAt ℂ P q ∧
      ∀ᶠ z in 𝓝 q, z ∈ leftBand → f z = P z)
    (hs : ∀ x : ℝ, x < a → f (atHeight x (-Real.pi)) = f (atHeight x Real.pi)) :
    (∀ w : ℂ, w ≠ 0 → ‖w‖ < Real.exp a → AnalyticAt ℂ (fun z => f (log z)) w) ∧
      ∀ q ∈ leftBand, q.re < a → f (log (exp q)) = f q := by
  refine ⟨?_, ?_⟩
  · intro w hw hwa
    let q := log w
    have hqa : q.re < a := by rw [show q.re = Real.log ‖w‖ from log_re w]; exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hw)).2 hwa
    have hqi : -Real.pi < q.im := by simpa [q, log_im] using neg_pi_lt_arg w
    have hqI : q.im ≤ Real.pi := by simpa [q, log_im] using arg_le_pi w
    have hq : q ∈ leftBand := ⟨hqa.le.trans ha, hqi.le, hqI⟩
    obtain ⟨P, hP, hPe⟩ := hf q hq hqa
    obtain ⟨v, hv, hvw, _, hvR⟩ := analytic_local_inverse_of_deriv_ne
      (f := exp) (p := q) analyticAt_cexp (by rw [Complex.deriv_exp]; exact exp_ne_zero _)
    have eqw : exp q = w := exp_log hw
    rw [eqw] at hv hvw hvR
    have hvt : Tendsto v (𝓝 w) (𝓝 q) := hvw ▸ hv.continuousAt.tendsto
    apply (hP.comp_of_eq hv hvw).congr
    have hvs : ∀ᶠ z in 𝓝 w, (v z).re < a ∧ -Real.pi < (v z).im :=
      hvt.eventually ((continuous_re.continuousAt.eventually (gt_mem_nhds hqa)).and
        (continuous_im.continuousAt.eventually (lt_mem_nhds hqi)))
    rcases hqI.lt_or_eq with hlt | heq
    · filter_upwards [hvR, hvs, hvt.eventually hPe,
        hvt.eventually (continuous_im.continuousAt.eventually (gt_mem_nhds hlt))] with z he hz hPz hzi
      change P (v z) = f (log z)
      rw [show log z = v z by exact (congrArg log he).symm.trans (log_exp hz.2 hzi.le)]
      exact (hPz ⟨hz.1.le.trans ha, hz.2.le, hzi.le⟩).symm
    · let x := q.re
      have hqeq : q = atHeight x Real.pi := by
        apply Complex.ext <;> simp [x, heq]
      have hqshift : q - fullTurn = atHeight x (-Real.pi) := by
        rw [hqeq]
        simp [atHeight, fullTurn]
        ring
      obtain ⟨Q, hQ, hQe⟩ := hf (atHeight x (-Real.pi))
        (by simp [leftBand, hqa.le.trans ha, neg_le_self Real.pi_pos.le, x]) (by simpa [x] using hqa)
      have he : P =ᶠ[𝓝 q] fun z => Q (z - fullTurn) := by
        rw [hqeq] at hP hPe ⊢
        exact band_germs_agree hqa hP hQ hPe hQe ha hs
      have hvs' : Tendsto (fun z => v z - fullTurn) (𝓝 w) (𝓝 (atHeight x (-Real.pi))) := by
        simpa only [hqshift] using hvt.sub_const fullTurn
      filter_upwards [hvR, hvs, hvt.eventually hPe, hvt.eventually he,
        hvs'.eventually hQe,
        hvs'.eventually (continuous_im.continuousAt.eventually
          (gt_mem_nhds (show (atHeight x (-Real.pi)).im < Real.pi by simp [Real.pi_pos])))]
        with z hz hvsmall hp hPQ hQz hzi
      rcases le_or_gt (v z).im Real.pi with hvi | hvi
      · change P (v z) = f (log z)
        rw [show log z = v z by exact (congrArg log hz).symm.trans (log_exp hvsmall.2 hvi)]
        exact (hp ⟨hvsmall.1.le.trans ha, hvsmall.2.le, hvi⟩).symm
      · have hlow : -Real.pi < (v z - fullTurn).im := by rw [sub_im, fullTurn_im]; linarith
        have hr : (v z - fullTurn).re = (v z).re := by simp
        have hlog : log z = v z - fullTurn := by
          rw [← log_exp hlow hzi.le, exp_sub, show exp fullTurn = 1 from exp_two_pi_mul_I,
            div_one, hz]
        change P (v z) = f (log z)
        rw [hlog, hPQ]
        exact (hQz ⟨by rw [hr]; exact hvsmall.1.le.trans ha, hlow.le, hzi.le⟩).symm
  · intro q hq hqa
    rcases hq.2.1.eq_or_lt with hqI | hqI
    · have hqeq : q = atHeight q.re (-Real.pi) := by
        apply Complex.ext <;> simp [← hqI]
      have he : exp (q + fullTurn) = exp q := by simp [exp_add, fullTurn, exp_two_pi_mul_I]
      have hq' : (q + fullTurn).im = Real.pi := by rw [add_im, fullTurn_im, ← hqI]; ring
      have hqeq' : q + fullTurn = atHeight q.re Real.pi := by
        apply Complex.ext <;> simp [hq']
      rw [← he, log_exp (by rw [hq']; linarith [Real.pi_pos]) hq'.le, hqeq', hqeq]
      simpa using (hs q.re hqa).symm
    · rw [log_exp hqI hq.2.2]

end FiniteJulia
