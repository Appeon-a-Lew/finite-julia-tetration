import FiniteJulia.Selection.WeldingRegular
import FiniteJulia.Welding.WeldingInfinity

/-! The exterior chart has a nonzero linear coefficient at infinity. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

private theorem WeldingLift.exterior_factor_nonzero {L : ℂ} {δ : ℝ} {Z Y g : ℂ → ℂ}
    (h : WeldingLift L δ Z) (hg : AnalyticAt ℂ g 0)
    (he : ∀ w : ℂ, 1 ≤ ‖w‖ → Y w = w * g w⁻¹)
    (hb : ∀ w : ℂ, 0 ≤ w.im → 1 ≤ ‖w‖ → Y w = liftLower δ Z L w) :
    g 0 ≠ 0 := by
  let W := weldingMobiusAtInfinity δ
  let P (z : ℂ) := log (W z)
  have hW₀ : W 0 = conj (weldingUnit δ) := weldingMobiusAtInfinity_zero δ
  obtain ⟨hP,hP₀,hPd⟩ := welding_log_atInfinity h.pos h.lt
  obtain ⟨f,hf,hf₀,hfd,hfe⟩ := h.pole
  let Q := f ∘ P
  have hP₀ : P 0 = liftPole δ := hP₀
  have hP : AnalyticAt ℂ P 0 := hP
  have hQa : AnalyticAt ℂ Q 0 := hf.comp_of_eq hP hP₀
  have hQ₀ : Q 0 = 0 := by simpa only [Q, Function.comp_apply, hP₀] using hf₀
  have hQd : deriv Q 0 ≠ 0 := by
    have hd : HasDerivAt f (deriv f (liftPole δ)) (P 0) := by rw [hP₀]; exact hf.differentiableAt.hasDerivAt
    rw [(hd.comp 0 hP.differentiableAt.hasDerivAt).deriv]
    exact mul_ne_zero hfd hPd
  let A (z : ℂ) := (dslope Q 0 z)⁻¹
  have hAa : AnalyticAt ℂ A 0 := (analyticAt_dslope hQa 0).inv (by simpa only [dslope_same] using hQd)
  have hAn : A 0 ≠ 0 := inv_ne_zero (by simpa only [dslope_same] using hQd)
  have hPg := (show Tendsto P (𝓝 0) (𝓝 (liftPole δ)) from hP₀ ▸ hP.continuousAt.tendsto).eventually hfe
  have hWs : W 0 ∈ slitPlane := by
    rw [hW₀]
    exact mem_slitPlane_iff.mpr (Or.inr (by
      rw [Complex.conj_im, weldingUnit_im]
      exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h.pos h.lt).ne'))
  have hWnear : ∀ᶠ z in 𝓝 (0 : ℂ), W z ∈ slitPlane :=
    (weldingMobiusAtInfinity_analyticAt δ).continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hWs)
  have hs (z : ℂ) (hz : z ≠ 0) (hzi : z.im = 0) (hr : ‖z‖ < 1)
      (hslit : W z ∈ slitPlane)
      (hp : (P z).re ≤ 0 → Z (P z) = (f (P z))⁻¹) : g z = A z := by
    have hzi' : z⁻¹.im = 0 := by simp [Complex.inv_im, hzi]
    have hv : 1 < ‖z⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hz)).mpr hr
    have hvn : z⁻¹ ≠ weldingUnit δ := by
      intro hx
      rw [hx,weldingUnit_norm] at hv
      exact hv.false
    have hm : weldingMobius δ z⁻¹ = W z := weldingMobius_inv δ hz
    have hPr : (P z).re ≤ 0 := by
      change (log (W z)).re ≤ 0
      rw [log_re, ← hm, weldingMobius_norm_eq_one h.pos h.lt hzi', Real.log_one]
    have hY : Y z⁻¹ = (Q z)⁻¹ := by
      rw [hb _ hzi'.ge hv.le, liftLower, if_neg hvn, weldingLogLower, hm, if_pos hslit]
      exact hp hPr
    have hQfact : z * dslope Q 0 z = Q z := by
      simpa only [sub_zero, smul_eq_mul, hQ₀] using sub_smul_dslope Q 0 z
    calc
      g z = z * Y z⁻¹ := by rw [he _ hv.le, inv_inv, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
      _ = A z := by
        rw [hY, ← hQfact, mul_inv_rev]
        change z * ((dslope Q 0 z)⁻¹ * z⁻¹) = (dslope Q 0 z)⁻¹
        rw [mul_left_comm, mul_inv_cancel₀ hz, mul_one]
  have ht : Tendsto ofReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hc : Tendsto ofReal (𝓝[>] (0 : ℝ)) (𝓝 (ofReal 0)) :=
      continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [ofReal_zero] using hc
  have heq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), g (t : ℂ) = A (t : ℂ) := by
    filter_upwards [ht.eventually hWnear, ht.eventually hPg, ht.eventually (ball_mem_nhds 0 zero_lt_one),
      eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hwt hpt hball ht₀
    exact hs (t : ℂ) (ofReal_ne_zero.mpr ht₀.ne') (ofReal_im _)
      (mem_ball_zero_iff.mp hball) hwt hpt
  have hgt := hg.continuousAt.tendsto.comp ht
  have hAt := hAa.continuousAt.tendsto.comp ht
  exact (tendsto_nhds_unique (hgt.congr' heq) hAt) ▸ hAn

/-- Differentiating the pole at infinity leaves a nonzero limit. -/
theorem WeldingLift.exterior_deriv_limit {L : ℂ} {δ : ℝ} {Z Y : ℂ → ℂ}
    (h : WeldingLift L δ Z) (hY : ExteriorChart Y)
    (hb : ∀ w : ℂ, 0 ≤ w.im → 1 ≤ ‖w‖ → Y w = liftLower δ Z L w) :
    ∃ a : ℂ, a ≠ 0 ∧ Tendsto (deriv Y) (Bornology.cobounded ℂ) (𝓝 a) := by
  obtain ⟨g,hg,he⟩ := hY
  have hga : AnalyticOnNhd ℂ g (ball 0 1) := hg.differentiableOn.analyticOnNhd isOpen_ball
  have hg₀ := hga 0 (mem_ball_self zero_lt_one)
  refine ⟨g 0, h.exterior_factor_nonzero hg₀ he hb, ?_⟩
  have hinv := tendsto_inv₀_cobounded (α := ℂ)
  have ht : Tendsto (fun w : ℂ => g w⁻¹ - w⁻¹ * deriv g w⁻¹) (Bornology.cobounded ℂ) (𝓝 (g 0)) := by
    simpa only [zero_mul, sub_zero] using
      (hg₀.continuousAt.tendsto.comp hinv).sub
        (hinv.mul (hg₀.deriv.continuousAt.tendsto.comp hinv))
  apply ht.congr'
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 2] with w hw
  have hw' : 1 < ‖w‖ := (by norm_num : (1 : ℝ) < 2).trans_le hw
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw')
  have hwinv : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv, inv_lt_one₀ (norm_pos_iff.mpr hw₀)]
    exact hw'
  have hder := ((hasDerivAt_id w).mul ((hga _ hwinv).differentiableAt.hasDerivAt.comp w
    (hasDerivAt_inv hw₀)))
  have hd : HasDerivAt (fun w => w * g w⁻¹) (g w⁻¹ - w⁻¹ * deriv g w⁻¹) w := by
    convert hder using 1
    simp only [Function.comp_apply, id_eq, one_mul]
    field_simp; ring
  have hEq : (fun w => w * g w⁻¹) =ᶠ[𝓝 w] Y := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hw')] with z hz
    exact (he z hz.le).symm
  exact (hd.congr_of_eventuallyEq hEq.symm).deriv.symm

end
end FiniteJulia
