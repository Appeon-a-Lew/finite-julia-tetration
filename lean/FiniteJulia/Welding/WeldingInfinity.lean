import FiniteJulia.Welding.WeldingLift
import FiniteJulia.Growth.ExteriorChart
import Mathlib.Analysis.Complex.RemovableSingularity

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

theorem welding_log_atInfinity {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    let P (z : ℂ) := log (weldingMobiusAtInfinity δ z)
    AnalyticAt ℂ P 0 ∧ P 0 = liftPole δ ∧ deriv P 0 ≠ 0 := by
  let W := weldingMobiusAtInfinity δ
  let P (z : ℂ) := log (W z)
  have hW₀ : W 0 = conj (weldingUnit δ) := weldingMobiusAtInfinity_zero δ
  have him : (W 0).im < 0 := by
    rw [hW₀, Complex.conj_im, weldingUnit_im]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hδ hπ)
  have hslit : W 0 ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr him.ne)
  have hW := weldingMobiusAtInfinity_analyticAt δ
  have hP : AnalyticAt ℂ P 0 := (analyticAt_clog hslit).comp' hW
  have hP₀ : P 0 = liftPole δ := by
    change log (W 0) = liftPole δ
    rw [hW₀, weldingUnit_conj]
    exact log_exp (by simp [Complex.mul_im]; linarith) (by simp [Complex.mul_im]; linarith [Real.pi_pos])
  have hPd : HasDerivAt P ((W 0)⁻¹ * deriv W 0) 0 :=
    (Complex.hasDerivAt_log hslit).comp 0 hW.differentiableAt.hasDerivAt
  exact ⟨hP, hP₀, hPd.deriv ▸ mul_ne_zero (inv_ne_zero (slitPlane_ne_zero hslit))
    (weldingMobiusAtInfinity_deriv_ne_zero hδ hπ)⟩

private theorem norm_inv_gt_one {z : ℂ} (hn : z ≠ 0) (hz : ‖z‖ < 1) : 1 < ‖z⁻¹‖ := by
  rw [norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hn)).mpr hz

private theorem WeldingLift.inverted_bound {L : ℂ} {δ : ℝ} {Z Y : ℂ → ℂ}
    (h : WeldingLift L δ Z)
    (hb : ∀ w : ℂ, 0 ≤ w.im → 1 ≤ ‖w‖ → Y w = liftLower δ Z L w)
    (hconj : ∀ w : ℂ, 1 ≤ ‖w‖ → Y (conj w) = conj (Y w)) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) r \ {0}, ‖z * Y z⁻¹‖ ≤ C := by
  let H (z : ℂ) := z * Y z⁻¹
  let W := weldingMobiusAtInfinity δ
  let P (z : ℂ) := log (W z)
  obtain ⟨hP, hP₀, hPd⟩ := welding_log_atInfinity h.pos h.lt
  obtain ⟨g, hg, hg₀, hgd, hge⟩ := h.pole
  have hP₀ : P 0 = liftPole δ := hP₀
  have hP : AnalyticAt ℂ P 0 := hP
  let Q := g ∘ P
  have hQa : AnalyticAt ℂ Q 0 := (hP₀.symm ▸ hg).comp hP
  have hQ₀ : Q 0 = 0 := by simpa only [Q, Function.comp_apply, hP₀] using hg₀
  have hQd : deriv Q 0 ≠ 0 := by
    have hd := ((hP₀.symm ▸ hg.differentiableAt).hasDerivAt.comp 0 hP.differentiableAt.hasDerivAt).deriv
    change deriv Q 0 = deriv g (P 0) * deriv P 0 at hd
    rw [hd, hP₀]
    exact mul_ne_zero hgd hPd
  let A (z : ℂ) := (dslope Q 0 z)⁻¹
  have hAc : ContinuousAt A 0 :=
    (continuousAt_dslope_same.mpr hQa.differentiableAt).inv₀ (by simpa only [dslope_same] using hQd)
  have hAb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖A z‖ < ‖A 0‖ + 1 :=
    hAc.norm.eventually_lt continuousAt_const (lt_add_one _)
  have hPg : ∀ᶠ z in 𝓝 (0 : ℂ), (P z).re ≤ 0 → Z (P z) = (g (P z))⁻¹ := by
    exact (show Tendsto P (𝓝 0) (𝓝 (liftPole δ)) from hP₀ ▸ hP.continuousAt.tendsto).eventually hge
  have hWs : W 0 ∈ slitPlane := by
    rw [show W 0 = conj (weldingUnit δ) from weldingMobiusAtInfinity_zero δ]
    have hi : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi h.pos h.lt
    exact mem_slitPlane_iff.mpr (Or.inr (by rw [Complex.conj_im, weldingUnit_im]; exact neg_ne_zero.mpr hi.ne'))
  have hWnear : ∀ᶠ z in 𝓝 (0 : ℂ), W z ∈ slitPlane :=
    (weldingMobiusAtInfinity_analyticAt δ).continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hWs)
  have hlower : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → z.im ≤ 0 → ‖H z‖ ≤ ‖A 0‖ + 1 := by
    have hn : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ zero_lt_one
    have hball : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 := hn.mono fun _ hz => mem_ball_zero_iff.mp hz
    filter_upwards [hWnear, hPg, hAb, hball] with z hzW hzP hzB hzU hz₀ hzIm
    have hzInv : 1 < ‖z⁻¹‖ := norm_inv_gt_one hz₀ hzU
    have hzInvIm : 0 ≤ z⁻¹.im := by
      rw [Complex.inv_im]
      exact div_nonneg (neg_nonneg.mpr hzIm) (normSq_nonneg _)
    have hzUnit : z⁻¹ ≠ weldingUnit δ := by
      intro he
      rw [he, weldingUnit_norm] at hzInv
      exact hzInv.false
    have heW : weldingMobius δ z⁻¹ = W z := weldingMobius_inv δ hz₀
    have hnorm : ‖W z‖ ≤ 1 := by
      rw [← heW]
      rcases hzInvIm.eq_or_lt with he | he
      · exact (weldingMobius_norm_eq_one h.pos h.lt he.symm).le
      · exact (weldingMobius_norm_lt_one h.pos h.lt he).le
    have hzRe : (P z).re ≤ 0 := by
      change (log (W z)).re ≤ 0
      rw [Complex.log_re]
      exact Real.log_nonpos (norm_nonneg _) hnorm
    have hZ : Y z⁻¹ = (Q z)⁻¹ := by
      rw [hb z⁻¹ hzInvIm hzInv.le, liftLower, if_neg hzUnit, weldingLogLower, heW, if_pos hzW]
      exact hzP hzRe
    have he : z * dslope Q 0 z = Q z := by
      simpa only [sub_zero, smul_eq_mul, hQ₀] using sub_smul_dslope Q 0 z
    have hEq : H z = A z := by
      rw [show H z = z * Y z⁻¹ from rfl, hZ, ← he, mul_inv_rev]
      change z * ((dslope Q 0 z)⁻¹ * z⁻¹) = (dslope Q 0 z)⁻¹
      rw [mul_left_comm, mul_inv_cancel₀ hz₀, mul_one]
    rw [hEq]
    exact hzB.le
  obtain ⟨s, hs, hsbound⟩ := Metric.eventually_nhds_iff.mp hlower
  let r := min s 1
  refine ⟨r, ‖A 0‖ + 1, lt_min hs zero_lt_one, min_le_right _ _, ?_⟩
  intro z hz
  have hzN : ‖z‖ < r := mem_ball_zero_iff.mp hz.1
  have hz₀ : z ≠ 0 := hz.2
  by_cases hside : z.im ≤ 0
  · exact hsbound (by simpa only [dist_zero_right] using hzN.trans_le (min_le_left _ _)) hz₀ hside
  · have hzi : 0 < z.im := lt_of_not_ge hside
    have hzInv : 1 < ‖z⁻¹‖ := norm_inv_gt_one hz₀ (hzN.trans_le (min_le_right _ _))
    have hcn : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz₀
    have hci : (conj z).im ≤ 0 := by rw [Complex.conj_im]; exact neg_nonpos.mpr hzi.le
    have hcd : dist (conj z) 0 < s := by
      simpa only [dist_zero_right, norm_conj] using hzN.trans_le (min_le_left s 1)
    have hHc : ‖H (conj z)‖ = ‖H z‖ := by
      change ‖conj z * Y ((conj z)⁻¹)‖ = ‖z * Y z⁻¹‖
      rw [← map_inv₀, hconj z⁻¹ hzInv.le, ← map_mul, norm_conj]
    rw [← hHc]
    exact hsbound hcd hcn hci

/-- The exterior welding chart has at most a simple pole at infinity. -/
theorem WeldingLift.exterior_chart {L : ℂ} {δ : ℝ} {Z Y : ℂ → ℂ}
    (h : WeldingLift L δ Z)
    (hb : ∀ w : ℂ, 0 ≤ w.im → 1 ≤ ‖w‖ → Y w = liftLower δ Z L w)
    (hconj : ∀ w : ℂ, 1 ≤ ‖w‖ → Y (conj w) = conj (Y w))
    (ha : ∀ w : ℂ, 1 < ‖w‖ → AnalyticAt ℂ Y w)
    (hc : ContinuousOn Y {w | 1 ≤ ‖w‖}) : ExteriorChart Y := by
  let H (z : ℂ) := z * Y z⁻¹
  let g := Function.update H 0 (limUnder (𝓝[≠] (0 : ℂ)) H)
  obtain ⟨r, C, hr, hr₁, hbound⟩ := h.inverted_bound hb hconj
  have hdiff (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (hz₀ : z ≠ 0) : DifferentiableAt ℂ H z := by
    have hdY := (ha z⁻¹ (norm_inv_gt_one hz₀ (mem_ball_zero_iff.mp hz))).differentiableAt
    exact differentiableAt_id.mul (hdY.comp z (differentiableAt_id.inv hz₀))
  have hBdd : BddAbove ((norm ∘ H) '' (ball (0 : ℂ) r \ {0})) :=
    ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact hbound z hz⟩
  have hgDiff : DifferentiableOn ℂ g (ball 0 r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ hr)
      (fun z hz => (hdiff z (ball_subset_ball hr₁ hz.1) hz.2).differentiableWithinAt) hBdd
  have hg₀ := hgDiff.differentiableAt (ball_mem_nhds _ hr)
  have hEq (z : ℂ) (hz : z ≠ 0) : g z = H z := Function.update_of_ne hz _ _
  have hev {z : ℂ} (hz : z ≠ 0) : g =ᶠ[𝓝 z] H := by
    have hs : ∀ᶠ w in 𝓝 z, w ≠ 0 := isOpen_ne.mem_nhds hz
    exact hs.mono hEq
  have hcontH : ContinuousOn H (closedBall (0 : ℂ) 1 \ {0}) := by
    have hi : ContinuousOn (fun z : ℂ => z⁻¹) (closedBall (0 : ℂ) 1 \ {0}) :=
      continuous_id.continuousOn.inv₀ fun z hz => hz.2
    have hmap : MapsTo (fun z : ℂ => z⁻¹) (closedBall (0 : ℂ) 1 \ {0}) {w | 1 ≤ ‖w‖} := by
      intro z hz
      change 1 ≤ ‖z⁻¹‖
      rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.mpr hz.2)).mpr (mem_closedBall_zero_iff.mp hz.1)
    exact continuous_id.continuousOn.mul (hc.comp hi hmap)
  refine ⟨g, DiffContOnCl.mk_ball ?_ ?_, ?_⟩
  · intro z hz
    rcases eq_or_ne z 0 with rfl | hne
    · exact hg₀.differentiableWithinAt
    · exact ((hdiff z hz hne).congr_of_eventuallyEq (hev hne)).differentiableWithinAt
  · intro z hz
    rcases eq_or_ne z 0 with rfl | hne
    · exact hg₀.continuousAt.continuousWithinAt
    · have hh := continuousWithinAt_diff_singleton.mp (hcontH z ⟨hz, hne⟩)
      exact hh.congr_of_eventuallyEq ((hev hne).filter_mono nhdsWithin_le_nhds) (hEq z hne)
  · intro w hw
    have hw₀ : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
    rw [hEq _ (inv_ne_zero hw₀), show H w⁻¹ = w⁻¹ * Y ((w⁻¹)⁻¹) from rfl,
      inv_inv, ← mul_assoc, mul_inv_cancel₀ hw₀, one_mul]

end FiniteJulia
