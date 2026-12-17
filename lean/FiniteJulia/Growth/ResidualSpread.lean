import FiniteJulia.Growth.Subexponential
import FiniteJulia.Growth.ThreeCircleStep
import FiniteJulia.Estimates.Sector

/-! Three-circle propagation of the residual across the upper fixed point. -/

open Filter Metric Set Topology

namespace FiniteJulia

private theorem exists_geometric_base {q : ℝ} (hq : q < 1) :
    ∃ s : ℝ, 1 < s ∧ q * s < 1 := by
  refine ⟨1 + (1 - q) / 2, by linarith, ?_⟩
  nlinarith [sq_nonneg (1 - q)]

private theorem residual_geometric_on_compact
    (h : SubexponentialOn juliaEval (closedBall 0 R))
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (hKL : K ⊆ leftDomain upperFixedPoint) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n, ∀ z ∈ K,
      ‖residual (juliaEval n) z‖ ≤ C * q ^ n := by
  let L := upperFixedPoint
  have hl := upperFixedPoint_spec
  have hcont : ContinuousOn (fun z => ‖sectorMap L z‖) K :=
    ((sectorMap_diffContOnCl hl.fixed hl.re_pos hl.pos hl.lt).continuousOn.mono
      (hKL.trans subset_closure)).norm
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne hcont
  let a := ‖sectorMap L z₀‖
  have ha : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := sectorMap_norm_lt_one hl.fixed hl.re_pos hl.pos hl.lt (hKL hz₀)
  obtain ⟨s, hs, has⟩ := exists_geometric_base ha1
  obtain ⟨C, hC, hb⟩ := h s hs
  refine ⟨(1 + Real.exp R) * C, s * a, by positivity, mul_nonneg (by linarith) ha,
    by simpa only [mul_comm] using has, ?_⟩
  intro n z hz
  have hcircle : circleMax (juliaPoly n) R ≤ C * s ^ n := by
    apply Real.sSup_le
    · rintro _ ⟨w, hw, rfl⟩
      exact hb n w (sphere_subset_closedBall hw)
    · positivity
  have hp : ‖sectorMap L z‖ ^ n ≤ a ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) (hmax hz) _
  calc
    ‖residual (juliaEval n) z‖ ≤ (1 + Real.exp R) * circleMax (juliaPoly n) R *
        ‖sectorMap L z‖ ^ n :=
      residual_schwarz_sector hl.fixed hl.re_pos hl.pos hl.lt (juliaPoly_system n) (hKL hz)
    _ ≤ (1 + Real.exp R) * (C * s ^ n) * ‖sectorMap L z‖ ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcircle (by positivity)) (by positivity)
    _ ≤ (1 + Real.exp R) * (C * s ^ n) * a ^ n :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Concentric disks for a three-circle step, placed diagonally inside the
left-hand region near the upper fixed point. -/
private theorem exists_tip_disks {b : ℝ} (hb : 0 < b) :
    ∃ (c : ℂ) (r d : ℝ), 0 < r ∧ 0 < d ∧
      closedBall c r ⊆ leftDomain upperFixedPoint ∧
      closedBall c (4 * r) ⊆ closedBall upperFixedPoint b ∧
      closedBall upperFixedPoint d ⊆ closedBall c (2 * r) := by
  let L := upperFixedPoint
  let δ := min (R / 8) (b / 5)
  let w : ℂ := (δ : ℂ) + (δ : ℂ) * Complex.I
  let c := L - w
  let r := 3 * δ / 4
  let d := δ / 20
  have hR : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδR : δ ≤ R / 8 := min_le_left _ _
  have hδb : δ ≤ b / 5 := min_le_right _ _
  have hr : 0 < r := by dsimp [r]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hwRe : w.re = δ := by simp [w, Complex.mul_re]
  have hwIm : w.im = δ := by simp [w, Complex.mul_im]
  have hcRe : c.re = L.re - δ := by simp [c, hwRe]
  have hcIm : c.im = L.im - δ := by simp [c, hwIm]
  have hLsq : R ^ 2 = L.re ^ 2 + L.im ^ 2 := by
    change ‖L‖ ^ 2 = _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hsum : R ≤ L.re + L.im := by
    have hre : 0 < L.re := upperFixedPoint_spec.re_pos
    have him : 0 < L.im := upperFixedPoint_spec.pos
    apply (sq_le_sq₀ hR.le (by positivity)).mp
    nlinarith only [hLsq, mul_nonneg hre.le him.le]
  have hcsq : ‖c‖ ^ 2 = R ^ 2 - 2 * δ * (L.re + L.im) + 2 * δ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hcRe, hcIm]
    nlinarith only [hLsq]
  have hcBound : ‖c‖ < R - r := by
    apply (sq_lt_sq₀ (norm_nonneg _) (by dsimp [r]; linarith)).mp
    dsimp [r]
    nlinarith only [hcsq, mul_nonneg hδ.le (sub_nonneg.mpr hsum),
      mul_nonneg hδ.le (sub_nonneg.mpr hδR), mul_pos hδ hR]
  have hwBound : ‖w‖ ≤ 29 * δ / 20 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwRe, hwIm]
    nlinarith only [sq_nonneg δ]
  have hcDist : dist c L ≤ 29 * δ / 20 := by
    rw [dist_eq_norm, show c - L = -w by dsimp [c]; ring, norm_neg]
    exact hwBound
  refine ⟨c, r, d, hr, hd, ?_, ?_, ?_⟩
  · intro z hz
    have hzdist : ‖z - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hzRe : z.re - c.re ≤ ‖z - c‖ := by
      simpa only [Complex.sub_re] using Complex.re_le_norm (z - c)
    change ‖z‖ < R ∧ z.re < L.re
    exact ⟨by linarith [norm_le_norm_sub_add z c], by dsimp [r] at hzdist; linarith⟩
  · intro z hz
    have hzdist := mem_closedBall.mp hz
    apply mem_closedBall.mpr
    dsimp [r] at hzdist
    linarith [dist_triangle z c L]
  · intro z hz
    have hzdist := mem_closedBall.mp hz
    apply mem_closedBall.mpr
    rw [dist_comm c L] at hcDist
    dsimp [r, d] at *
    linarith [dist_triangle z L c]

/-- Subexponential polynomial bounds on the critical closed disk and near
the upper fixed point force local uniform residual convergence there. -/
theorem residual_near_tip_of_subexponential
    (h : SubexponentialOn juliaEval (closedBall 0 R)) {r : ℝ} (hr : 0 < r)
    (hb : SubexponentialOn juliaEval (closedBall upperFixedPoint r)) :
    ∃ d : ℝ, 0 < d ∧ TendstoUniformlyOn (fun n => residual (juliaEval n))
      (fun _ => 0) atTop (closedBall upperFixedPoint d) := by
  obtain ⟨b, hb0, houter⟩ := hb.residual_ball upperFixedPoint_spec.fixed hr
  obtain ⟨c, a, d, ha, hd, hinner, houter', htip⟩ := exists_tip_disks hb0
  obtain ⟨C, q, hC, hq, hq1, hCq⟩ := residual_geometric_on_compact h
    (isCompact_closedBall c a) ⟨c, mem_closedBall_self ha.le⟩ hinner
  obtain ⟨s, hs, hqs⟩ := exists_geometric_base hq1
  obtain ⟨B, hB, hBs⟩ := (houter.mono houter') s hs
  have hf (n : ℕ) : Differentiable ℂ (residual (juliaEval n)) := by
    unfold residual juliaEval
    fun_prop
  obtain ⟨D, t, hD, ht, ht1, hDt⟩ := three_circle_geometric_step ha hC hB.le hq (by linarith) hqs
    (fun n z _ => (hf n).analyticAt z) hCq hBs
  refine ⟨d, hd, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hzero := (tendsto_pow_atTop_nhds_zero_of_lt_one ht ht1).const_mul D
  rw [mul_zero] at hzero
  filter_upwards [hzero.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm, dist_zero_right]
  exact (hDt n z (htip hz)).trans_lt hn

end FiniteJulia
