import FiniteJulia.Kneser.RadialSchwarz
import FiniteJulia.Estimates.Conditional
import FiniteJulia.Estimates.Quadratic
import FiniteJulia.Constants.SharpFixedPoint

/-! The compact error bound for inverse-power growth at the circle.
In particular, the quadratic coefficient criterion in §7 gives an
explicit power rate without first passing to subsequences. -/

open Filter Set Metric MeasureTheory Topology
open scoped Real
namespace FiniteJulia
noncomputable section

variable {L x : ℂ} {A : ℂ → ℂ} {d ε : ℝ} {M : ℕ → ℝ} {K : Set ℂ}

private theorem seam_lensGap (h : UpperFixed L) (hc : GoodCut L ε) (ha : ε < L.re) :
    ∃ q : ℝ, 0 < q ∧ ∀ t : ℝ, |t| < L.im →
      q * (L.im - |t|) ≤ lensGap L (seam L ε t) := by
  obtain ⟨c,hc',hgap⟩ := seam_boundary_gap h.fixed h.pos hc.pos ha
  have hR := zero_lt_one.trans h.one_lt
  refine ⟨c / ‖L‖,by positivity,?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := hgap t ht.le
  have hS := sub_pos.mpr ht
  rw [div_mul_eq_mul_div]
  apply le_min
  · exact (div_le_self (by positivity) h.one_lt.le).trans h₁
  rw [div_le_iff₀ hR]
  apply h₂.trans
  have he : ‖L‖ = Real.exp L.re := by rw [← Complex.norm_exp,h.fixed]
  rw [he, Complex.norm_exp]
  have hh := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp ((seam L ε t).re - L.re)) (Real.exp_pos L.re).le
  rw [← Real.exp_add,sub_add_cancel] at hh
  linarith

theorem RadialBound.seam_decay (b : RadialBound L d M) (h : UpperFixed L)
    (hc : GoodCut L ε) (ha : ε < L.re) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ t : ℝ, |t| < L.im →
      ‖residual (juliaEval n) (seam L ε t)‖ ≤ B * M n / (L.im - |t|) ^ d *
        Real.exp (-(c * (n : ℝ)) * (L.im - |t|) ^ sectorExponent L) := by
  obtain ⟨B,hB,hd⟩ := b.residual_decay h
  obtain ⟨q,hq,hg⟩ := seam_lensGap h hc ha
  obtain ⟨c,hdc,hs⟩ := sectorMap_seam_gap h.fixed h.re_pos h.pos h.lt hc.pos hc.left
  refine ⟨B / q ^ d,c / 2,by positivity,by positivity,?_⟩
  intro n hn t ht
  have hM := b.nonneg n
  have hS := sub_pos.mpr ht
  apply (hd n hn _ (hc.left t ht)).trans
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow (by positivity) (hg t ht) b.order)).trans
    rw [Real.mul_rpow hq.le hS.le]
    exact le_of_eq (by ring)
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (hs t ht) (Nat.cast_nonneg (α := ℝ) n)]

private theorem radial_cap (h : RealAbelChart L A) (b : RadialBound L d M)
    (hd : 1 < beta L - d) (hc : GoodCut L ε) (ha : ε < L.re) (h1 : CutPole L ε 1)
    (hK : IsCompact K) (hp : ∀ x ∈ K, CutPole L ε x) :
    Covered juliaEval (target A) M (beta L - d) (sectorExponent L) K := by
  have he := h.toAbelChart.endBounds h.conj_eq
  obtain ⟨C,D,hC,hD,hbounds⟩ := h.toAbelChart.cap_constants he hc h1 hK hp
  obtain ⟨B,c,hB,hc',hdec⟩ := b.seam_decay h.toUpperFixed hc ha
  apply Covered.cap (D / (2 * π) * (2 * C * B)) c hc'
  intro n hn z hz
  obtain ⟨hi,hk⟩ := hbounds z hz
  let F := fun s : ℝ => s ^ (beta L - d - 2) *
    Real.exp (-(c * (n : ℝ)) * s ^ sectorExponent L)
  obtain ⟨hint,hint'⟩ := folded_moment hd (sectorExponent_pos h.lt) hc' h.pos hn
  let g := fun t : ℝ => (C * B * M n) * F (L.im - |t|)
  have hg : IntegrableOn g (Ioo (-L.im) L.im) := hint.const_mul _
  have hM := b.nonneg n
  have hmaj (t : ℝ) (ht : |t| < L.im) :
      C * (L.im - |t|) ^ (beta L - 2) *
        ‖residual (juliaPoly n).eval (seam L ε t)‖ ≤ g t := by
    have hS := sub_pos.mpr ht
    apply (mul_le_mul_of_nonneg_left (hdec n hn t ht)
      (show 0 ≤ C * (L.im - |t|) ^ (beta L - 2) by positivity)).trans
    unfold g F
    rw [show beta L - d - 2 = beta L - 2 - d by ring,Real.rpow_sub hS (beta L - 2) d]
    exact le_of_eq (by ring)
  apply (h.toAbelChart.cap_comparison he hc h1 (hp z hz) hi hk n hg hmaj).trans
  unfold g
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hint' (show 0 ≤ C * B * M n by positivity))
    (show 0 ≤ D / (2 * π) by positivity)).trans
  exact le_of_eq (by ring)

theorem RealAbelChart.radial_covered (h : RealAbelChart L A) (b : RadialBound L d M)
    (hd : 1 < beta L - d) (hK : IsCompact K) (hsub : K ⊆ ball 0 ‖L‖) :
    Covered juliaEval (target A) M (beta L - d) (sectorExponent L) K := by
  have hL := h.toUpperFixed
  refine covered_compact_of_local h.fixed h.pos h.lt h.toAbelChart.target_eq
    (b.local_decay hL) ?_ hK hsub
  intro z hz hzr
  obtain ⟨ε,hc,ha,h1,hnear⟩ := (hL.good_cuts.and
    (((gt_mem_nhds hL.re_pos : ∀ᶠ e in 𝓝 (0 : ℝ), e < L.re).filter_mono
      nhdsWithin_le_nhds).and (hL.cut_poles hz hzr))).exists
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  exact ⟨_,closedBall_mem_nhds z hr,radial_cap h b hd hc ha h1
    (isCompact_closedBall _ _) (fun _ hw => hball hw)⟩

def radialRate (L : ℂ) (d : ℝ) : ℝ := rho (beta L - d) (sectorExponent L)

/-- A radial envelope of order d reduces the power of decay by d/ν. -/
theorem RealAbelChart.radial_estimate (h : RealAbelChart L A) (b : RadialBound L d M)
    (hd : 1 < beta L - d) (hK : IsCompact K) (hsub : K ⊆ ball 0 ‖L‖) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ z ∈ K,
      ‖juliaEval n z - target A z‖ ≤ C * (n : ℝ) ^ (-radialRate L d) * M n :=
  FiniteJulia.estimate hd (sectorExponent_pos h.lt) b.nonneg (h.radial_covered b hd hK hsub)

theorem RealAbelChart.radial_limit (h : RealAbelChart L A) (b : RadialBound L d M)
    (hd : 1 < beta L - d)
    (hg : Tendsto (fun n : ℕ => M n / (n : ℝ) ^ radialRate L d) atTop (𝓝 0)) :
    JuliaLimit L A :=
  JuliaLimit.of_compact h.toUpperFixed fun _ hK hsub =>
    FiniteJulia.convergence hd (sectorExponent_pos h.lt) b.nonneg (h.radial_covered b hd hK hsub) hg

/-- A fixed envelope gives the rate directly, without a degree-dependent factor. -/
theorem RealAbelChart.constant_radial (h : RealAbelChart L A) {D : ℝ}
    (b : RadialBound L d (fun _ => D)) (hd : 1 < beta L - d) :
    JuliaLimit L A ∧ ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 ‖L‖ →
      ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ z ∈ K,
        ‖juliaEval n z - target A z‖ ≤ C * (n : ℝ) ^ (-radialRate L d) := by
  have hr : 0 < radialRate L d := div_pos (sub_pos.mpr hd) (sectorExponent_pos h.lt)
  constructor
  · apply h.radial_limit b hd
    have ht := ((tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop).const_mul D
    rw [mul_zero] at ht
    apply ht.congr'
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply,Real.rpow_neg (Nat.cast_nonneg (α := ℝ) n),div_eq_mul_inv]
  · intro K hK hsub
    obtain ⟨C,hC⟩ := h.radial_estimate b hd hK hsub
    exact ⟨C * D,fun n hn z hz => (hC n hn z hz).trans_eq (mul_right_comm _ _ _)⟩

theorem UpperFixed.quadratic_rate (h : UpperFixed L) :
    0 < radialRate L 3 ∧ radialRate L 3 = (beta L - 4) / sectorExponent L := by
  unfold radialRate rho
  rw [show beta L - 3 - 1 = beta L - 4 by ring]
  exact ⟨div_pos (sub_pos.mpr h.beta_gt_four) (sectorExponent_pos h.lt),rfl⟩

/-- The alternative coefficient condition of §7, with the quantitative rate
(β − 4)/ν for the error on each compact subset of the disk. -/
theorem RealAbelChart.quadratic_limit (h : RealAbelChart L A) {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ n j : ℕ, ‖(juliaPoly n).coeff j‖ * ‖L‖ ^ j ≤ D * ((j : ℝ) + 1) ^ 2) :
    JuliaLimit L A ∧ ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 ‖L‖ →
      ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ z ∈ K, ‖juliaEval n z - target A z‖ ≤
        C * (n : ℝ) ^ (-((beta L - 4) / sectorExponent L)) := by
  rw [← h.toUpperFixed.quadratic_rate.2]
  apply h.constant_radial (D := 2 * D * ‖L‖ ^ 3) _ (by linarith [h.toUpperFixed.beta_gt_four])
  refine ⟨by norm_num,fun _ => by positivity,?_⟩
  intro n _ z hz
  simpa only [juliaEval, Real.rpow_ofNat] using
    norm_eval_le_of_quadratic_coeff_bound (zero_lt_one.trans h.toUpperFixed.one_lt) hD hz (hw n)

end
end FiniteJulia
