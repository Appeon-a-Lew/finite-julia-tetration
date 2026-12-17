import FiniteJulia.Estimates.CapResidue
import FiniteJulia.Estimates.LensMoment
import FiniteJulia.Estimates.Propagation
import FiniteJulia.Estimates.Coefficients

/-! Combining the lens estimate and the compact pullback argument.
The finite family is the unique normalized Julia family, not an abstract
sequence with a postulated covering or a postulated residual estimate. -/
open Set Filter Topology Complex MeasureTheory Metric
open scoped Real
namespace FiniteJulia
noncomputable section

def boundaryMax (L : ℂ) (n : ℕ) := circleMax (juliaPoly n) ‖L‖

def juliaEval (n : ℕ) := (juliaPoly n).eval

variable {L x : ℂ} {A : ℂ → ℂ} {ε : ℝ} {K : Set ℂ}

theorem AbelChart.cap_constants (h : AbelChart L A) (he : EndBounds L A)
    (hc : GoodCut L ε) (h1 : CutPole L ε 1)
    (hK : IsCompact K) (hp : ∀ x ∈ K, CutPole L ε x) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ x ∈ K,
      ‖(deriv A x)⁻¹‖ ≤ D ∧ ∀ t : ℝ, |t| < L.im →
      ‖weightedKernel A x (seam L ε t) * deriv (seam L ε) t‖ ≤
        C * (L.im - |t|) ^ (beta L - 2) := by
  obtain ⟨B,hB,hk⟩ := he.uniform_kernel h hc h1 hK hp
  obtain ⟨E,hE,hs⟩ := seam_speed (L := L) ε
  have hi : ContinuousOn (fun z => (deriv A z)⁻¹) K := by
    intro z hz
    have hn := hc.norm_lt (hp z hz).mem
    exact ((h.holo z hn).deriv.continuousAt.inv₀ (h.conformal z hn)).continuousWithinAt
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hi
  refine ⟨B * E,max 1 D,mul_pos hB hE,by positivity,fun z hz =>
    ⟨(hD z hz).trans (le_max_right ..), ?_⟩⟩
  intro t ht
  rw [norm_mul, mul_right_comm B E]
  exact mul_le_mul (hk z hz t ht) (hs _ (Ioo_subset_Icc_self (abs_lt.mp ht))) (norm_nonneg _)
    (mul_nonneg hB.le (Real.rpow_nonneg (sub_nonneg.mpr ht.le) _))

theorem AbelChart.transport_error (h : AbelChart L A) (hx : ‖x‖ < ‖L‖) (n : ℕ) :
    ‖(juliaPoly n).eval x - target A x‖ =
      ‖(deriv A x)⁻¹‖ * ‖transport A (juliaPoly n).eval x - transport A (juliaPoly n).eval 1‖ := by
  have hne := h.conformal x hx
  rw [← norm_mul]
  congr 1
  unfold transport target
  simp only [juliaPoly_eval_one]
  field_simp

theorem AbelChart.cap_comparison (h : AbelChart L A) (he : EndBounds L A)
    (hc : GoodCut L ε) (h1 : CutPole L ε 1) (hx : CutPole L ε x)
    {C D : ℝ} (hD : ‖(deriv A x)⁻¹‖ ≤ D)
    (hk : ∀ t : ℝ, |t| < L.im →
      ‖weightedKernel A x (seam L ε t) * deriv (seam L ε) t‖ ≤
        C * (L.im - |t|) ^ (beta L - 2))
    (n : ℕ) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo (-L.im) L.im))
    (hg' : ∀ t : ℝ, |t| < L.im → C * (L.im - |t|) ^ (beta L - 2) *
        ‖residual (juliaPoly n).eval (seam L ε t)‖ ≤ g t) :
    ‖juliaEval n x - target A x‖ ≤ D / (2 * π) * ∫ t in Ioo (-L.im) L.im, g t := by
  have hh := he.residue_bound h hc hx h1 (juliaPoly n) hg (fun t ht => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hk t ht) (norm_nonneg _)).trans (hg' t ht))
  rw [juliaEval, h.transport_error (hc.norm_lt hx.mem), div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul hD _ (norm_nonneg _) ((norm_nonneg _).trans hD)
  exact (le_div_iff₀ (by positivity)).mpr hh

theorem AbelChart.local_cuts (h : AbelChart L A) (hx : ‖x‖ < ‖L‖) (hxr : L.re ≤ x.re) :
    ∃ ε : ℝ, GoodCut L ε ∧ CutPole L ε 1 ∧ ∃ K ∈ 𝓝 x, IsCompact K ∧
      ∀ z ∈ K, CutPole L ε z := by
  obtain ⟨ε,hc,h1,hnear⟩ := (h.toUpperFixed.good_cuts.and
    (h.toUpperFixed.cut_poles hx hxr)).exists
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  exact ⟨ε,hc,h1,_,closedBall_mem_nhds _ hr,isCompact_closedBall _ _,fun _ hz => hb hz⟩

theorem AbelChart.cap_covered (h : AbelChart L A) (he : EndBounds L A)
    (hc : GoodCut L ε) (h1 : CutPole L ε 1) (hK : IsCompact K)
    (hp : ∀ x ∈ K, CutPole L ε x) :
    Covered juliaEval (target A) (boundaryMax L) (beta L) (sectorExponent L) K := by
  obtain ⟨C,D,hC,hD,hbounds⟩ := h.cap_constants he hc h1 hK hp
  obtain ⟨c,hc',hdecay⟩ := residual_schwarz_sector_exp h.fixed h.toUpperFixed.re_pos
    h.pos h.lt hc.pos hc.left
  apply Covered.cap (D / (2 * π) * (2 * C * (1 + Real.exp ‖L‖))) c hc'
  intro n hn z hz
  obtain ⟨hd,hk⟩ := hbounds z hz
  have hb : 1 < beta L := by linarith [h.toUpperFixed.beta_gt_two]
  obtain ⟨hg,hg'⟩ := seam_residual_moment h.pos h.lt hb hc' hC.le hn
    (hdecay _ n (juliaPoly_system n))
  apply (h.cap_comparison he hc h1 (hp z hz) hd hk n hg (fun _ _ => le_rfl)).trans
  simpa only [mul_assoc, boundaryMax] using
    mul_le_mul_of_nonneg_left hg' (show 0 ≤ D / (2 * π) by positivity)

theorem AbelChart.covered (h : AbelChart L A) (he : EndBounds L A)
    (hK : IsCompact K) (hsub : K ⊆ ball 0 ‖L‖) :
    Covered juliaEval (target A) (boundaryMax L) (beta L) (sectorExponent L) K := by
  refine covered_compact_of_local h.fixed h.pos h.lt h.target_eq
    (juliaPoly_local_residual_decay h.fixed h.toUpperFixed.re_pos h.pos h.lt) ?_ hK hsub
  intro z hz hzr
  obtain ⟨e,hc,h1,T,hT,ht,hp⟩ := h.local_cuts hz hzr
  exact ⟨T,hT,h.cap_covered he hc h1 ht hp⟩

theorem AbelChart.estimate (h : AbelChart L A) (he : EndBounds L A)
    (hK : IsCompact K) (hsub : K ⊆ ball 0 ‖L‖) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ z ∈ K, ‖juliaEval n z - target A z‖ ≤
      C * (n : ℝ) ^ (-rate L) * boundaryMax L n := by
  exact FiniteJulia.estimate (by linarith [h.toUpperFixed.beta_gt_two]) (sectorExponent_pos h.lt)
    (fun n => circleMax_nonneg (juliaPoly n) ‖L‖) (h.covered he hK hsub)

theorem AbelChart.convergence (h : AbelChart L A) (he : EndBounds L A)
    (hg : Tendsto (fun n : ℕ => boundaryMax L n / (n : ℝ) ^ rate L) atTop (𝓝 0))
    (hK : IsCompact K) (hsub : K ⊆ ball 0 ‖L‖) :
    TendstoUniformlyOn juliaEval (target A) atTop K :=
  FiniteJulia.convergence (by linarith [h.toUpperFixed.beta_gt_two]) (sectorExponent_pos h.lt)
    (fun n => circleMax_nonneg (juliaPoly n) ‖L‖) (h.covered he hK hsub) hg

end
end FiniteJulia
