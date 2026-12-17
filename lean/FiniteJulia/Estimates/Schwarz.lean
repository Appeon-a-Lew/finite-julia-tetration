import FiniteJulia.Estimates.Contours
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

open Filter Metric Set
open scoped Topology

namespace FiniteJulia

/-- The maximum of the polynomial norm on the circle bounds its norm on the closed disk. -/
theorem norm_eval_le_circleMax (p : Polynomial ℂ) {R : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ R) : ‖p.eval z‖ ≤ circleMax p R := by
  have hr : 0 ≤ R := (norm_nonneg z).trans hz
  rcases hr.eq_or_lt with hR | hR
  · have hz₀ : z = 0 := norm_le_zero_iff.mp (hR ▸ hz)
    simp [← hR, hz₀, circleMax]
  have hd : Differentiable ℂ p.eval := p.differentiable
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl
  · rw [frontier_ball _ hR.ne']
    have hcompact : IsCompact ((fun w : ℂ => ‖p.eval w‖) '' sphere 0 R) :=
      (isCompact_sphere _ _).image hd.continuous.norm
    exact fun w hw => le_csSup hcompact.bddAbove ⟨w, hw, rfl⟩
  · rw [closure_ball _ hR.ne']
    exact mem_closedBall_zero_iff.mpr hz

/-- A circle norm bound for the residual when both evaluation points lie in the closed disk. -/
theorem norm_residual_le_circleMax (p : Polynomial ℂ) {R : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ R) (he : ‖Complex.exp z‖ ≤ R) :
    ‖residual p.eval z‖ ≤ (1 + Real.exp R) * circleMax p R := by
  have hexp : ‖Complex.exp (-z)‖ ≤ Real.exp R :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by simpa using hz))
  calc
    ‖residual p.eval z‖ ≤ ‖Complex.exp (-z) * p.eval (Complex.exp z)‖ + ‖p.eval z‖ :=
      norm_sub_le _ _
    _ ≤ Real.exp R * circleMax p R + circleMax p R := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul hexp (norm_eval_le_circleMax p he)
        (norm_nonneg _) (Real.exp_nonneg _)) (norm_eval_le_circleMax p hz)
    _ = (1 + Real.exp R) * circleMax p R := by ring

/-- Divide out the zero and apply the maximum modulus principle on disks approaching radius one. -/
private theorem norm_le_mul_pow_of_eventually_factor {f g : ℂ → ℂ} {n : ℕ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableAt ℂ g 0)
    (hfactor : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z ^ n * g z)
    (hbound : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖f u‖ ≤ M * ‖u‖ ^ n := by
  let q : ℂ → ℂ := fun z => if z = 0 then g 0 else f z / z ^ n
  have hqeq : q =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [hfactor] with z hz
    by_cases hz₀ : z = 0
    · simp [q, hz₀]
    · simp only [q, if_neg hz₀]
      exact (div_eq_iff (pow_ne_zero n hz₀)).mpr (by simpa [mul_comm] using hz)
  have hq : DifferentiableOn ℂ q (ball 0 1) := by
    intro z hz
    by_cases hz₀ : z = 0
    · subst z
      exact (hg.congr_of_eventuallyEq hqeq).differentiableWithinAt
    · have hdiv : DifferentiableAt ℂ (fun w : ℂ => f w / w ^ n) z :=
        (hf.differentiableAt (isOpen_ball.mem_nhds hz)).div
          (differentiableAt_id.pow n) (pow_ne_zero n hz₀)
      apply (hdiv.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hz₀] with w hw
      simp [q, hw]
  have hqu : ‖q u‖ ≤ M := by
    have ht : Tendsto (fun r : ℝ => M / r ^ n) (𝓝[<] 1) (𝓝 M) := by
      simpa using (tendsto_const_nhds.div (tendsto_id.pow n)
        (pow_ne_zero n (one_ne_zero : (1 : ℝ) ≠ 0))).mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT hu] with r hr
    have hr₀ : 0 < r := (norm_nonneg u).trans_lt hr.1
    have hdiff : DiffContOnCl ℂ q (ball 0 r) :=
      hq.diffContOnCl_ball (closedBall_subset_ball hr.2)
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff
    · rw [frontier_ball _ hr₀.ne']
      intro z hz
      have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
      have hz₀ : z ≠ 0 := norm_pos_iff.mp (hzr ▸ hr₀)
      simp only [q, if_neg hz₀, norm_div, norm_pow, hzr]
      exact div_le_div_of_nonneg_right (hbound z (mem_ball_zero_iff.mpr (hzr ▸ hr.2)))
        (by positivity)
    · rw [closure_ball _ hr₀.ne']
      exact mem_closedBall_zero_iff.mpr hr.1.le
  have hqu_eq : f u = u ^ n * q u := by
    by_cases hu₀ : u = 0
    · simpa [q, hu₀] using hfactor.self_of_nhds
    · simp only [q, if_neg hu₀, mul_comm (u ^ n), div_mul_cancel₀ _ (pow_ne_zero n hu₀)]
  rw [hqu_eq, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hqu (by positivity)

/-- The residual retains a zero of order at least `n` after composition with `ψ`. -/
theorem residual_schwarz {p : Polynomial ℂ} {n : ℕ} {R a : ℝ}
    (h : JuliaSystem p n) (ha : Real.exp a = R) {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hψ₀ : ψ 0 = 0)
    (hmap : MapsTo ψ (ball 0 1) {z : ℂ | ‖z‖ < R ∧ z.re < a})
    {u : ℂ} (hu : ‖u‖ < 1) :
    ‖residual p.eval (ψ u)‖ ≤ (1 + Real.exp R) * circleMax p R * ‖u‖ ^ n := by
  obtain ⟨_, _, g, hg, hfactor⟩ := h
  have hzero : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ zero_lt_one
  have hψdiff := hψ.differentiableAt hzero
  have hds := (Complex.differentiableOn_dslope hzero).mpr hψ |>.differentiableAt hzero
  have hgcomp : DifferentiableAt ℂ (fun z => g (ψ z)) 0 :=
    (hψ₀ ▸ hg.differentiableAt).comp 0 hψdiff
  have hd : Differentiable ℂ (residual p.eval) := by
    unfold residual
    fun_prop
  refine norm_le_mul_pow_of_eventually_factor (hd.comp_differentiableOn hψ)
    ((hds.pow n).mul hgcomp) ?_ ?_ hu
  · have ht : Tendsto ψ (𝓝 0) (𝓝 0) := by
      simpa only [hψ₀] using hψdiff.continuousAt.tendsto
    filter_upwards [ht.eventually hfactor] with z hz
    have hψz : z * dslope ψ 0 z = ψ z := by
      simpa [hψ₀, smul_eq_mul] using sub_smul_dslope ψ 0 z
    change residual p.eval (ψ z) = z ^ n * (dslope ψ 0 z ^ n * g (ψ z))
    rw [hz, ← mul_assoc, ← mul_pow, hψz]
  · intro z hz
    obtain ⟨hzR, hza⟩ := hmap hz
    refine norm_residual_le_circleMax p hzR.le ?_
    rw [Complex.norm_exp, ← ha]
    exact Real.exp_le_exp.mpr hza.le

/-- Staying at least `t` from the unit circle gives exponential decay in `n`. -/
theorem residual_schwarz_exp {p : Polynomial ℂ} {n : ℕ} {R a : ℝ}
    (h : JuliaSystem p n) (ha : Real.exp a = R) {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hψ₀ : ψ 0 = 0)
    (hmap : MapsTo ψ (ball 0 1) {z : ℂ | ‖z‖ < R ∧ z.re < a})
    {u : ℂ} {t : ℝ} (ht : 0 < t) (hu : ‖u‖ ≤ 1 - t) :
    ‖residual p.eval (ψ u)‖ ≤ (1 + Real.exp R) * circleMax p R *
      Real.exp (-(n : ℝ) * t) := by
  have hc : 0 ≤ circleMax p R := by
    apply Real.sSup_nonneg
    rintro _ ⟨z, _, rfl⟩
    exact norm_nonneg (p.eval z)
  refine (residual_schwarz h ha hψ hψ₀ hmap (hu.trans_lt (sub_lt_self _ ht))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hu.trans (Real.one_sub_le_exp_neg t)) n

end FiniteJulia
