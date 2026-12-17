import FiniteJulia.Basic

open Filter Set MeasureTheory
open scoped Topology
namespace FiniteJulia
noncomputable section

variable {p : ℕ → ℂ → ℂ} {P : ℂ → ℂ} {M : ℕ → ℝ} {β ν : ℝ} {K : Set ℂ}

/-- The kernel includes the Jacobian and can be extended by zero off the arc. -/
theorem cap_of_seam (hb : 1 < β) (hv : 0 < ν)
    (γ : ℝ → ℂ) (W : ℂ → ℝ → ℂ) {C D c : ℝ} (hc : 0 < c)
    (identityBound : ∀ n : ℕ, 0 < n → ∀ x ∈ K,
      ‖p n x - P x‖ ≤ ∫ s in Ioi (0 : ℝ), ‖W x s‖ * ‖residual (p n) (γ s)‖)
    (kernel : ∀ x ∈ K, ∀ s : ℝ, 0 < s → ‖W x s‖ ≤ C * s ^ (β - 2))
    (schwarz : ∀ n : ℕ, 0 < n → ∀ s : ℝ, 0 < s →
      ‖residual (p n) (γ s)‖ ≤ D * M n * Real.exp (-(c * n) * s ^ ν)) :
    Covered p P M β ν K := by
  apply Covered.cap (C * D) c hc
  intro n hn x hx
  have hi : IntegrableOn (fun s : ℝ => s ^ (β - 2) * Real.exp (-(c * n) * s ^ ν))
      (Ioi 0) := by
    by_contra h
    have hz : moment β ν c n = 0 := integral_undef h
    rw [moment_eq hb hv hc hn] at hz
    have hr : 0 < rho β ν := div_pos (by linarith) hv
    have hg := Real.Gamma_pos_of_pos hr
    exact (ne_of_gt (by positivity)) hz
  apply (identityBound n hn x hx).trans
  have hh := (show Integrable _ _ from hi).const_mul (C * D * M n)
  rw [mul_right_comm (C * D), moment, ← integral_const_mul]
  by_cases h : Integrable (fun s => ‖W x s‖ * ‖residual (p n) (γ s)‖)
      (volume.restrict (Ioi (0 : ℝ)))
  · apply integral_mono_ae h hh
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hk := kernel x hx s hs
    refine (mul_le_mul hk (schwarz n hn s hs) (norm_nonneg _) ((norm_nonneg _).trans hk)).trans ?_
    exact le_of_eq (by ring)
  · rw [integral_undef h]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hk := kernel x hx s hs
    have hr := schwarz n hn s hs
    exact (mul_nonneg ((norm_nonneg _).trans hk) ((norm_nonneg _).trans hr)).trans
      (le_of_eq (by ring))

theorem linear_growth {r : ℝ} (hr : 1 < r) (hm : ∀ n, 0 ≤ M n)
    (C : ℝ) (h : ∀ᶠ n : ℕ in atTop, M n ≤ C * n) :
    Tendsto (fun n : ℕ => M n / (n : ℝ) ^ r) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hr)).comp
    tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (hm n) (by positivity)
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn'
  change M n / (n : ℝ) ^ r ≤ C * (n : ℝ) ^ (-(r - 1))
  rw [neg_sub, Real.rpow_sub (by positivity), Real.rpow_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn (by positivity)


def circleMax (p : Polynomial ℂ) (R : ℝ) :=
  sSup ((fun z => ‖p.eval z‖) '' Metric.sphere 0 R)

theorem polynomial_convergence {R : ℝ} (q : ℕ → Polynomial ℂ)
    (hb : 1 < β) (hv : 0 < ν)
    (cover : ∀ S : Set ℂ, IsCompact S → S ⊆ Metric.ball 0 R →
      Covered (fun n => (q n).eval) P (fun n => circleMax (q n) R) β ν S)
    (growth : Tendsto (fun n : ℕ => circleMax (q n) R / (n : ℝ) ^ rho β ν) atTop (𝓝 0)) :
    ∀ S : Set ℂ, IsCompact S → S ⊆ Metric.ball 0 R →
      TendstoUniformlyOn (fun n => (q n).eval) P atTop S := by
  intro S hS hs
  apply convergence hb hv _ (cover S hS hs) growth
  intro n
  apply Real.sSup_nonneg
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg _

end
end FiniteJulia
