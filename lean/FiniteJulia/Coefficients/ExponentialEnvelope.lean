import FiniteJulia.Coefficients.CramerEstimate
import FiniteJulia.Estimates.Main

/-! An all-degree bound and a fixed open neighborhood of the origin
on which the Julia residual converges geometrically to zero. -/

open Filter Finset Metric Set Topology
namespace FiniteJulia
noncomputable section

private theorem julia_binomial_diff (n : ℕ) (z : ℂ) :
    juliaEval n z = 1 +
      ∑ k ∈ Finset.range n, (juliaPoly n).coeff (k+1) * (z^(k+1) - z) := by
  have h (x : ℂ) : juliaEval n x = 1 +
      ∑ k ∈ Finset.range n, (juliaPoly n).coeff (k+1) * x^(k+1) := by
    rw [juliaEval,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1),
      Finset.sum_range_succ',Polynomial.coeff_zero_eq_eval_zero, (juliaPoly_system n).2.1,
      pow_zero,mul_one,add_comm]
  have h₁ := h 1
  simp only [juliaEval,juliaPoly_eval_one,one_pow,mul_one,eq_comm (a := (1:ℂ)),
    add_eq_left] at h₁
  rw [h]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h₁,zero_mul,sub_zero]

theorem norm_julia_binomial (n : ℕ) {r : ℝ} (hr : 1 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖juliaEval n z‖ ≤ 2 * (1 + 2 * r)^n - 1 := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  rw [julia_binomial_diff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  apply (add_le_add le_rfl (norm_sum_le _ _)).trans
  let f (k : ℕ) : ℝ := (2*r)^k * (n.choose k : ℝ)
  have hterm (k : ℕ) :
      ‖(juliaPoly n).coeff (k+1) * (z^(k+1) - z)‖ ≤ 2 * f (k+1) := by
    by_cases hk : k = 0
    · subst k
      simp only [zero_add,pow_one,sub_self,mul_zero,norm_zero]
      unfold f; positivity
    rw [norm_mul]
    have hpow : ‖z^(k+1) - z‖ ≤ 2 * r^(k+1) := by
      apply (norm_sub_le _ _).trans
      rw [norm_pow,two_mul]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz _)
        (hz.trans (le_self_pow₀ hr (Nat.succ_ne_zero _)))
    refine (mul_le_mul (julia_coeff_cramer_bound n (k+1) (by omega))
      hpow (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold f
    rw [mul_pow]
    ring
  refine (add_le_add le_rfl (sum_le_sum (fun k _ => hterm k))).trans ?_
  have hs : (1 + 2 * r)^n = (∑ k ∈ Finset.range n, f (k+1)) + 1 := by
    rw [add_comm,add_pow,Finset.sum_range_succ']
    simp [f]
  rw [hs,← Finset.mul_sum]
  linarith

theorem all_degree_boundary_bound (n : ℕ) : M n ≤ 2 * (1 + 2 * R)^n - 1 := by
  have hr := upperFixedPoint_spec.one_lt.le
  apply Real.sSup_le
  · rintro _ ⟨z,hz,rfl⟩
    exact norm_julia_binomial n hr (mem_sphere_zero_iff_norm.mp hz).le
  · exact (norm_nonneg _).trans (norm_julia_binomial n hr (z := 0)
      (by rw [norm_zero]; exact norm_nonneg _))

/-- The estimate is useful wherever the sector-map modulus is smaller
than the reciprocal of the binomial growth factor. -/
theorem unconditional_residual_bound (n : ℕ) {z : ℂ} (hz : z ∈ leftDomain upperFixedPoint) :
    ‖residual (juliaEval n) z‖ ≤ 2 * (1 + Real.exp R) *
      ((1 + 2 * R) * ‖sectorMap upperFixedPoint z‖) ^ n := by
  have h := upperFixedPoint_spec
  apply (residual_schwarz_sector h.fixed h.re_pos h.pos h.lt (juliaPoly_system n) hz).trans
  have hm : M n ≤ 2 * (1 + 2 * R)^n := (all_degree_boundary_bound n).trans (by linarith)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ 1 + Real.exp R)) (pow_nonneg (norm_nonneg _) n)).trans_eq
  rw [mul_pow]
  ring

theorem unconditional_residual_uniform {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    TendstoUniformlyOn (fun n => residual (juliaEval n)) (fun _ => 0) atTop
      {z | z ∈ leftDomain upperFixedPoint ∧ (1 + 2 * R) * ‖sectorMap upperFixedPoint z‖ ≤ q} := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul (2 * (1 + Real.exp R))
  rw [mul_zero] at ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm, dist_zero_right]
  apply (unconditional_residual_bound n hz.1).trans_lt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold R; positivity) hz.2 n) (by positivity)) hn

/-- No growth assumption is needed for uniform decay of the defect
on a fixed disk of positive radius. -/
theorem unconditional_residual_disk :
    ∃ r : ℝ, 0 < r ∧ TendstoUniformlyOn (fun n => residual (juliaEval n))
      (fun _ => 0) atTop (closedBall (0 : ℂ) r) := by
  have h := upperFixedPoint_spec
  have ho : IsOpen (leftDomain upperFixedPoint) :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hz : (0 : ℂ) ∈ leftDomain upperFixedPoint :=
    ⟨by rw [norm_zero]; exact zero_lt_one.trans h.one_lt, h.re_pos⟩
  have hφ := ((sectorMap_diffContOnCl h.fixed h.re_pos h.pos h.lt).differentiableAt
    ho hz).continuousAt
  have hf : ContinuousAt (fun z => (1 + 2 * R) * ‖sectorMap upperFixedPoint z‖) 0 :=
    continuousAt_const.mul hφ.norm
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ leftDomain upperFixedPoint ∧
      (1 + 2 * R) * ‖sectorMap upperFixedPoint z‖ ≤ 1/2 :=
    (ho.eventually_mem hz).and (hf.eventually (ge_mem_nhds
      (by simp [sectorMap_zero h.re_pos])))
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hsmall
  exact ⟨r, hr, (unconditional_residual_uniform (q := 1/2) (by norm_num) (by norm_num)).mono hball⟩

end
end FiniteJulia
