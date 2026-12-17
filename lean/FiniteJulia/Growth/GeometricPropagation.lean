import FiniteJulia.Growth.ThreeCircleStep

open Filter Metric Set Topology

namespace FiniteJulia

/-- The sequence grows more slowly than every positive exponential rate
greater than one, with exponents measured by `v`. -/
def SlowOn (v : ℕ → ℕ) (f : ℕ → ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∀ s : ℝ, 1 < s → ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ z ∈ S, ‖f n z‖ ≤ C * s ^ v n

/-- The sequence decays geometrically on a closed neighborhood of the point. -/
def FastAt (v : ℕ → ℕ) (f : ℕ → ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ r C q : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ n, ∀ x ∈ closedBall z r, ‖f n x‖ ≤ C * q ^ v n

private def FastOn (v : ℕ → ℕ) (f : ℕ → ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n, ∀ z ∈ S, ‖f n z‖ ≤ C * q ^ v n

private theorem FastOn.mono {v : ℕ → ℕ} {f : ℕ → ℂ → ℂ} {S T : Set ℂ}
    (h : FastOn v f S) (hst : T ⊆ S) : FastOn v f T := by
  obtain ⟨C, q, hC, hq, hq₁, hB⟩ := h
  exact ⟨C, q, hC, hq, hq₁, fun n z hz => hB n z (hst hz)⟩

private theorem fastOn_double {v : ℕ → ℕ} {f : ℕ → ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : ∀ n, AnalyticOnNhd ℂ (f n) (closedBall z (4 * r)))
    (hs : SlowOn v f (closedBall z (4 * r))) (hf : FastOn v f (closedBall z r)) :
    FastOn v f (closedBall z (2 * r)) := by
  obtain ⟨C, q, hC, hq, hq₁, hinner⟩ := hf
  let s := 2 / (1 + q)
  have hqpos : 0 < 1 + q := by linarith
  have hs₁ : 1 < s := (lt_div_iff₀ hqpos).mpr (by linarith)
  have hqs : q * s < 1 := by
    dsimp only [s]
    rw [← mul_div_assoc]
    exact (div_lt_one hqpos).mpr (by linarith)
  obtain ⟨B, hB, houter⟩ := hs s hs₁
  have hbase : 0 ≤ q * s := mul_nonneg hq (zero_lt_one.trans hs₁).le
  refine ⟨Real.sqrt (C * B), Real.sqrt (q * s), Real.sqrt_nonneg _, Real.sqrt_nonneg _,
    by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hbase hqs, ?_⟩
  have hsqrt (k : ℕ) : Real.sqrt ((q * s)^k) = (Real.sqrt (q * s))^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hbase _), ih, pow_succ]
  intro n w hw
  have h := three_circle_step hr (mul_nonneg hC (pow_nonneg hq _)) (ha n)
    (hinner n) (houter n) hw
  rw [mul_mul_mul_comm, ← mul_pow, Real.sqrt_mul (mul_nonneg hC hB.le), hsqrt] at h
  exact h

private theorem fastOn_of_dyadic_seed {v : ℕ → ℕ} {f : ℕ → ℂ → ℂ} {z : ℂ} {U : Set ℂ}
    (ha : ∀ n, AnalyticOnNhd ℂ (f n) U)
    (hs : ∀ K : Set ℂ, IsCompact K → K ⊆ U → SlowOn v f K)
    (N : ℕ) {r : ℝ} (hr : 0 < r) (hb : closedBall z (4 * r) ⊆ U)
    (hseed : FastOn v f (closedBall z (r / (2 : ℝ)^N))) :
    FastOn v f (closedBall z r) := by
  induction N generalizing r with
  | zero => simpa only [pow_zero, div_one] using hseed
  | succ N ih =>
      have hhalf : closedBall z (4 * (r / 2)) ⊆ U :=
        (closedBall_subset_closedBall (by linarith)).trans hb
      have he : r / (2 : ℝ)^(N + 1) = (r / 2) / (2 : ℝ)^N := by
        rw [pow_succ']; field_simp
      rw [he] at hseed
      have hfast := ih (half_pos hr) hhalf hseed
      have h := fastOn_double (half_pos hr) (fun n => (ha n).mono hhalf)
        (hs _ (isCompact_closedBall _ _) hhalf) hfast
      have heq : 2 * (r / 2) = r := by ring
      rwa [heq] at h

/-- Subexponential local growth lets geometric decay at one point propagate
through an open preconnected domain. -/
theorem geometric_propagation {v : ℕ → ℕ} {f : ℕ → ℂ → ℂ} {U : Set ℂ}
    (ho : IsOpen U) (hc : IsPreconnected U) (ha : ∀ n, AnalyticOnNhd ℂ (f n) U)
    (hs : ∀ K : Set ℂ, IsCompact K → K ⊆ U → SlowOn v f K) {p : ℂ} (hp : p ∈ U)
    (hf : FastAt v f p) : ∀ z ∈ U, FastAt v f z := by
  let D := {z : ℂ | FastAt v f z}
  have hD : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨r, C, q, hr, hC, hq, hq₁, hB⟩ := hz
    filter_upwards [ball_mem_nhds z (half_pos hr)] with w hw
    have hsub : closedBall w (r / 2) ⊆ closedBall z r :=
      closedBall_subset_closedBall' (by linarith [mem_ball.mp hw])
    exact ⟨r / 2, C, q, half_pos hr, hC, hq, hq₁, fun n x hx => hB n x (hsub hx)⟩
  apply hc.subset_of_closure_inter_subset hD ⟨p, hp, hf⟩
  intro z hz
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz.2)
  let r := ε / 8
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨w, hw, hwD⟩ := mem_closure_iff_nhds.mp hz.1 _ (ball_mem_nhds z (half_pos hr))
  have hdist := mem_ball.mp hw
  have hsub : closedBall w (4 * r) ⊆ U :=
    (closedBall_subset_closedBall' (by dsimp [r] at hdist ⊢; linarith)).trans hεU
  obtain ⟨r₀, C, q, hr₀, hC, hq, hq₁, hB⟩ := hwD
  obtain ⟨N, hN⟩ := exists_nat_gt (r / r₀)
  have hN₂ : (r / r₀) ≤ (2 : ℝ)^N :=
    hN.le.trans (by exact_mod_cast (show N < 2^N from Nat.lt_two_pow_self).le)
  have hrad : r / (2 : ℝ)^N ≤ r₀ := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact ((div_le_iff₀ hr₀).mp hN₂).trans_eq (mul_comm _ _)
  have hseed : FastOn v f (closedBall w (r / (2 : ℝ)^N)) :=
    (show FastOn v f (closedBall w r₀) from ⟨C, q, hC, hq, hq₁, hB⟩).mono
      (closedBall_subset_closedBall hrad)
  have hfast := fastOn_of_dyadic_seed ha hs N hr hsub hseed
  have hsub' : closedBall z (r / 2) ⊆ closedBall w r := by
    apply closedBall_subset_closedBall'
    rw [dist_comm]
    linarith
  obtain ⟨C', q', hC', hq', hq'₁, hB'⟩ := hfast.mono hsub'
  exact ⟨r / 2, C', q', half_pos hr, hC', hq', hq'₁, hB'⟩

/-- If the degrees tend to infinity, geometric decay gives uniform convergence
to zero on the same closed neighborhood. -/
theorem FastAt.tendstoUniformlyOn {v : ℕ → ℕ} {f : ℕ → ℂ → ℂ} {z : ℂ}
    (h : FastAt v f z) (hv : Tendsto v atTop atTop) :
    ∃ r > 0, TendstoUniformlyOn f (fun _ => 0) atTop (closedBall z r) := by
  obtain ⟨r, C, q, hr, hC, hq, hq₁, hb⟩ := h
  have hh := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).comp hv).const_mul C
  rw [mul_zero] at hh
  refine ⟨r, hr, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with n hn w hw
  rw [dist_comm, dist_zero_right]
  exact (hb n w hw).trans_lt hn

/-- Strictly increasing degrees imply pointwise convergence at a point of
geometric decay. -/
theorem FastAt.tendsto {v : ℕ → ℕ} {f : ℕ → ℂ → ℂ} {z : ℂ}
    (h : FastAt v f z) (hv : StrictMono v) :
    Tendsto (fun n => f n z) atTop (𝓝 0) := by
  obtain ⟨r, hr, hlim⟩ := h.tendstoUniformlyOn hv.tendsto_atTop
  exact hlim.tendsto_at (mem_closedBall_self hr.le)

end FiniteJulia
