import FiniteJulia.Growth.CriticalGrowth

/-! The degree bound transfers the critical obstruction to a fixed compact
subset of the open disk. This rules out every locally uniform limit, even
along subsequences and with no regularity assumption on the proposed limit. -/

namespace FiniteJulia
open Filter Metric Set Topology

theorem circleMax_mono (p : Polynomial ℂ) {r t : ℝ} (hrt : r ≤ t) :
    circleMax p r ≤ circleMax p t := by
  apply Real.sSup_le _ (circleMax_nonneg _ _)
  rintro _ ⟨w, hw, rfl⟩
  exact norm_eval_le_circleMax p ((mem_sphere_zero_iff_norm.mp hw).trans_le hrt)

theorem circleMax_outer {p : Polynomial ℂ} {n : ℕ} (hp : p.natDegree ≤ n)
    {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    circleMax p t ≤ (t / r) ^ n * circleMax p r := by
  have ht := hr.trans_le hrt
  apply Real.sSup_le _ (mul_nonneg (pow_nonneg (div_nonneg ht.le hr.le) _) (circleMax_nonneg _ _))
  rintro _ ⟨z,hz,rfl⟩
  have he := mem_sphere_zero_iff_norm.mp hz
  exact (polynomial_growth_exterior hp hr (fun _ hw => norm_eval_le_circleMax _ hw)
    (hrt.trans_eq he.symm)).trans_eq (by rw [he])

theorem circleMax_inward {p : Polynomial ℂ} {n : ℕ} (hp : p.natDegree ≤ n)
    {r t s : ℝ} (hr : 0 < r) (hrt : r ≤ t) (hs : s ^ n < circleMax p t) :
    (s * r / t) ^ n < circleMax p r := by
  have ht := hr.trans_le hrt
  apply lt_of_mul_lt_mul_left _ (pow_nonneg (div_nonneg ht.le hr.le) n)
  rw [← mul_pow,show t / r * (s * r / t) = s by field_simp]
  exact hs.trans_le (circleMax_outer hp hr hrt)

/-- A single radius strictly inside the original disk and a single base
work simultaneously for all larger radii and all sufficiently large degrees. -/
theorem julia_interior_exponential :
    ∃ r s : ℝ, 1 < r ∧ r < R ∧ 1 < s ∧
      ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, r ≤ t → s ^ n < circleMax (juliaPoly n) t := by
  obtain ⟨a,ha,h⟩ := julia_critical_exponential
  have hR : 1 < R := upperFixedPoint_spec.one_lt
  have hR₀ := zero_lt_one.trans hR
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hR (div_lt_self hR₀ ha))
  obtain ⟨hr₁,hra⟩ := max_lt_iff.mp hr
  have hs : 1 < a * r / R := by
    rw [lt_div_iff₀ hR₀,one_mul,mul_comm]
    exact (div_lt_iff₀ (zero_lt_one.trans ha)).mp hra
  refine ⟨r,_,hr₁,hr',hs,?_⟩
  filter_upwards [h] with n hn t ht
  exact (circleMax_inward (juliaPoly_system n).1 (zero_lt_one.trans hr₁) hr'.le hn).trans_le
    (circleMax_mono _ ht)

theorem exists_peak_of_lt_circleMax {p : Polynomial ℂ} {t B : ℝ} (hB : 0 ≤ B)
    (h : B < circleMax p t) : ∃ z ∈ sphere (0:ℂ) t, B < ‖p.eval z‖ := by
  by_contra! hn
  apply h.not_ge
  apply Real.sSup_le _ hB
  rintro _ ⟨z,hz,rfl⟩
  exact hn z hz

theorem julia_interior_peaks :
    ∃ r s : ℝ, 1 < r ∧ r < R ∧ 1 < s ∧ ∀ᶠ n : ℕ in atTop,
      ∃ z ∈ sphere (0:ℂ) r, s ^ n < ‖juliaEval n z‖ := by
  obtain ⟨r,s,hr,hr',hs,h⟩ := julia_interior_exponential
  refine ⟨r,s,hr,hr',hs,?_⟩
  filter_upwards [h] with n hn
  exact exists_peak_of_lt_circleMax (pow_nonneg (zero_le_one.trans hs.le) n) (hn r le_rfl)

theorem julia_no_disk_bound {v : ℕ → ℕ} (hv : StrictMono v) :
    ¬ ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 R →
      ∃ B : ℝ, ∀ n, ∀ z ∈ K, ‖juliaEval (v n) z‖ ≤ B := by
  intro h
  obtain ⟨r,s,_,hr,hs,hp⟩ := julia_interior_peaks
  obtain ⟨B,hB⟩ := h _ (isCompact_sphere (0:ℂ) r)
    (sphere_subset_closedBall.trans (closedBall_subset_ball hr))
  obtain ⟨k,⟨z,hz,hg⟩,hk⟩ := (hv.tendsto_atTop.eventually
    (hp.and ((tendsto_pow_atTop_atTop_of_one_lt hs).eventually (eventually_ge_atTop B)))).exists
  exact hg.not_ge ((hB k z hz).trans hk)

/-- One compact circle defeats every subsequence and every candidate limit. -/
theorem julia_no_uniform_subsequence :
    ∃ r : ℝ, 1 < r ∧ r < R ∧ ∀ v : ℕ → ℕ, StrictMono v → ∀ F : ℂ → ℂ,
      ¬ TendstoUniformlyOn (juliaEval ∘ v) F atTop (sphere 0 r) := by
  obtain ⟨r,s,hr,hr',hs,hp⟩ := julia_interior_peaks
  refine ⟨r,hr,hr',fun v hv F h => ?_⟩
  have h₁ := Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one
  obtain ⟨m,hm⟩ := h₁.exists
  let B := circleMax (juliaPoly (v m)) r
  have hlarge := hv.tendsto_atTop.eventually
    (hp.and ((tendsto_pow_atTop_atTop_of_one_lt hs).eventually (eventually_ge_atTop (B+2))))
  obtain ⟨k,hk,⟨z,hz,hg⟩,hb⟩ := (h₁.and hlarge).exists
  have hd : dist (juliaEval (v k) z) (juliaEval (v m) z) < 1 + 1 :=
    lt_of_le_of_lt (dist_triangle _ (F z) _) (add_lt_add
      ((dist_comm _ _).trans_lt (hk z hz)) (hm z hz))
  have hnorm : ‖juliaEval (v m) z‖ ≤ B := norm_eval_le_circleMax _
    (mem_sphere_zero_iff_norm.mp hz).le
  have he := dist_triangle (juliaEval (v k) z) (juliaEval (v m) z) 0
  rw [dist_zero_right,dist_zero_right] at he
  linarith

theorem julia_no_compact_convergence {v : ℕ → ℕ} (hv : StrictMono v) (F : ℂ → ℂ) :
    ¬ ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 R →
      TendstoUniformlyOn (juliaEval ∘ v) F atTop K := by
  obtain ⟨r,_,hr,h⟩ := julia_no_uniform_subsequence
  exact fun hc => h v hv F (hc _ (isCompact_sphere _ _)
    (sphere_subset_closedBall.trans (closedBall_subset_ball hr)))

end FiniteJulia
