import FiniteJulia.Growth.TipGrowth
import FiniteJulia.Growth.ExteriorGrowth
import FiniteJulia.Germs.VitaliPatch

/-! Normalized exponential peaks along any subsequence with subexponential growth. -/

open Filter Metric Set Topology

namespace FiniteJulia

/-- Each fixed exponential rate greater than one also bounds the polynomials
on a slightly larger disk than the critical disk. -/
theorem SlowOn.enlargement {v : ℕ → ℕ} (h : SlowOn v (juliaEval ∘ v) (closedBall 0 R))
    {s : ℝ}
    (hs : 1 < s) : ∃ r C : ℝ, R < r ∧ 0 < C ∧ ∀ n : ℕ, ∀ w ∈ closedBall (0 : ℂ) r,
      ‖juliaEval (v n) w‖ ≤ C * s ^ (v n) := by
  let q := Real.sqrt s
  have hq : 1 < q := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hs
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hR : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  obtain ⟨C, hC, hbound⟩ := h q hq
  refine ⟨R * q, C, lt_mul_of_one_lt_right hR hq, hC, fun n w hw => ?_⟩
  have hg : q ^ (v n) * (C * q ^ (v n)) = C * s ^ (v n) := by
    have hsq : q * q = s := by rw [← sq]; exact Real.sq_sqrt (zero_lt_one.trans hs).le
    rw [← hsq, mul_pow]
    ring
  rw [← hg]
  by_cases hwR : ‖w‖ ≤ R
  · exact (hbound n w (mem_closedBall_zero_iff.mpr hwR)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq.le))
  · apply (polynomial_growth_exterior (juliaPoly_system (v n)).1 hR
      (fun z hz => hbound n z (mem_closedBall_zero_iff.mpr hz)) (le_of_not_ge hwR)).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hR.le)
    exact (div_le_iff₀ hR).mpr (by simpa only [mul_comm q R] using mem_closedBall_zero_iff.mp hw)

theorem subexponential_enlargement (h : JuliaLimit upperFixedPoint kneser) {s : ℝ}
    (hs : 1 < s) : ∃ r C : ℝ, R < r ∧ 0 < C ∧ ∀ n : ℕ, ∀ w ∈ closedBall (0 : ℂ) r,
      ‖juliaEval n w‖ ≤ C * s ^ n := by
  exact (show SlowOn id (juliaEval ∘ id) (closedBall 0 R) from
    subexponential_closed_disk_of_limit h).enlargement hs

theorem SlowOn.subsequence {v : ℕ → ℕ} {f : ℕ → ℂ → ℂ} {S : Set ℂ}
    (h : SlowOn v (f ∘ v) S) (u : ℕ → ℕ) : SlowOn (v ∘ u) (f ∘ (v ∘ u)) S := by
  intro s hs
  obtain ⟨C,hC,hb⟩ := h s hs
  exact ⟨C,hC,fun n => hb (u n)⟩

/-- Normalizing a subsequence by its exponential frontier peaks gives local
uniform convergence to zero inside the domain. Any limiting peak lies beyond
the critical radius. -/
theorem SlowOn.exponential_normalization {ν : ℕ → ℕ} (hν : StrictMono ν)
    (h : SlowOn ν (juliaEval ∘ ν) (closedBall 0 R))
    {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U) (hb : Bornology.IsBounded U)
    (h0 : (0 : ℂ) ∈ U) {r : ℝ} (hr : 0 < r)
    (hu : closedBall upperFixedPoint r ⊆ closure U) :
    ∃ (v : ℕ → ℕ) (M : ℕ → ℝ) (s : ℝ) (z : ℕ → ℂ) (a : ℂ),
      StrictMono v ∧ SlowOn v (juliaEval ∘ v) (closedBall 0 R) ∧ 1 < s ∧ (∀ k, s ^ (v k) ≤ M k) ∧
      (∀ k, ∀ w ∈ closure U, ‖juliaEval (v k) w‖ ≤ M k) ∧
      (∀ k, z k ∈ frontier U ∧ ‖juliaEval (v k) (z k)‖ = M k) ∧
      Tendsto z atTop (𝓝 a) ∧ a ∈ frontier U ∧ R < ‖a‖ ∧
      TendstoLocallyUniformlyOn (fun k w => juliaEval (v k) w / (M k : ℂ))
        (fun _ => 0) atTop U := by
  obtain ⟨s, hs, hfreq⟩ := h.exterior_peaks hν hr
  have hs0 : 0 < s := zero_lt_one.trans hs
  obtain ⟨ν₀, hν₀, hupeak⟩ := extraction_of_frequently_atTop hfreq.frequently
  let u := ν ∘ ν₀
  have huu : StrictMono u := hν.comp hν₀
  choose p hpd _ hpp using hupeak
  have hpU (k : ℕ) : p k ∈ closure U := hu (by
    rw [mem_closedBall, dist_eq_norm, hpd k])
  have hcompact : IsCompact (frontier U) := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_frontier, hb.closure.subset frontier_subset_closure⟩
  have hfront : (frontier U).Nonempty := by
    by_contra! hn
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (C := 0) hb
      (juliaPoly (u 0)).differentiable.diffContOnCl (fun x hx => by simp [hn] at hx) (hpU 0)
    exact (pow_pos hs0 _).not_ge ((hpp 0).le.trans hmax)
  have hchoose (k : ℕ) : ∃ w ∈ frontier U, IsMaxOn (fun w => ‖juliaEval (u k) w‖) (frontier U) w :=
    hcompact.exists_isMaxOn hfront ((juliaPoly (u k)).continuous.norm.continuousOn)
  choose w hw hwm using hchoose
  obtain ⟨a, ha, b, hbmono, hab⟩ := hcompact.isSeqCompact hw
  let v := u ∘ b
  let z := w ∘ b
  let M (k : ℕ) := ‖juliaEval (v k) (z k)‖
  have hv : StrictMono v := huu.comp hbmono
  have hz (k : ℕ) : z k ∈ frontier U := hw (b k)
  have hmax (k : ℕ) (x : ℂ) (hx : x ∈ closure U) : ‖juliaEval (v k) x‖ ≤ M k :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hb (juliaPoly (v k)).differentiable.diffContOnCl
      (fun y hy => hwm (b k) hy) hx
  have hhigh (k : ℕ) : s ^ (v k) ≤ M k := (hpp (b k)).le.trans (hmax k (p (b k)) (hpU (b k)))
  have hM (k : ℕ) : 0 < M k := (pow_pos hs0 _).trans_le (hhigh k)
  let F (k : ℕ) (x : ℂ) := juliaEval (v k) x / (M k : ℂ)
  have hnorm (k : ℕ) (x : ℂ) : ‖F k x‖ = ‖juliaEval (v k) x‖ / M k := by
    simp [F, abs_of_pos (hM k)]
  let t := (1 + s) / 2
  have ht : 1 < t := by dsimp [t]; linarith
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hts : t < s := by dsimp [t]; linarith
  have hslow : SlowOn v (juliaEval ∘ v) (closedBall 0 R) := h.subsequence (ν₀ ∘ b)
  obtain ⟨r', C, hr', hC, hB⟩ := hslow.enlargement ht
  have hsmall (k : ℕ) (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) r') :
      ‖F k x‖ ≤ C * (t / s) ^ (v k) := by
    rw [hnorm, div_pow, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (hB k x hx) (hM k).le).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hs0 _) (hhigh k))
  have hrate := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ht0.le hs0.le)
    ((div_lt_one hs0).mpr hts)).comp hv.tendsto_atTop).const_mul C
  rw [mul_zero] at hrate
  have hsmallU : TendstoUniformlyOn F (fun _ => 0) atTop (closedBall (0 : ℂ) r') := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hrate.eventually (gt_mem_nhds hε)] with k hk x hx
    rw [dist_comm, dist_zero_right]
    exact (hsmall k x hx).trans_lt hk
  have haR : R < ‖a‖ := by
    by_contra! hle
    have hz' : ∀ᶠ k in atTop, z k ∈ ball (0 : ℂ) r' :=
      hab.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hle.trans_lt hr')))
    have hnear := Metric.tendstoUniformlyOn_iff.mp hsmallU 1 zero_lt_one
    obtain ⟨k, hk, hk'⟩ := (hnear.and hz').exists
    have hlt := hk (z k) (ball_subset_closedBall hk')
    rw [dist_comm, dist_zero_right, hnorm, show ‖juliaEval (v k) (z k)‖ = M k from rfl,
      div_self (hM k).ne'] at hlt
    exact (lt_irrefl _ hlt)
  have hrl : 0 < r' := (zero_lt_one.trans upperFixedPoint_spec.one_lt).trans hr'
  have hfreq0 : ∃ᶠ x in 𝓝[≠] (0 : ℂ), Tendsto (fun k => F k x) atTop (𝓝 0) := by
    have hmem : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∈ ball (0 : ℂ) r' :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hrl)
    exact hmem.frequently.mono fun x hx => hsmallU.tendsto_at (ball_subset_closedBall hx)
  have hconv : TendstoLocallyUniformlyOn F (fun _ => 0) atTop U := by
    apply vitali_patch ho hc _ _ (differentiableOn_const 0) h0 hfreq0
    · intro k
      exact ((juliaPoly (v k)).differentiable.div_const _).differentiableOn
    · intro x hx
      refine ⟨U, ho.mem_nhds hx, 1, fun k y hy => ?_⟩
      rw [hnorm, div_le_one (hM k)]
      exact hmax k y (subset_closure hy)
  exact ⟨v, M, s, z, a, hv, hslow, hs, hhigh, hmax, fun k => ⟨hz k, rfl⟩, hab, ha, haR, hconv⟩

theorem JuliaLimit.exponential_normalization (h : JuliaLimit upperFixedPoint kneser)
    {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U) (hb : Bornology.IsBounded U)
    (h0 : (0 : ℂ) ∈ U) {r : ℝ} (hr : 0 < r)
    (hu : closedBall upperFixedPoint r ⊆ closure U) :
    ∃ (v : ℕ → ℕ) (M : ℕ → ℝ) (s : ℝ) (z : ℕ → ℂ) (a : ℂ),
      StrictMono v ∧ 1 < s ∧ (∀ k, s ^ (v k) ≤ M k) ∧
      (∀ k, ∀ w ∈ closure U, ‖juliaEval (v k) w‖ ≤ M k) ∧
      (∀ k, z k ∈ frontier U ∧ ‖juliaEval (v k) (z k)‖ = M k) ∧
      Tendsto z atTop (𝓝 a) ∧ a ∈ frontier U ∧ R < ‖a‖ ∧
      TendstoLocallyUniformlyOn (fun k w => juliaEval (v k) w / (M k : ℂ))
        (fun _ => 0) atTop U := by
  have hslow : SlowOn id (juliaEval ∘ id) (closedBall 0 R) := subexponential_closed_disk_of_limit h
  obtain ⟨v,M,s,z,a,hv,_,rest⟩ :=
    hslow.exponential_normalization strictMono_id ho hc hb h0 hr hu
  exact ⟨v,M,s,z,a,hv,rest⟩

end FiniteJulia
