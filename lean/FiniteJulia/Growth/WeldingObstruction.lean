import FiniteJulia.Growth.ChartEstimates
import FiniteJulia.Growth.ChartPeak
import FiniteJulia.Growth.ChartSeed
import FiniteJulia.Growth.ChartVitali

/-! A geometric obstruction to convergence on the full open disk.
The hypotheses on the two maps contain no estimates on the polynomials. -/

namespace FiniteJulia
open Metric Set Filter Topology

private theorem along_zero {F : ℕ → ℂ → ℂ} {U : Set ℂ}
    (h : TendstoLocallyUniformlyOn F (fun _ => 0) atTop U)
    {v : ℕ → ℕ} (hv : StrictMono v) {w : ℕ → ℂ} {b : ℂ}
    (hw : Tendsto w atTop (𝓝 b)) (hb : U ∈ 𝓝 b) :
    Tendsto (fun k => F (v k) (w k)) atTop (𝓝 0) := by
  have hh : TendstoLocallyUniformlyOn (fun k => F (v k)) (fun _ => 0) atTop U := by
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
    obtain ⟨S,hS,he⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp h ε hε x hx
    exact ⟨S,hS,hv.tendsto_atTop.eventually he⟩
  exact hh.tendsto_comp continuousWithinAt_const (mem_of_mem_nhds hb)
    (tendsto_nhdsWithin_iff.mpr ⟨hw,hw.eventually_mem hb⟩)

namespace JuliaWelding

variable {U : Set ℂ} {X Y : ℂ → ℂ} (h : JuliaWelding U X Y)
include h

theorem quotient_decay_of_slow {v : ℕ → ℕ}
    (hl : SlowOn v (juliaEval ∘ v) (closedBall 0 R)) (hv : StrictMono v) {M : ℕ → ℝ} {s : ℝ}
    (hs : 1 < s) (hM : ∀ k, s ^ v k ≤ M k)
    (hmax : ∀ k, ∀ w ∈ closure U, ‖juliaEval (v k) w‖ ≤ M k)
    {b : ℂ} (hb : ‖b‖ = 1) (hc : ChartContact U X Y b) :
    ∃ V ∈ 𝓝 b, TendstoLocallyUniformlyOn
      (fun k => chartQuotient X (v k) (M k)) (fun _ => 0) atTop V := by
  have hp (k : ℕ) : 0 < M k := (pow_pos (zero_lt_one.trans hs) _).trans_le (hM k)
  obtain ⟨B,hB⟩ := h.interior_bound
  obtain ⟨C,hC⟩ := h.exterior_bound hc
  obtain ⟨p,hp₁,htip⟩ := h.tip
  apply chart_vitali (B := B) (C := max B C) _ _ hp₁
    (hl.chart_seed h.inside hp₁ htip hv hs hM) hb
  · have hb₀ : b ≠ 0 := norm_pos_iff.mp (by rw [hb]; norm_num)
    filter_upwards [hc.1.eventually_analyticAt, hC, isOpen_ne.mem_nhds hb₀] with w ha he hw
    intro k
    refine ⟨chartQuotient_differentiableAt ha.differentiableAt hw (hp k), ?_⟩
    rcases lt_or_ge ‖w‖ 1 with hi | hi
    · exact le_max_of_le_left (hB _ _ (hp k) (hmax k) w hw hi)
    · exact le_max_of_le_right (he hi _ _ (hp k) (hmax k))
  · intro k w hw
    exact (chartQuotient_differentiableAt
      (h.inside.differentiableAt isOpen_ball (mem_ball_zero_iff.mpr hw.2))
        hw.1 (hp k)).differentiableWithinAt
  · exact fun k => hB _ _ (hp k) (hmax k)

theorem peak_decay_of_slow {v : ℕ → ℕ}
    (hl : SlowOn v (juliaEval ∘ v) (closedBall 0 R)) (hv : StrictMono v) {M : ℕ → ℝ} {s : ℝ}
    (hs : 1 < s) (hM : ∀ k, s ^ v k ≤ M k)
    (hmax : ∀ k, ∀ w ∈ closure U, ‖juliaEval (v k) w‖ ≤ M k)
    (hconv : TendstoLocallyUniformlyOn (fun k w => juliaEval (v k) w / (M k : ℂ))
      (fun _ => 0) atTop U)
    {b : ℂ} (hb : ‖b‖ = 1) (hc : ChartContact U X Y b)
    {u : ℕ → ℕ} (hu : StrictMono u) {c : ℕ → ℂ}
    (hc₁ : ∀ k, ‖c k‖ = 1) (ht : Tendsto c atTop (𝓝 b)) :
    Tendsto (fun k => juliaEval (v (u k)) (Y (c k)) / (M (u k) : ℂ)) atTop (𝓝 0) := by
  obtain ⟨V, hV, hq⟩ := h.quotient_decay_of_slow hl hv hs hM hmax hb hc
  have he := along_zero hq hu ht hV
  let F (k : ℕ) (z : ℂ) := juliaEval (v (u k)) z / (M (u k) : ℂ)
  have hr : Tendsto (fun k => Complex.exp (-X (c k)) * F k (Complex.exp (X (c k))) -
      F k (X (c k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at he ⊢
    refine he.congr' (Eventually.of_forall fun k => ?_)
    dsimp [chartQuotient, residual, F]
    rw [← mul_div_assoc, ← sub_div, norm_div, norm_mul, norm_pow, hc₁ k, one_pow, mul_one,
      norm_div]
  have hx : Tendsto (fun k => X (c k)) atTop (𝓝 (X b)) :=
    hc.1.continuousAt.tendsto.comp ht
  rcases hc.2 with ⟨hY,hE⟩ | ⟨hY,hI⟩
  · have hf : Tendsto (fun k => F k (Complex.exp (X (c k)))) atTop (𝓝 0) :=
      along_zero hconv hu hx.cexp (h.op.mem_nhds hE)
    have hdiff := (hx.neg.cexp.mul hf).sub hr
    rw [mul_zero, sub_zero] at hdiff
    apply hdiff.congr'
    filter_upwards [ht.eventually hY] with k hk
    change _ - (_ - F k _) = F k (Y (c k))
    rw [hk (hc₁ k).ge, sub_sub_cancel]
  · have hf : Tendsto (fun k => F k (X (c k))) atTop (𝓝 0) :=
      along_zero hconv hu hx (h.op.mem_nhds hI)
    have hsum := (hr.add hf).div hx.neg.cexp (Complex.exp_ne_zero _)
    rw [add_zero, zero_div] at hsum
    apply hsum.congr'
    filter_upwards [ht.eventually hY] with k hk
    change (_ - _ + _) / _ = F k (Y (c k))
    rw [hk (hc₁ k).ge, sub_add_cancel, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

theorem quotient_decay (hl : JuliaLimit upperFixedPoint kneser)
    {v : ℕ → ℕ} (hv : StrictMono v) {M : ℕ → ℝ} {s : ℝ}
    (hs : 1 < s) (hM : ∀ k, s ^ v k ≤ M k)
    (hmax : ∀ k, ∀ w ∈ closure U, ‖juliaEval (v k) w‖ ≤ M k)
    {b : ℂ} (hb : ‖b‖ = 1) (hc : ChartContact U X Y b) :
    ∃ V ∈ 𝓝 b, TendstoLocallyUniformlyOn
      (fun k => chartQuotient X (v k) (M k)) (fun _ => 0) atTop V := by
  have hh : SlowOn id (juliaEval ∘ id) (closedBall 0 R) := subexponential_closed_disk_of_limit hl
  exact h.quotient_decay_of_slow (hh.subsequence v) hv hs hM hmax hb hc

theorem peak_decay (hl : JuliaLimit upperFixedPoint kneser)
    {v : ℕ → ℕ} (hv : StrictMono v) {M : ℕ → ℝ} {s : ℝ}
    (hs : 1 < s) (hM : ∀ k, s ^ v k ≤ M k)
    (hmax : ∀ k, ∀ w ∈ closure U, ‖juliaEval (v k) w‖ ≤ M k)
    (hconv : TendstoLocallyUniformlyOn (fun k w => juliaEval (v k) w / (M k : ℂ))
      (fun _ => 0) atTop U)
    {b : ℂ} (hb : ‖b‖ = 1) (hc : ChartContact U X Y b)
    {u : ℕ → ℕ} (hu : StrictMono u) {c : ℕ → ℂ}
    (hc₁ : ∀ k, ‖c k‖ = 1) (ht : Tendsto c atTop (𝓝 b)) :
    Tendsto (fun k => juliaEval (v (u k)) (Y (c k)) / (M (u k) : ℂ)) atTop (𝓝 0) := by
  have hh : SlowOn id (juliaEval ∘ id) (closedBall 0 R) := subexponential_closed_disk_of_limit hl
  exact h.peak_decay_of_slow (hh.subsequence v) hv hs hM hmax hconv hb hc hu hc₁ ht

/-- An admissible welding would rule out even one slowly growing
subsequence on the original disk. -/
theorem no_slow {ν : ℕ → ℕ} (hν : StrictMono ν)
    (hslow : SlowOn ν (juliaEval ∘ ν) (closedBall 0 R)) : False := by
  obtain ⟨r, hr, ht⟩ := h.around
  obtain ⟨v,M,s,z,a,hv,hl,hs,hM,hmax,hz,ha,_,haR,hconv⟩ :=
    hslow.exponential_normalization hν h.op h.conn h.bounded h.zero hr ht
  obtain ⟨u,c,b,hu,hc₁,hcY,hct,hb,he⟩ :=
    chart_peak h.outside h.covers ha (fun k => (hz k).1) haR
  have hc := h.contact b hb (by rwa [he])
  have hdec := h.peak_decay_of_slow hl hv hs hM hmax hconv hb hc hu hc₁ hct
  rw [tendsto_zero_iff_norm_tendsto_zero] at hdec
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    refine hdec.congr' (Eventually.of_forall fun k => ?_)
    have hpos : 0 < M (u k) := (pow_pos (zero_lt_one.trans hs) _).trans_le (hM _)
    rw [norm_div, hcY k, (hz _).2, Complex.norm_of_nonneg hpos.le, div_self hpos.ne']
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hone)

/-- An admissible welding forces eventual exponential growth already
on the critical circle. -/
theorem exponential_growth :
    ∃ s : ℝ, 1 < s ∧ ∀ᶠ n : ℕ in atTop, s ^ n < M n := by
  have hall : ∃ s : ℝ, 1 < s ∧ ∀ᶠ n : ℕ in atTop, ∃ z ∈ closedBall (0:ℂ) R,
      s ^ n < ‖juliaEval n z‖ := exponential_alternative (fun _ hv => h.no_slow hv)
  obtain ⟨s,hs,hp⟩ := hall
  refine ⟨s,hs,?_⟩
  filter_upwards [hp] with n hn
  obtain ⟨z,hz,hg⟩ := hn
  exact hg.trans_le (norm_eval_le_circleMax _ (mem_closedBall_zero_iff.mp hz))

/-- A pair of charts satisfying the stated geometric conditions excludes
convergence to the Kneser field on the entire critical disk. -/
theorem not_juliaLimit : ¬ JuliaLimit upperFixedPoint kneser := by
  intro hl
  exact h.no_slow strictMono_id (subexponential_closed_disk_of_limit hl)

end JuliaWelding
end FiniteJulia
