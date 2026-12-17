import FiniteJulia.Constants.RadiusBound
import FiniteJulia.Growth.ExponentialAlternative
import FiniteJulia.Growth.SlowResidual
import FiniteJulia.Growth.SlowField
import FiniteJulia.Growth.Subexponential

/-! Exponential growth outside the critical disk. This result is
unconditional, and the lower bounds hold at all sufficiently large degrees. -/

namespace FiniteJulia
open Filter Metric Set Topology

theorem SlowOn.closedBall_of_sphere {v : ℕ → ℕ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (h : SlowOn v (juliaEval ∘ v) (sphere x r)) :
    SlowOn v (juliaEval ∘ v) (closedBall x r) := by
  intro s hs
  obtain ⟨C,hC,hc⟩ := h s hs
  refine ⟨C,hC,fun n z hz => ?_⟩
  have hf : Differentiable ℂ (juliaEval (v n)) := (juliaPoly (v n)).differentiable
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hf.diffContOnCl _ (show z ∈ closure (ball x r) by rwa [closure_ball x hr.ne'])
  rw [frontier_ball x hr.ne']
  exact hc n

/-- A subsequence cannot have subexponential growth both on the original
disk and in any neighborhood of the fixed point. -/
theorem no_slow_tip {v : ℕ → ℕ} (hv : StrictMono v) {r : ℝ} (hr : 0 < r)
    (hs : SlowOn v (juliaEval ∘ v) (closedBall 0 R))
    (ht : SlowOn v (juliaEval ∘ v) (closedBall upperFixedPoint r)) : False := by
  obtain ⟨G,hg,hg0,hg1,huniq,hlog⟩ := upperFixedPoint_spec.exists_koenigs_field
  exact julia_no_field_approximation hv hg hg0 huniq hlog
    (fun n => deriv (juliaEval (v n)) upperFixedPoint)
    (slow_field_limit hv hr hs ht (slow_residual_fast hr hs ht) hg hg0 hg1 hlog)

/-- Every circle of larger radius has an exponential peak for each
sufficiently large degree, even for the rational test radius 11/8. -/
theorem julia_exterior_exponential {r : ℝ} (hr : R < r) :
    ∃ s : ℝ, 1 < s ∧ ∀ᶠ n : ℕ in atTop, ∃ z ∈ sphere (0:ℂ) r,
      s ^ n < ‖juliaEval n z‖ := by
  apply exponential_alternative
  intro v hv hh
  have hs := hh.closedBall_of_sphere ((zero_lt_one.trans upperFixedPoint_spec.one_lt).trans hr)
  apply no_slow_tip hv (sub_pos.mpr hr) (hs.mono (closedBall_subset_closedBall hr.le))
  apply hs.mono
  apply closedBall_subset_closedBall'
  rw [dist_zero_right]
  change _ - R + R ≤ r
  linarith

theorem julia_circleMax_exponential {r : ℝ} (hr : R < r) :
    ∃ s : ℝ, 1 < s ∧ ∀ᶠ n : ℕ in atTop, s ^ n < circleMax (juliaPoly n) r := by
  obtain ⟨s,hs,h⟩ := julia_exterior_exponential hr
  refine ⟨s,hs,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨z,hz,hg⟩ := hn
  exact hg.trans_le (norm_eval_le_circleMax _ (mem_sphere_zero_iff_norm.mp hz).le)

theorem julia_eleven_eighths_exponential :
    ∃ s : ℝ, 1 < s ∧ ∀ᶠ n : ℕ in atTop, s ^ n < circleMax (juliaPoly n) (11/8) :=
  julia_circleMax_exponential upperFixedPoint_spec.radius_lt_eleven_eighths

/-- A sharper localization. If the original circle is slow on a
subsequence, the exponential peaks must occur on every exterior arc
around L, eventually on that same subsequence. -/
theorem SlowOn.exterior_peaks {v : ℕ → ℕ} (hv : StrictMono v)
    (hs : SlowOn v (juliaEval ∘ v) (closedBall 0 R)) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 1 < s ∧ ∀ᶠ k : ℕ in atTop, ∃ z : ℂ,
      ‖z - upperFixedPoint‖ = r ∧ R < ‖z‖ ∧ s ^ v k < ‖juliaEval (v k) z‖ := by
  let K := closedBall (0:ℂ) R ∪ sphere upperFixedPoint r
  have hall : ∃ s : ℝ, 1 < s ∧ ∀ᶠ n : ℕ in atTop, ∃ z ∈ K, s ^ n < ‖juliaEval n z‖ := by
    apply exponential_alternative
    intro u hu hh
    exact no_slow_tip hu hr (hh.mono subset_union_left)
      ((hh.mono subset_union_right).closedBall_of_sphere hr)
  obtain ⟨s,hs',hp⟩ := hall
  obtain ⟨q,hq,hqs⟩ := exists_between hs'
  obtain ⟨C,hC,hc⟩ := hs q hq
  have hq₀ := zero_lt_one.trans hq
  have hS := zero_lt_one.trans hs'
  have hsmall := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hq₀.le hS.le) ((div_lt_one hS).mpr hqs)).const_mul C
  rw [mul_zero] at hsmall
  refine ⟨s,hs',?_⟩
  filter_upwards [hv.tendsto_atTop.eventually hp,
    hv.tendsto_atTop.eventually (hsmall.eventually_lt_const zero_lt_one)] with k hk hsm
  obtain ⟨z,hz,hg⟩ := hk
  have hnot : z ∉ closedBall (0:ℂ) R := by
    intro hmem
    rw [div_pow,← mul_div_assoc,div_lt_one (pow_pos hS _)] at hsm
    exact hg.not_ge ((hc k z hmem).trans hsm.le)
  have htip := hz.resolve_left hnot
  exact ⟨z,by simpa [mem_sphere,dist_eq_norm] using htip,
    lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hnot),hg⟩

/-- The rational radius used in finite checks must eventually give
unbounded weighted sums, even if the critical circle behaves differently. -/
theorem julia_weighted_exterior_exponential {r : ℝ} (hr : R < r) :
    ∃ s : ℝ, 1 < s ∧ ∀ᶠ n : ℕ in atTop, s ^ n <
      ∑ j ∈ Finset.range (n + 1), ‖(juliaPoly n).coeff j‖ * r ^ j := by
  obtain ⟨s,hs,hp⟩ := julia_circleMax_exponential hr
  refine ⟨s,hs,hp.mono fun n hn => hn.trans_le ?_⟩
  exact circleMax_le_weighted_coeff_sum (juliaPoly_system n).1 ((norm_nonneg _).trans hr.le)

theorem julia_larger_circle_diverges {r : ℝ} (hr : R < r) :
    Tendsto (fun n => circleMax (juliaPoly n) r) atTop atTop := by
  obtain ⟨s,hs,hp⟩ := julia_circleMax_exponential hr
  exact tendsto_atTop_mono' atTop (hp.mono fun _ h => h.le) (tendsto_pow_atTop_atTop_of_one_lt hs)

/-- No subsequence can have locally bounded values on a larger open disk. -/
theorem julia_no_larger_disk_bound {r : ℝ} (hr : R < r)
    {v : ℕ → ℕ} (hv : StrictMono v) :
    ¬ ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 r →
      ∃ B : ℝ, ∀ n, ∀ z ∈ K, ‖juliaEval (v n) z‖ ≤ B := by
  intro h
  obtain ⟨d,hd,hd'⟩ := exists_between hr
  obtain ⟨B,hB⟩ := h _ (isCompact_sphere (0:ℂ) d)
    (sphere_subset_closedBall.trans (closedBall_subset_ball hd'))
  obtain ⟨s,hs,hp⟩ := julia_exterior_exponential hd
  obtain ⟨k,⟨z,hz,hg⟩,hk⟩ := (hv.tendsto_atTop.eventually
    (hp.and ((tendsto_pow_atTop_atTop_of_one_lt hs).eventually (eventually_ge_atTop B)))).exists
  exact hg.not_ge ((hB k z hz).trans hk)

end FiniteJulia
