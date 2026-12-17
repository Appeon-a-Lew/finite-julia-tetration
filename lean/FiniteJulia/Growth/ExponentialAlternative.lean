import FiniteJulia.Growth.GeometricPropagation
import FiniteJulia.Germs.GermLimit
import FiniteJulia.Growth.OriginObstruction
import FiniteJulia.Estimates.Main

/-! An eventual exponential lower bound is the exact alternative to a
subsequence of subexponential growth. Near zero the unconditional normal
family theorem excludes approximation by the Koenigs field on such a
subsequence. -/

namespace FiniteJulia
open Filter Metric Set Topology

/-- The degree parameter is retained on each subsequence. In particular
the constant in a subexponential bound may depend on the base, but no
extra factor depending on the subsequence index is allowed. -/
theorem exponential_alternative {f : ℕ → ℂ → ℂ} {K : Set ℂ}
    (hno : ∀ v : ℕ → ℕ, StrictMono v → ¬ SlowOn v (f ∘ v) K) :
    ∃ s : ℝ, 1 < s ∧ ∀ᶠ n : ℕ in atTop, ∃ z ∈ K, s^n < ‖f n z‖ := by
  by_contra hn
  let a (n : ℕ) := 1 + 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 1 < a n := lt_add_of_pos_right _ (by positivity)
  have hfar (k : ℕ) : ∃ n ≥ k, ∀ z ∈ K, ‖f n z‖ ≤ (a k)^n := by
    by_contra! h
    exact hn ⟨a k,ha k,eventually_atTop.mpr ⟨k,h⟩⟩
  choose u hu hb using hfar
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  obtain ⟨v,hv,huv⟩ := strictMono_subseq_of_tendsto_atTop ht
  apply hno _ huv
  intro s hs
  have hlim : Tendsto a atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hlim.comp hv.tendsto_atTop).eventually_lt_const hs)
  let M (k : ℕ) := a (v k) ^ (u (v k))
  have hM (k : ℕ) : 0 ≤ M k := pow_nonneg (zero_le_one.trans (ha _).le) _
  let C := 1 + ∑ k ∈ Finset.range N, M k
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hM k)
  refine ⟨C,zero_lt_one.trans_le hC,fun n z hz => ?_⟩
  have hs₀ := zero_lt_one.trans hs
  apply (hb (v n) z hz).trans
  by_cases hl : N ≤ n
  · exact (pow_le_pow_left₀ (zero_le_one.trans (ha _).le) (hN n hl).le _).trans
      (le_mul_of_one_le_left (pow_nonneg hs₀.le _) hC)
  have hsingle := Finset.single_le_sum (f := M) (fun k _ => hM k)
    (Finset.mem_range.mpr (lt_of_not_ge hl))
  exact (hsingle.trans (le_add_of_nonneg_left zero_le_one)).trans
    (le_mul_of_one_le_right (zero_le_one.trans hC) (one_le_pow₀ hs.le))

/-- No subsequence of the finite systems approaches a sequence of scalar
multiples of the Koenigs field throughout the upper half-disk. -/
theorem julia_no_field_approximation {v : ℕ → ℕ} (hv : StrictMono v)
    {G : ℂ → ℂ} (hg : AnalyticOnNhd ℂ G upperPlane)
    (hg0 : G upperFixedPoint = 0)
    (huniq : ∀ z ∈ upperPlane, G z = 0 → z = upperFixedPoint)
    (hlog : ∀ z ∈ upperPlane, G z = z * G (Complex.log z))
    (c : ℕ → ℂ)
    (ht : ∀ z ∈ upperDisk upperFixedPoint,
      Tendsto (fun n => juliaEval (v n) z - c n * G z) atTop (𝓝 0)) : False := by
  obtain ⟨d,hd,U,hU,hsub,_,hseq⟩ := julia_germ_subsequence
  obtain ⟨u,F,hu,hF,hFa,hF0,_⟩ := hseq v hv
  let b := min d R
  have hR : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  have hb : 0 < b := lt_min hd hR
  have hsmall : ball (0:ℂ) b ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hsub
  let D := ball (0 : ℂ) b ∩ upperPlane
  have hin (z : ℂ) (hz : z ∈ D) : z ∈ upperDisk upperFixedPoint :=
    ⟨(mem_ball_zero_iff.mp hz.1).trans_le (min_le_right _ _),hz.2⟩
  have hprod (z : ℂ) (hz : z ∈ D) :
      Tendsto (fun k => c (u k) * G z) atTop (𝓝 (F z)) := by
    have hdiff := (hF.tendsto_at (hsmall hz.1)).sub ((ht z (hin z hz)).comp hu.tendsto_atTop)
    rw [sub_zero] at hdiff
    exact hdiff.congr' (Eventually.of_forall fun k => sub_sub_cancel _ _)
  let p : ℂ := ↑(b/2) * Complex.I
  have hp : p ∈ D := by
    constructor
    · rw [mem_ball_zero_iff, show p = _ from rfl, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_of_nonneg (half_pos hb).le]
      exact half_lt_self hb
    · simpa [p,upperPlane] using half_pos hb
  have hpG : G p ≠ 0 := by
    intro hn
    have hs : ‖p‖ < ‖upperFixedPoint‖ := (hin p hp).1
    exact hs.ne (congrArg norm (huniq p hp.2 hn))
  have hc : Tendsto (fun k => c (u k)) atTop (𝓝 (F p / G p)) :=
    ((hprod p hp).div_const (G p)).congr' (Eventually.of_forall fun _ => mul_div_cancel_right₀ _ hpG)
  apply field_origin_contradiction upperFixedPoint_spec hg hg0 huniq hlog
    hb ((hFa.analyticOnNhd hU).mono hsmall) hF0 (c := F p / G p)
  exact fun z hz => tendsto_nhds_unique (hprod z hz) (hc.mul_const _)

end FiniteJulia
