import FiniteJulia.Growth.BernsteinExterior
import FiniteJulia.Estimates.Main

/-! Subexponential growth on the critical closed disk and for the fixed-point residual. -/

open Filter Metric Set Topology
open scoped BigOperators

namespace FiniteJulia

/-- Growth bounded uniformly on `D` by every exponential of base greater than one. -/
def SubexponentialOn (f : ℕ → ℂ → ℂ) (D : Set ℂ) : Prop :=
  ∀ s : ℝ, 1 < s → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : ℂ), z ∈ D → ‖f n z‖ ≤ C * s ^ n

theorem SubexponentialOn.mono {f : ℕ → ℂ → ℂ} {D E : Set ℂ}
    (h : SubexponentialOn f D) (hED : E ⊆ D) : SubexponentialOn f E := by
  intro s hs
  obtain ⟨C, hC, hb⟩ := h s hs
  exact ⟨C, hC, fun n z hz => hb n z (hED hz)⟩

/-- Compact convergence inside the critical radius gives subexponential
growth up to and including that radius. -/
theorem subexponential_closed_disk_of_limit (h : JuliaLimit upperFixedPoint kneser) :
    SubexponentialOn juliaEval (closedBall 0 R) := by
  classical
  intro s hs
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hR : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt
  let r := R / s
  have hr : 0 < r := div_pos hR hs0
  have hrR : r < R := div_lt_self hR hs
  let K := closedBall (0 : ℂ) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKR : K ⊆ ball 0 R := closedBall_subset_ball hrR
  have hP : ContinuousOn P K := by
    intro z hz
    exact (kneser_chart.toAbelChart.target_analytic (mem_ball_zero_iff.mp (hKR hz))).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hP
  have hclose := Metric.tendstoUniformlyOn_iff.mp (h.compact K hK hKR) 1 zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp hclose
  choose b hb using fun n : ℕ => hK.exists_bound_of_continuousOn
    (show ContinuousOn (juliaEval n) K from (juliaPoly n).continuous.continuousOn)
  let C : ℝ := 1 + |B| + ∑ n ∈ Finset.range N, |b n|
  have hsum : 0 ≤ ∑ n ∈ Finset.range N, |b n| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ r) : ‖juliaEval n z‖ ≤ C := by
    have hzK : z ∈ K := mem_closedBall_zero_iff.mpr hz
    by_cases hn : N ≤ n
    · have hnear := hN n hn z hzK
      rw [dist_comm, dist_eq_norm] at hnear
      calc
        ‖juliaEval n z‖ ≤ ‖juliaEval n z - P z‖ + ‖P z‖ := norm_le_norm_sub_add _ _
        _ ≤ C := by dsimp [C]; linarith [hB z hzK, le_abs_self B]
    · have hnN := Finset.mem_range.mpr (lt_of_not_ge hn)
      have hsingle := Finset.single_le_sum (fun i (_ : i ∈ Finset.range N) => abs_nonneg (b i)) hnN
      exact (hb n z hzK).trans (by dsimp [C]; linarith [le_abs_self (b n), abs_nonneg B])
  refine ⟨C, hC, fun n z hz => ?_⟩
  by_cases hzr : ‖z‖ ≤ r
  · exact (hbound n z hzr).trans (le_mul_of_one_le_right hC.le (one_le_pow₀ hs.le))
  · have hratio : ‖z‖ / r ≤ s := by
      apply (div_le_iff₀ hr).mpr
      have heq : s * r = R := by dsimp [r]; field_simp
      rw [heq]
      exact mem_closedBall_zero_iff.mp hz
    calc
      ‖juliaEval n z‖ ≤ (‖z‖ / r) ^ n * C :=
        polynomial_growth_exterior (juliaPoly_system n).1 hr (hbound n) (le_of_not_ge hzr)
      _ ≤ C * s ^ n := by
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hr.le) hratio _) hC.le

/-- Subexponential growth near a fixed point of the exponential passes to the
Julia residual on a smaller closed ball. -/
theorem SubexponentialOn.residual_ball {L : ℂ} (h : Complex.exp L = L)
    {r : ℝ} (hr : 0 < r) (hb : SubexponentialOn juliaEval (closedBall L r)) :
    ∃ d : ℝ, 0 < d ∧ SubexponentialOn (fun n => residual (juliaEval n)) (closedBall L d) := by
  have hexpN : ball L r ∈ 𝓝 (Complex.exp L) := by rw [h]; exact ball_mem_nhds _ hr
  obtain ⟨δ, hδ, hmap⟩ := Metric.mem_nhds_iff.mp
    (Complex.continuous_exp.continuousAt.preimage_mem_nhds hexpN)
  let d := min r (δ / 2)
  have hd : 0 < d := lt_min hr (half_pos hδ)
  have hdr : closedBall L d ⊆ closedBall L r := closedBall_subset_closedBall (min_le_left _ _)
  have hdδ : closedBall L d ⊆ ball L δ :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ))
  have hm (z : ℂ) (hz : z ∈ closedBall L d) : Complex.exp z ∈ closedBall L r :=
    ball_subset_closedBall (hmap (hdδ hz))
  let g (z : ℂ) := Complex.exp (-z)
  have hg : Continuous g := Complex.continuous_exp.comp continuous_neg
  obtain ⟨M, hM, hMg⟩ := ((isCompact_closedBall L d).image hg).isBounded.exists_pos_norm_le
  refine ⟨d, hd, fun s hs => ?_⟩
  obtain ⟨C, hC, hCs⟩ := hb s hs
  refine ⟨(M + 1) * C, by positivity, fun n z hz => ?_⟩
  calc
    ‖residual (juliaEval n) z‖ ≤ ‖g z‖ * ‖juliaEval n (Complex.exp z)‖ + ‖juliaEval n z‖ := by
      simpa [residual, g, norm_mul] using
        norm_sub_le (g z * juliaEval n (Complex.exp z)) (juliaEval n z)
    _ ≤ M * (C * s ^ n) + C * s ^ n :=
      add_le_add (mul_le_mul (hMg (g z) (mem_image_of_mem _ hz)) (hCs n _ (hm z hz))
        (norm_nonneg _) hM.le) (hCs n _ (hdr hz))
    _ = _ := by ring

end FiniteJulia
