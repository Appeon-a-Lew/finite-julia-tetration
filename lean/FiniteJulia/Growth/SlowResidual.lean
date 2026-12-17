import FiniteJulia.Growth.GeometricPropagation
import FiniteJulia.Growth.ResidualBall
import FiniteJulia.Estimates.Descent

open Filter Metric Set Topology

namespace FiniteJulia

theorem SlowOn.mono {v : ℕ → ℕ} {f : ℕ → ℂ → ℂ} {S T : Set ℂ}
    (h : SlowOn v f S) (hst : T ⊆ S) : SlowOn v f T := by
  intro s hs
  obtain ⟨C, hC, hB⟩ := h s hs
  exact ⟨C, hC, fun n z hz => hB n z (hst hz)⟩

theorem SlowOn.union {v : ℕ → ℕ} {f : ℕ → ℂ → ℂ} {S T : Set ℂ}
    (hS : SlowOn v f S) (hT : SlowOn v f T) : SlowOn v f (S ∪ T) := by
  intro s hs
  obtain ⟨C, hC, hB⟩ := hS s hs
  obtain ⟨D, hD, hE⟩ := hT s hs
  refine ⟨max C D, hC.trans_le (le_max_left _ _), fun n z hz => ?_⟩
  rcases hz with hz | hz
  · exact (hB n z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_lt_one.trans hs).le _))
  · exact (hE n z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (zero_lt_one.trans hs).le _))

private theorem residual_fast_at_zero (v : ℕ → ℕ) :
    FastAt v (fun n => residual (juliaEval (v n))) 0 := by
  let e := 1 + 2 * Real.exp 1
  have he : 0 < e := by dsimp [e]; positivity
  let r := (1 / 2) / e
  have hr : 0 < r := div_pos (by norm_num) he
  have hr₁ : r < 1 := (div_lt_one he).mpr (by dsimp [e]; linarith [Real.exp_pos 1])
  refine ⟨r, 2 * (1 + Real.exp 1), 1 / 2, hr, by positivity, by norm_num, by norm_num, ?_⟩
  intro n w hw
  have hwn : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
  have hbase : e * ‖w‖ ≤ 1 / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ he).mp hwn
  have hb := residual_ball_bound zero_lt_one (v n) (hwn.trans_lt hr₁)
  rw [div_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg he.le (norm_nonneg _)) hbase _) (by positivity))

/-- Subexponential growth of the Julia polynomials on their norm disk and
a disk about the fixed point forces geometric decay of the residual there. -/
theorem slow_residual_fast {v : ℕ → ℕ} {r : ℝ} (hr : 0 < r)
    (hs : SlowOn v (juliaEval ∘ v) (closedBall 0 R))
    (ht : SlowOn v (juliaEval ∘ v) (closedBall upperFixedPoint r)) :
    FastAt v (fun n => residual (juliaEval (v n))) upperFixedPoint := by
  let L := upperFixedPoint
  have hL : UpperFixed L := upperFixedPoint_spec
  let V := closedBall (0 : ℂ) R ∪ closedBall L r
  have hslowV : SlowOn v (juliaEval ∘ v) V := hs.union ht
  have hnear : ∀ᶠ z in 𝓝 L, Complex.exp z ∈ ball L r :=
    Complex.continuous_exp.continuousAt.eventually_mem (by rw [hL.fixed]; exact ball_mem_nhds L hr)
  obtain ⟨δ₀, hδ₀, hE⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := min r δ₀
  have hδ : 0 < δ := lt_min hr hδ₀
  let U := leftDomain L ∪ ball L δ
  have hleft : IsOpen (leftDomain L) :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hco : Convex ℝ (leftDomain L) :=
    (disk_convex L).inter (convex_halfSpace_lt ⟨Complex.add_re, Complex.smul_re⟩ L.re)
  have hcl : L ∈ closure (leftDomain L) :=
    closure_mono inter_subset_left
      (mem_closure_iff_nhdsWithin_neBot.mpr hL.nhdsWithin_leftUpper_neBot)
  have hover : (leftDomain L ∩ ball L δ).Nonempty := by
    obtain ⟨w, hwδ, hwl⟩ := mem_closure_iff_nhds.mp hcl _ (ball_mem_nhds L hδ)
    exact ⟨w, hwl, hwδ⟩
  have hU : IsOpen U := hleft.union isOpen_ball
  have hUcon : IsPreconnected U :=
    IsPreconnected.union' hover hco.isPreconnected (convex_ball L δ).isPreconnected
  have hUV : U ⊆ V := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl (mem_closedBall_zero_iff.mpr hz.1.le)
    · exact Or.inr ((ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _))) hz)
  have heV : MapsTo Complex.exp U V := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl (mem_closedBall_zero_iff.mpr (hL.exp_norm_lt hz).le)
    · exact Or.inr (ball_subset_closedBall (hE (ball_subset_ball (min_le_right _ _) hz)))
  have hVnorm (z : ℂ) (hz : z ∈ V) : ‖z‖ ≤ R + r := by
    rcases hz with hz | hz
    · exact (mem_closedBall_zero_iff.mp hz).trans (le_add_of_nonneg_right hr.le)
    · calc
        ‖z‖ = ‖z - L + L‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - L‖ + ‖L‖ := norm_add_le _ _
        _ ≤ R + r := by
          have hz' := mem_closedBall.mp hz
          rw [dist_eq_norm] at hz'
          simpa only [add_comm, show ‖L‖ = R from rfl] using add_le_add_right hz' ‖L‖
  let f (n : ℕ) := residual (juliaEval (v n))
  have hfa (n : ℕ) : AnalyticOnNhd ℂ (f n) U := by
    have hd : Differentiable ℂ (f n) := by
      change Differentiable ℂ (residual (juliaPoly (v n)).eval)
      unfold residual
      fun_prop
    exact hd.differentiableOn.analyticOnNhd hU
  have hslow : SlowOn v f U := by
    intro s hs₁
    obtain ⟨B, hB, hb⟩ := hslowV s hs₁
    refine ⟨(1 + Real.exp (R + r)) * B, by positivity, ?_⟩
    intro n z hz
    have hexp : ‖Complex.exp (-z)‖ ≤ Real.exp (R + r) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm (-z)).trans
        (by rw [norm_neg]; exact hVnorm z (hUV hz)))
    change ‖Complex.exp (-z) * juliaEval (v n) (Complex.exp z) - juliaEval (v n) z‖ ≤ _
    calc
      _ ≤ ‖Complex.exp (-z)‖ * ‖juliaEval (v n) (Complex.exp z)‖ + ‖juliaEval (v n) z‖ := by
        simpa only [norm_mul] using norm_sub_le (Complex.exp (-z) * juliaEval (v n) (Complex.exp z))
          (juliaEval (v n) z)
      _ ≤ Real.exp (R + r) * (B * s ^ v n) + B * s ^ v n :=
        add_le_add (mul_le_mul hexp (hb n _ (heV hz)) (norm_nonneg _) (Real.exp_nonneg _))
          (hb n z (hUV hz))
      _ = _ := by ring
  have hzero : (0 : ℂ) ∈ U := Or.inl ⟨by simpa only [norm_zero] using zero_lt_one.trans hL.one_lt,
    hL.re_pos⟩
  exact geometric_propagation hU hUcon hfa (fun K _ hK => hslow.mono hK)
    hzero (residual_fast_at_zero v) _ (Or.inr (mem_ball_self hδ))

end FiniteJulia
