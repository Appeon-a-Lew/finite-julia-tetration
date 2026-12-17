import FiniteJulia.Growth.KoenigsStability
import FiniteJulia.Growth.JuliaReflectionObstruction
import FiniteJulia.Germs.JuliaHarmonics

/-! A consistency test for candidate regions of convergence. Locally uniform
convergence to the real Kneser field throughout the open disk precludes
uniform decay of the Julia residual in a neighborhood of either tip. -/

namespace FiniteJulia
open Metric Complex Set Filter
open scoped ComplexConjugate Topology
noncomputable section

private theorem upper_overlap {L : ℂ} (h : UpperFixed L) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ upperDisk L, z ∈ ball L r := by
  have hcl : L ∈ closure (ball (0:ℂ) ‖L‖) := by
    rw [closure_ball 0 (zero_lt_one.trans h.one_lt).ne']
    exact mem_closedBall_zero_iff.mpr le_rfl
  obtain ⟨z,⟨hz,hz'⟩,hzd⟩ := mem_closure_iff_nhds.mp hcl _
    (inter_mem (isOpen_upperPlane.mem_nhds (show L ∈ upperPlane from h.pos)) (ball_mem_nhds L hr))
  exact ⟨z,⟨mem_ball_zero_iff.mp hzd,hz⟩,hz'⟩

private theorem pointwise_field_limit {L : ℂ} (h : UpperFixed L)
    {G : ℂ → ℂ} (hg : AnalyticOnNhd ℂ G upperPlane)
    (hg0 : G L = 0) (hg1 : deriv G L = 1)
    (hlog : ∀ z ∈ upperPlane, G z = z * G (log z))
    {δ : ℝ} (hδ : 0 < δ) {p : ℕ → ℂ → ℂ}
    (hp : ∀ n, AnalyticOnNhd ℂ (p n) (closedBall L δ))
    (hres : TendstoUniformlyOn (fun n => residual (p n)) (fun _ => 0) atTop (closedBall L δ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ closedBall L r,
      Tendsto (fun n => p n z - deriv (p n) L * G z) atTop (𝓝 0) := by
  obtain ⟨r,C,hr,hrδ,hC,_,hb⟩ := h.field_stability hg hg0 hg1 hlog hδ
  have hsub := closedBall_subset_closedBall (x := L) hrδ
  refine ⟨r,hr,?_⟩
  intro z hz
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hq : 0 < ε / (2*C) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hres _ hq] with n hn
  have hsmall (w : ℂ) (hw : w ∈ closedBall L r) : ‖residual (p n) w‖ ≤ ε / (2*C) := by
    have hw' := hn w (hsub hw)
    rw [dist_comm,dist_zero_right] at hw'
    exact hw'.le
  rw [dist_zero_right]
  refine (hb ((hp n).mono hsub) hq.le hsmall z hz).trans_lt ?_
  rw [show C * (ε/(2*C)) = ε/2 by field_simp]
  exact half_lt_self hε

/-- No sequence of holomorphic functions can approximate a real field
nonzero at zero on the disk and solve Julia's equation with vanishing uniform
residual on a fixed neighborhood of L. -/
theorem tip_residual_obstruction {L : ℂ} (h : UpperFixed L)
    {F : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F (disk L))
    (hc : ∀ z ∈ disk L, F (conj z) = conj (F z))
    (hne : F 0 ≠ 0)
    {p : ℕ → ℂ → ℂ} (hlim : ∀ z ∈ upperDisk L, Tendsto (fun n => p n z) atTop (𝓝 (F z)))
    {δ : ℝ} (hδ : 0 < δ) (hp : ∀ n, AnalyticOnNhd ℂ (p n) (closedBall L δ)) :
    ¬ TendstoUniformlyOn (fun n => residual (p n)) (fun _ => 0) atTop (closedBall L δ) := by
  intro hres
  obtain ⟨G,hg,hg0,hg1,huniq,hlog⟩ := h.exists_koenigs_field
  obtain ⟨r,hr,he⟩ := pointwise_field_limit h hg hg0 hg1 hlog hδ hp hres
  obtain ⟨z,hz,hzr⟩ := upper_overlap h hr
  have hnz : G z ≠ 0 := by
    intro hg'
    have hzz : z = L := huniq _ hz.2 hg'
    have hlt : ‖z‖ < ‖L‖ := hz.1
    exact lt_irrefl _ (hzz ▸ hlt)
  let c := F z / G z
  have hmul (w : ℂ) (hw : w ∈ upperDisk L) (hw' : w ∈ ball L r) :
      Tendsto (fun n => deriv (p n) L * G w) atTop (𝓝 (F w)) := by
    have ht := (hlim w hw).sub (he _ (ball_subset_closedBall hw'))
    simpa only [sub_zero,sub_sub_cancel] using ht
  have ht : Tendsto (fun n => deriv (p n) L) atTop (𝓝 c) := by
    simpa only [mul_div_cancel_right₀ _ hnz] using (hmul z hz hzr).div_const (G z)
  have hF : EqOn F (fun w => c * G w) (upperDisk L) := by
    have hh : AnalyticOnNhd ℂ (fun w => c * G w) (upperDisk L) :=
      fun w hw => analyticAt_const.fun_mul (hg w hw.2)
    apply (hf.mono (show upperDisk L ⊆ disk L from fun _ h => h.1)).eqOn_of_preconnected_of_eventuallyEq
      hh (upperDisk_convex L).isPreconnected hz
    filter_upwards [(upperDisk_open L).eventually_mem hz, isOpen_ball.eventually_mem hzr]
      with w hw hw'
    exact tendsto_nhds_unique (hmul w hw hw') (ht.mul_const (G w))
  have hc0 : c ≠ 0 := by
    intro hc'
    have heq : EqOn F (fun _ => 0) (disk L) := by
      apply hf.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
        (disk_convex L).isPreconnected (show z ∈ disk L from hz.1)
      filter_upwards [(upperDisk_open L).eventually_mem hz] with w hw
      simpa [hc'] using hF hw
    exact hne (heq (show (0:ℂ) ∈ disk L from by
      change ‖(0:ℂ)‖ < ‖L‖
      rw [norm_zero]
      exact zero_lt_one.trans h.one_lt))
  apply julia_reflection_obstruction h hf hc (G := fun w => c * G w) _ _ _ _ hF
  · exact fun w hw => analyticAt_const.fun_mul (hg w hw)
  · intro w hw
    change c * G w = w * (c * G (log w))
    rw [hlog w hw, mul_left_comm]
  · exact (congrArg (c * ·) hg0).trans (mul_zero _)
  · intro w hw hg'
    exact huniq w hw ((mul_eq_zero.mp hg').resolve_left hc0)

theorem JuliaLimit.no_residual_near_fixed (h : JuliaLimit upperFixedPoint kneser)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ TendstoUniformlyOn (fun n => residual (juliaEval n)) (fun _ => 0) atTop
      (closedBall upperFixedPoint δ) := by
  apply tip_residual_obstruction upperFixedPoint_spec (F := P) _ _ _ _ hδ
  · intro n z _
    exact (juliaPoly n).differentiable.analyticAt _
  · exact fun z hz => P_analytic z (mem_ball_zero_iff.mpr hz)
  · intro z hz
    simpa [juliaHarmonic] using juliaHarmonic_conj 0 hz
  · rw [P_zero]
    exact one_ne_zero
  · intro z hz
    exact (h.compact {z} isCompact_singleton
      (singleton_subset_iff.mpr (mem_ball_zero_iff.mpr hz.1))).tendsto_at (mem_singleton z)

end
end FiniteJulia
