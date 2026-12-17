import FiniteJulia.Germs.UniformEnvelope
import FiniteJulia.Coefficients.ExponentialEnvelope
import FiniteJulia.Kneser.Montel
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Filter Metric Set Topology
open scoped Topology

namespace FiniteJulia

private theorem eval_exp_eq_residual_add (n : ℕ) (z : ℂ) :
    juliaEval n (Complex.exp z) =
      Complex.exp z * (residual (juliaEval n) z + juliaEval n z) := by
  rw [residual, sub_add_cancel, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul]

/-- Every subsequence has a further subsequence converging locally uniformly
on an open neighborhood of both Julia germs. Its limit satisfies the Julia
equation on a fixed disk about zero. -/
theorem julia_germ_subsequence :
    ∃ d > (0 : ℝ), ∃ U : Set ℂ, IsOpen U ∧ ball (0 : ℂ) d ⊆ U ∧
      (∀ z ∈ ball (0 : ℂ) d, Complex.exp z ∈ U) ∧
      ∀ v : ℕ → ℕ, StrictMono v →
        ∃ (u : ℕ → ℕ) (F : ℂ → ℂ), StrictMono u ∧
          TendstoLocallyUniformlyOn (juliaEval ∘ v ∘ u) F atTop U ∧
          DifferentiableOn ℂ F U ∧ F 0 = 1 ∧ F 1 = 1 ∧
          ∀ z ∈ ball (0 : ℂ) d, F (Complex.exp z) = Complex.exp z * F z := by
  obtain ⟨a, ha, hbound⟩ := julia_uniform_disk
  obtain ⟨b, hb, hres⟩ := unconditional_residual_disk
  let d := min a b
  have hd : 0 < d := lt_min ha hb
  let V := ball (0 : ℂ) d
  let U := V ∪ Complex.exp '' V
  have hVa : V ⊆ closedBall (0 : ℂ) a :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left a b))
  have hVb : V ⊆ closedBall (0 : ℂ) b :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right a b))
  have hVU : V ⊆ U := subset_union_left
  have hExpU (z : ℂ) (hz : z ∈ V) : Complex.exp z ∈ U :=
    Or.inr (mem_image_of_mem _ hz)
  have hU : IsOpen U := isOpen_ball.union (Complex.isOpenMap_exp _ isOpen_ball)
  have hzero : (0 : ℂ) ∈ U := hVU (mem_ball_self hd)
  have hone : (1 : ℂ) ∈ U := by
    simpa only [Complex.exp_zero] using hExpU 0 (mem_ball_self hd)
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall (0 : ℂ) b,
      ‖residual (juliaEval n) z‖ ≤ 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hres 1 zero_lt_one] with n hn z hz
    have hh := hn z hz
    rw [dist_comm, dist_zero_right] at hh
    exact hh.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  have hUbound (n : ℕ) (hn : N ≤ n) (z : ℂ) (hz : z ∈ U) :
      ‖juliaEval n z‖ ≤ 3 * Real.exp d := by
    rcases hz with hz | ⟨w, hw, rfl⟩
    · exact (hbound n z (hVa hz)).trans
        (by linarith [Real.one_le_exp hd.le] : (2 : ℝ) ≤ 3 * Real.exp d)
    · rw [eval_exp_eq_residual_add, norm_mul]
      have hexp : ‖Complex.exp w‖ ≤ Real.exp d := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr (Complex.re_le_norm w |>.trans
          (mem_ball_zero_iff.mp hw).le)
      have hsum : ‖residual (juliaEval n) w + juliaEval n w‖ ≤ 3 :=
        (norm_add_le _ _).trans (by
          linarith [hN n hn w (hVb hw), hbound n w (hVa hw)])
      simpa only [mul_comm (Real.exp d)] using
        mul_le_mul hexp hsum (norm_nonneg _) (Real.exp_pos _).le
  refine ⟨d, hd, U, hU, hVU, hExpU, fun v hv => ?_⟩
  let f (n : ℕ) := juliaEval (v (n + N))
  have hf (n : ℕ) : DifferentiableOn ℂ (f n) U :=
    (juliaPoly (v (n + N))).differentiable.differentiableOn
  have hfbound (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖f n z‖ ≤ 3 * Real.exp d := by
    have hvn : n + N ≤ v (n + N) := hv.id_le _
    exact hUbound _ ((Nat.le_add_left _ _).trans hvn) z hz
  obtain ⟨u₀, F, hu₀, hconv, hhol, _⟩ := montel_subsequence hU hf hfbound
  let u (n : ℕ) := u₀ n + N
  have hu : StrictMono u := fun _ _ hh => Nat.add_lt_add_right (hu₀ hh) _
  have hconv' : TendstoLocallyUniformlyOn (juliaEval ∘ v ∘ u) F atTop U := hconv
  refine ⟨u, F, hu, hconv', hhol, ?_, ?_, ?_⟩
  · have h := hconv'.tendsto_at hzero
    have hnorm (n : ℕ) : juliaEval n 0 = 1 := (juliaPoly_system n).2.1
    simp only [Function.comp_apply, hnorm] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  · have h := hconv'.tendsto_at hone
    simp only [Function.comp_apply, juliaEval, juliaPoly_eval_one] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  · intro z hz
    have hzV : z ∈ V := hz
    have hR := (hres.tendsto_at (hVb hzV)).comp (hv.comp hu).tendsto_atTop
    have hzlim := hconv'.tendsto_at (hVU hzV)
    have hElim := hconv'.tendsto_at (hExpU z hzV)
    have hlim := (hR.add hzlim).const_mul (Complex.exp z)
    rw [zero_add] at hlim
    apply tendsto_nhds_unique hElim
    refine hlim.congr' (Eventually.of_forall ?_)
    intro n
    exact (eval_exp_eq_residual_add (v (u n)) z).symm

end FiniteJulia
