import FiniteJulia.Germs.GermLimit
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Convex.PathConnected

open Filter Metric Set Topology
open scoped Topology

namespace FiniteJulia

/-- A uniform bound in a logarithmic strip gives subsequential Julia limits
on a fixed connected open neighborhood of the real unit interval. -/
theorem connected_germ_of_strip
    (hb : ∃ B A : ℝ, 0 ≤ B ∧ 1 ≤ A ∧
      ∀ n : ℕ, ∀ x : ℝ, 0 < x → x < 1 →
        ∀ t : ℂ, ‖t‖ ≤ 1 / (2 * A) → ‖juliaEval n ((x : ℂ) * Complex.exp t)‖ ≤ B) :
    ∃ d > (0 : ℝ), ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → (x : ℂ) ∈ U) ∧
      ball (0 : ℂ) d ⊆ U ∧ (∀ z ∈ ball (0 : ℂ) d, Complex.exp z ∈ U) ∧
      ∀ v : ℕ → ℕ, StrictMono v →
        ∃ (u : ℕ → ℕ) (F : ℂ → ℂ), StrictMono u ∧
          TendstoLocallyUniformlyOn (juliaEval ∘ v ∘ u) F atTop U ∧
          DifferentiableOn ℂ F U ∧ F 0 = 1 ∧ F 1 = 1 ∧
          ∀ z ∈ ball (0 : ℂ) d, F (Complex.exp z) = Complex.exp z * F z := by
  obtain ⟨B, A, _, hA, hstrip⟩ := hb
  obtain ⟨a, ha, horigin⟩ := julia_uniform_disk
  obtain ⟨b, hbpos, hres⟩ := unconditional_residual_disk
  obtain ⟨g, hg, G, _, hgball, hgexp, hgseq⟩ := julia_germ_subsequence
  let d := min g (min a b)
  have hd : 0 < d := lt_min hg (lt_min ha hbpos)
  let V := ball (0 : ℂ) d
  let W := Complex.exp '' V
  let S := Complex.ofReal '' Icc (0 : ℝ) 1
  let strip : Set ℂ := {z | z.re < 0 ∧ ‖z.im‖ < 1 / (2 * A)}
  let T := Complex.exp '' strip
  let D := (V ∪ W) ∪ T
  let U := connectedComponentIn D (0 : ℂ)
  have hApos := zero_lt_one.trans_le hA
  have hδ : 0 < 1 / (2 * A) := by positivity
  have hVa : V ⊆ closedBall (0 : ℂ) a :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall
      ((min_le_right g (min a b)).trans (min_le_left a b)))
  have hVb : V ⊆ closedBall (0 : ℂ) b :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall
      ((min_le_right g (min a b)).trans (min_le_right a b)))
  have hVg : V ⊆ ball (0 : ℂ) g := ball_subset_ball (min_le_left g (min a b))
  have hVD : V ⊆ D := subset_union_left.trans subset_union_left
  have hWD : W ⊆ D := subset_union_right.trans subset_union_left
  have hT : IsOpen T := Complex.isOpenMap_exp strip
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.norm continuous_const))
  have hD : IsOpen D := (isOpen_ball.union (Complex.isOpenMap_exp V isOpen_ball)).union hT
  have hSPre : IsPreconnected S :=
    (convex_Icc (0 : ℝ) 1).isPreconnected.image _ Complex.continuous_ofReal.continuousOn
  have hS0 : (0 : ℂ) ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hS1 : (1 : ℂ) ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hW1 : (1 : ℂ) ∈ W := ⟨0, mem_ball_self hd, Complex.exp_zero⟩
  have hSD : S ⊆ D := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.1.eq_or_lt with h0 | h0
    · subst x
      simpa only [Complex.ofReal_zero] using hVD (mem_ball_self hd)
    rcases hx.2.eq_or_lt with h1 | h1
    · subst x
      simpa only [Complex.ofReal_one] using hWD hW1
    apply subset_union_right (s := V ∪ W)
    refine ⟨(Real.log x : ℂ), ?_, ?_⟩
    · exact ⟨by simpa only [Complex.ofReal_re] using Real.log_neg h0 h1,
        by simpa only [Complex.ofReal_im, norm_zero] using hδ⟩
    · rw [← Complex.ofReal_exp, Real.exp_log h0]
  have hVU : V ⊆ U := (convex_ball (0 : ℂ) d).isPreconnected.subset_connectedComponentIn
    (mem_ball_self hd) hVD
  have hSU : S ⊆ U := hSPre.subset_connectedComponentIn hS0 hSD
  have hWPre : IsPreconnected W :=
    (convex_ball (0 : ℂ) d).isPreconnected.image _ Complex.continuous_exp.continuousOn
  have hWU : W ⊆ U := subset_union_right.trans
    ((IsPreconnected.union 1 hS1 hW1 hSPre hWPre).subset_connectedComponentIn
      (Or.inl hS0) (union_subset hSD hWD))
  have hexpU (z : ℂ) (hz : z ∈ V) : Complex.exp z ∈ U :=
    hWU (mem_image_of_mem _ hz)
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall (0 : ℂ) b,
      ‖residual (juliaEval n) z‖ ≤ 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hres 1 zero_lt_one] with n hn z hz
    have h := hn z hz
    rw [dist_comm, dist_zero_right] at h
    exact h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  let C := max B (3 * Real.exp d)
  have hDbound (n : ℕ) (hn : N ≤ n) (z : ℂ) (hz : z ∈ D) :
      ‖juliaEval n z‖ ≤ C := by
    rcases hz with (hz | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
    · have h2 : (2 : ℝ) ≤ 3 * Real.exp d := by linarith [Real.one_le_exp hd.le]
      exact (horigin n z (hVa hz)).trans (h2.trans (le_max_right _ _))
    · have hE : juliaEval n (Complex.exp w) =
          Complex.exp w * (residual (juliaEval n) w + juliaEval n w) := by
        rw [residual, sub_add_cancel, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
          Complex.exp_zero, one_mul]
      have hEbound : ‖Complex.exp w‖ ≤ Real.exp d := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans
          (mem_ball_zero_iff.mp hw).le)
      have hsum : ‖residual (juliaEval n) w + juliaEval n w‖ ≤ 3 :=
        (norm_add_le _ _).trans (by
          linarith [hN n hn w (hVb hw), horigin n w (hVa hw)])
      rw [hE, norm_mul]
      exact (mul_le_mul hEbound hsum (norm_nonneg _) (Real.exp_nonneg _)).trans
        ((mul_comm _ _).le.trans (le_max_right _ _))
    · have hrep : Complex.exp w =
          (Real.exp w.re : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
      rw [hrep]
      have ht : ‖(w.im : ℂ) * Complex.I‖ ≤ 1 / (2 * A) := by
        simpa only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one] using hw.2.le
      exact (hstrip n _ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr hw.1) _ ht).trans
        (le_max_left _ _)
  have hU : IsOpen U := hD.connectedComponentIn
  refine ⟨d, hd, U, hU, isPreconnected_connectedComponentIn, ?_, hVU, hexpU, ?_⟩
  · exact fun x hx hx' => hSU ⟨x, ⟨hx, hx'⟩, rfl⟩
  · intro v hv
    let f (n : ℕ) := juliaEval (v (n + N))
    have hf (n : ℕ) : DifferentiableOn ℂ (f n) U :=
      (juliaPoly (v (n + N))).differentiable.differentiableOn
    have hfbound (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖f n z‖ ≤ C := by
      have hvn : n + N ≤ v (n + N) := hv.id_le _
      exact hDbound _ ((Nat.le_add_left _ _).trans hvn) z (connectedComponentIn_subset D 0 hz)
    obtain ⟨u₀, F, hu₀, hFlim, hFhol, _⟩ := montel_subsequence hU hf hfbound
    let u (n : ℕ) := u₀ n + N
    have hu : StrictMono u := fun _ _ hh => Nat.add_lt_add_right (hu₀ hh) _
    have hFconv : TendstoLocallyUniformlyOn (juliaEval ∘ v ∘ u) F atTop U := hFlim
    obtain ⟨u', F', hu', hF'conv, _, hzero, hone, hJulia⟩ := hgseq (v ∘ u) (hv.comp hu)
    have hagree (z : ℂ) (hz : z ∈ U) (hzg : z ∈ G) : F z = F' z :=
      tendsto_nhds_unique ((hFconv.tendsto_at hz).comp hu'.tendsto_atTop)
        (hF'conv.tendsto_at hzg)
    have hg0 : (0 : ℂ) ∈ G := hgball (mem_ball_self hg)
    have hg1 : (1 : ℂ) ∈ G := by simpa only [Complex.exp_zero] using hgexp 0 (mem_ball_self hg)
    refine ⟨u, F, hu, hFconv, hFhol, (hagree 0 (hSU hS0) hg0).trans hzero,
      (hagree 1 (hSU hS1) hg1).trans hone, ?_⟩
    intro z hz
    rw [hagree (Complex.exp z) (hexpU z hz) (hgexp z (hVg hz)),
      hagree z (hVU hz) (hgball (hVg hz))]
    exact hJulia z (hVg hz)

end FiniteJulia
