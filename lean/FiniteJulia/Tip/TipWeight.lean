import FiniteJulia.Tip.TipZoom

/-! The finite degree estimates survive the change of scale. The polynomial
power drops out of the product with the reflected opposite trace. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

def tipEnv (c : ℝ) (v : ℂ) := c * Real.exp (-v.re/2)

theorem continuous_tipEnv (c : ℝ) : Continuous (tipEnv c) := by unfold tipEnv; fun_prop

@[simp] theorem tipEnv_sub (c : ℝ) (v : ℂ) :
    tipEnv c (v-fullTurn) = tipEnv c v := by simp [tipEnv]

@[simp] theorem tipEnv_add (c : ℝ) (v : ℂ) :
    tipEnv c (v+fullTurn) = tipEnv c v := by simp [tipEnv]

@[simp] theorem tipEnv_conj (c : ℝ) (v : ℂ) :
    tipEnv c (conj v) = tipEnv c v := by simp [tipEnv]

namespace TipZoom

structure Control (t : TipZoom) (c : ℝ) : Prop where
  pos : 0 < c
  inner : ∀ v : ℂ, ∀ᶠ p in t.near v, p.2.im ∈ Icc 0 Real.pi →
    ‖t.P p.1 p.2‖ ≤ tipEnv c p.2 ∧
    ‖t.P p.1 (p.2-fullTurn)‖ ≤ tipEnv c p.2 ∧ ‖t.C p.1 p.2‖ ≤ tipEnv c p.2
  outer : ∀ v : ℂ, ∀ᶠ p in t.near v, p.2.im ∈ Icc (-Real.pi) 0 →
    ‖t.H p.1 p.2‖ ≤ tipEnv c p.2

variable (t : TipZoom)

theorem norm_scale_sq (i : ℕ) : ‖t.scale i‖ ^ 2 = Real.exp (t.a i) := by
  rw [scale, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add,
    add_halves]

theorem norm_s (i : ℕ) (v : ℂ) :
    ‖t.s i v‖ = Real.exp (t.a i) * Real.exp v.re := by
  rw [s, norm_exp, q_re, Real.exp_add]

private theorem zoom_weight {v : ℂ} {i : ℕ} {D : ℝ}
    (hD : 0 < D) (hw : TipWindow t.δ (t.s i v))
    {b : ℂ} (hb : ‖edgePoly t.δ (t.W i v)‖ * ‖b‖ ^ 2 ≤ D) :
    ‖t.scale i * b‖ ≤ tipEnv (Real.sqrt (D / tipSep t.δ ^ 2)) v := by
  have hs := tipSep_pos hw.pos hw.lt
  have he := (mul_le_mul_of_nonneg_right hw.sep_weight (sq_nonneg ‖b‖)).trans hb
  rw [t.norm_s] at he
  unfold tipEnv
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_mul, mul_pow, t.norm_scale_sq, mul_pow, Real.sq_sqrt (by positivity),
    sq (Real.exp _), ← Real.exp_add, add_halves, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _), le_div_iff₀ (sq_pos_of_pos hs)]
  convert he using 1
  ring

theorem C_residual {i : ℕ} {v : ℂ} (hw : t.W i v ≠ 0)
    (hx : t.X (t.W i v) = t.U i v) (he : t.U i (v-fullTurn) = exp (t.U i v)) :
    t.C i v = -(t.scale i * edgeResidual t.X (t.n i) (t.B i) (t.W i v)) := by
  rw [C, P, P, A, he, p, p, edgeResidual_eq hw, residual, hx, power]
  ring

theorem H_exterior {i : ℕ} {v : ℂ} (hy : t.Y (t.W i v) = t.U i v) :
    t.H i v = t.scale i * edgeExterior t.Y (t.n i) (t.B i) (t.W i v) := by
  rw [H, P, p, power, edgeExterior, hy, div_mul_eq_div_div, mul_div_assoc]

theorem control : ∃ c : ℝ, t.Control c := by
  obtain ⟨D,hD,hd⟩ := t.edge.inside_weight
  let M := max 4 D
  have h₄ : 4 ≤ M := le_max_left _ _
  have h₁ : 1 ≤ M := by linarith
  have hM : 0 < M := by linarith
  have hs := tipSep_pos t.edge.charts.lift.pos t.edge.charts.lift.lt
  refine ⟨Real.sqrt (M / tipSep t.δ ^ 2), ⟨by positivity, ?_, ?_⟩⟩
  · intro v
    filter_upwards [t.near_chart v] with p hp
    intro h
    obtain ⟨hw,hz,he⟩ := hp
    have hi := hw.inside (by rw [t.q_im]; exact h)
    have hx : t.X (t.W p.1 p.2) = t.U p.1 p.2 :=
      (hw.x_chart t.edge.charts (by rw [t.q_im]; exact h)).trans
        (hz ⟨by linarith [h.1,Real.pi_pos],h.2⟩)
    have hh := t.edge.weight p.1 (t.W p.1 p.2) hi
    rw [hx] at hh
    rw [t.C_residual hw.ne hx he, norm_neg, P, P, he]
    exact ⟨t.zoom_weight hM hw (hh.1.trans h₁), t.zoom_weight hM hw (hh.2.trans h₁),
      t.zoom_weight hM hw ((hd p.1 _ hi).trans (le_max_right _ _))⟩
  · intro v
    filter_upwards [t.near_chart v] with p hp
    intro h
    obtain ⟨hw,hz,_⟩ := hp
    have hi := hw.outside (by rw [t.q_im]; exact h)
    have hy : t.Y (t.W p.1 p.2) = t.U p.1 p.2 :=
      (hw.y_chart t.edge.charts (by rw [t.q_im]; exact h)).trans
        (hz ⟨h.1,by linarith [h.2,Real.pi_pos]⟩)
    rw [t.H_exterior hy]
    apply t.zoom_weight hM hw
    exact (t.edge.outside_weight p.1 hi).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hw.bound 2).trans (by norm_num; exact h₄))

theorem pair {i : ℕ} {v : ℂ} (hs : ‖t.s i v‖ < 1) :
    (t.P i v - t.A i v * t.P i (v-fullTurn)) * conj (t.P i (conj v)) =
      t.C i v * conj (t.H i (conj v)) := by
  have he : t.power i v * conj (t.power i (conj v)) = 1 := by
    rw [power,power,W,W,t.s_conj,map_pow,← mul_pow,weldingMobius_reflect _ hs,one_pow]
  rw [C,H,map_div₀,div_mul_div_comm,he,div_one]

theorem Control.jump_bound {t : TipZoom} {c : ℝ} (h : t.Control c)
    {v : ℂ} (hv : v.im ∈ Icc 0 Real.pi) :
    ∀ᶠ i in t.filt, ‖t.P i v - t.A i v * t.P i (v-fullTurn)‖ * ‖t.P i (conj v)‖ ≤
        (tipEnv c v)^2 := by
  filter_upwards [prod_at_point (h.inner v),prod_at_point (h.outer (conj v)),
    prod_at_point (t.near_chart v)] with i hi ho hc
  have hvc : (conj v).im ∈ Icc (-Real.pi) 0 := by
    rw [conj_im]
    exact ⟨neg_le_neg hv.2,neg_nonpos.mpr hv.1⟩
  have hh : ‖t.H i (conj v)‖ ≤ tipEnv c v := by rw [← tipEnv_conj c v]; exact ho hvc
  have hu : ‖t.C i v‖ ≤ tipEnv c v := (hi hv).2.2
  have he := congrArg norm (t.pair (i := i) (v := v) hc.1.small)
  rw [norm_mul, norm_conj, norm_mul, norm_conj] at he
  rw [he,sq]
  exact mul_le_mul hu hh (norm_nonneg _) ((norm_nonneg _).trans hu)

end TipZoom
end
end FiniteJulia
