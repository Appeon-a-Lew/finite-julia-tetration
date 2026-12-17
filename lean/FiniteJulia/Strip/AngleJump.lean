import FiniteJulia.Strip.EndDescent
import FiniteJulia.Strip.ClosedStrip

/-! A bounded imaginary part excludes additive real monodromy at the
strip end. Exponentiating with the reciprocal of the proposed jump
produces a bounded invariant function bounded away from zero. -/

namespace FiniteJulia
open Complex Set Filter Topology
noncomputable section

variable {L : ℂ}

theorem UpperFixed.end_real_jump (h : UpperFixed L) {f : ℂ → ℂ} {C B : ℝ}
    (hf : ∀ᶠ z in stripEnd L, AnalyticAt ℂ f z ∧ |(f z).im| ≤ B)
    (hj : ∀ᶠ x : ℝ in atBot, ∀ᶠ w in 𝓝 (x:ℂ),
      f (w + (stripWidth L:ℂ)*I) = f (seamC L.im w) + (C : ℂ)) :
    C = 0 ∧ ∃ a : ℂ, Tendsto f (stripEnd L) (𝓝 a) := by
  have ht : ∃ t : ℝ, t ≠ 0 ∧ exp ((t : ℂ) * I * (C : ℂ)) = 1 := by
    by_cases hC : C = 0
    · exact ⟨1,one_ne_zero,by simp [hC]⟩
    refine ⟨2 * Real.pi / C,div_ne_zero (by positivity) hC,?_⟩
    push_cast
    rw [mul_right_comm,div_mul_cancel₀ _ (ofReal_ne_zero.mpr hC),exp_two_pi_mul_I]
  obtain ⟨t,ht₀,ht⟩ := ht
  let k := (t:ℂ) * I
  let G (z : ℂ) := k * f z
  have hg : ∀ᶠ z in stripEnd L, AnalyticAt ℂ G z ∧ |(G z).re| ≤ |t| * B := by
    filter_upwards [hf] with z hz
    refine ⟨analyticAt_const.fun_mul hz.1, ?_⟩
    simp only [G,k,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,sub_zero,
      add_zero,zero_mul,zero_sub,abs_neg,abs_mul]
    exact mul_le_mul_of_nonneg_left hz.2 (abs_nonneg _)
  have hb : ∀ᶠ z in stripEnd L, AnalyticAt ℂ (exp ∘ G) z ∧ ‖exp (G z)‖ ≤ Real.exp (|t| * B) :=
    hg.mono fun z hz => ⟨hz.1.cexp,(norm_exp _).trans_le
      (Real.exp_le_exp.mpr (le_trans (le_abs_self _) hz.2))⟩
  have he : ∀ᶠ x : ℝ in atBot, ∀ᶠ w in 𝓝 (x:ℂ),
      exp (G (w + (stripWidth L:ℂ)*I)) = exp (G (seamC L.im w)) := by
    filter_upwards [hj] with x hx
    filter_upwards [hx] with w hw
    dsimp only [G,k]
    rw [hw,mul_add,exp_add,ht,mul_one]
  obtain ⟨a,ha⟩ := h.limit_of_strip_invariant (J := exp ∘ G) hb he
  haveI : (stripEnd L).NeBot := h.stripEnd_seam.neBot
  have hane : a ≠ 0 := by
    apply norm_pos_iff.mp
    apply (Real.exp_pos (-(|t| * B))).trans_le
    apply ge_of_tendsto ha.norm
    filter_upwards [hg] with z hz
    rw [Function.comp_apply,norm_exp]
    exact Real.exp_le_exp.mpr (abs_le.mp hz.2).1
  obtain ⟨b,hb'⟩ := stripEnd_lift_exp (f := G) (hg.mono fun _ hz => hz.1.continuousAt) ha hane
  have hk : k ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht₀) I_ne_zero
  have hl : Tendsto f (stripEnd L) (𝓝 (b / k)) :=
    (hb'.div_const k).congr' (Eventually.of_forall fun _ => mul_div_cancel_left₀ _ hk)
  have hj' : (C : ℂ) = 0 := h.stripEnd_jump_zero hl (hj.mono fun x hx => hx.self_of_nhds)
  exact ⟨ofReal_eq_zero.mp hj',_,hl⟩

/-- The logarithmic correction from straightening the transition has
limit zero. Hence the constant in the seam equation vanishes. -/
theorem UpperFixed.angle_jump_zero (h : UpperFixed L) {σ : ℂ → ℂ} {C : ℝ}
    (hol : AnalyticOnNhd ℂ σ (closedStrip L))
    (hb : ∀ z ∈ closedStrip L, -(1/4:ℝ) ≤ (σ z).im ∧ (σ z).im ≤ 0)
    (hs : ∀ x : ℝ, x ≤ 0 → ∀ᶠ w in 𝓝 (x:ℂ),
      σ (w + (stripWidth L:ℂ)*I) = σ (seamC L.im w) + log (deriv (seamC L.im) w) + C) :
    C = 0 ∧ ∃ a : ℂ, Tendsto σ (stripEnd L) (𝓝 a) := by
  obtain ⟨g,d,hg,hg0,hstep⟩ := h.strip_linearization
  let Z := straightLog g
  have ht : Tendsto (deriv Z) (stripEnd L) (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨c,hc⟩ := straightLog_tail hg hg0 hε
    exact eventually_stripEnd.mpr ⟨c,fun z hz _ _ => by
      rw [dist_eq_norm]; exact (hc z hz).2.2⟩
  have hone : (1 : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simp))
  let J (z : ℂ) := σ z - log (deriv Z z)
  have hJ : ∀ᶠ z in stripEnd L, AnalyticAt ℂ J z ∧ |(J z).im| ≤ 1/4 + Real.pi := by
    obtain ⟨c,hc⟩ := straightLog_tail hg hg0 zero_lt_one
    filter_upwards [ht.eventually (isOpen_slitPlane.eventually_mem hone),
      (stripEnd_left L).eventually_lt_atBot c,
      (show ∀ᶠ z in stripEnd L, z ∈ closedStrip L from
        eventually_stripEnd.mpr ⟨0, fun _ hx hy hz => ⟨hx.le,hy,hz⟩⟩)] with z hs' hx hz
    refine ⟨(hol z hz).fun_sub ((analyticAt_clog hs').comp' (hc z hx).1.deriv),?_⟩
    change |(σ z - log _).im| ≤ _
    rw [sub_im,log_im]
    exact (abs_sub _ _).trans (add_le_add
      (abs_le.mpr ⟨(hb z hz).1,(hb z hz).2.trans (by norm_num)⟩) (abs_arg_le_pi _))
  obtain ⟨c,hc⟩ := h.straightLog_log_deriv_seam hg hg0 (c₀ := d) hstep
  have hj : ∀ᶠ x : ℝ in atBot, ∀ᶠ w in 𝓝 (x:ℂ),
      J (w + (stripWidth L:ℂ)*I) = J (seamC L.im w) + C := by
    filter_upwards [eventually_lt_atBot c,eventually_le_atBot (0:ℝ)] with x hx hx'
    filter_upwards [hs x hx',hc x hx] with w hw hw'
    dsimp only [J,Z]
    rw [hw,hw']
    abel
  obtain ⟨hC,a,ha⟩ := h.end_real_jump hJ hj
  have hadd := ha.add (ht.clog hone)
  rw [log_one,add_zero] at hadd
  exact ⟨hC,a,hadd.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)⟩

end
end FiniteJulia
