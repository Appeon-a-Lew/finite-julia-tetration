import FiniteJulia.Tip.TipWeight
import FiniteJulia.Tip.FlatProfile

/-! A profile which is normal on the entire logarithmic plane has no
negative powers at the physical origin. For this it is important to use
the polynomial before taking the ultrafilter limit. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

theorem germBound_compact {l : Ultrafilter ℕ} {f : ℕ → ℂ → ℂ} {K : Set ℂ}
    (hk : IsCompact K) (hg : ∀ v ∈ K, GermBound l f v) :
    ∃ B : ℝ, ∀ᶠ i in (l : Filter ℕ), ∀ v ∈ K, ‖f i v‖ ≤ B := by
  apply hk.induction_on (p := fun S => ∃ B : ℝ, ∀ᶠ i in (l : Filter ℕ), ∀ v ∈ S, ‖f i v‖ ≤ B)
  · exact ⟨0, Eventually.of_forall (by simp)⟩
  · rintro S T hst ⟨B,hB⟩
    exact ⟨B,hB.mono fun i hi v hv => hi v (hst hv)⟩
  · rintro S T ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨max A B, ?_⟩
    filter_upwards [hA,hB] with i ha hb
    rintro v (hv|hv)
    · exact (ha _ hv).trans (le_max_left _ _)
    · exact (hb _ hv).trans (le_max_right _ _)
  · intro v hv
    obtain ⟨r,hr,B,hB⟩ := hg v hv
    exact ⟨ball v r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds v hr), B,
      hB.mono fun _ hi => hi.2⟩

namespace TipZoom

variable (t : TipZoom)

/-- In this plane the origin is an ordinary finite point of every approximant. -/
def physical (i : ℕ) (z : ℂ) := t.p i (t.d.ψ (exp (tipLambda * t.a i) * t.d.g 0 * z))

theorem Q_eq_physical (i : ℕ) (v : ℂ) :
    t.Q i v = t.physical i (exp (tipLambda * v)) := by
  rw [Q, physical, TipForm.flat, q, mul_add, exp_add, mul_right_comm]

theorem physical_hol (r : ℝ) :
    ∀ᶠ i in t.filt, DiffContOnCl ℂ (t.physical i) (ball 0 r) := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp t.d.hol.eventually_analyticAt
  have ha : Tendsto (fun i => exp (tipLambda * (t.a i : ℂ))) t.filt (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact Real.tendsto_exp_atBot.comp (t.left.const_mul_atBot (by linarith [tipLambda_re.1]))
  have ht := ((ha.mul_const (t.d.g 0)).norm.mul_const r)
  rw [zero_mul,norm_zero,zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  have h : DifferentiableOn ℂ (t.physical i) (closedBall 0 r) := by
    intro z hz
    let a := exp (tipLambda * t.a i) * t.d.g 0
    have ha' : a * z ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff,norm_mul]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (norm_nonneg _)).trans_lt hi
    have hh : AnalyticAt ℂ t.d.ψ (a*z) := hsub ha'
    have hc : DifferentiableAt ℂ (fun z : ℂ => a*z) z := by fun_prop
    exact ((t.p_diff i _).comp z (hh.differentiableAt.comp z hc)).differentiableWithinAt
  exact h.diffContOnCl_ball (Subset.refl _)

theorem physical_bound (hg : ∀ v : ℂ, GermBound t.l t.Q v) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, ∀ᶠ i in t.filt, ∀ z : ℂ, ‖z‖ ≤ r → ‖t.physical i z‖ ≤ B := by
  let logArc (y : ℝ) := ((Real.log r : ℂ) + (y : ℂ) * I) / tipLambda
  have hk : IsCompact (logArc '' Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.image (by unfold logArc; fun_prop)
  obtain ⟨B,hB⟩ := germBound_compact hk (fun v _ => hg v)
  refine ⟨B, ?_⟩
  filter_upwards [t.physical_hol r,hB] with i ha hb
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ha
  · intro w hw
    rw [frontier_ball _ hr.ne',mem_sphere_zero_iff_norm] at hw
    have hw₀ : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hr)
    have he : exp (tipLambda * logArc (arg w)) = w := by
      dsimp only [logArc]
      rw [mul_div_cancel₀ _ tipLambda_ne, ← hw]
      exact exp_log hw₀
    have hn := hb _ (mem_image_of_mem logArc (show arg w ∈ Icc (-Real.pi) Real.pi from
      ⟨(neg_pi_lt_arg w).le,arg_le_pi w⟩))
    rwa [t.Q_eq_physical,he] at hn
  · rw [closure_ball _ hr.ne']
    exact mem_closedBall_zero_iff.mpr hz

theorem profile_left (hg : ∀ v : ℂ, GermBound t.l t.Q v) :
    ∃ B : ℝ, ∀ v : ℂ, v.re ≤ 0 → v.im ∈ Icc (-2*Real.pi) Real.pi →
      ‖t.profile v‖ ≤ B := by
  obtain ⟨B,hB⟩ := t.physical_bound hg (Real.exp_pos (|tipLambda.im| * (2*Real.pi)))
  refine ⟨B, fun v hv hy => ?_⟩
  apply le_of_tendsto (hg v).tendsto_const.norm
  filter_upwards [hB] with i hi
  rw [t.Q_eq_physical]
  apply hi
  rw [norm_exp,Real.exp_le_exp,mul_re]
  have h₁ : tipLambda.re * v.re ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [tipLambda_re.1]) hv
  have h₂ : |v.im| ≤ 2*Real.pi := abs_le.mpr
    ⟨by linarith [hy.1], by linarith [hy.2,Real.pi_pos]⟩
  have h₃ := neg_le_abs (tipLambda.im * v.im)
  rw [abs_mul] at h₃
  linarith [mul_le_mul_of_nonneg_left h₂ (abs_nonneg tipLambda.im)]

theorem normal_vanish (hg : ∀ v : ℂ, GermBound t.l t.Q v) (v : ℂ) :
    Tendsto (fun i => t.P i v) t.filt (𝓝 0) := by
  obtain ⟨c,h⟩ := t.control
  have hz : t.profile v = 0 := by
    apply flatProfile_zero h.pos (fun z => (hg z).analyticAt.differentiableAt)
      t.profile_periodic (t.profile_left hg) (z := v)
    · intro z hy
      constructor
      · apply le_of_tendsto (t.lim_P (hg z)).norm
        exact (prod_at_point (h.inner z)).mono fun _ hi => (hi hy).1
      · apply le_of_tendsto (t.lim_P (hg (z-fullTurn))).norm
        exact (prod_at_point (h.inner z)).mono fun _ hi => (hi hy).2.1
    · intro z hy
      have hj := (t.lim_P (hg z)).sub ((t.lim_A z).mul (t.lim_P (hg (z-fullTurn))))
      exact le_of_tendsto (hj.norm.mul (t.lim_P (hg (conj z))).norm) (h.jump_bound hy)
  rw [← hz]
  exact t.lim_P (hg v)

end TipZoom
end
end FiniteJulia
