import FiniteJulia.Estimates.Regular
import FiniteJulia.Estimates.Sweep
import FiniteJulia.Estimates.Sector

/-! The normalized Abel chart and the coordinates used in the residue argument.
Injectivity is required only in the original cap including its straight edge.
On each displaced cap the needed uniqueness of pole preimages is proved below. -/
open Complex Set Filter Metric Topology
open scoped Real ComplexConjugate
namespace FiniteJulia
noncomputable section

def cylinder (A : ℂ → ℂ) (z : ℂ) : ℂ := exp (2 * π * I * A z)

def target (A : ℂ → ℂ) (z : ℂ) : ℂ := deriv A 1 / deriv A z

variable {L z x : ℂ} {ε : ℝ} {A : ℂ → ℂ}

theorem UpperFixed.beta_gt_two (h : UpperFixed L) : 2 < beta L := by
  have hv := sectorExponent_pos h.lt
  have h₁ := (lt_div_iff₀ hv).mp h.rate_gt_one
  have h₂ : 1 < sectorExponent L := by
    rw [sectorExponent, lt_div_iff₀ (by linarith [h.lt, Real.pi_pos])]
    linarith [h.pos]
  linarith

/-- Analytic continuation of the Abel coordinate in the disk. -/
structure AbelChart (L : ℂ) (A : ℂ → ℂ) : Prop extends UpperFixed L where
  normal : A 1 = 0
  holo : ∀ z : ℂ, ‖z‖ < ‖L‖ → AnalyticAt ℂ A z
  conformal : ∀ z : ℂ, ‖z‖ < ‖L‖ → deriv A z ≠ 0
  translate : ∀ z ∈ leftDomain L, A (exp z) = A z + 1
  single : InjOn (cylinder A) {z | ‖z‖ < ‖L‖ ∧ L.re ≤ z.re}

theorem cylinder_ne_zero (A : ℂ → ℂ) (z : ℂ) : cylinder A z ≠ 0 := exp_ne_zero _

theorem AbelChart.cylinder_holo (h : AbelChart L A) (hz : ‖z‖ < ‖L‖) :
    AnalyticAt ℂ (cylinder A) z :=
  (analyticAt_const.fun_mul (h.holo z hz)).cexp

theorem AbelChart.cylinder_deriv (h : AbelChart L A) (hz : ‖z‖ < ‖L‖) :
    deriv (cylinder A) z = cylinder A z * (2 * π * I * deriv A z) :=
  (((h.holo z hz).differentiableAt.hasDerivAt.const_mul (2 * π * I)).cexp).deriv

theorem AbelChart.cylinder_regular (h : AbelChart L A) (hz : ‖z‖ < ‖L‖) :
    deriv (cylinder A) z ≠ 0 := by
  rw [h.cylinder_deriv hz]
  exact mul_ne_zero (cylinder_ne_zero A z) (mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    (h.conformal z hz))

theorem AbelChart.cylinder_eq (h : AbelChart L A) (hz : z ∈ leftDomain L) :
    cylinder A (exp z) = cylinder A z := by
  unfold cylinder
  rw [h.translate z hz, mul_add, mul_one, exp_periodic]

theorem UpperFixed.exp_norm_lt (h : UpperFixed L) (hz : z ∈ leftDomain L) :
    ‖exp z‖ < ‖L‖ := by
  calc
    _ = Real.exp z.re := Complex.norm_exp _
    _ < Real.exp L.re := Real.exp_lt_exp.mpr hz.2
    _ = ‖L‖ := (Complex.norm_exp _).symm.trans (congrArg norm h.fixed)

theorem AbelChart.deriv_eq (h : AbelChart L A) (hz : z ∈ leftDomain L) :
    deriv A (exp z) * exp z = deriv A z := by
  have ho : IsOpen (leftDomain L) :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_re continuous_const)
  have hd := ((h.holo (exp z) (h.toUpperFixed.exp_norm_lt hz)).differentiableAt.hasDerivAt.comp z
    (Complex.hasDerivAt_exp z))
  have ht : (fun u => A u + 1) =ᶠ[𝓝 z] A ∘ exp :=
    (ho.eventually_mem hz).mono fun u hu => (h.translate u hu).symm
  exact (hd.congr_of_eventuallyEq ht).unique
    ((h.holo z hz.1).differentiableAt.hasDerivAt.add_const 1)

theorem AbelChart.cylinder_deriv_eq (h : AbelChart L A) (hz : z ∈ leftDomain L) :
    deriv (cylinder A) (exp z) * exp z = deriv (cylinder A) z := by
  rw [h.cylinder_deriv (h.toUpperFixed.exp_norm_lt hz), h.cylinder_deriv hz.1,
    h.cylinder_eq hz, mul_assoc, mul_assoc, h.deriv_eq hz]

theorem AbelChart.target_eq (h : AbelChart L A) (z : ℂ) (hz : z ∈ leftDomain L) :
    residual (target A) z = 0 := by
  unfold residual target
  rw [exp_neg, ← h.deriv_eq hz, div_mul_eq_div_div, div_eq_mul_inv _ (exp z)]
  ring

theorem AbelChart.target_analytic (h : AbelChart L A) (hz : ‖z‖ < ‖L‖) :
    AnalyticAt ℂ (target A) z :=
  analyticAt_const.fun_div (h.holo z hz).deriv (h.conformal z hz)

structure GoodCut (L : ℂ) (ε : ℝ) : Prop where
  pos : 0 < ε
  left : ∀ t : ℝ, |t| < L.im → seam L ε t ∈ leftDomain L
  sweep_bounds : ∀ z ∈ sweptCap L ε, ‖z‖ < ‖L‖ ∧ |z.im| < L.im ∧
    (z.re < L.re → ‖exp z‖ < ‖L‖ ∧ L.re < (exp z).re)

structure CutPole (L : ℂ) (ε : ℝ) (x : ℂ) : Prop where
  between : betweenSides L ε x
  mem : x ∈ sweptCap L ε
  outside : exp x ∉ sweptCap L ε
  avoids : ∀ z ∈ sweptCap L ε, exp z ≠ x

theorem UpperFixed.good_cuts (h : UpperFixed L) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), GoodCut L e := by
  filter_upwards [seam_eventually h.fixed h.pos h.lt, sweptCap_eventually h.fixed h.pos h.lt]
    with e he hs
  exact ⟨he.1, fun t ht => (he.2.2 t ht).1, hs⟩

theorem UpperFixed.cut_poles (h : UpperFixed L) (hx : ‖x‖ < ‖L‖) (hxr : L.re ≤ x.re) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), CutPole L e 1 ∧ ∀ᶠ w in 𝓝 x, CutPole L e w := by
  filter_upwards [sweptCap_near_right h.fixed h.pos h.lt hx hxr,
    sweptCap_near_one h.fixed h.pos h.lt] with e hne h1
  obtain ⟨ha,hb,hc,hd⟩ := h1.self_of_nhds
  refine ⟨⟨ha,hb,hc,hd⟩, ?_⟩
  filter_upwards [hne] with w hw
  exact ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2⟩

theorem GoodCut.norm_lt (h : GoodCut L ε) (hz : z ∈ sweptCap L ε) : ‖z‖ < ‖L‖ :=
  (h.sweep_bounds z hz).1

/-- Moving the cut does not introduce extra preimages of either pole. -/
theorem AbelChart.pole_unique (h : AbelChart L A) (he : GoodCut L ε)
    (hx : CutPole L ε x) (hz : z ∈ sweptCap L ε) (heq : cylinder A z = cylinder A x) :
    z = x := by
  obtain ⟨hzn,hzi,hze⟩ := he.sweep_bounds z hz
  obtain ⟨hxn,hxi,hxe⟩ := he.sweep_bounds x hx.mem
  by_cases hzr : z.re < L.re
  · rw [← h.cylinder_eq ⟨hzn,hzr⟩] at heq
    have hz' := hze hzr
    by_cases hxr : x.re < L.re
    · rw [← h.cylinder_eq ⟨hxn,hxr⟩] at heq
      have hx' := hxe hxr
      have hl : exp z = exp x := h.single ⟨hz'.1,hz'.2.le⟩ ⟨hx'.1,hx'.2.le⟩ heq
      have hlog {u : ℂ} (hu : |u.im| < L.im) : log (exp u) = u :=
        log_exp (by linarith [(abs_lt.mp hu).1,h.lt,Real.pi_pos])
          (by linarith [(abs_lt.mp hu).2,h.lt,Real.pi_pos])
      rw [← hlog hzi, ← hlog hxi, hl]
    · exact (hx.avoids z hz (h.single ⟨hz'.1,hz'.2.le⟩ ⟨hxn,le_of_not_gt hxr⟩ heq)).elim
  · by_cases hxr : x.re < L.re
    · rw [← h.cylinder_eq ⟨hxn,hxr⟩] at heq
      have hx' := hxe hxr
      have hh : z = exp x := h.single ⟨hzn, le_of_not_gt hzr⟩ ⟨hx'.1,hx'.2.le⟩ heq
      exact (hx.outside (hh ▸ hz)).elim
    · exact h.single ⟨hzn, le_of_not_gt hzr⟩ ⟨hxn, le_of_not_gt hxr⟩ heq

end
end FiniteJulia
