import FiniteJulia.Tip.LiftNormalForm
import FiniteJulia.Tip.TipSymbol

/-! Straightening the analytic unit in the tip expansion. Both changes of
variable are exact, so composing with polynomials of increasing degree
does not require a Taylor estimate for the polynomials. -/

open Complex Filter Set Metric Topology
namespace FiniteJulia
noncomputable section

def tipLambda := (stripGamma upperFixedPoint)⁻¹
def tipPeriod := fullTurn * stripGamma upperFixedPoint

theorem tipLambda_re : 1/2 < tipLambda.re ∧ tipLambda.re < 1 := by
  rw [tipLambda, stripGamma_inv_re]
  have hl : upperFixedPoint.im / (2 * Real.pi) < 1/2 :=
    (div_lt_iff₀ Real.two_pi_pos).mpr (by linarith [upperFixedPoint_spec.lt, Real.pi_pos])
  constructor <;> linarith [div_pos upperFixedPoint_spec.pos Real.two_pi_pos]

theorem tipLambda_ne : tipLambda ≠ 0 := by
  intro he
  have h := tipLambda_re.1
  rw [he, zero_re] at h
  norm_num at h

theorem tipLambda_turn : tipLambda * fullTurn = fullTurn - upperFixedPoint := by
  rw [tipLambda, stripGamma_inv, sub_mul, one_mul,
    div_mul_cancel₀ _ (show fullTurn ≠ 0 from two_pi_I_ne_zero)]

theorem tipLambda_period : tipLambda * tipPeriod = fullTurn := by
  have hn := inv_ne_zero tipLambda_ne
  rw [tipLambda, inv_inv] at hn
  rw [tipPeriod, mul_comm fullTurn, ← mul_assoc, tipLambda, inv_mul_cancel₀ hn, one_mul]

theorem tipPeriod_bounds :
    (0.51 ≤ tipPeriod.re ∧ tipPeriod.re ≤ 0.513) ∧
    (7.94 ≤ tipPeriod.im ∧ tipPeriod.im ≤ 7.96) :=
  upperFixedPoint_spec.tip_symbol_parameters

theorem tipPeriod_width : 2 * Real.pi < tipPeriod.im ∧ tipPeriod.im < 3 * Real.pi := by
  constructor <;> linarith [tipPeriod_bounds.2.1, tipPeriod_bounds.2.2, Real.pi_gt_three,
    Real.pi_lt_d20]

theorem exp_fullTurn : exp fullTurn = 1 := exp_two_pi_mul_I

structure TipForm (Z : ℂ → ℂ) where
  ψ : ℂ → ℂ
  g : ℂ → ℂ
  A : ℝ
  hol : AnalyticAt ℂ ψ 0
  base : ψ 0 = upperFixedPoint
  reg : deriv ψ 0 ≠ 0
  koenigs : ∀ᶠ z in 𝓝 (0 : ℂ), exp (ψ z) = ψ (upperFixedPoint * z)
  unitHol : AnalyticAt ℂ g 0
  unit : g 0 ≠ 0
  chart : ∀ q ∈ leftBand, q.re < A → Z q = ψ (exp (tipLambda * q) * g (exp q))

theorem StripMap.tipForm {F : ℂ → ℂ} (h : StripMap upperFixedPoint F) :
    Nonempty (TipForm (stripLift upperFixedPoint F)) := by
  obtain ⟨ψ,g,A,hψ,h₀,hd,hk,hg,hg₀,hc⟩ := h.stripLift_normal_form upperFixedPoint_spec
  exact ⟨⟨ψ,g,A,hψ,h₀,hd,hk,hg,hg₀,hc⟩⟩

namespace TipForm
variable {Z : ℂ → ℂ} (d : TipForm Z)

/-- Polynomial arguments in the original and straightened logarithmic coordinates. -/
def raw (q : ℂ) : ℂ := d.ψ (exp (tipLambda * q) * d.g (exp q))
def flat (q : ℂ) : ℂ := d.ψ (exp (tipLambda * q) * d.g 0)

theorem flat_periodic (q : ℂ) : d.flat (q + tipPeriod) = d.flat q := by
  rw [flat, mul_add, tipLambda_period, exp_add, exp_fullTurn, mul_one, flat]

theorem raw_step {q : ℂ} (hq : exp (d.ψ (exp (tipLambda * q) * d.g (exp q))) =
      d.ψ (upperFixedPoint * (exp (tipLambda * q) * d.g (exp q)))) :
    d.raw (q - fullTurn) = exp (d.raw q) := by
  rw [raw, raw, hq, mul_sub, tipLambda_turn, exp_sub q, exp_fullTurn, div_one,
    sub_sub_eq_add_sub, exp_sub, exp_fullTurn, div_one, exp_add, upperFixedPoint_spec.fixed]
  congr 1
  ring

def corr (s : ℂ) : ℂ := tipLambda⁻¹ * log (d.g s / d.g 0)

theorem corr_zero : d.corr 0 = 0 := by
  rw [corr, div_self d.unit, log_one, mul_zero]

theorem corr_hol : AnalyticAt ℂ d.corr 0 := by
  exact analyticAt_const.fun_mul ((d.unitHol.div analyticAt_const d.unit).clog
    (by change d.g 0 / d.g 0 ∈ slitPlane; rw [div_self d.unit]; exact one_mem_slitPlane))

theorem raw_flat {q : ℂ} (hu : d.g (exp q) ≠ 0) :
    d.raw q = d.flat (q + d.corr (exp q)) := by
  rw [raw, flat, mul_add, corr, mul_inv_cancel_left₀ tipLambda_ne, exp_add,
    exp_log (div_ne_zero hu d.unit), mul_assoc, div_mul_cancel₀ _ d.unit]

theorem exists_back :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ b 0 = 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), d.g (s * exp (b s)) ≠ 0 ∧ b s + d.corr (s * exp (b s)) = 0 := by
  let f := fun s : ℂ => s * exp (d.corr s)
  have hf : AnalyticAt ℂ f 0 := analyticAt_id.fun_mul (analyticAt_cexp.comp d.corr_hol)
  have hd : deriv f 0 ≠ 0 := by
    have he := (hasDerivAt_id' (0 : ℂ)).mul (d.corr_hol.differentiableAt.hasDerivAt.cexp)
    rw [show deriv f 0 = _ from he.deriv, d.corr_zero, exp_zero, zero_mul, add_zero, one_mul]
    exact one_ne_zero
  obtain ⟨j,hj,hj₀,_,hR⟩ := analytic_local_inverse_of_deriv_ne hf hd
  have hf₀ : f 0 = 0 := zero_mul _
  rw [hf₀] at hj hj₀ hR
  refine ⟨fun s => -d.corr (j s), (d.corr_hol.comp_of_eq hj hj₀).neg,
    by dsimp only; rw [hj₀, d.corr_zero, neg_zero], ?_⟩
  have ht : Tendsto j (𝓝 0) (𝓝 0) := by simpa only [hj₀] using hj.continuousAt.tendsto
  filter_upwards [hR, ht.eventually (d.unitHol.continuousAt.eventually_ne d.unit)] with s hs hg
  have he : s * exp (-d.corr (j s)) = j s := by
    calc
      _ = f (j s) * exp (-d.corr (j s)) := by rw [hs]
      _ = j s := by rw [show f (j s) = j s * exp (d.corr (j s)) from rfl, mul_assoc, ← exp_add, add_neg_cancel,
        exp_zero, mul_one]
  rw [he, neg_add_cancel]
  exact ⟨hg,rfl⟩

def back : ℂ → ℂ := d.exists_back.choose

theorem back_hol : AnalyticAt ℂ d.back 0 := d.exists_back.choose_spec.1

theorem back_zero : d.back 0 = 0 := d.exists_back.choose_spec.2.1

theorem flat_raw : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ q : ℂ, exp q = s →
    d.flat q = d.raw (q + d.back s) := by
  filter_upwards [d.exists_back.choose_spec.2.2] with s hs
  change d.g (s * exp (d.back s)) ≠ 0 ∧ d.back s + d.corr (s * exp (d.back s)) = 0 at hs
  intro q hq
  have he : exp (q + d.back s) = s * exp (d.back s) := by rw [exp_add, hq]
  rw [d.raw_flat (by rw [he]; exact hs.1), he, add_assoc, hs.2, add_zero]

end TipForm
end
end FiniteJulia
