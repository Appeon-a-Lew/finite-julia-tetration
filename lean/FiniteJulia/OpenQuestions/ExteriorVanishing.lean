import FiniteJulia.Selection.UpperTip
import FiniteJulia.Preprint.Geometry
import FiniteJulia.Angular.CriticalRate
import FiniteJulia.Tip.EdgeCoreLimit
import FiniteJulia.Tip.EdgePeak
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Exterior Quotient Vanishing, Leading Coefficient Decay, and Sharp Exterior Growth Bounds

Using the uniform weighted edge bound (`LiftedCharts.uniform_edge_bound`) with a **constant**
normalization `B > 0`, we show that:

1. Both unnormalized welding quotients vanish locally uniformly:
   - `residual (juliaEval n) (s.X w) / w ^ n → 0` locally uniformly on `ball 0 1`
     (and with the removable singularity filled at `0`, `edgeResidual s.X n 1 → 0`),
   - `juliaEval n (s.Y w) / w ^ n → 0` locally uniformly on `{w : ℂ | 1 < ‖w‖}` and
     even uniformly on `{w : ℂ | ρ ≤ ‖w‖}` for every `1 < ρ`.

2. Evaluating the inverted exterior quotient at infinity yields exponential decay of the
   leading coefficients at the exterior conformal radius `c_∞ = lim_{w → ∞} (s.Y w / w)`:
   - `‖(juliaPoly n).coeff n‖ * ‖c_∞‖ ^ n → 0`,
   - `limsup (fun n => ‖(juliaPoly n).coeff n‖ ^ ((n : ℝ)⁻¹)) atTop ≤ ‖c_∞‖⁻¹`.

3. Combining exterior vanishing with the uniform bound on `liveCore s.X` and the maximum
   modulus principle on exterior level-set complements yields exact geometric upper bounds
   on `circleMax (juliaPoly n) r` and `juliaRoot r`, including the sharp critical-circle
   bound `1 < exteriorRadius s R`, `circleMax (juliaPoly n) R / (exteriorRadius s R) ^ n → 0`,
   and `limsup (juliaRoot R ∘ v) atTop ≤ exteriorRadius s R`.
-/

open Asymptotics Bornology Complex Filter Finset Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia
noncomputable section

/-! ## Part 1: Constant-normalization Edge Sewing and Ultrafilter Vanishing -/

private structure ConstEdgeNorm (l : Ultrafilter ℕ) (δ : ℝ) (Z X Y : ℂ → ℂ)
    (n : ℕ → ℕ) (B : ℝ) : Prop where
  charts : LiftedCharts δ Z X Y
  regular : RegularLift δ X Y
  contact : ∀ w : ℂ, ‖w‖ = 1 → w ≠ weldingUnit δ → w ≠ conj (weldingUnit δ) →
    ChartContact (liveCore X) X Y w
  hn : Tendsto n (l : Filter ℕ) atTop
  hB : 0 < B
  weight : ∀ i w, ‖w‖ ≤ 1 →
    ‖edgePoly δ w‖ * ‖juliaEval (n i) (X w) / (B : ℂ)‖ ^ 2 ≤ 1 ∧
    ‖edgePoly δ w‖ * ‖juliaEval (n i) (exp (X w)) / (B : ℂ)‖ ^ 2 ≤ 1

namespace ConstEdgeNorm
variable {l : Ultrafilter ℕ} {δ : ℝ} {Z X Y : ℂ → ℂ} {n : ℕ → ℕ} {B : ℝ}
variable (h : ConstEdgeNorm l δ Z X Y n B)
include h

private theorem core_germ :
    ∀ z ∈ liveCore X, GermBound l (fun i v => juliaEval (n i) v / (B : ℂ)) z :=
  core_germ_of_edge_weight (l := l) (B := fun _ => B) h.regular h.weight

omit h in
private theorem analytic_image_open {F : ℂ → ℂ}
    (hF : ∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℂ F z ∧ deriv F z ≠ 0) :
    IsOpen (F '' ball (0 : ℂ) 1) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, hz, rfl⟩
  exact map_nhds_of_analytic_regular (hF z hz).1 (hF z hz).2
    (Filter.image_mem_map (isOpen_ball.mem_nhds hz))

private theorem liveCore_open : IsOpen (liveCore X) := by
  have hb (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      AnalyticAt ℂ X z ∧ deriv X z ≠ 0 := by
    have hn := mem_ball_zero_iff.mp hz
    exact h.regular.xin z hn.le (fun he => hn.ne (he ▸ weldingUnit_norm δ))
      (fun he => hn.ne (he ▸ (norm_conj (weldingUnit δ)).trans (weldingUnit_norm δ)))
  apply (analytic_image_open (F := X) hb).union
  apply analytic_image_open
  intro z hz
  have hx := hb z hz
  refine ⟨analyticAt_cexp.comp hx.1, ?_⟩
  have he := (Complex.hasDerivAt_exp (X z)).comp z hx.1.differentiableAt.hasDerivAt
  exact he.deriv ▸ mul_ne_zero (Complex.exp_ne_zero _) hx.2

private theorem inside_weight :
    ∃ C : ℝ, 0 < C ∧ ∀ i w, ‖w‖ ≤ 1 →
      ‖edgePoly δ w‖ * ‖edgeResidual X (n i) B w‖ ^ 2 ≤ C := by
  obtain ⟨C, hC, hb⟩ := edge_residual_bound (δ := δ) h.charts.inside h.charts.zero
  exact ⟨C, hC, fun i => hb (n i) B (h.weight i)⟩

private theorem outside_weight (i : ℕ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖edgePoly δ w‖ * ‖edgeExterior Y (n i) B w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  refine edge_exterior_bound h.charts.outside (fun z hz => ?_) hw
  have hcontact (z : ℂ) (hz : ‖z‖ = 1)
      (hz₁ : z ≠ weldingUnit δ) (hz₂ : z ≠ conj (weldingUnit δ)) :
      Y z = X z ∨ Y z = exp (X z) := by
    rcases (h.contact z hz hz₁ hz₂).2 with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact Or.inl (hm.self_of_nhds hz.ge)
    · exact Or.inr (hm.self_of_nhds hz.ge)
  by_cases hz₁ : z = weldingUnit δ
  · simp [hz₁, edgePoly]
  by_cases hz₂ : z = conj (weldingUnit δ)
  · simp [hz₂, edgePoly]
  have hnorm (v : ℂ) : ‖juliaEval (n i) v / ((B : ℂ) * z ^ n i)‖ =
      ‖juliaEval (n i) v / (B : ℂ)‖ := by
    rw [norm_div, norm_mul, norm_pow, hz, one_pow, mul_one, norm_div]
  rw [edgeExterior, hnorm]
  rcases hcontact z hz hz₁ hz₂ with he | he
  · rw [he]; exact (h.weight i z hz.le).1
  · rw [he]; exact (h.weight i z hz.le).2

omit h in
private theorem norm_le_of_weight {q z : ℂ} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (haq : a ≤ ‖q‖) (hb : ‖q‖ * ‖z‖ ^ 2 ≤ C) : ‖z‖ ≤ Real.sqrt (C / a) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (div_nonneg hC ha.le), le_div_iff₀ ha, mul_comm]
  exact (mul_le_mul_of_nonneg_right haq (sq_nonneg _)).trans hb

omit h in
private theorem edgePoly_lower {b : ℂ} (hb : b ≠ weldingUnit δ) (hb' : b ≠ conj (weldingUnit δ)) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ w in 𝓝 b, a ≤ ‖edgePoly δ w‖ := by
  have hpos : 0 < ‖edgePoly δ b‖ := norm_pos_iff.mpr (edgePoly_ne_zero hb hb')
  refine ⟨‖edgePoly δ b‖ / 2, half_pos hpos, ?_⟩
  exact ((analyticAt_edgePoly δ b).continuousAt.norm.eventually
    (le_mem_nhds (half_lt_self hpos)))

private theorem interior_germ {b : ℂ} (hb : ‖b‖ < 1) :
    GermBound l (fun i => edgeResidual X (n i) B) b := by
  obtain ⟨C, hC, hbound⟩ := h.inside_weight
  have hbu : b ≠ weldingUnit δ := fun he => hb.ne (he ▸ weldingUnit_norm δ)
  have hbu' : b ≠ conj (weldingUnit δ) :=
    fun he => hb.ne (he ▸ (norm_conj _).trans (weldingUnit_norm δ))
  obtain ⟨a, ha, hnear⟩ := edgePoly_lower hbu hbu'
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hnear.and (isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hb)))
  have hs : ball b r ⊆ ball (0 : ℂ) 1 := fun _ hw => (hball hw).2
  refine ⟨r, hr, Real.sqrt (C / a), Eventually.of_forall fun i => ⟨?_, ?_⟩⟩
  · exact (edgeResidual_diffCont h.charts.inside h.charts.zero (n i) B).differentiableOn.mono hs
  · exact fun w hw => norm_le_of_weight ha hC.le (hball hw).1
      (hbound i w (mem_ball_zero_iff.mp (hs hw)).le)

private theorem exterior_germ {b : ℂ} (hb : 1 < ‖b‖) :
    GermBound l (fun i => edgeExterior Y (n i) B) b := by
  have hbu : b ≠ weldingUnit δ := fun he => hb.ne' (he ▸ weldingUnit_norm δ)
  have hbu' : b ≠ conj (weldingUnit δ) :=
    fun he => hb.ne' (he ▸ (norm_conj _).trans (weldingUnit_norm δ))
  obtain ⟨a, ha, hnear⟩ := edgePoly_lower hbu hbu'
  let c := ‖b‖ + 1
  have hbound : ∀ᶠ w : ℂ in 𝓝 b, ‖w‖ ≤ c :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_add_one _))
  have hnear' : ∀ᶠ w : ℂ in 𝓝 b, 1 < ‖w‖ :=
    continuous_norm.continuousAt.eventually (lt_mem_nhds hb)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hnear.and (hnear'.and hbound))
  refine ⟨r, hr, Real.sqrt (c ^ 2 / a), Eventually.of_forall fun i => ⟨?_, ?_⟩⟩
  · intro w hw
    have hwn := (hball hw).2.1
    have hw0 := norm_pos_iff.mp (zero_lt_one.trans hwn)
    have hY := (h.regular.yout w hwn).1.differentiableAt
    have hp : Differentiable ℂ (fun z => juliaEval (n i) z / (B : ℂ)) := by
      unfold juliaEval
      fun_prop
    have he := ((hp (Y w)).comp w hY).fun_div (differentiableAt_id.pow (n i)) (pow_ne_zero _ hw0)
    simpa only [Function.comp_apply, edgeExterior, div_div, Pi.pow_apply, id_eq] using
      he.differentiableWithinAt
  · intro w hw
    obtain ⟨ha', h1, hc⟩ := hball hw
    exact norm_le_of_weight ha (sq_nonneg _) ha'
      ((h.outside_weight i h1.le).trans (pow_le_pow_left₀ (norm_nonneg _) hc 2))

omit h in
private theorem residual_minus_eq {w : ℂ} {i : ℕ} (hw : w ≠ 0) (hm : Y w = X w) :
    edgeResidual X (n i) B w =
      exp (-X w) * ((juliaEval (n i) (exp (X w)) / (B : ℂ)) / w ^ n i) -
        edgeExterior Y (n i) B w := by
  rw [edgeResidual_eq hw, edgeExterior, residual, hm, sub_div, mul_div_assoc, div_div, div_div]

omit h in
private theorem residual_plus_eq {w : ℂ} {i : ℕ} (hw : w ≠ 0) (hm : Y w = exp (X w)) :
    edgeResidual X (n i) B w =
      exp (-X w) * edgeExterior Y (n i) B w -
        (juliaEval (n i) (X w) / (B : ℂ)) / w ^ n i := by
  rw [edgeResidual_eq hw, edgeExterior, residual, hm, sub_div, mul_div_assoc, div_div]

private theorem seam_bound
    {b : ℂ} {Q : ℂ → ℂ} (hQ : ContinuousAt Q b) (hQb : Q b ∈ liveCore X)
    (hb : ‖b‖ = 1) (hb₁ : b ≠ weldingUnit δ) (hb₂ : b ≠ conj (weldingUnit δ))
    (he : ∀ᶠ w in 𝓝 b, 1 ≤ ‖w‖ → ∀ i,
      ‖edgeResidual X (n i) B w‖ ≤
        (‖exp (-X w)‖ + 1) *
          (‖edgeExterior Y (n i) B w‖ + ‖juliaEval (n i) (Q w) / (B : ℂ)‖)) :
    GermBound l (fun i => edgeResidual X (n i) B) b := by
  obtain ⟨C, hC, hinside⟩ := h.inside_weight
  obtain ⟨a, ha, hnear⟩ := edgePoly_lower hb₁ hb₂
  obtain ⟨rQ, hrQ, CQ, hCQ⟩ := h.core_germ (Q b) hQb
  let aX := ‖exp (-X b)‖ + 1
  let aY := ‖b‖ + 1
  have haX : 0 ≤ aX + 1 := by dsimp [aX]; positivity
  have hQnear := hQ.eventually_mem (ball_mem_nhds (Q b) hrQ)
  have hX := (h.regular.xin b hb.le hb₁ hb₂).1
  have hXnear : ∀ᶠ w in 𝓝 b, ‖exp (-X w)‖ ≤ aX :=
    hX.continuousAt.neg.cexp.norm.eventually (ge_mem_nhds (lt_add_one _))
  have hYnear : ∀ᶠ w : ℂ in 𝓝 b, ‖w‖ ≤ aY :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_add_one _))
  have hnz : ∀ᶠ w : ℂ in 𝓝 b, w ≠ 0 :=
    isOpen_ne.mem_nhds (norm_ne_zero_iff.mp (hb.trans_ne one_ne_zero))
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (hnear.and (he.and (hQnear.and (hXnear.and (hYnear.and (hX.eventually_analyticAt.and hnz))))))
  refine ⟨r, hr, max (Real.sqrt (C / a)) ((aX + 1) * (Real.sqrt (aY ^ 2 / a) + max CQ 0)), ?_⟩
  filter_upwards [hCQ] with i hi
  refine ⟨?_, ?_⟩
  · intro w hw
    obtain ⟨_, _, _, _, _, hwX, hw0⟩ := hs hw
    exact (edgeResidual_differentiableAt hwX.differentiableAt hw0).differentiableWithinAt
  · intro w hw
    obtain ⟨ha', hrel, hqw, hXw, hYw, _, _⟩ := hs hw
    by_cases hwn : ‖w‖ ≤ 1
    · exact (norm_le_of_weight ha hC.le ha' (hinside i w hwn)).trans (le_max_left _ _)
    · have hwn' : 1 ≤ ‖w‖ := le_of_not_ge hwn
      have hout := norm_le_of_weight ha (sq_nonneg aY) ha' ((h.outside_weight i hwn').trans
        (pow_le_pow_left₀ (norm_nonneg _) hYw 2))
      apply (hrel hwn' i).trans
      apply le_trans _ (le_max_right _ _)
      apply mul_le_mul (add_le_add_right hXw 1)
        (add_le_add hout ((hi.2 (Q w) hqw).trans (le_max_left _ _)))
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) haX

private theorem boundary_germ {b : ℂ} (hb : ‖b‖ = 1)
    (hb₁ : b ≠ weldingUnit δ) (hb₂ : b ≠ conj (weldingUnit δ)) :
    GermBound l (fun i => edgeResidual X (n i) B) b := by
  have hc := h.contact b hb hb₁ hb₂
  have hdiv (i : ℕ) (w z : ℂ) (hw : 1 ≤ ‖w‖) :
      ‖(juliaEval (n i) z / (B : ℂ)) / w ^ n i‖ ≤ ‖juliaEval (n i) z / (B : ℂ)‖ := by
    rw [norm_div, norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ hw)
  rcases hc.2 with ⟨hm, hq⟩ | ⟨hm, hq⟩
  · apply h.seam_bound (Q := fun w => exp (X w)) hc.1.continuousAt.cexp hq hb hb₁ hb₂
    filter_upwards [hm] with w hm hwn i
    rw [residual_minus_eq (norm_pos_iff.mp (zero_lt_one.trans_le hwn)) (hm hwn)]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have hle := mul_le_mul_of_nonneg_left (hdiv i w (exp (X w)) hwn) (norm_nonneg (exp (-X w)))
    nlinarith only [hle, norm_nonneg (exp (-X w)), norm_nonneg (edgeExterior Y (n i) B w),
      mul_nonneg (norm_nonneg (exp (-X w))) (norm_nonneg (edgeExterior Y (n i) B w)),
      norm_nonneg (juliaEval (n i) (exp (X w)) / (B : ℂ))]
  · apply h.seam_bound (Q := X) hc.1.continuousAt hq hb hb₁ hb₂
    filter_upwards [hm] with w hm hwn i
    rw [residual_plus_eq (norm_pos_iff.mp (zero_lt_one.trans_le hwn)) (hm hwn)]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have hle := hdiv i w (X w) hwn
    nlinarith only [hle, norm_nonneg (edgeExterior Y (n i) B w),
      mul_nonneg (norm_nonneg (exp (-X w))) (norm_nonneg (juliaEval (n i) (X w) / (B : ℂ)))]

private theorem closed_disk_germ {b : ℂ} (hb : ‖b‖ ≤ 1)
    (hb₁ : b ≠ weldingUnit δ) (hb₂ : b ≠ conj (weldingUnit δ)) :
    GermBound l (fun i => edgeResidual X (n i) B) b := by
  rcases lt_or_eq_of_le hb with hi | he
  · exact h.interior_germ hi
  · exact h.boundary_germ he hb₁ hb₂

/-- For any point `w` strictly outside the unit circle and any `z` in `liveCore X`,
the bounded sequence `juliaEval (n i) z / B` divided by `w ^ (n i)` vanishes along `l`. -/
private theorem companion_tendsto_gt {w z : ℂ} (hw : 1 < ‖w‖) (hz : z ∈ liveCore X) :
    Tendsto (fun i => (juliaEval (n i) z / (B : ℂ)) / w ^ n i) (l : Filter ℕ) (𝓝 0) := by
  have hval := (h.core_germ z hz).tendsto_const
  have hinv : Tendsto (fun i => (w ^ n i)⁻¹) (l : Filter ℕ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (norm_nonneg w))
      (inv_lt_one_of_one_lt₀ hw)).comp h.hn
    apply hpow.congr'
    exact Eventually.of_forall fun i => by simp [norm_inv, norm_pow, inv_pow]
  have hmul := hval.mul hinv
  rw [mul_zero] at hmul
  exact hmul.congr' (Eventually.of_forall fun i => (div_eq_mul_inv _ _).symm)

private theorem edgeRatio_eventually_minus {b : ℂ} (hx : AnalyticAt ℂ X b)
    (hd : GermBound l (fun i => edgeResidual X (n i) B) b)
    (hm : ∀ᶠ w in 𝓝 b, 1 ≤ ‖w‖ → Y w = X w) (hcore : exp (X b) ∈ liveCore X) :
    ∀ᶠ w in 𝓝 b, 1 < ‖w‖ →
      edgeH l Y n (fun _ => B) w / deriv Y w = -(edgeD l X n (fun _ => B) w / deriv X w) := by
  have hc := hx.continuousAt.cexp.eventually_mem (h.liveCore_open.mem_nhds hcore)
  filter_upwards [hx.eventually_analyticAt, hd.eventually, hc, hm, hm.eventually_nhds]
    with w hwX hwD hwc hwm hw' hw₁
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw₁)
  have hcomp := h.companion_tendsto_gt hw₁ hwc
  have hy : Tendsto (fun i => edgeExterior Y (n i) B w) (l : Filter ℕ)
      (𝓝 (-edgeD l X n (fun _ => B) w)) := by
    have hh := (hcomp.const_mul (exp (-X w))).sub hwD.tendsto_const
    rw [mul_zero, zero_sub] at hh
    apply hh.congr'
    exact Eventually.of_forall fun i => by
      dsimp only
      rw [residual_minus_eq hw0 (hwm hw₁.le)]
      ring
  have hH : edgeH l Y n (fun _ => B) w = -edgeD l X n (fun _ => B) w :=
    tendsto_nhds_unique (h.exterior_germ hw₁).tendsto_const hy
  have hY : Y =ᶠ[𝓝 w] X := by
    filter_upwards [hw', continuous_norm.continuousAt.eventually (lt_mem_nhds hw₁)] with z hz hz'
    exact hz hz'.le
  rw [hH, hY.deriv_eq, neg_div]

private theorem edgeRatio_eventually_plus {b : ℂ} (hx : AnalyticAt ℂ X b)
    (hd : GermBound l (fun i => edgeResidual X (n i) B) b)
    (hm : ∀ᶠ w in 𝓝 b, 1 ≤ ‖w‖ → Y w = exp (X w)) (hcore : X b ∈ liveCore X) :
    ∀ᶠ w in 𝓝 b, 1 < ‖w‖ →
      edgeH l Y n (fun _ => B) w / deriv Y w = edgeD l X n (fun _ => B) w / deriv X w := by
  have hc := hx.continuousAt.eventually_mem (h.liveCore_open.mem_nhds hcore)
  filter_upwards [hx.eventually_analyticAt, hd.eventually, hc, hm, hm.eventually_nhds]
    with w hwX hwD hwc hwm hw' hw₁
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw₁)
  have hcomp := h.companion_tendsto_gt hw₁ hwc
  have hy : Tendsto (fun i => edgeExterior Y (n i) B w) (l : Filter ℕ)
      (𝓝 (exp (X w) * edgeD l X n (fun _ => B) w)) := by
    have hh := (hwD.tendsto_const.add hcomp).const_mul (exp (X w))
    rw [add_zero] at hh
    apply hh.congr'
    exact Eventually.of_forall fun i => by
      dsimp only
      rw [residual_plus_eq hw0 (hwm hw₁.le), sub_add_cancel, ← mul_assoc, ← exp_add,
        add_neg_cancel, exp_zero, one_mul]
  have hH : edgeH l Y n (fun _ => B) w = exp (X w) * edgeD l X n (fun _ => B) w :=
    tendsto_nhds_unique (h.exterior_germ hw₁).tendsto_const hy
  have hY : Y =ᶠ[𝓝 w] fun z => exp (X z) := by
    filter_upwards [hw', continuous_norm.continuousAt.eventually (lt_mem_nhds hw₁)] with z hz hz'
    exact hz hz'.le
  have hY' : deriv Y w = exp (X w) * deriv X w :=
    hY.deriv_eq.trans ((Complex.hasDerivAt_exp (X w)).comp w hwX.differentiableAt.hasDerivAt).deriv
  rw [hH, hY', mul_div_mul_left _ _ (exp_ne_zero _)]

private theorem tips_distinct : weldingUnit δ ≠ conj (weldingUnit δ) := by
  have hi : 0 < (weldingUnit δ).im := by
    rw [weldingUnit_im]
    exact Real.sin_pos_of_pos_of_lt_pi h.charts.lift.pos h.charts.lift.lt
  intro he
  have hh := congrArg Complex.im he
  rw [conj_im] at hh
  linarith

private theorem edgeSquare_boundary {b : ℂ} (hb : ‖b‖ = 1)
    (hb₁ : b ≠ weldingUnit δ) (hb₂ : b ≠ conj (weldingUnit δ)) :
    AnalyticAt ℂ (edgeSquare l X Y n (fun _ => B)) b := by
  have hx := h.regular.xin b hb.le hb₁ hb₂
  have hd := h.boundary_germ hb hb₁ hb₂
  apply (((hd.analyticAt).fun_div hx.1.deriv hx.2).pow 2).congr
  rcases (h.contact b hb hb₁ hb₂).2 with ⟨hm, hcore⟩ | ⟨hm, hcore⟩
  · filter_upwards [h.edgeRatio_eventually_minus hx.1 hd hm hcore] with w hw
    change (edgeD l X n (fun _ => B) w / deriv X w) ^ 2 = edgeSquare l X Y n (fun _ => B) w
    by_cases hwi : ‖w‖ ≤ 1
    · exact (if_pos hwi).symm
    rw [edgeSquare, if_neg hwi, hw (lt_of_not_ge hwi), neg_sq]
  · filter_upwards [h.edgeRatio_eventually_plus hx.1 hd hm hcore] with w hw
    change (edgeD l X n (fun _ => B) w / deriv X w) ^ 2 = edgeSquare l X Y n (fun _ => B) w
    by_cases hwi : ‖w‖ ≤ 1
    · exact (if_pos hwi).symm
    rw [edgeSquare, if_neg hwi, hw (lt_of_not_ge hwi)]

private theorem edgeSquare_analyticAt {w : ℂ}
    (hw₁ : w ≠ weldingUnit δ) (hw₂ : w ≠ conj (weldingUnit δ)) :
    AnalyticAt ℂ (edgeSquare l X Y n (fun _ => B)) w := by
  rcases lt_trichotomy ‖w‖ 1 with hin | hbd | hout
  · have hX := h.regular.xin w hin.le hw₁ hw₂
    have hD := (h.interior_germ hin).analyticAt
    apply ((hD.fun_div hX.1.deriv hX.2).pow 2).congr
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hin)] with z hz
    exact (if_pos hz.le).symm
  · exact h.edgeSquare_boundary hbd hw₁ hw₂
  · have hY := h.regular.yout w hout
    have hH := (h.exterior_germ hout).analyticAt
    apply ((hH.fun_div hY.1.deriv hY.2).pow 2).congr
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hout)] with z hz
    exact (if_neg hz.not_ge).symm

private theorem weighted_edgeSquare_inner :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ weldingUnit δ →
      w ≠ conj (weldingUnit δ) →
      ‖edgePoly δ w * edgeSquare l X Y n (fun _ => B) w‖ ≤ C * ‖(deriv X w)⁻¹‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := h.inside_weight
  refine ⟨C, hC, fun w hw hw₁ hw₂ => ?_⟩
  have ht := (h.closed_disk_germ hw hw₁ hw₂).tendsto_const.norm.pow 2
  have hb' : ‖edgePoly δ w‖ * ‖edgeD l X n (fun _ => B) w‖ ^ 2 ≤ C :=
    le_of_tendsto (ht.const_mul ‖edgePoly δ w‖) (Eventually.of_forall (fun i => hb i w hw))
  rw [edgeSquare, if_pos hw, norm_mul, norm_pow, div_eq_mul_inv, norm_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb' (sq_nonneg _)

private theorem weighted_edgeSquare_outer {w : ℂ} (hw : 1 < ‖w‖) :
    ‖edgePoly δ w * edgeSquare l X Y n (fun _ => B) w‖ ≤ ‖w‖ ^ 2 * ‖(deriv Y w)⁻¹‖ ^ 2 := by
  have ht := (h.exterior_germ hw).tendsto_const.norm.pow 2
  have hb' : ‖edgePoly δ w‖ * ‖edgeH l Y n (fun _ => B) w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    le_of_tendsto (ht.const_mul ‖edgePoly δ w‖)
      (Eventually.of_forall (fun i => h.outside_weight i hw.le))
  rw [edgeSquare, if_neg hw.not_ge, norm_mul, norm_pow, div_eq_mul_inv, norm_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb' (sq_nonneg _)

private theorem weighted_edgeSquare_tip {p p' : ℂ}
    (hp : p ∈ ({weldingUnit δ, conj (weldingUnit δ)} : Set ℂ))
    (hpp' : p ≠ p') (hpair : ∀ w : ℂ, w ≠ p → w ≠ p' →
      w ≠ weldingUnit δ ∧ w ≠ conj (weldingUnit δ)) :
    Tendsto (fun w => edgePoly δ w * edgeSquare l X Y n (fun _ => B) w) (𝓝[≠] p) (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := h.weighted_edgeSquare_inner
  have hxt := ((h.regular.xtip p hp).norm.pow 2).const_mul C
  rw [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hxt
  have hyt := ((h.regular.ytip p hp).norm.pow 2).const_mul 4
  rw [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hyt
  have hpn : ‖p‖ = 1 := by
    rcases mem_insert_iff.mp hp with rfl | hp'
    · exact weldingUnit_norm δ
    · rw [mem_singleton_iff.mp hp', norm_conj, weldingUnit_norm]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hxt' := eventually_nhdsWithin_iff.mp (hxt.eventually (gt_mem_nhds hε))
  have hyt' := eventually_nhdsWithin_iff.mp (hyt.eventually (gt_mem_nhds hε))
  have hnear : ∀ᶠ w in 𝓝 p, ‖w‖ < 2 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖p‖ < 2 by rw [hpn]; norm_num))
  have hne : ∀ᶠ w in 𝓝 p, w ≠ p' := isOpen_ne.mem_nhds hpp'
  filter_upwards [hxt'.filter_mono nhdsWithin_le_nhds, hyt'.filter_mono nhdsWithin_le_nhds,
    hnear.filter_mono nhdsWithin_le_nhds, hne.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin (s := ({p} : Set ℂ)ᶜ)] with w hx hy hnear hne hw
  rw [dist_zero_right]
  change w ≠ p at hw
  by_cases hwi : ‖w‖ ≤ 1
  · obtain ⟨hw₁, hw₂⟩ := hpair w hw hne
    exact (hbound w hwi hw₁ hw₂).trans_lt (hx ⟨hwi, hw⟩)
  · have hwo := lt_of_not_ge hwi
    calc
      _ ≤ ‖w‖ ^ 2 * ‖(deriv Y w)⁻¹‖ ^ 2 := h.weighted_edgeSquare_outer hwo
      _ ≤ 4 * ‖(deriv Y w)⁻¹‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have he := pow_le_pow_left₀ (norm_nonneg w) hnear.le 2
        norm_num at he
        exact he
      _ < ε := hy hwo

private theorem edgeSquare_tip_removable {p p' : ℂ}
    (hp : p ∈ ({weldingUnit δ, conj (weldingUnit δ)} : Set ℂ)) (hpp' : p ≠ p')
    (hpair : ∀ w : ℂ, w ≠ p → w ≠ p' → w ≠ weldingUnit δ ∧ w ≠ conj (weldingUnit δ))
    (hfact : ∀ w : ℂ, edgePoly δ w = (w - p) * (w - p')) :
    AnalyticAt ℂ (Function.update (edgeSquare l X Y n (fun _ => B)) p
      (limUnder (𝓝[≠] p) (edgeSquare l X Y n (fun _ => B)))) p := by
  let Q := edgeSquare l X Y n (fun _ => B)
  have ht := h.weighted_edgeSquare_tip hp hpp' hpair
  have hc : Tendsto (fun w : ℂ => (w - p')⁻¹) (𝓝[≠] p) (𝓝 ((p - p')⁻¹)) :=
    ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hpp')).tendsto.mono_left
      nhdsWithin_le_nhds
  have hmul : Tendsto (fun w => (w - p) * Q w) (𝓝[≠] p) (𝓝 0) := by
    have hu := ht.mul hc
    rw [zero_mul] at hu
    apply hu.congr'
    have hne : ∀ᶠ w in 𝓝 p, w ≠ p' := isOpen_ne.mem_nhds hpp'
    filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with w hw
    rw [hfact, show (w - p) * (w - p') * Q w * (w - p')⁻¹ =
      (w - p) * Q w * ((w - p') * (w - p')⁻¹) by ring,
      mul_inv_cancel₀ (sub_ne_zero.mpr hw), mul_one]
  have hsmall : (fun w => Q w - Q p) =o[𝓝[≠] p] fun w => (w - p)⁻¹ := by
    apply isLittleO_of_tendsto' ?_
    · have hn : Tendsto (fun w : ℂ => w - p) (𝓝[≠] p) (𝓝 0) := by
        simpa only [id_eq, sub_self] using
          ((continuousAt_id.sub continuousAt_const :
            ContinuousAt (fun w : ℂ => w - p) p).tendsto.mono_left
            (nhdsWithin_le_nhds (s := ({p} : Set ℂ)ᶜ)))
      have hd := hmul.sub (hn.mul_const (Q p))
      rw [zero_mul, sub_zero] at hd
      apply hd.congr'
      exact Eventually.of_forall fun w => by
        change (w - p) * Q w - (w - p) * Q p = (Q w - Q p) / (w - p)⁻¹
        rw [div_inv_eq_mul]
        ring
    · filter_upwards [eventually_mem_nhdsWithin (s := ({p} : Set ℂ)ᶜ)] with w hw
      exact fun he => (inv_ne_zero (sub_ne_zero.mpr hw) he).elim
  let S := ({p'} : Set ℂ)ᶜ
  have hS : IsOpen S := isClosed_singleton.isOpen_compl
  have hmem : p ∈ S := hpp'
  have hd : DifferentiableOn ℂ Q (S \ {p}) := by
    intro w hw
    have hh := hpair w hw.2 hw.1
    exact (h.edgeSquare_analyticAt hh.1 hh.2).differentiableAt.differentiableWithinAt
  exact (Complex.differentiableOn_update_limUnder_of_isLittleO (hS.mem_nhds hmem)
    hd hsmall).analyticOnNhd hS p hmem

private theorem edgeSquare_bound_infinity :
    ∃ C : ℝ, ∀ᶠ w : ℂ in cobounded ℂ, ‖edgeSquare l X Y n (fun _ => B) w‖ ≤ C := by
  obtain ⟨a, ha, hlim⟩ := h.regular.pole
  obtain ⟨K, hK⟩ := (hlim.inv₀ ha).norm.isBoundedUnder_le
  refine ⟨4 * K ^ 2, ?_⟩
  change ∀ᶠ w : ℂ in cobounded ℂ, ‖(deriv Y w)⁻¹‖ ≤ K at hK
  filter_upwards [hK, tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (2 : ℝ))]
    with w hw hw₂
  have hw₁ : 1 < ‖w‖ := (by norm_num : (1 : ℝ) < 2).trans_le hw₂
  have huw : w ≠ weldingUnit δ := fun he => hw₁.ne' (he ▸ weldingUnit_norm δ)
  have hvw : w ≠ conj (weldingUnit δ) :=
    fun he => hw₁.ne' (he ▸ (norm_conj _).trans (weldingUnit_norm δ))
  have hedge : ‖w‖ ^ 2 ≤ 4 * ‖edgePoly δ w‖ := by
    have hA : ‖w‖ / 2 ≤ ‖w - weldingUnit δ‖ := by
      have hh := norm_le_norm_sub_add w (weldingUnit δ)
      rw [weldingUnit_norm] at hh
      linarith
    have hB : ‖w‖ / 2 ≤ ‖w - conj (weldingUnit δ)‖ := by
      have hh := norm_le_norm_sub_add w (conj (weldingUnit δ))
      rw [norm_conj, weldingUnit_norm] at hh
      linarith
    have hh := mul_le_mul hA hB (by positivity : 0 ≤ ‖w‖ / 2) (norm_nonneg _)
    rw [edgePoly, norm_mul]
    nlinarith only [hh]
  have hp : 0 < ‖edgePoly δ w‖ := norm_pos_iff.mpr (edgePoly_ne_zero huw hvw)
  apply le_of_mul_le_mul_left _ hp
  rw [← norm_mul]
  calc
    _ ≤ ‖w‖ ^ 2 * ‖(deriv Y w)⁻¹‖ ^ 2 := h.weighted_edgeSquare_outer hw₁
    _ ≤ (4 * ‖edgePoly δ w‖) * K ^ 2 :=
      mul_le_mul hedge (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

private theorem squared_ratio_constant :
    ∃ c : ℂ,
      (∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ weldingUnit δ → w ≠ conj (weldingUnit δ) →
        (edgeD l X n (fun _ => B) w / deriv X w) ^ 2 = c) ∧
      (∀ w : ℂ, 1 < ‖w‖ → (edgeH l Y n (fun _ => B) w / deriv Y w) ^ 2 = c) := by
  let u := weldingUnit δ
  let v := conj u
  let Q := edgeSquare l X Y n (fun _ => B)
  let Qu := Function.update Q u (limUnder (𝓝[≠] u) Q)
  let Qv := Function.update Q v (limUnder (𝓝[≠] v) Q)
  let F := Function.update Qu v (limUnder (𝓝[≠] v) Q)
  have huv : u ≠ v := h.tips_distinct
  have hQu : AnalyticAt ℂ Qu u :=
    h.edgeSquare_tip_removable (p' := v) (by simp [u]) huv (fun _ hw hw' => ⟨hw, hw'⟩)
      (fun _ => rfl)
  have hQv : AnalyticAt ℂ Qv v :=
    h.edgeSquare_tip_removable (p' := u) (by simp [v, u]) huv.symm (fun _ hw hw' => ⟨hw', hw⟩)
      (fun _ => mul_comm _ _)
  have hEq (w : ℂ) (hu : w ≠ u) (hv : w ≠ v) : F w = Q w := by
    dsimp only [F, Qu]
    rw [Function.update_of_ne hv, Function.update_of_ne hu]
  have hF : Differentiable ℂ F := by
    intro w
    by_cases hu : w = u
    · subst w
      apply (hQu.congr ?_).differentiableAt
      have hev : ∀ᶠ z in 𝓝 u, z ≠ v := isOpen_ne.mem_nhds huv
      filter_upwards [hev] with z hz
      exact (Function.update_of_ne hz _ _).symm
    by_cases hv : w = v
    · subst w
      apply (hQv.congr ?_).differentiableAt
      have heu : ∀ᶠ z in 𝓝 v, z ≠ u := isOpen_ne.mem_nhds huv.symm
      filter_upwards [heu] with z hz
      by_cases hv : z = v
      · subst z
        simp only [Qv, F, Function.update_self]
      · dsimp only [Qv]
        rw [Function.update_of_ne hv, hEq z hz hv]
    apply ((h.edgeSquare_analyticAt hu hv).congr ?_).differentiableAt
    have heu : ∀ᶠ z in 𝓝 w, z ≠ u := isOpen_ne.mem_nhds hu
    have hev : ∀ᶠ z in 𝓝 w, z ≠ v := isOpen_ne.mem_nhds hv
    filter_upwards [heu, hev] with z hz₁ hz₂
    exact (hEq z hz₁ hz₂).symm
  have huN : ‖u‖ = 1 := weldingUnit_norm δ
  have hvN : ‖v‖ = 1 := (norm_conj _).trans huN
  obtain ⟨C, hC⟩ := h.edgeSquare_bound_infinity
  have hFar : ∀ᶠ w : ℂ in cobounded ℂ, ‖F w‖ ≤ C := by
    filter_upwards [hC, tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (1 : ℝ))]
      with w hw hw'
    have hwu : w ≠ u := fun h => hw'.ne' (h ▸ huN)
    have hwv : w ≠ v := fun h => hw'.ne' (h ▸ hvN)
    rwa [hEq w hwu hwv]
  obtain ⟨r, hr⟩ := Bornology.IsCobounded.closedBall_compl_subset hFar (0 : ℂ)
  obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hbounded : IsBounded (range F) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max C C', ?_⟩
    rintro _ ⟨w, rfl⟩
    by_cases hw : w ∈ closedBall (0 : ℂ) r
    · exact (hC' w hw).trans (le_max_right _ _)
    · exact (hr hw).trans (le_max_left _ _)
  obtain ⟨c, hc⟩ := hF.exists_const_forall_eq_of_bounded hbounded
  refine ⟨c, ?_, ?_⟩
  · intro w hw hwu hwv
    have hh := (hEq w hwu hwv).symm.trans (hc w)
    simpa only [Q, edgeSquare, if_pos hw] using hh
  · intro w hw
    have hwu : w ≠ u := fun h => hw.ne' (h ▸ huN)
    have hwv : w ≠ v := fun h => hw.ne' (h ▸ hvN)
    have hh := (hEq w hwu hwv).symm.trans (hc w)
    simpa only [Q, edgeSquare, if_neg hw.not_ge] using hh

private theorem corner_regular {b : ℂ} (hb : b.im = 0) :
    b ≠ weldingUnit δ ∧ b ≠ conj (weldingUnit δ) := by
  have hi : 0 < (weldingUnit δ).im := by
    rw [weldingUnit_im]
    exact Real.sin_pos_of_pos_of_lt_pi h.charts.lift.pos h.charts.lift.lt
  constructor
  · rintro rfl; linarith
  · rintro rfl; rw [conj_im] at hb; linarith

private theorem exp_corner_ne {b : ℂ} (hb : b.im = 0) (hn : ‖b‖ = 1) :
    exp (X b) ≠ X b := by
  have hi : (X b).im = 0 := by
    rw [h.charts.xu b hb.ge hn.le]
    exact h.charts.lift.upper_real hb hn.le
  have hre := conj_eq_iff_re.mp (conj_eq_iff_im.mpr hi)
  intro he
  have hh := congrArg Complex.re he
  rw [← hre, exp_ofReal_re, ofReal_re] at hh
  linarith [Real.add_one_le_exp (X b).re]

private theorem corner_minus :
    (∀ᶠ w in 𝓝 (-1 : ℂ), 1 ≤ ‖w‖ → Y w = X w) ∧ exp (X (-1)) ∈ liveCore X := by
  have hi : (-1 : ℂ).im = 0 := by simp
  have hn : ‖(-1 : ℂ)‖ = 1 := by simp
  have hj : 0 < (weldingMobius δ (-1)).re := by
    rw [weldingMobius_at_neg_one h.charts.lift.pos h.charts.lift.lt]
    simp
  have hY : Y (-1) = X (-1) := by
    rw [h.charts.yu _ hi.ge hn.ge, h.charts.xu _ hi.ge hn.le]
    exact (h.charts.lift.seam_pos hi.ge hn hj).choose_spec.2.2
  obtain ⟨hb₁, hb₂⟩ := h.corner_regular hi
  rcases (h.contact _ hn hb₁ hb₂).2 with hm | ⟨hm, _⟩
  · exact hm
  · exact (h.exp_corner_ne hi hn ((hm.self_of_nhds hn.ge).symm.trans hY)).elim

private theorem corner_plus :
    (∀ᶠ w in 𝓝 (1 : ℂ), 1 ≤ ‖w‖ → Y w = exp (X w)) ∧ X 1 ∈ liveCore X := by
  have hi : (1 : ℂ).im = 0 := by simp
  have hn : ‖(1 : ℂ)‖ = 1 := by simp
  have hj : (weldingMobius δ 1).re < 0 := by
    rw [weldingMobius_at_one h.charts.lift.pos h.charts.lift.lt]
    simp
  have hY : Y 1 = exp (X 1) := by
    rw [h.charts.yu _ hi.ge hn.ge, h.charts.xu _ hi.ge hn.le]
    exact (h.charts.lift.seam_neg hi.ge hn hj).choose_spec.2.2
  obtain ⟨hb₁, hb₂⟩ := h.corner_regular hi
  rcases (h.contact _ hn hb₁ hb₂).2 with ⟨hm, _⟩ | hm
  · exact (h.exp_corner_ne hi hn (hY.symm.trans (hm.self_of_nhds hn.ge))).elim
  · exact hm

omit h in
private theorem constant_of_square {S : Set ℂ} (hS : IsPreconnected S) {F : ℂ → ℂ}
    (hF : ContinuousOn F S) {c a : ℂ} (ha : a ∈ S)
    (he : ∀ z ∈ S, F z ^ 2 = c) :
    ∀ z ∈ S, F z = F a := by
  classical
  let T : Finset ℂ := {F a, -F a}
  letI : Finite (↑(T : Set ℂ)) := T.finite_toSet
  have hmap : MapsTo F S (T : Set ℂ) := by
    intro z hz
    have hh := sq_eq_sq_iff_eq_or_eq_neg.mp ((he z hz).trans (he a ha).symm)
    simpa [T] using hh
  exact fun z hz => hS.constant_of_mapsTo hF hmap hz ha

omit h in
private theorem exterior_preconnected : IsPreconnected {w : ℂ | 1 < ‖w‖} := by
  let f (p : ℝ × ℂ) := p.1 • p.2
  have hf : Continuous f := continuous_fst.smul continuous_snd
  have hRank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hConn : IsConnected (Set.Ioi (1 : ℝ)) := isConnected_Ioi
  have hSphere := isConnected_sphere hRank (0 : ℂ) (r := 1) zero_le_one
  have he : f '' (Set.Ioi 1 ×ˢ sphere 0 1) = {w : ℂ | 1 < ‖w‖} := by
    ext w
    constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      have hrpos := zero_lt_one.trans (show 1 < r from hr)
      have hnorm : ‖f (r, u)‖ = r := by
        rw [show f (r, u) = r • u from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos,
          mem_sphere_zero_iff_norm.mp hu, mul_one]
      simpa only [mem_setOf_eq, hnorm] using hr
    · intro hw
      have hwp : 0 < ‖w‖ := zero_lt_one.trans hw
      let u := ‖w‖⁻¹ • w
      have hu : u ∈ sphere 0 1 := by
        rw [mem_sphere_zero_iff_norm, show u = _ from rfl, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hwp.le), inv_mul_cancel₀ hwp.ne']
      refine ⟨(‖w‖, u), ⟨hw, hu⟩, ?_⟩
      change ‖w‖ • (‖w‖⁻¹ • w) = w
      rw [smul_smul, mul_inv_cancel₀ hwp.ne', one_smul]
  rw [← he]
  exact ((hConn.prod hSphere).image _ hf.continuousOn).isPreconnected

omit h in
private theorem sphere_in_exterior_closure {b : ℂ} (hb : ‖b‖ = 1) :
    b ∈ closure {w : ℂ | 1 < ‖w‖} := by
  let f (t : ℝ) := (t : ℂ) * b
  have hcont : Continuous f := continuous_ofReal.mul continuous_const
  have ht : Tendsto f (𝓝[>] (1 : ℝ)) (𝓝 b) := by
    simpa only [f, Complex.ofReal_one, one_mul] using
      (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
  apply mem_closure_of_tendsto ht
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))] with t ht
  have ht' : 1 < t := ht
  change 1 < ‖(t : ℂ) * b‖
  rwa [norm_mul, Complex.norm_of_nonneg ((zero_lt_one.trans ht').le), hb, mul_one]

omit h in
private theorem eq_of_frequent_const {G : ℂ → ℂ} {b c : ℂ} (hG : ContinuousAt G b)
    (he : ∃ᶠ w in 𝓝 b, G w = c) : G b = c := by
  have hh : G b ∈ closure ({c} : Set ℂ) :=
    mem_closure_iff_frequently.mpr (hG.tendsto.frequently he)
  rwa [isClosed_singleton.closure_eq, mem_singleton_iff] at hh

/-- Under the constant uniform edge bound, BOTH the interior residual quotient limit `edgeD`
and the exterior quotient limit `edgeH` vanish identically along every ultrafilter. -/
private theorem both_limits_zero :
    (∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ weldingUnit δ → w ≠ conj (weldingUnit δ) →
      edgeD l X n (fun _ => B) w = 0) ∧
    (∀ w : ℂ, 1 < ‖w‖ → edgeH l Y n (fun _ => B) w = 0) := by
  obtain ⟨c, hdc, hhc⟩ := h.squared_ratio_constant
  let d (w : ℂ) := edgeD l X n (fun _ => B) w / deriv X w
  let e (w : ℂ) := edgeH l Y n (fun _ => B) w / deriv Y w
  have hdAt (b : ℂ) (hb : ‖b‖ ≤ 1) (hb₁ : b ≠ weldingUnit δ)
      (hb₂ : b ≠ conj (weldingUnit δ)) : ContinuousAt d b :=
    ((h.closed_disk_germ hb hb₁ hb₂).analyticAt.fun_div
      (h.regular.xin b hb hb₁ hb₂).1.deriv (h.regular.xin b hb hb₁ hb₂).2).continuousAt
  have hdAtInside (b : ℂ) (hb : b ∈ ball (0 : ℂ) 1) : ContinuousAt d b := by
    have hn := mem_ball_zero_iff.mp hb
    exact hdAt b hn.le (fun h => hn.ne (h ▸ weldingUnit_norm δ))
      (fun h => hn.ne (h ▸ (norm_conj _).trans (weldingUnit_norm δ)))
  have hdi : ∀ z ∈ ball (0 : ℂ) 1, d z = d 0 := by
    apply constant_of_square (convex_ball (0 : ℂ) 1).isPreconnected
      (fun z hz => (hdAtInside z hz).continuousWithinAt) (mem_ball_self zero_lt_one)
    intro z hz
    have hn := mem_ball_zero_iff.mp hz
    exact hdc z hn.le (fun h => hn.ne (h ▸ weldingUnit_norm δ))
      (fun h => hn.ne (h ▸ (norm_conj _).trans (weldingUnit_norm δ)))
  have hdb (b : ℂ) (hb : ‖b‖ ≤ 1) (hb₁ : b ≠ weldingUnit δ)
      (hb₂ : b ≠ conj (weldingUnit δ)) : d b = d 0 := by
    have hbcl : b ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.mpr hb
    exact eq_of_frequent_const (hdAt b hb hb₁ hb₂)
      ((mem_closure_iff_frequently.mp hbcl).mono fun _ hz => hdi _ hz)
  have hec : ∀ z : ℂ, 1 < ‖z‖ → e z = e 2 := by
    apply constant_of_square exterior_preconnected _ (show 1 < ‖(2 : ℂ)‖ by norm_num) hhc
    intro z hz
    have hY := h.regular.yout z hz
    exact ((h.exterior_germ hz).analyticAt.fun_div hY.1.deriv hY.2).continuousAt.continuousWithinAt
  have hcorner (b : ℂ) (hi : b.im = 0) (hb : ‖b‖ = 1) :
      AnalyticAt ℂ X b ∧ GermBound l (fun i => edgeResidual X (n i) B) b ∧ d b = d 0 := by
    obtain ⟨hbu, hbv⟩ := h.corner_regular hi
    exact ⟨(h.regular.xin b hb.le hbu hbv).1, h.boundary_germ hb hbu hbv,
      hdb b hb.le hbu hbv⟩
  obtain ⟨hx₁, hg₁, hd₁⟩ := hcorner (-1) (by simp) (by simp)
  obtain ⟨hx₂, hg₂, hd₂⟩ := hcorner 1 (by simp) (by simp)
  have hminus := h.edgeRatio_eventually_minus hx₁ hg₁ h.corner_minus.1 h.corner_minus.2
  have hplus := h.edgeRatio_eventually_plus hx₂ hg₂ h.corner_plus.1 h.corner_plus.2
  have hfreq (b : ℂ) (hb : ‖b‖ = 1) : ∃ᶠ z in 𝓝 b, 1 < ‖z‖ :=
    mem_closure_iff_frequently.mp (sphere_in_exterior_closure hb)
  have hneg : d (-1) = -e 2 := by
    apply eq_of_frequent_const (hdAt (-1) (by simp) (h.corner_regular (b := -1) (by simp)).1
      (h.corner_regular (b := -1) (by simp)).2)
    refine ((hfreq (-1) (by simp)).and_eventually hminus).mono ?_
    rintro z ⟨hz, hrel⟩
    have he := hrel hz
    change e z = -d z at he
    rw [hec z hz] at he
    rw [he, neg_neg]
  have hpos : d 1 = e 2 := by
    apply eq_of_frequent_const (hdAt 1 (by simp) (h.corner_regular (b := 1) (by simp)).1
      (h.corner_regular (b := 1) (by simp)).2)
    refine ((hfreq 1 (by simp)).and_eventually hplus).mono ?_
    rintro z ⟨hz, hrel⟩
    exact (hrel hz).symm.trans (hec z hz)
  have hd0 : d 0 = 0 := by
    rw [hd₁] at hneg
    rw [hd₂] at hpos
    linear_combination (hneg + hpos) / 2
  have he0 : e 2 = 0 := by
    rw [← hpos, hd₂, hd0]
  refine ⟨fun w hw hw₁ hw₂ => ?_, fun w hw => ?_⟩
  · have hz := (hdb w hw hw₁ hw₂).trans hd0
    exact (div_eq_zero_iff.mp hz).resolve_right (h.regular.xin w hw hw₁ hw₂).2
  · have hz := (hec w hw).trans he0
    exact (div_eq_zero_iff.mp hz).resolve_right (h.regular.yout w hw).2

end ConstEdgeNorm

/-! ## Part 2: Main Theorem 1 — Locally Uniform Vanishing of Both Welding Quotients -/

private theorem tendsto_of_forall_ultrafilter_le {α : Type*} [TopologicalSpace α]
    {f : ℕ → α} {x : α}
    (h : ∀ l : Ultrafilter ℕ, (l : Filter ℕ) ≤ atTop → Tendsto f (l : Filter ℕ) (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  intro s hs
  by_contra hns
  haveI hne : (atTop ⊓ 𝓟 (f ⁻¹' s)ᶜ).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro t ht
    by_contra hemp
    apply hns
    show f ⁻¹' s ∈ atTop
    exact mem_of_superset ht fun n hn => by_contra fun hns' => hemp ⟨n, hn, hns'⟩
  let l := Ultrafilter.of (atTop ⊓ 𝓟 (f ⁻¹' s)ᶜ)
  have hl : (l : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hmem1 : f ⁻¹' s ∈ (l : Filter ℕ) := h l hl hs
  have hmem2 : (f ⁻¹' s)ᶜ ∈ (l : Filter ℕ) :=
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)
  exact l.neBot.ne (empty_mem_iff_bot.mp (by simpa using inter_mem hmem1 hmem2))

/-- A sequence of locally uniformly bounded holomorphic functions that converges
pointwise to `0` on an open set converges locally uniformly to `0`. -/
private theorem tendstoLocallyUniformlyOn_zero_of_local_bound {U : Set ℂ}
    {f : ℕ → ℂ → ℂ}
    (hbd : ∀ b ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ball b r ⊆ U ∧
      ∀ n : ℕ, DifferentiableOn ℂ (f n) (ball b r) ∧ ∀ z ∈ ball b r, ‖f n z‖ ≤ C)
    (hpt : ∀ b ∈ U, Tendsto (fun n => f n b) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn f 0 atTop U := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε b hb
  obtain ⟨r, hr, C, hsub, hfn⟩ := hbd b hb
  let s := r / 2
  have hs : 0 < s := half_pos hr
  have hs_sub : ball b s ⊆ ball b r := ball_subset_ball (half_le_self hr.le)
  let K := max C 1 / s
  have hK : 0 < K := div_pos (zero_lt_one.trans_le (le_max_right _ _)) hs
  have hLip (n : ℕ) (z : ℂ) (hz : z ∈ ball b s) : ‖f n z - f n b‖ ≤ K * dist z b := by
    have hderiv (w : ℂ) (hw : w ∈ ball b s) : ‖deriv (f n) w‖ ≤ K := by
      have hwcb : closedBall w s ⊆ ball b r := by
        apply closedBall_subset_ball'
        dsimp only [s] at hw ⊢
        linarith [mem_ball.mp hw]
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs ((hfn n).1.diffContOnCl_ball hwcb)
      intro u hu
      exact ((hfn n).2 u (hwcb (sphere_subset_closedBall hu))).trans (le_max_left _ _)
    have hmv := (convex_ball b s).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hfn n).1.differentiableAt (isOpen_ball.mem_nhds (hs_sub hw)))
      hderiv (mem_ball_self hs) hz
    simpa only [dist_eq_norm] using hmv
  let δ := min s (ε / (2 * K))
  have hδ : 0 < δ := lt_min hs (div_pos hε (by positivity))
  refine ⟨ball b δ ∩ U, inter_mem (nhdsWithin_le_nhds (ball_mem_nhds b hδ)) self_mem_nhdsWithin, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hpt b hb) (ε / 2) (half_pos hε)] with n hn z hz
  have hzs : z ∈ ball b s := ball_subset_ball (min_le_left _ _) hz.1
  have hzb : dist z b < ε / (2 * K) := (mem_ball.mp hz.1).trans_le (min_le_right _ _)
  have hKdist : K * dist z b < ε / 2 := calc
    K * dist z b < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hzb hK
    _ = ε / 2 := by field_simp
  have hfb : ‖f n b‖ < ε / 2 := by simpa only [dist_zero_right] using hn
  change dist (0 : ℂ) (f n z) < ε
  rw [dist_zero_left]
  calc
    ‖f n z‖ = ‖(f n z - f n b) + f n b‖ := by ring_nf
    _ ≤ ‖f n z - f n b‖ + ‖f n b‖ := norm_add_le _ _
    _ ≤ K * dist z b + ‖f n b‖ := add_le_add_right (hLip n z hzs) _
    _ < ε / 2 + ε / 2 := add_lt_add hKdist hfb
    _ = ε := add_halves ε

private theorem constEdgeNorm_of_ultrafilter (s : WeldSystem) {B : ℝ} (hB : 0 < B)
    (hweight : ∀ n w, ‖w‖ ≤ 1 →
      ‖edgePoly s.δ w‖ * ‖juliaEval n (s.X w) / (B : ℂ)‖ ^ 2 ≤ 1 ∧
      ‖edgePoly s.δ w‖ * ‖juliaEval n (exp (s.X w)) / (B : ℂ)‖ ^ 2 ≤ 1)
    (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop) :
    ConstEdgeNorm l s.δ (stripLift upperFixedPoint s.F) s.X s.Y id B :=
  ⟨s.charts, s.charts.regular s.strip, s.charts.strict_match_circle s.strip,
    tendsto_id.mono_left hl, hB, hweight⟩

private theorem edgeResidual_const_tendstoLocallyUniformlyOn (s : WeldSystem) :
    ∃ B : ℝ, 0 < B ∧
      TendstoLocallyUniformlyOn (fun n => edgeResidual s.X n B) 0 atTop (ball (0 : ℂ) 1) ∧
      TendstoLocallyUniformlyOn (fun n => edgeExterior s.Y n B) 0 atTop {w : ℂ | 1 < ‖w‖} := by
  obtain ⟨B, hB, hweight⟩ := s.charts.uniform_edge_bound s.strip
  have hR := s.charts.regular s.strip
  have hcontact := s.charts.strict_match_circle s.strip
  refine ⟨B, hB, ?_, ?_⟩
  · apply tendstoLocallyUniformlyOn_zero_of_local_bound
    · intro b hb
      obtain ⟨C, hC, hbound⟩ := edge_residual_bound (δ := s.δ) s.charts.inside s.charts.zero
      have hbn : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
      have hbu : b ≠ weldingUnit s.δ := fun he => hbn.ne (he ▸ weldingUnit_norm s.δ)
      have hbu' : b ≠ conj (weldingUnit s.δ) :=
        fun he => hbn.ne (he ▸ (norm_conj _).trans (weldingUnit_norm s.δ))
      have hpos : 0 < ‖edgePoly s.δ b‖ := norm_pos_iff.mpr (edgePoly_ne_zero hbu hbu')
      have hnear : ∀ᶠ w in 𝓝 b, ‖edgePoly s.δ b‖ / 2 ≤ ‖edgePoly s.δ w‖ :=
        (analyticAt_edgePoly s.δ b).continuousAt.norm.eventually
          (le_mem_nhds (half_lt_self hpos))
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hnear.and (isOpen_ball.eventually_mem hb))
      refine ⟨r, hr, Real.sqrt (C / (‖edgePoly s.δ b‖ / 2)), fun _ hw => (hball hw).2, fun n => ⟨?_, ?_⟩⟩
      · exact (edgeResidual_diffCont s.charts.inside s.charts.zero n B).differentiableOn.mono
          (fun _ hw => (hball hw).2)
      · intro w hw
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (div_nonneg hC.le (half_pos hpos).le), le_div_iff₀ (half_pos hpos), mul_comm]
        exact (mul_le_mul_of_nonneg_right (hball hw).1 (sq_nonneg _)).trans
          (hbound n B (hweight n) w (mem_ball_zero_iff.mp (hball hw).2).le)
    · intro b hb
      have hbn : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
      have hbu : b ≠ weldingUnit s.δ := fun he => hbn.ne (he ▸ weldingUnit_norm s.δ)
      have hbu' : b ≠ conj (weldingUnit s.δ) :=
        fun he => hbn.ne (he ▸ (norm_conj _).trans (weldingUnit_norm s.δ))
      apply tendsto_of_forall_ultrafilter_le
      intro l hl
      have hc := constEdgeNorm_of_ultrafilter s hB hweight l hl
      have ht := (hc.interior_germ hbn).tendsto_const
      have h0 := hc.both_limits_zero.1 b hbn.le hbu hbu'
      simpa only [edgeD, h0] using ht
  · have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    apply tendstoLocallyUniformlyOn_zero_of_local_bound
    · intro b hb
      have hbn : 1 < ‖b‖ := hb
      have hbu : b ≠ weldingUnit s.δ := fun he => hbn.ne' (he ▸ weldingUnit_norm s.δ)
      have hbu' : b ≠ conj (weldingUnit s.δ) :=
        fun he => hbn.ne' (he ▸ (norm_conj _).trans (weldingUnit_norm s.δ))
      have hpos : 0 < ‖edgePoly s.δ b‖ := norm_pos_iff.mpr (edgePoly_ne_zero hbu hbu')
      have hnear : ∀ᶠ w in 𝓝 b, ‖edgePoly s.δ b‖ / 2 ≤ ‖edgePoly s.δ w‖ :=
        (analyticAt_edgePoly s.δ b).continuousAt.norm.eventually
          (le_mem_nhds (half_lt_self hpos))
      let c := ‖b‖ + 1
      have hcb : ∀ᶠ w : ℂ in 𝓝 b, ‖w‖ ≤ c :=
        continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_add_one _))
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        (hnear.and ((hopen.eventually_mem hb).and hcb))
      have hout (n : ℕ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
          ‖edgePoly s.δ w‖ * ‖edgeExterior s.Y n B w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
        (constEdgeNorm_of_ultrafilter s hB hweight (Ultrafilter.of atTop)
          (Ultrafilter.of_le atTop)).outside_weight n hw
      refine ⟨r, hr, Real.sqrt (c ^ 2 / (‖edgePoly s.δ b‖ / 2)),
        fun _ hw => (hball hw).2.1, fun n => ⟨?_, ?_⟩⟩
      · intro w hw
        have hwn : 1 < ‖w‖ := (hball hw).2.1
        have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hwn)
        have hY := (hR.yout w hwn).1.differentiableAt
        have hp : Differentiable ℂ (fun z => juliaEval n z / (B : ℂ)) := by
          unfold juliaEval
          fun_prop
        have he := ((hp (s.Y w)).comp w hY).fun_div (differentiableAt_id.pow n) (pow_ne_zero _ hw0)
        simpa only [Function.comp_apply, edgeExterior, div_div, Pi.pow_apply, id_eq] using
          he.differentiableWithinAt
      · intro w hw
        obtain ⟨ha', h1, hc'⟩ := hball hw
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (div_nonneg (sq_nonneg c) (half_pos hpos).le),
          le_div_iff₀ (half_pos hpos), mul_comm]
        exact (mul_le_mul_of_nonneg_right ha' (sq_nonneg _)).trans
          ((hout n h1.le).trans (pow_le_pow_left₀ (norm_nonneg _) hc' 2))
    · intro b hb
      apply tendsto_of_forall_ultrafilter_le
      intro l hl
      have hc := constEdgeNorm_of_ultrafilter s hB hweight l hl
      have ht := (hc.exterior_germ hb).tendsto_const
      have h0 := hc.both_limits_zero.2 b hb
      simpa only [edgeH, h0] using ht

/-- **Main Theorem 1A (Analytic Interior Residual Quotient):**
With the removable singularity at `0` filled (`edgeResidual s.X n 1`), the unnormalized
interior residual quotient converges locally uniformly to `0` on `ball 0 1`. -/
theorem residual_quotient_analytic_tendsto_zero (s : WeldSystem) :
    TendstoLocallyUniformlyOn (fun n => edgeResidual s.X n 1) 0 atTop (ball (0 : ℂ) 1) := by
  obtain ⟨B, hB, hres, _⟩ := edgeResidual_const_tendstoLocallyUniformlyOn s
  have hB0 : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr hB.ne'
  have hEq (n : ℕ) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      edgeResidual s.X n 1 w = (B : ℂ) * edgeResidual s.X n B w := by
    by_cases hw0 : w = 0
    · subst w
      have h1 := (edgeResidual_diffCont s.charts.inside s.charts.zero n 1).continuousOn_ball.continuousAt
        (closedBall_mem_nhds (0 : ℂ) zero_lt_one)
      have h2 := (edgeResidual_diffCont s.charts.inside s.charts.zero n B).continuousOn_ball.continuousAt
        (closedBall_mem_nhds (0 : ℂ) zero_lt_one)
      have hev : edgeResidual s.X n 1 =ᶠ[𝓝[≠] (0 : ℂ)] fun z => (B : ℂ) * edgeResidual s.X n B z := by
        filter_upwards [eventually_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with z hz
        rw [edgeResidual_eq hz, edgeResidual_eq hz]
        simp only [residual, Complex.ofReal_one, div_one, sub_div, mul_div_assoc]
        field_simp [hB0]
      exact tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds)
        (((h2.tendsto.const_mul (B : ℂ)).mono_left nhdsWithin_le_nhds).congr' hev.symm)
    · rw [edgeResidual_eq hw0, edgeResidual_eq hw0]
      simp only [residual, Complex.ofReal_one, div_one, sub_div, mul_div_assoc]
      field_simp [hB0]
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε b hb
  obtain ⟨t, ht, htn⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hres (ε / B) (div_pos hε hB) b hb
  refine ⟨t ∩ ball (0 : ℂ) 1, inter_mem ht self_mem_nhdsWithin, ?_⟩
  filter_upwards [htn] with n hn w hw
  change dist (0 : ℂ) (edgeResidual s.X n 1 w) < ε
  rw [hEq n w hw.2, dist_zero_left, norm_mul, Complex.norm_of_nonneg hB.le]
  have hwn := hn w hw.1
  rw [Pi.zero_apply, dist_zero_left] at hwn
  calc
    B * ‖edgeResidual s.X n B w‖ < B * (ε / B) := mul_lt_mul_of_pos_left hwn hB
    _ = ε := mul_div_cancel₀ ε hB.ne'

/-- **Main Theorem 1B (Unnormalized Interior Residual Quotient):**
`residual (juliaEval n) (s.X w) / w ^ n` converges locally uniformly to `0` on `ball 0 1`. -/
theorem residual_quotient_tendsto_zero (s : WeldSystem) :
    TendstoLocallyUniformlyOn (fun n w => residual (juliaEval n) (s.X w) / w ^ n) 0
      atTop (ball (0 : ℂ) 1) := by
  have hres := residual_quotient_analytic_tendsto_zero s
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε b hb
  obtain ⟨t, ht, htn⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hres ε hε b hb
  refine ⟨t, ht, ?_⟩
  filter_upwards [htn, eventually_ge_atTop 1] with n hn hn1 w hw
  change dist (0 : ℂ) (residual (juliaEval n) (s.X w) / w ^ n) < ε
  by_cases hw0 : w = 0
  · subst w
    rw [zero_pow (by omega : n ≠ 0), div_zero, dist_self]
    exact hε
  · have hEq : residual (juliaEval n) (s.X w) / w ^ n = edgeResidual s.X n 1 w := by
      rw [edgeResidual_eq hw0]
      simp [residual]
    rw [hEq]
    exact hn w hw

/-- **Main Theorem 1C (Unnormalized Exterior Quotient):**
`juliaEval n (s.Y w) / w ^ n` converges locally uniformly to `0` on `{w : ℂ | 1 < ‖w‖}`. -/
theorem exterior_quotient_tendsto_zero (s : WeldSystem) :
    TendstoLocallyUniformlyOn (fun n w => juliaEval n (s.Y w) / w ^ n) 0
      atTop {w : ℂ | 1 < ‖w‖} := by
  obtain ⟨B, hB, _, hext⟩ := edgeResidual_const_tendstoLocallyUniformlyOn s
  have hB0 : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr hB.ne'
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε b hb
  obtain ⟨t, ht, htn⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hext (ε / B) (div_pos hε hB) b hb
  refine ⟨t, ht, ?_⟩
  filter_upwards [htn] with n hn w hw
  change dist (0 : ℂ) (juliaEval n (s.Y w) / w ^ n) < ε
  have hEq : juliaEval n (s.Y w) / w ^ n = (B : ℂ) * edgeExterior s.Y n B w := by
    rw [edgeExterior]
    field_simp [hB0]
  rw [hEq, dist_zero_left, norm_mul, Complex.norm_of_nonneg hB.le]
  have hwn := hn w hw
  rw [Pi.zero_apply, dist_zero_left] at hwn
  calc
    B * ‖edgeExterior s.Y n B w‖ < B * (ε / B) := mul_lt_mul_of_pos_left hwn hB
    _ = ε := mul_div_cancel₀ ε hB.ne'

/-! ## Part 3: Main Theorem 2 — Uniform Exterior Decay & Leading Coefficient Exponential Decay -/

private theorem cobounded_complex_neBot : (cobounded ℂ).NeBot := by
  refine Filter.neBot_iff.mpr fun h => ?_
  have h1 := tendsto_norm_cobounded_atTop (E := ℂ)
  rw [h] at h1
  exact not_false (by
    have : (⊥ : Filter ℂ) = ⊥ := rfl
    have he := Filter.empty_mem_iff_bot.mpr h
    have hcb : IsCobounded (∅ : Set ℂ) := he
    obtain ⟨r, hr⟩ := hcb.closedBall_compl_subset (0 : ℂ)
    exact hr (show ((max r 0 + 1 : ℝ) : ℂ) ∉ closedBall (0 : ℂ) r by
      rw [mem_closedBall_zero_iff, Complex.norm_of_nonneg (by positivity)]
      linarith [le_max_left r 0]))

/-- The exterior chart `s.Y` has a nonzero linear coefficient `c` at infinity:
both `s.Y w / w` and `deriv s.Y w` converge to `c` as `w → ∞`. -/
theorem exists_exterior_pole_coeff (s : WeldSystem) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun w => s.Y w / w) (cobounded ℂ) (𝓝 c) ∧
      Tendsto (deriv s.Y) (cobounded ℂ) (𝓝 c) := by
  haveI : (cobounded ℂ).NeBot := cobounded_complex_neBot
  obtain ⟨g, hg, he⟩ := s.charts.outside
  obtain ⟨a, ha, hderiv⟩ := (s.charts.regular s.strip).pole
  have hga : AnalyticOnNhd ℂ g (ball 0 1) := hg.differentiableOn.analyticOnNhd isOpen_ball
  have hg₀ : AnalyticAt ℂ g 0 := hga 0 (mem_ball_self zero_lt_one)
  have hinv := tendsto_inv₀_cobounded (α := ℂ)
  have ht : Tendsto (fun w : ℂ => g w⁻¹ - w⁻¹ * deriv g w⁻¹) (cobounded ℂ) (𝓝 (g 0)) := by
    simpa only [zero_mul, sub_zero] using
      (hg₀.continuousAt.tendsto.comp hinv).sub
        (hinv.mul (hg₀.deriv.continuousAt.tendsto.comp hinv))
  have hderiv_g : Tendsto (deriv s.Y) (cobounded ℂ) (𝓝 (g 0)) := by
    apply ht.congr'
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 2] with w hw
    have hw' : 1 < ‖w‖ := (by norm_num : (1 : ℝ) < 2).trans_le hw
    have hw₀ : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw')
    have hwinv : w⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv, inv_lt_one₀ (norm_pos_iff.mpr hw₀)]
      exact hw'
    have hder := ((hasDerivAt_id w).mul ((hga _ hwinv).differentiableAt.hasDerivAt.comp w
      (hasDerivAt_inv hw₀)))
    have hd : HasDerivAt (fun w => w * g w⁻¹) (g w⁻¹ - w⁻¹ * deriv g w⁻¹) w := by
      convert hder using 1
      simp only [Function.comp_apply, id_eq, one_mul]
      field_simp; ring
    have hEq : (fun w => w * g w⁻¹) =ᶠ[𝓝 w] s.Y := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hw')] with z hz
      exact (he z hz.le).symm
    exact (hd.congr_of_eventuallyEq hEq.symm).deriv.symm
  have hga_eq : g 0 = a := tendsto_nhds_unique hderiv_g hderiv
  refine ⟨a, ha, ?_, hderiv⟩
  have hgw : Tendsto (fun w : ℂ => g w⁻¹) (cobounded ℂ) (𝓝 a) :=
    hga_eq ▸ hg₀.continuousAt.tendsto.comp hinv
  apply hgw.congr'
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with w hw
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
  rw [he w hw, mul_div_cancel_left₀ _ hw₀]

private theorem exterior_inverted_bound (s : WeldSystem) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (ball 0 1) ∧
      (∀ w : ℂ, 1 ≤ ‖w‖ → s.Y w = w * g w⁻¹) ∧
      Tendsto (fun w => s.Y w / w) (cobounded ℂ) (𝓝 (g 0)) ∧
      TendstoUniformlyOn
        (fun n v => ∑ k ∈ range (n + 1), (juliaPoly n).coeff k * v ^ (n - k) * g v ^ k)
        0 atTop (closedBall (0 : ℂ) ρ⁻¹) := by
  haveI : (cobounded ℂ).NeBot := cobounded_complex_neBot
  obtain ⟨g, hg, he⟩ := s.charts.outside
  have hga : AnalyticOnNhd ℂ g (ball 0 1) := hg.differentiableOn.analyticOnNhd isOpen_ball
  have hg₀ : AnalyticAt ℂ g 0 := hga 0 (mem_ball_self zero_lt_one)
  have hinv := tendsto_inv₀_cobounded (α := ℂ)
  have hgw : Tendsto (fun w : ℂ => s.Y w / w) (cobounded ℂ) (𝓝 (g 0)) := by
    apply (hg₀.continuousAt.tendsto.comp hinv).congr'
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with w hw
    have hw₀ : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
    dsimp only [Function.comp_apply]
    rw [he w hw, mul_div_cancel_left₀ _ hw₀]
  refine ⟨g, hg, he, hgw, ?_⟩
  let F (n : ℕ) (v : ℂ) := ∑ k ∈ range (n + 1), (juliaPoly n).coeff k * v ^ (n - k) * g v ^ k
  have hρpos : 0 < ρ := zero_lt_one.trans hρ
  have hinv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρpos
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hcb_sub : closedBall (0 : ℂ) ρ⁻¹ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hinv_lt
  have hF_diff (n : ℕ) : DiffContOnCl ℂ (F n) (ball (0 : ℂ) ρ⁻¹) := by
    apply DiffContOnCl.mk_ball
    · apply DifferentiableOn.fun_sum
      intro k _
      exact (((differentiableOn_const _).mul (differentiableOn_id.pow _)).mul
        ((hg.differentiableOn.mono (ball_subset_ball hinv_lt.le)).pow _))
    · apply continuousOn_finset_sum
      intro k _
      exact ((continuousOn_const.mul (continuous_id.continuousOn.pow _)).mul
        ((hg.continuousOn_ball.mono (hcb_sub.trans ball_subset_closedBall)).pow _))
  have hFeq (n : ℕ) {v : ℂ} (hv : v ≠ 0) (hvinv : 1 ≤ ‖v⁻¹‖) :
      F n v = juliaEval n (s.Y v⁻¹) / (v⁻¹) ^ n := by
    dsimp only [F]
    rw [juliaEval, he _ hvinv, inv_inv,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1),
      inv_pow, div_inv_eq_mul, mul_comm _ (v ^ n), mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hpow : v ^ n * v⁻¹ ^ k = v ^ (n - k) := by
      calc
        _ = (v ^ (n - k) * v ^ k) * v⁻¹ ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
        _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, mul_one]
    rw [mul_pow, ← hpow]
    ring
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hsp_sub : sphere (0 : ℂ) ρ ⊆ {w : ℂ | 1 < ‖w‖} := by
    intro w hw
    change 1 < ‖w‖
    rwa [mem_sphere_zero_iff_norm.mp hw]
  have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mp
    (exterior_quotient_tendsto_zero s) (sphere 0 ρ) hsp_sub (isCompact_sphere 0 ρ)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni (ε / 2) (half_pos hε)] with n hn v hv
  change dist (0 : ℂ) (F n v) < ε
  rw [dist_zero_left]
  have hmax : ‖F n v‖ ≤ ε / 2 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hF_diff n)
    · intro u hu
      have hun : ‖u‖ = ρ⁻¹ := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hu)
      have hu0 : u ≠ 0 := norm_pos_iff.mp (hun.symm ▸ hinv_pos)
      have huinv : ‖u⁻¹‖ = ρ := by rw [norm_inv, hun, inv_inv]
      rw [hFeq n hu0 (huinv.symm ▸ hρ.le)]
      have hmn := hn u⁻¹ (mem_sphere_zero_iff_norm.mpr huinv)
      rw [Pi.zero_apply, dist_zero_left] at hmn
      exact hmn.le
    · rwa [closure_ball _ hinv_pos.ne']
  exact hmax.trans_lt (half_lt_self hε)

/-- **Uniform Exterior Vanishing on Unbounded Exteriors:**
For every `ρ > 1`, `juliaEval n (s.Y w) / w ^ n` converges uniformly to `0` on
the unbounded set `{w : ℂ | ρ ≤ ‖w‖}`. -/
theorem exterior_quotient_tendstoUniformlyOn_exterior (s : WeldSystem) {ρ : ℝ} (hρ : 1 < ρ) :
    TendstoUniformlyOn (fun n w => juliaEval n (s.Y w) / w ^ n) 0 atTop {w : ℂ | ρ ≤ ‖w‖} := by
  obtain ⟨g, _, he, _, hF⟩ := exterior_inverted_bound s hρ
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF ε hε] with n hn w hw
  have hw1 : 1 < ‖w‖ := hρ.trans_le hw
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw1)
  have hwinv : w⁻¹ ∈ closedBall (0 : ℂ) ρ⁻¹ := by
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_anti₀ (zero_lt_one.trans hρ) hw
  have hEq : juliaEval n (s.Y w) / w ^ n =
      ∑ k ∈ range (n + 1), (juliaPoly n).coeff k * (w⁻¹) ^ (n - k) * g (w⁻¹) ^ k := by
    rw [juliaEval, he w hw1.le,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1),
      div_eq_mul_inv, mul_comm _ ((w ^ n)⁻¹), ← inv_pow, mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hpow : (w⁻¹) ^ n * w ^ k = (w⁻¹) ^ (n - k) := by
      calc
        _ = ((w⁻¹) ^ (n - k) * (w⁻¹) ^ k) * w ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
        _ = _ := by rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hw0, one_pow, mul_one]
    rw [mul_pow, ← hpow]
    ring
  rw [hEq]
  exact hn w⁻¹ hwinv

/-- **Main Theorem 2A (Leading Coefficient Exponential Decay at the Exterior Conformal Radius):**
If `c = lim_{w → ∞} (s.Y w / w)`, then `‖(juliaPoly n).coeff n‖ * ‖c‖ ^ n → 0`. -/
theorem leading_coeff_exterior_decay (s : WeldSystem) {c : ℂ}
    (hc : Tendsto (fun w => s.Y w / w) (cobounded ℂ) (𝓝 c)) :
    Tendsto (fun n => ‖(juliaPoly n).coeff n‖ * ‖c‖ ^ n) atTop (𝓝 0) := by
  haveI : (cobounded ℂ).NeBot := cobounded_complex_neBot
  obtain ⟨g, _, _, hgw, hF⟩ := exterior_inverted_bound s (ρ := 2) (by norm_num)
  have hgc : g 0 = c := tendsto_nhds_unique hgw hc
  have h0 := (hF.tendsto_at (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹))).norm
  rw [Pi.zero_apply, norm_zero] at h0
  apply h0.congr'
  refine Eventually.of_forall fun n => ?_
  have hsum : (∑ k ∈ range (n + 1), (juliaPoly n).coeff k * (0 : ℂ) ^ (n - k) * g 0 ^ k) =
      (juliaPoly n).coeff n * c ^ n := by
    rw [Finset.sum_eq_single n]
    · simp [hgc]
    · intro k hk hkn
      have hpos : 0 < n - k :=
        Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hk)) hkn)
      rw [zero_pow hpos.ne', mul_zero, zero_mul]
    · intro h
      exact (h (mem_range.mpr (Nat.lt_succ_self n))).elim
  dsimp only
  rw [hsum, norm_mul, norm_pow]

/-- **Main Theorem 2B (Root-Rate Upper Bound on Leading Coefficients):**
`limsup (fun n => ‖(juliaPoly n).coeff n‖ ^ ((n : ℝ)⁻¹)) atTop ≤ ‖c‖⁻¹`. -/
theorem leading_coeff_root_limsup_le (s : WeldSystem) {c : ℂ}
    (hc : Tendsto (fun w => s.Y w / w) (cobounded ℂ) (𝓝 c)) :
    limsup (fun n => ‖(juliaPoly n).coeff n‖ ^ ((n : ℝ)⁻¹)) atTop ≤ ‖c‖⁻¹ := by
  haveI : (cobounded ℂ).NeBot := cobounded_complex_neBot
  obtain ⟨c₀, hc₀, hc₀lim, _⟩ := exists_exterior_pole_coeff s
  have hcc₀ : c = c₀ := tendsto_nhds_unique hc hc₀lim
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr (hcc₀ ▸ hc₀)
  have hdec := leading_coeff_exterior_decay s hc
  have hev : ∀ᶠ n : ℕ in atTop, ‖(juliaPoly n).coeff n‖ ^ ((n : ℝ)⁻¹) ≤ ‖c‖⁻¹ := by
    filter_upwards [hdec.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℕ)]
      with n hn hn0
    have hle : ‖(juliaPoly n).coeff n‖ ≤ (‖c‖⁻¹) ^ n := by
      rw [inv_pow, ← one_div]
      exact (le_div_iff₀ (pow_pos hcpos n)).mpr (by simpa [one_mul] using hn.le)
    calc
      ‖(juliaPoly n).coeff n‖ ^ ((n : ℝ)⁻¹) ≤ ((‖c‖⁻¹) ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (norm_nonneg _) hle (by positivity)
      _ = ‖c‖⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hcpos.le),
          mul_inv_cancel₀ (by positivity), Real.rpow_one]
  have hdown : IsBoundedUnder (· ≥ ·) atTop (fun n => ‖(juliaPoly n).coeff n‖ ^ ((n : ℝ)⁻¹)) :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun n =>
      Real.rpow_nonneg (norm_nonneg _) _)⟩
  exact limsup_le_of_le hdown.isCobounded_flip hev

/-! ## Part 4: Main Theorem 3 — Geometric Exterior Upper Bounds on `circleMax` and `juliaRoot` -/

/-- The finite Julia polynomials are uniformly bounded on every compact subset of `liveCore s.X`. -/
theorem liveCore_uniform_bound (s : WeldSystem) {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ liveCore s.X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ z ∈ K, ‖juliaEval n z‖ ≤ C := by
  obtain ⟨B, hB, hweight⟩ := s.charts.uniform_edge_bound s.strip
  have hR := s.charts.regular s.strip
  have hX (w : ℂ) (hw : ‖w‖ < 1) : AnalyticAt ℂ s.X w ∧ deriv s.X w ≠ 0 :=
    hR.xin w hw.le (fun h => hw.ne (h ▸ weldingUnit_norm s.δ))
      (fun h => hw.ne (h ▸ (norm_conj _).trans (weldingUnit_norm s.δ)))
  have hloc_img {G : ℂ → ℂ}
      (hb : ∀ n w, ‖w‖ ≤ 1 → ‖edgePoly s.δ w‖ * ‖juliaEval n (G w) / (B : ℂ)‖ ^ 2 ≤ 1)
      {w : ℂ} (hw : ‖w‖ < 1) (hG : AnalyticAt ℂ G w) (hG' : deriv G w ≠ 0) :
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ z ∈ ball (G w) r, ‖juliaEval n z‖ ≤ C := by
    have hw₁ : w ≠ weldingUnit s.δ := fun he => hw.ne (he ▸ weldingUnit_norm s.δ)
    have hw₂ : w ≠ conj (weldingUnit s.δ) :=
      fun he => hw.ne (he ▸ (norm_conj _).trans (weldingUnit_norm s.δ))
    let a := ‖edgePoly s.δ w‖ / 2
    have ha : 0 < a := half_pos (norm_pos_iff.mpr (edgePoly_ne_zero hw₁ hw₂))
    have hnear : ∀ᶠ u in 𝓝 w, a ≤ ‖edgePoly s.δ u‖ :=
      (analyticAt_edgePoly s.δ w).continuousAt.norm.eventually
        (le_mem_nhds (half_lt_self (norm_pos_iff.mpr (edgePoly_ne_zero hw₁ hw₂))))
    have hnear' : ∀ᶠ u : ℂ in 𝓝 w, ‖u‖ < 1 :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds hw)
    let U := {u : ℂ | a ≤ ‖edgePoly s.δ u‖ ∧ ‖u‖ < 1}
    have himage : G '' U ∈ 𝓝 (G w) :=
      map_nhds_of_analytic_regular hG hG' (Filter.image_mem_map (hnear.and hnear'))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp himage
    refine ⟨r, hr, B * Real.sqrt (1 / a), by positivity, fun n z hz => ?_⟩
    obtain ⟨u, ⟨hu, hu'⟩, rfl⟩ := hsub hz
    have hq : ‖juliaEval n (G u) / (B : ℂ)‖ ≤ Real.sqrt (1 / a) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (div_nonneg zero_le_one ha.le), le_div_iff₀ ha, mul_comm]
      exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans (hb n u hu'.le)
    rw [norm_div, Complex.norm_of_nonneg hB.le, div_le_iff₀ hB] at hq
    linarith
  have hloc (z : ℂ) (hz : z ∈ liveCore s.X) :
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ u ∈ ball z r, ‖juliaEval n u‖ ≤ C := by
    rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · have hw' := mem_ball_zero_iff.mp hw
      exact hloc_img (fun n v hv => (hweight n v hv).1) hw' (hX w hw').1 (hX w hw').2
    · have hw' := mem_ball_zero_iff.mp hw
      have hx := hX w hw'
      have hE : AnalyticAt ℂ (exp ∘ s.X) w := analyticAt_cexp.comp hx.1
      have he := (Complex.hasDerivAt_exp (s.X w)).comp w hx.1.differentiableAt.hasDerivAt
      exact hloc_img (fun n v hv => (hweight n v hv).2) hw' hE
        (he.deriv ▸ mul_ne_zero (exp_ne_zero _) hx.2)
  choose r hr C hC hball using fun (z : K) => hloc z.1 (hKs z.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K => ball z.1 (r z))
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩)
  refine ⟨∑ i ∈ t, C i, sum_nonneg fun i _ => hC i, fun n z hz => ?_⟩
  obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.mp (ht hz)
  exact (hball i n z hzi).trans (single_le_sum (fun j _ => hC j) hit)

/-- Converting `circleMax (juliaPoly n) r / G ^ n → 0` into the subsequential root upper bound
`limsup (juliaRoot r ∘ v) atTop ≤ G`. -/
theorem juliaRoot_limsup_le_of_div_pow_tendsto_zero {r G : ℝ} (hr : 0 ≤ r) (hG : 0 < G)
    (h : Tendsto (fun n => circleMax (juliaPoly n) r / G ^ n) atTop (𝓝 0))
    (v : ℕ → ℕ) (hv : StrictMono v) :
    limsup (juliaRoot r ∘ v) atTop ≤ G := by
  obtain ⟨_, hdown⟩ := juliaRoot_bounded hr v
  have hev : ∀ᶠ k : ℕ in atTop, (juliaRoot r ∘ v) k ≤ G := by
    filter_upwards [hv.tendsto_atTop.eventually (h.eventually (gt_mem_nhds zero_lt_one)),
      hv.tendsto_atTop.eventually_gt_atTop (0 : ℕ)] with k hk hk0
    have hM : circleMax (juliaPoly (v k)) r ≤ G ^ v k :=
      (div_le_one (pow_pos hG _)).mp hk.le
    change circleMax (juliaPoly (v k)) r ^ ((v k : ℝ)⁻¹) ≤ G
    calc
      circleMax (juliaPoly (v k)) r ^ ((v k : ℝ)⁻¹) ≤ (G ^ v k) ^ ((v k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (circleMax_nonneg _ _) hM (by positivity)
      _ = G := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hG.le, mul_inv_cancel₀ (by positivity),
          Real.rpow_one]
  exact limsup_le_of_le hdown.isCobounded_flip hev

/-- **Main Theorem 3A (Compact Covering Upper Bound on `circleMax`):**
Whenever `sphere 0 r` is covered by `K₀ ∪ s.Y '' K₁` with `K₀ ⊆ liveCore s.X` compact and
`K₁ ⊆ {w | 1 < ‖w‖ ∧ ‖w‖ ≤ G}` compact (`G > 1`), we have
`circleMax (juliaPoly n) r / G ^ n → 0`. -/
theorem circleMax_div_pow_tendsto_zero_of_cover (s : WeldSystem) {r G : ℝ}
    (hG : 1 < G) {K₀ K₁ : Set ℂ} (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hK₀s : K₀ ⊆ liveCore s.X) (hK₁s : K₁ ⊆ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ ≤ G})
    (hcov : sphere (0 : ℂ) r ⊆ K₀ ∪ s.Y '' K₁) :
    Tendsto (fun n => circleMax (juliaPoly n) r / G ^ n) atTop (𝓝 0) := by
  have hGpos : 0 < G := zero_lt_one.trans hG
  obtain ⟨C₀, hC₀, hK₀bd⟩ := liveCore_uniform_bound s hK₀ hK₀s
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hK₁open : K₁ ⊆ {w : ℂ | 1 < ‖w‖} := fun w hw => (hK₁s hw).1
  have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mp
    (exterior_quotient_tendsto_zero s) K₁ hK₁open hK₁
  have hC₀_lim : Tendsto (fun n : ℕ => C₀ / G ^ n) atTop (𝓝 0) := by
    have hinv := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hGpos.le)
      (inv_lt_one_of_one_lt₀ hG)).const_mul C₀
    rw [mul_zero] at hinv
    exact hinv.congr' (Eventually.of_forall fun n => by dsimp only; rw [div_eq_mul_inv, inv_pow])
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hC₀_lim.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendstoUniformlyOn_iff.mp huni (ε / 2) (half_pos hε)] with n hC₀n hK₁n
  rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (circleMax_nonneg _ _) (pow_nonneg hGpos.le _))]
  have hM : circleMax (juliaPoly n) r ≤ (ε / 2) * G ^ n := by
    apply Real.sSup_le _ (by positivity)
    rintro _ ⟨z, hz, rfl⟩
    rcases hcov hz with hz₀ | ⟨w, hw₁, rfl⟩
    · have hle := (hK₀bd n z hz₀).trans ((div_lt_iff₀ (pow_pos hGpos n)).mp hC₀n).le
      exact hle
    · obtain ⟨hw_gt, hw_le⟩ := hK₁s hw₁
      have hwpos : 0 < ‖w‖ := zero_lt_one.trans hw_gt
      have hwn := hK₁n w hw₁
      rw [Pi.zero_apply, dist_zero_left, norm_div, norm_pow] at hwn
      have h1 : ‖juliaEval n (s.Y w)‖ ≤ (ε / 2) * ‖w‖ ^ n :=
        ((div_lt_iff₀ (pow_pos hwpos n)).mp hwn).le
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hwpos.le hw_le n) (half_pos hε).le)
  exact ((div_le_iff₀ (pow_pos hGpos n)).mpr hM).trans_lt (half_lt_self hε)

/-- **Main Theorem 3B (Compact Covering Upper Bound on `juliaRoot`):**
Under the same compact covering hypothesis, `limsup (juliaRoot r ∘ v) atTop ≤ G`
for every strictly increasing subsequence `v`. -/
theorem juliaRoot_limsup_le_of_cover (s : WeldSystem) {r G : ℝ}
    (hr : 0 ≤ r) (hG : 1 < G) {K₀ K₁ : Set ℂ} (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hK₀s : K₀ ⊆ liveCore s.X) (hK₁s : K₁ ⊆ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ ≤ G})
    (hcov : sphere (0 : ℂ) r ⊆ K₀ ∪ s.Y '' K₁) (v : ℕ → ℕ) (hv : StrictMono v) :
    limsup (juliaRoot r ∘ v) atTop ≤ G :=
  juliaRoot_limsup_le_of_div_pow_tendsto_zero hr (zero_lt_one.trans hG)
    (circleMax_div_pow_tendsto_zero_of_cover s hG hK₀ hK₁ hK₀s hK₁s hcov) v hv

/-! ### Exterior Level-Set Complement Geometry and Sharp `exteriorRadius` -/

private theorem exterior_norm_lower_bound (s : WeldSystem) :
    ∃ a : ℝ, 0 < a ∧ ∃ M : ℝ, 1 ≤ M ∧ ∀ w : ℂ, M ≤ ‖w‖ → a * ‖w‖ ≤ ‖s.Y w‖ := by
  obtain ⟨c, hc, hlim, _⟩ := exists_exterior_pole_coeff s
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hnorm : Tendsto (fun w : ℂ => ‖s.Y w / w‖) (cobounded ℂ) (𝓝 ‖c‖) := hlim.norm
  have hev := hnorm.eventually (lt_mem_nhds (half_lt_self hcpos))
  obtain ⟨r, hr⟩ := Bornology.IsCobounded.closedBall_compl_subset hev (0 : ℂ)
  refine ⟨‖c‖ / 2, half_pos hcpos, max 1 (r + 1), le_max_left _ _, fun w hw => ?_⟩
  have hwr : w ∉ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff]
    linarith [le_max_right 1 (r + 1)]
  have hwpos : 0 < ‖w‖ := zero_lt_one.trans_le ((le_max_left 1 (r + 1)).trans hw)
  have hgt : ‖c‖ / 2 < ‖s.Y w / w‖ := hr hwr
  rw [norm_div] at hgt
  exact ((lt_div_iff₀ hwpos).mp hgt).le

/-- For every `G > 1`, the exterior image `s.Y '' {w | G ≤ ‖w‖}` is closed in `ℂ`. -/
theorem exterior_image_isClosed (s : WeldSystem) {G : ℝ} (hG : 1 < G) :
    IsClosed (s.Y '' {w : ℂ | G ≤ ‖w‖}) := by
  obtain ⟨a, ha, M, _, hlow⟩ := exterior_norm_lower_bound s
  rw [← isSeqClosed_iff_isClosed]
  intro x z hx hxz
  choose w hw hwx using hx
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ k : ℕ, ‖x k‖ ≤ C := by
    obtain ⟨K, hK⟩ := hxz.norm.isBoundedUnder_le
    rw [Filter.eventually_map, eventually_atTop] at hK
    obtain ⟨N, hN⟩ := hK
    refine ⟨max K (∑ k ∈ range N, ‖x k‖), fun k => ?_⟩
    by_cases hk : N ≤ k
    · exact (hN k hk).trans (le_max_left _ _)
    · exact (single_le_sum (fun j _ => norm_nonneg (x j)) (mem_range.mpr (lt_of_not_ge hk))).trans
        (le_max_right _ _)
  let R₀ := max M (C / a)
  let A : Set ℂ := closedBall (0 : ℂ) R₀ ∩ {u : ℂ | G ≤ ‖u‖}
  have hA : IsCompact A :=
    (isCompact_closedBall (0 : ℂ) R₀).inter_right (isClosed_le continuous_const continuous_norm)
  have hwA (k : ℕ) : w k ∈ A := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, hw k⟩
    by_cases hM : M ≤ ‖w k‖
    · have hle : a * ‖w k‖ ≤ C := (hlow (w k) hM).trans (hwx k ▸ hC k)
      exact ((le_div_iff₀' ha).mpr hle).trans (le_max_right _ _)
    · exact (le_of_not_ge hM).trans (le_max_left _ _)
  obtain ⟨w₀, hw₀, φ, hφ, hφlim⟩ := hA.tendsto_subseq hwA
  have hYcont : ContinuousOn s.Y {u : ℂ | 1 ≤ ‖u‖} := s.charts.outside.continuousOn
  have hYlim : Tendsto (fun k => s.Y (w (φ k))) atTop (𝓝 (s.Y w₀)) := by
    have hmem : {u : ℂ | 1 ≤ ‖u‖} ∈ 𝓝 w₀ :=
      mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds (hG.trans_le hw₀.2))
        fun u (hu : 1 < ‖u‖) => hu.le
    exact (hYcont.continuousAt hmem).tendsto.comp hφlim
  have hYeq : (fun k => s.Y (w (φ k))) = fun k => x (φ k) := funext fun k => hwx (φ k)
  rw [hYeq] at hYlim
  have heq : s.Y w₀ = z := tendsto_nhds_unique hYlim (hxz.comp hφ.tendsto_atTop)
  exact ⟨w₀, hw₀.2, heq⟩

/-- For every `G > 1`, the complement `(s.Y '' {w | G ≤ ‖w‖})ᶜ` is bounded in `ℂ`. -/
theorem exterior_complement_isBounded (s : WeldSystem) {G : ℝ} (hG : 1 < G) :
    IsBounded ((s.Y '' {w : ℂ | G ≤ ‖w‖})ᶜ) := by
  haveI : (cobounded ℂ).NeBot := cobounded_complex_neBot
  obtain ⟨g, hg, he⟩ := s.charts.outside
  obtain ⟨c, hc, hclim, _⟩ := exists_exterior_pole_coeff s
  have hga : AnalyticOnNhd ℂ g (ball 0 1) := hg.differentiableOn.analyticOnNhd isOpen_ball
  have hg₀ : AnalyticAt ℂ g 0 := hga 0 (mem_ball_self zero_lt_one)
  have hgw : Tendsto (fun w : ℂ => s.Y w / w) (cobounded ℂ) (𝓝 (g 0)) := by
    apply (hg₀.continuousAt.tendsto.comp (tendsto_inv₀_cobounded (α := ℂ))).congr'
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with w hw
    have hw₀ : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
    dsimp only [Function.comp_apply]
    rw [he w hw, mul_div_cancel_left₀ _ hw₀]
  have hg0_ne : g 0 ≠ 0 := (tendsto_nhds_unique hgw hclim).symm ▸ hc
  let f (v : ℂ) := v * (g v)⁻¹
  have hf_ana : AnalyticAt ℂ f 0 := analyticAt_id.fun_mul (hg₀.inv hg0_ne)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : deriv f 0 ≠ 0 := by
    have hd : HasDerivAt f (1 * (g 0)⁻¹ + 0 * deriv (fun v => (g v)⁻¹) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul (hg₀.inv hg0_ne).differentiableAt.hasDerivAt
    rw [one_mul, zero_mul, add_zero] at hd
    rw [hd.deriv]
    exact inv_ne_zero hg0_ne
  have hGpos : 0 < G := zero_lt_one.trans hG
  have hGinv_pos : 0 < G⁻¹ := inv_pos.mpr hGpos
  have hg_ne_near : ∀ᶠ v in 𝓝 (0 : ℂ), g v ≠ 0 :=
    hg₀.continuousAt.eventually_ne hg0_ne
  obtain ⟨ε₀, hε₀, hε₀_ne⟩ := Metric.mem_nhds_iff.mp hg_ne_near
  let ε := min ε₀ (G⁻¹ / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hGinv_pos)
  have himage : f '' ball (0 : ℂ) ε ∈ 𝓝 (f 0) :=
    map_nhds_of_analytic_regular hf_ana hf_deriv (Filter.image_mem_map (ball_mem_nhds 0 hε))
  rw [hf0] at himage
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp himage
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := δ⁻¹)).subset fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  by_contra hgt
  push_neg at hgt
  have hzpos : 0 < ‖z‖ := (inv_pos.mpr hδ).trans hgt
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hzinv : z⁻¹ ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_inv]
    exact (inv_lt_iff_one_lt_mul₀ hzpos).mpr (by
      have := (inv_lt_iff_one_lt_mul₀ hδ).mp hgt
      linarith)
  obtain ⟨v, hv, hfv⟩ := hδsub hzinv
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [hf0] at hfv
    exact inv_ne_zero hz0 hfv.symm
  have hvn : ‖v‖ < G⁻¹ := (mem_ball_zero_iff.mp hv).trans_le
    ((min_le_right _ _).trans (half_lt_self hGinv_pos).le)
  have hGv : G < ‖v⁻¹‖ := by
    rw [norm_inv]
    exact (lt_inv_comm₀ hGpos (norm_pos_iff.mpr hv0)).mpr hvn
  have hgv0 : g v ≠ 0 := hε₀_ne (ball_subset_ball (min_le_left _ _) hv)
  have hYv : s.Y v⁻¹ = z := by
    rw [he v⁻¹ (hG.trans hGv).le, inv_inv]
    change v * (g v)⁻¹ = z⁻¹ at hfv
    have hinv_eq : (v * (g v)⁻¹)⁻¹ = z := by rw [hfv, inv_inv]
    calc
      v⁻¹ * g v = (v * (g v)⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv, mul_comm]
      _ = z := hinv_eq
  exact hz ⟨v⁻¹, hGv.le, hYv⟩

/-- For every `G > 1`, the frontier of `(s.Y '' {w | G ≤ ‖w‖})ᶜ` is contained in `s.Y '' sphere 0 G`. -/
theorem frontier_exterior_complement_subset (s : WeldSystem) {G : ℝ} (hG : 1 < G) :
    frontier ((s.Y '' {w : ℂ | G ≤ ‖w‖})ᶜ) ⊆ s.Y '' sphere (0 : ℂ) G := by
  let E := s.Y '' {w : ℂ | G ≤ ‖w‖}
  have hEclosed : IsClosed E := exterior_image_isClosed s hG
  have hWopen : IsOpen Eᶜ := hEclosed.isOpen_compl
  have hR := s.charts.regular s.strip
  intro z hz
  rw [hWopen.frontier_eq] at hz
  have hzE : z ∈ E := not_not.mp hz.2
  obtain ⟨w, hwG, rfl⟩ := hzE
  have hwG' : G ≤ ‖w‖ := hwG
  rcases lt_or_eq_of_le hwG' with hw_gt | hweq
  · exfalso
    have hY := hR.yout w (hG.trans hw_gt)
    have hopen_gt : IsOpen {u : ℂ | G < ‖u‖} := isOpen_lt continuous_const continuous_norm
    have himg : s.Y '' {u : ℂ | G < ‖u‖} ∈ 𝓝 (s.Y w) :=
      map_nhds_of_analytic_regular hY.1 hY.2 (Filter.image_mem_map (hopen_gt.mem_nhds hw_gt))
    have hsub : s.Y '' {u : ℂ | G < ‖u‖} ⊆ E :=
      image_mono fun u (hu : G < ‖u‖) => hu.le
    have hmem : E ∈ 𝓝 (s.Y w) := mem_of_superset himg hsub
    obtain ⟨y, hyE, hyW⟩ := mem_closure_iff_nhds.mp hz.1 E hmem
    exact hyW hyE
  · exact ⟨w, mem_sphere_zero_iff_norm.mpr hweq.symm, rfl⟩

/-- **Main Theorem 3C (Sharp Exterior Level-Set Upper Bound on `circleMax`):**
For any `r : ℝ` and `G > 1` such that `s.Y` maps `{w | G < ‖w‖}` strictly outside
`closedBall 0 r`, we have `circleMax (juliaPoly n) r / G ^ n → 0`. -/
theorem circleMax_div_pow_tendsto_zero_of_exterior_level (s : WeldSystem) {r G : ℝ}
    (hG : 1 < G) (hlevel : ∀ w : ℂ, G < ‖w‖ → r < ‖s.Y w‖) :
    Tendsto (fun n => circleMax (juliaPoly n) r / G ^ n) atTop (𝓝 0) := by
  have hGpos : 0 < G := zero_lt_one.trans hG
  let E := s.Y '' {w : ℂ | G ≤ ‖w‖}
  let W := Eᶜ
  have hWbd : IsBounded W := exterior_complement_isBounded s hG
  have hfront : frontier W ⊆ s.Y '' sphere (0 : ℂ) G := frontier_exterior_complement_subset s hG
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hsp_sub : sphere (0 : ℂ) G ⊆ {w : ℂ | 1 < ‖w‖} := by
    intro w hw; change 1 < ‖w‖; rwa [mem_sphere_zero_iff_norm.mp hw]
  have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mp
    (exterior_quotient_tendsto_zero s) (sphere 0 G) hsp_sub (isCompact_sphere 0 G)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni (ε / 2) (half_pos hε)] with n hn
  rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (circleMax_nonneg _ _) (pow_nonneg hGpos.le _))]
  have hsp_bd : ∀ u ∈ s.Y '' sphere (0 : ℂ) G, ‖juliaEval n u‖ ≤ (ε / 2) * G ^ n := by
    rintro _ ⟨w, hw, rfl⟩
    have hwn : ‖w‖ = G := mem_sphere_zero_iff_norm.mp hw
    have hdist := hn w hw
    rw [Pi.zero_apply, dist_zero_left, norm_div, norm_pow, hwn] at hdist
    exact ((div_lt_iff₀ (pow_pos hGpos n)).mp hdist).le
  have hM : circleMax (juliaPoly n) r ≤ (ε / 2) * G ^ n := by
    apply Real.sSup_le _ (by positivity)
    rintro _ ⟨z, hz, rfl⟩
    have hzr : ‖z‖ ≤ r := (mem_sphere_zero_iff_norm.mp hz).le
    by_cases hzW : z ∈ W
    · exact Complex.norm_le_of_forall_mem_frontier_norm_le hWbd
        (juliaPoly n).differentiable.diffContOnCl (fun u hu => hsp_bd u (hfront hu))
        (subset_closure hzW)
    · have hzE : z ∈ E := not_not.mp hzW
      obtain ⟨w, hwG, rfl⟩ := hzE
      have hweq : ‖w‖ = G := le_antisymm
        (le_of_not_gt fun hgt => (hlevel w hgt).not_ge hzr) hwG
      exact hsp_bd (s.Y w) ⟨w, mem_sphere_zero_iff_norm.mpr hweq, rfl⟩
  exact ((div_le_iff₀ (pow_pos hGpos n)).mpr hM).trans_lt (half_lt_self hε)

theorem juliaRoot_limsup_le_of_exterior_level (s : WeldSystem) {r G : ℝ}
    (hr : 0 ≤ r) (hG : 1 < G) (hlevel : ∀ w : ℂ, G < ‖w‖ → r < ‖s.Y w‖)
    (v : ℕ → ℕ) (hv : StrictMono v) :
    limsup (juliaRoot r ∘ v) atTop ≤ G :=
  juliaRoot_limsup_le_of_div_pow_tendsto_zero hr (zero_lt_one.trans hG)
    (circleMax_div_pow_tendsto_zero_of_exterior_level s hG hlevel) v hv

/-- The sharp exterior chart radius enclosing `closedBall 0 r`:
`exteriorRadius s r = max 1 (sup {‖w‖ | 1 ≤ ‖w‖ ∧ ‖s.Y w‖ ≤ r})`. -/
def exteriorRadius (s : WeldSystem) (r : ℝ) : ℝ :=
  sSup (insert (1 : ℝ) {x : ℝ | ∃ w : ℂ, 1 ≤ ‖w‖ ∧ ‖s.Y w‖ ≤ r ∧ x = ‖w‖})

theorem exteriorRadius_bddAbove (s : WeldSystem) (r : ℝ) :
    BddAbove (insert (1 : ℝ) {x : ℝ | ∃ w : ℂ, 1 ≤ ‖w‖ ∧ ‖s.Y w‖ ≤ r ∧ x = ‖w‖}) := by
  obtain ⟨a, ha, M, _, hlow⟩ := exterior_norm_lower_bound s
  refine ⟨max 1 (max M (r / a)), ?_⟩
  rintro x (rfl | ⟨w, _, hwY, rfl⟩)
  · exact le_max_left _ _
  · refine le_trans ?_ (le_max_right 1 _)
    by_cases hM : M ≤ ‖w‖
    · exact ((le_div_iff₀' ha).mpr ((hlow w hM).trans hwY)).trans (le_max_right _ _)
    · exact (le_of_not_ge hM).trans (le_max_left _ _)

theorem one_le_exteriorRadius (s : WeldSystem) (r : ℝ) : 1 ≤ exteriorRadius s r :=
  le_csSup (exteriorRadius_bddAbove s r) (mem_insert 1 _)

theorem exteriorRadius_mono (s : WeldSystem) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    exteriorRadius s r₁ ≤ exteriorRadius s r₂ := by
  apply csSup_le_csSup (exteriorRadius_bddAbove s r₂) ⟨1, mem_insert 1 _⟩
  rintro x (rfl | ⟨w, hw1, hwY, rfl⟩)
  · exact mem_insert 1 _
  · exact mem_insert_of_mem 1 ⟨w, hw1, hwY.trans hr, rfl⟩

theorem exteriorRadius_level (s : WeldSystem) (r : ℝ) {w : ℂ}
    (hw : exteriorRadius s r < ‖w‖) : r < ‖s.Y w‖ := by
  by_contra hle
  push_neg at hle
  have hw1 : 1 ≤ ‖w‖ := (one_le_exteriorRadius s r).trans hw.le
  have hmem : ‖w‖ ∈ insert (1 : ℝ) {x : ℝ | ∃ u : ℂ, 1 ≤ ‖u‖ ∧ ‖s.Y u‖ ≤ r ∧ x = ‖u‖} :=
    mem_insert_of_mem 1 ⟨w, hw1, hle, rfl⟩
  exact hw.not_ge (le_csSup (exteriorRadius_bddAbove s r) hmem)

/-- **Main Theorem 3D (Unconditional Geometric Exterior Upper Bound for ALL `r ≥ 0`):**
For every `r ≥ 0` and every strictly increasing subsequence `v`,
`limsup (juliaRoot r ∘ v) atTop ≤ exteriorRadius s r`. -/
theorem juliaRoot_limsup_le_exteriorRadius (s : WeldSystem) {r : ℝ} (hr : 0 ≤ r)
    (v : ℕ → ℕ) (hv : StrictMono v) :
    limsup (juliaRoot r ∘ v) atTop ≤ exteriorRadius s r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let G := exteriorRadius s r + ε
  have hG : 1 < G := by linarith [one_le_exteriorRadius s r]
  exact juliaRoot_limsup_le_of_exterior_level s hr hG
    (fun w hw => exteriorRadius_level s r (by linarith)) v hv

/-- For every radius `r ≥ R` (in particular at the critical radius `R`), the exterior chart
necessarily dips inside `closedBall 0 r`, so `1 < exteriorRadius s r`. -/
theorem one_lt_exteriorRadius_of_crit_le (s : WeldSystem) {r : ℝ} (hr : R ≤ r) :
    1 < exteriorRadius s r := by
  have hcrit := juliaRoot_critical_rate (v := id) strictMono_id
  have hmono : limsup (juliaRoot R ∘ id) atTop ≤ limsup (juliaRoot r ∘ id) atTop :=
    (juliaRoot_radius_bounds strictMono_id (zero_lt_one.trans upperFixedPoint_spec.one_lt) hr).2.1
  have hup := juliaRoot_limsup_le_exteriorRadius s
    ((zero_lt_one.trans upperFixedPoint_spec.one_lt).le.trans hr) id strictMono_id
  exact hcrit.1.trans_le (hcrit.2.trans (hmono.trans hup))

/-- **Main Theorem 3E (Exact Exterior-Radius Decay for ALL `r ≥ R`, Including `r = R`):**
`circleMax (juliaPoly n) r / (exteriorRadius s r) ^ n → 0`. -/
theorem circleMax_div_exteriorRadius_pow_tendsto_zero (s : WeldSystem) {r : ℝ} (hr : R ≤ r) :
    Tendsto (fun n => circleMax (juliaPoly n) r / (exteriorRadius s r) ^ n) atTop (𝓝 0) :=
  circleMax_div_pow_tendsto_zero_of_exterior_level s
    (one_lt_exteriorRadius_of_crit_le s hr)
    (fun _ hw => exteriorRadius_level s r hw)

/-- Explicit critical-circle instantiation (`r = R`): `circleMax (juliaPoly n) R / (exteriorRadius s R) ^ n → 0`. -/
theorem critical_circleMax_div_exteriorRadius_tendsto_zero (s : WeldSystem) :
    Tendsto (fun n => circleMax (juliaPoly n) R / (exteriorRadius s R) ^ n) atTop (𝓝 0) :=
  circleMax_div_exteriorRadius_pow_tendsto_zero s le_rfl

/-- Explicit critical-circle instantiation (`r = R`):
`1 < liminf (juliaRoot R ∘ v) atTop ≤ limsup (juliaRoot R ∘ v) atTop ≤ exteriorRadius s R`. -/
theorem critical_juliaRoot_bounds (s : WeldSystem) (v : ℕ → ℕ) (hv : StrictMono v) :
    1 < liminf (juliaRoot R ∘ v) atTop ∧
      liminf (juliaRoot R ∘ v) atTop ≤ limsup (juliaRoot R ∘ v) atTop ∧
      limsup (juliaRoot R ∘ v) atTop ≤ exteriorRadius s R :=
  ⟨(juliaRoot_critical_rate hv).1, (juliaRoot_critical_rate hv).2,
    juliaRoot_limsup_le_exteriorRadius s (norm_nonneg _) v hv⟩

/-- Asymptotic linear slope of `exteriorRadius s r` as `r → ∞` is bounded by `‖c_∞‖⁻¹`. -/
theorem exteriorRadius_asymptotic_le (s : WeldSystem) {c : ℂ}
    (hc : Tendsto (fun w => s.Y w / w) (cobounded ℂ) (𝓝 c))
    {a : ℝ} (ha : ‖c‖⁻¹ < a) :
    ∀ᶠ r : ℝ in atTop, exteriorRadius s r ≤ a * r := by
  haveI : (cobounded ℂ).NeBot := cobounded_complex_neBot
  obtain ⟨c₀, hc₀, hc₀lim, _⟩ := exists_exterior_pole_coeff s
  have hc_ne : c ≠ 0 := (tendsto_nhds_unique hc hc₀lim).symm ▸ hc₀
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hapos : 0 < a := (inv_pos.mpr hcpos).trans ha
  have hinv_lt : a⁻¹ < ‖c‖ := (inv_lt_comm₀ hapos hcpos).mpr ha
  have hev := hc.norm.eventually (lt_mem_nhds hinv_lt)
  obtain ⟨M₀, hM₀⟩ := Bornology.IsCobounded.closedBall_compl_subset hev (0 : ℂ)
  let M := max 1 (M₀ + 1)
  have hMpos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (M / a)] with r hr
  have hMr : M ≤ a * r := (div_le_iff₀' hapos).mp hr
  apply csSup_le ⟨1, mem_insert 1 _⟩
  rintro x (rfl | ⟨w, _, hwY, rfl⟩)
  · exact (le_max_left 1 (M₀ + 1)).trans hMr
  · by_cases hwm : M ≤ ‖w‖
    · have hwout : w ∉ closedBall (0 : ℂ) M₀ := by
        rw [mem_closedBall_zero_iff]
        linarith [le_max_right 1 (M₀ + 1)]
      have hgt : a⁻¹ < ‖s.Y w / w‖ := hM₀ hwout
      have hwpos : 0 < ‖w‖ := hMpos.trans_le hwm
      rw [norm_div] at hgt
      have h1 : a⁻¹ * ‖w‖ ≤ ‖s.Y w‖ := ((lt_div_iff₀ hwpos).mp hgt).le
      have h2 : a⁻¹ * ‖w‖ ≤ r := h1.trans hwY
      calc
        ‖w‖ = a * (a⁻¹ * ‖w‖) := by rw [← mul_assoc, mul_inv_cancel₀ hapos.ne', one_mul]
        _ ≤ a * r := mul_le_mul_of_nonneg_left h2 hapos.le
    · exact (le_of_not_ge hwm).trans hMr

/-- **Unconditional Existence Summary (from `Preprint.geometry`):**
There exists a welding system `s` with nonzero exterior pole coefficient `c` such that
both unnormalized welding quotients vanish locally uniformly, the leading coefficients
decay exponentially at rate `‖c‖`, and `exteriorRadius s` gives exact geometric exterior
upper bounds for all radii `r ≥ 0` (and sharp decay at `r = R`). -/
theorem exterior_vanishing_and_growth_bounds :
    ∃ s : WeldSystem, ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun w => s.Y w / w) (cobounded ℂ) (𝓝 c) ∧
      TendstoLocallyUniformlyOn (fun n w => residual (juliaEval n) (s.X w) / w ^ n) 0
        atTop (ball (0 : ℂ) 1) ∧
      TendstoLocallyUniformlyOn (fun n w => juliaEval n (s.Y w) / w ^ n) 0
        atTop {w : ℂ | 1 < ‖w‖} ∧
      Tendsto (fun n => ‖(juliaPoly n).coeff n‖ * ‖c‖ ^ n) atTop (𝓝 0) ∧
      limsup (fun n => ‖(juliaPoly n).coeff n‖ ^ ((n : ℝ)⁻¹)) atTop ≤ ‖c‖⁻¹ ∧
      1 < exteriorRadius s R ∧
      Tendsto (fun n => circleMax (juliaPoly n) R / (exteriorRadius s R) ^ n) atTop (𝓝 0) ∧
      (∀ r : ℝ, 0 ≤ r → ∀ v : ℕ → ℕ, StrictMono v →
        limsup (juliaRoot r ∘ v) atTop ≤ exteriorRadius s r) := by
  obtain ⟨s, _⟩ := Preprint.geometry
  obtain ⟨c, hc, hclim, _⟩ := exists_exterior_pole_coeff s
  exact ⟨s, c, hc, hclim, residual_quotient_tendsto_zero s, exterior_quotient_tendsto_zero s,
    leading_coeff_exterior_decay s hclim, leading_coeff_root_limsup_le s hclim,
    one_lt_exteriorRadius_of_crit_le s le_rfl,
    critical_circleMax_div_exteriorRadius_tendsto_zero s,
    fun r hr v hv => juliaRoot_limsup_le_exteriorRadius s hr v hv⟩

end
end FiniteJulia
