import FiniteJulia.Tip.FlatProfile
import FiniteJulia.Tip.LiveCore
import FiniteJulia.Estimates.StripDescent

/-! Local descent of a Julia field from the lifted tip to its Koenigs
cylinder. The edge bound permits a subpole singularity, which is removable. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

def tipDifferencePeriod : ℂ := tipPeriod - fullTurn

theorem tipDifferencePeriod_bounds :
    (0.51 ≤ tipDifferencePeriod.re ∧ tipDifferencePeriod.re ≤ 0.513) ∧
      (1.5 < tipDifferencePeriod.im ∧ tipDifferencePeriod.im < 2) := by
  unfold tipDifferencePeriod
  rw [sub_re, fullTurn_re, sub_zero, sub_im, fullTurn_im]
  exact ⟨tipPeriod_bounds.1, by
    constructor <;> linarith [tipPeriod_bounds.2.1, tipPeriod_bounds.2.2, Real.pi_gt_d20, Real.pi_lt_d20]⟩

theorem tipLambda_differencePeriod : tipLambda * tipDifferencePeriod = upperFixedPoint := by
  rw [tipDifferencePeriod, mul_sub, tipLambda_period, tipLambda_turn, sub_sub_cancel]

theorem tipDifference_frequency_re : 2 < (stripFrequency tipDifferencePeriod).re := by
  let D := tipDifferencePeriod
  have hd : 0 < D.im := by linarith [tipDifferencePeriod_bounds.2.1]
  have hD : D ≠ 0 := fun he => hd.ne' (he ▸ zero_im)
  change 2 < (stripFrequency D).re
  rw [stripFrequency, ← fullTurn, div_re, fullTurn_re, fullTurn_im, zero_mul, zero_div, zero_add,
    lt_div_iff₀ (normSq_pos.mpr hD), normSq_apply]
  have h₁ := mul_le_mul_of_nonneg_right tipDifferencePeriod_bounds.1.2
    (show 0 ≤ D.re by linarith [tipDifferencePeriod_bounds.1.1])
  have h₂ := mul_le_mul_of_nonneg_right tipDifferencePeriod_bounds.2.2.le hd.le
  have h₃ := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hd.le
  linarith [tipDifferencePeriod_bounds.1.2, tipDifferencePeriod_bounds.2.2, tipDifferencePeriod_bounds.2.1]

theorem exp_mul_left_eventually {P : ℂ → Prop} {κ : ℂ} (hκ : 0 < κ.re) {H : ℝ}
    (hP : ∀ᶠ w in 𝓝 (0 : ℂ), P w) :
    ∃ a : ℝ, ∀ q : ℂ, q.re < a → |q.im| ≤ H → P (exp (κ * q)) := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hP
  refine ⟨(Real.log r - |κ.im| * H) / κ.re, fun q hq hqI => hb ?_⟩
  rw [mem_ball_zero_iff, norm_exp]
  apply (Real.lt_log_iff_exp_lt hr).mp
  have hq' := (lt_div_iff₀ hκ).mp hq
  have hi : -(κ.im * q.im) ≤ |κ.im| * H := by
    calc
      _ ≤ |κ.im * q.im| := neg_le_abs _
      _ = |κ.im| * |q.im| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hqI (abs_nonneg _)
  rw [mul_re]
  linarith

theorem exp_left_eventually {P : ℂ → Prop} (hP : ∀ᶠ w in 𝓝 (0 : ℂ), P w) :
    ∃ a : ℝ, ∀ q : ℂ, q.re < a → P (exp q) := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hP
  refine ⟨Real.log r, fun q hq => hb ?_⟩
  rwa [mem_ball_zero_iff, norm_exp, ← Real.lt_log_iff_exp_lt hr]

namespace TipForm
variable {Z : ℂ → ℂ} (d : TipForm Z)

def flatInput (q : ℂ) : ℂ := exp (tipLambda * q) * d.g 0

def flatField (q : ℂ) : ℂ := d.flatInput q * deriv d.ψ (d.flatInput q)

theorem flatInput_left_eventually {P : ℂ → Prop} (hP : ∀ᶠ t in 𝓝 (0 : ℂ), P t) :
    ∃ a : ℝ, ∀ q : ℂ, q.re < a → |q.im| ≤ 4 → P (d.flatInput q) := by
  have ht : Tendsto (fun t : ℂ => t * d.g 0) (𝓝 0) (𝓝 0) :=
    by simpa only [id_eq, zero_mul] using
      (tendsto_id : Tendsto (id : ℂ → ℂ) (𝓝 0) (𝓝 0)).mul_const (d.g 0)
  exact exp_mul_left_eventually (by linarith [tipLambda_re.1]) (H := 4) (ht.eventually hP)

theorem flatInput_step (q : ℂ) :
    d.flatInput (q + tipDifferencePeriod) = upperFixedPoint * d.flatInput q := by
  rw [flatInput, mul_add, tipLambda_differencePeriod, exp_add, upperFixedPoint_spec.fixed, flatInput]
  ring

theorem flat_step :
    ∃ a : ℝ, ∀ q : ℂ, q.re < a → |q.im| ≤ 4 →
      d.flat (q + tipDifferencePeriod) = exp (d.flat q) ∧
        d.flatField (q + tipDifferencePeriod) = exp (d.flat q) * d.flatField q := by
  let L := upperFixedPoint
  have hLm : Tendsto (fun t => L * t) (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_id : Tendsto (id : ℂ → ℂ) (𝓝 0) (𝓝 0)).const_mul L
  have he := d.koenigs
  have hder : ∀ᶠ t in 𝓝 (0 : ℂ),
      deriv d.ψ (L * t) * L = exp (d.ψ t) * deriv d.ψ t := by
    filter_upwards [eventually_eventually_nhds.mpr he, d.hol.eventually_analyticAt,
      hLm.eventually d.hol.eventually_analyticAt] with t ht ht₁ ht₂
    have hc := ((ht₂.differentiableAt.hasDerivAt).comp t ((hasDerivAt_id' t).const_mul L))
    have hd := ((ht₁.differentiableAt.hasDerivAt).cexp)
    have heq : (fun w => exp (d.ψ w)) =ᶠ[𝓝 t] (fun w => d.ψ (L * w)) := ht
    have hu := heq.deriv_eq
    change deriv (fun w => exp (d.ψ w)) t = deriv (fun w => d.ψ (L * w)) t at hu
    have hc' : HasDerivAt (fun w => d.ψ (L * w)) (deriv d.ψ (L * t) * L) t := by
      simpa only [mul_one, Function.comp_apply] using hc
    rw [hc'.deriv, hd.deriv] at hu
    exact hu.symm
  obtain ⟨a, ha⟩ := d.flatInput_left_eventually (d.koenigs.and hder)
  refine ⟨a, fun q hq hqi => ?_⟩
  obtain ⟨h₁,h₂⟩ := ha q hq hqi
  have hbase (u : ℂ) : d.flat u = d.ψ (d.flatInput u) := rfl
  refine ⟨by rw [hbase, hbase, d.flatInput_step]; exact h₁.symm, ?_⟩
  dsimp only [flatField]
  rw [d.flatInput_step, hbase]
  change (L * d.flatInput q) * deriv d.ψ (L * d.flatInput q) = _
  calc
    _ = d.flatInput q * (deriv d.ψ (L * d.flatInput q) * L) := by ring
    _ = _ := by rw [h₂]; ring

end TipForm

private theorem LiftedCharts.raw_core_bound {δ : ℝ} {Z X Y f : ℂ → ℂ}
    (hc : LiftedCharts δ Z X Y) {B : ℝ}
    (hb : ∀ w : ℂ, ‖w‖ < 1 → ‖edgePoly δ w‖ * ‖f (X w)‖ ^ 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ openUpperBand, Z q ∈ X '' ball (0 : ℂ) 1 ∧
      ‖f (Z q)‖ ≤ C * Real.exp (-q.re / 2) := by
  let s := Real.sin δ
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hc.lift.pos hc.lift.lt
  let C := Real.sqrt (max 1 B) / s
  have hC : 0 < C := div_pos (Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))) hs
  refine ⟨C, hC, fun q hq => ?_⟩
  obtain ⟨w,hwi,hwn,hM,hE⟩ := hc.lift.upper_preimage hq
  have hw : X w = Z q := (hc.xu w hwi.le hwn.le).trans hE
  refine ⟨⟨w,mem_ball_zero_iff.mpr hwn,hw⟩,?_⟩
  have hsep : s ≤ ‖w - conj (weldingUnit δ)‖ := by
    apply le_trans _ (im_le_norm _)
    rw [sub_im,conj_im,weldingUnit_im]
    dsimp only [s]
    linarith
  have hD : 0 < ‖w - conj (weldingUnit δ)‖ := hs.trans_le hsep
  have he := congrArg norm hM
  rw [weldingMobius_norm,norm_exp,div_eq_iff hD.ne'] at he
  have hweight : s ^ 2 * Real.exp q.re ≤ ‖edgePoly δ w‖ := by
    rw [edgePoly,norm_mul,he]
    calc
      _ ≤ ‖w - conj (weldingUnit δ)‖ ^ 2 * Real.exp q.re :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsep 2) (Real.exp_pos _).le
      _ = _ := by ring
  have hbf := hb w hwn
  rw [hw] at hbf
  have hbound := (mul_le_mul_of_nonneg_right hweight (sq_nonneg ‖f (Z q)‖)).trans hbf
  have hh : (‖f (Z q)‖ * (s * Real.exp (q.re / 2))) ^ 2 ≤ max 1 B := by
    rw [mul_pow,mul_pow,← Real.exp_nat_mul]
    norm_num
    have he : 2 * (q.re / 2) = q.re := by ring
    rw [he]
    rw [mul_comm (‖f (Z q)‖ ^ 2)]
    exact Or.inr hbound
  have hpoint := le_of_sq_le_sq (hh.trans_eq (Real.sq_sqrt
    (zero_lt_one.trans_le (le_max_left 1 B)).le).symm) (Real.sqrt_nonneg _)
  calc
    _ ≤ Real.sqrt (max 1 B) / (s * Real.exp (q.re / 2)) :=
      (le_div_iff₀ (mul_pos hs (Real.exp_pos _))).mpr hpoint
    _ = C * Real.exp (-q.re / 2) := by
      dsimp only [C]
      rw [show -q.re / 2 = -(q.re / 2) by ring, Real.exp_neg, div_mul_eq_div_div]
      rfl


namespace TipForm
variable {δ : ℝ} {Z X Y f : ℂ → ℂ} (d : TipForm Z) (hc : LiftedCharts δ Z X Y)
include hc

/-- The limit divided by the local Koenigs field descends holomorphically
across the punctured-cylinder end. -/
theorem flat_core_descent (hf : AnalyticOnNhd ℂ f (liveCore X))
    (hj : ∀ z ∈ X '' ball (0 : ℂ) 1, f (exp z) = exp z * f z) {B : ℝ}
    (hb : ∀ w : ℂ, ‖w‖ < 1 → ‖edgePoly δ w‖ * ‖f (X w)‖ ^ 2 ≤ B) :
    ∃ a : ℝ, ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ q ∈ leftHalfStrip tipDifferencePeriod a (1/4) (1/2),
        d.flat q ∈ X '' ball (0 : ℂ) 1 ∧
        f (d.flat q) = d.flatField q * G (stripExp tipDifferencePeriod q) := by
  let D := tipDifferencePeriod
  let ν := stripFrequency D
  have hD₁ : 0 < D.re := by linarith [tipDifferencePeriod_bounds.1.1]
  have hD₂ : 0 < D.im := by linarith [tipDifferencePeriod_bounds.2.1]
  have hDne : D ≠ 0 := fun he => hD₂.ne' (he ▸ zero_im)
  have hDδ : (1/2 : ℝ) < D.im := by linarith [tipDifferencePeriod_bounds.2.1]
  have hUpper : (1/4 : ℝ) + D.im + 1/2 < Real.pi - 1/10 := by
    linarith [tipDifferencePeriod_bounds.2.2, Real.pi_gt_three]
  have htK : 0 < (ν - tipLambda).re - 1/2 := by
    rw [sub_re]
    linarith [tipDifference_frequency_re, tipLambda_re.2]
  obtain ⟨C,hC,hraw⟩ := LiftedCharts.raw_core_bound hc hb
  have hback : ∀ᶠ t in 𝓝 (0 : ℂ), ‖d.back t‖ < 1/10 :=
    d.back_hol.continuousAt.norm.eventually (gt_mem_nhds (by simp [d.back_zero]))
  obtain ⟨a₁,ha₁⟩ := exp_left_eventually (hback.and d.flat_raw)
  obtain ⟨a₂,ha₂⟩ := d.flat_step
  let k := ‖deriv d.ψ 0‖ / 2
  have hk : 0 < k := half_pos (norm_pos_iff.mpr d.reg)
  have hdk : ∀ᶠ t in 𝓝 (0 : ℂ), k < ‖deriv d.ψ t‖ :=
    d.hol.deriv.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr d.reg)))
  obtain ⟨a₃,ha₃⟩ := d.flatInput_left_eventually
    (d.hol.eventually_analyticAt.and hdk)
  let a := min a₁ (min a₂ (min a₃ (min (-1) (d.A - 1))))
  let S := leftHalfStrip D a (1/4) (1/2)
  have hQI {q : ℂ} (hq : q ∈ S) : |q.im| ≤ 4 := by
    have hqn : 0 < q.im := (by norm_num : (0 : ℝ) < 1/4).trans hq.2.1
    rw [abs_of_pos hqn]
    linarith [hq.2.2, hUpper, Real.pi_lt_d6]
  have hflat_base (q : ℂ) (hq : q ∈ S) :
      d.flat q ∈ X '' ball (0 : ℂ) 1 ∧ ‖f (d.flat q)‖ ≤
        (C * Real.exp 1) * Real.exp (-q.re / 2) := by
    obtain ⟨hback, hform⟩ := ha₁ q (hq.1.trans_le (min_le_left _ _))
    let u := q + d.back (exp q)
    have huI := (abs_im_le_norm _).trans_lt hback
    have huR := (abs_re_le_norm _).trans_lt hback
    have hu : u ∈ openUpperBand := by
      change (q + _).re < 0 ∧ 0 < (q + _).im ∧ (q + _).im < Real.pi
      constructor
      · rw [add_re]
        have hq₀ : q.re < -1 := hq.1.trans_le (min_le_of_right_le
          (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))))
        linarith [(abs_lt.mp huR).2]
      · rw [add_im]
        exact ⟨by linarith [hq.2.1, (abs_lt.mp huI).1], by linarith [hq.2.2,hUpper,(abs_lt.mp huI).2]⟩
    have huA : u.re < d.A := by
      have hqA : q.re < d.A - 1 := hq.1.trans_le (min_le_of_right_le
        (min_le_of_right_le (min_le_of_right_le (min_le_right _ _))))
      change (q + _).re < d.A
      rw [add_re]
      linarith [(abs_lt.mp huR).2]
    have hform' : d.flat q = Z u :=
      (hform q rfl).trans (d.chart u ⟨hu.1.le,by linarith [hu.2.1,Real.pi_pos],hu.2.2.le⟩ huA).symm
    have hu₁ := hraw u hu
    rw [hform']
    refine ⟨hu₁.1, hu₁.2.trans ?_⟩
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    change -((q + _).re) / 2 ≤ _
    rw [add_re]
    linarith [(abs_lt.mp huR).1]
  have hflat_analytic (q : ℂ) (hq : q ∈ S) : AnalyticAt ℂ d.flat q := by
    have ht := (ha₃ q (hq.1.trans_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))))
      (hQI hq)).1
    have hinput : AnalyticAt ℂ d.flatInput q := by unfold flatInput; fun_prop
    exact ht.comp' (f := d.flatInput) hinput
  have hfield (q : ℂ) (hq : q ∈ S) : AnalyticAt ℂ d.flatField q ∧ d.flatField q ≠ 0 := by
    obtain ⟨ht, hdt⟩ := ha₃ q
      (hq.1.trans_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))) (hQI hq)
    have hinput : AnalyticAt ℂ d.flatInput q := by unfold flatInput; fun_prop
    refine ⟨hinput.fun_mul (ht.deriv.comp' hinput), ?_⟩
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) d.unit) (norm_pos_iff.mp (hk.trans hdt))
  let T (q : ℂ) := stripExp D q * (f (d.flat q) / d.flatField q)
  have hT : DifferentiableOn ℂ T S := by
    intro q hq
    have he : AnalyticAt ℂ (stripExp D) q := by unfold stripExp; fun_prop
    have hF := (hf _ (Or.inl (hflat_base q hq).1)).comp (hflat_analytic q hq)
    exact (he.fun_mul (hF.div (hfield q hq).1 (hfield q hq).2)).differentiableAt.differentiableWithinAt
  have hper : ∀ q ∈ S, q + D ∈ S → T (q + D) = T q := by
    intro q hq _
    obtain ⟨h₁,h₂⟩ := ha₂ q
      (hq.1.trans_le (min_le_of_right_le (min_le_left _ _))) (hQI hq)
    have hExp : stripExp D (q + D) = stripExp D q := by
      unfold stripExp
      rw [mul_add,stripFrequency,← fullTurn,div_mul_cancel₀ _ hDne,exp_add,exp_fullTurn,mul_one]
    dsimp only [T]
    rw [hExp, h₁, h₂, hj _ (hflat_base q hq).1, mul_div_mul_left _ _ (exp_ne_zero _)]
  have hlim : ∀ ε > 0, ∃ b : ℝ, ∀ q ∈ S, q.re < b → ‖T q‖ < ε := by
    let E := Real.exp (|(ν - tipLambda).im| * 4)
    let K := ‖d.g 0‖ * k
    let A := E * (C * Real.exp 1) / K
    have hK : 0 < K := mul_pos (norm_pos_iff.mpr d.unit) hk
    have hA : 0 < A := div_pos (mul_pos (Real.exp_pos _) (mul_pos hC (Real.exp_pos _))) hK
    intro ε hε
    refine ⟨Real.log (ε / A) / ((ν - tipLambda).re - 1/2), fun q hq hqb => ?_⟩
    have hden : K ≤ ‖d.g 0 * deriv d.ψ (d.flatInput q)‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ha₃ q
        (hq.1.trans_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))) (hQI hq)).2.le
        (norm_nonneg _)
    have hTform : T q = exp ((ν - tipLambda) * q) * f (d.flat q) /
        (d.g 0 * deriv d.ψ (d.flatInput q)) := by
      change exp (ν * q) * (f (d.flat q) / d.flatField q) = _
      simp only [flatField, flatInput, sub_mul, exp_sub, div_eq_mul_inv, mul_inv_rev]
      ring
    have hE : ‖exp ((ν - tipLambda) * q)‖ ≤ E * Real.exp ((ν - tipLambda).re * q.re) := by
      rw [norm_exp]
      dsimp only [E]
      rw [← Real.exp_add, mul_re]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (hQI hq) (abs_nonneg (ν - tipLambda).im)
      rw [← abs_mul] at h
      linarith [neg_le_abs ((ν - tipLambda).im * q.im)]
    rw [hTform,norm_div,norm_mul]
    calc
      _ ≤ (E * Real.exp ((ν - tipLambda).re * q.re) *
          ((C * Real.exp 1) * Real.exp (-q.re / 2))) / K := by
        exact div_le_div₀ (by positivity) (mul_le_mul hE (hflat_base q hq).2
          (norm_nonneg _) (by positivity)) hK hden
      _ = A * Real.exp (((ν - tipLambda).re - 1/2) * q.re) := by
        dsimp only [A]
        rw [show ((ν - tipLambda).re - 1/2) * q.re =
          (ν - tipLambda).re * q.re + -q.re / 2 by ring, Real.exp_add]
        ring
      _ < A * (ε / A) := by
        apply mul_lt_mul_of_pos_left _ hA
        apply (Real.lt_log_iff_exp_lt (div_pos hε hA)).mp
        linarith [(lt_div_iff₀ htK).mp hqb]
      _ = ε := by field_simp
  obtain ⟨G,hG,hG₀,b,hba,hGb⟩ :=
    analytic_descent hD₁ hD₂ (by norm_num : (0:ℝ) < 1/2) hDδ hT hper hlim
  refine ⟨b, dslope G 0, analyticAt_dslope hG 0, ?_⟩
  intro q hq
  have hqa : q ∈ S := ⟨hq.1.trans hba,hq.2⟩
  have he := hGb q hqa hq.1
  have he' : stripExp D q * dslope G 0 (stripExp D q) = G (stripExp D q) := by
    simpa only [sub_zero,hG₀,smul_eq_mul] using sub_smul_dslope G 0 (stripExp D q)
  change stripExp D q * (f (d.flat q) / d.flatField q) = _ at he
  rw [← he'] at he
  have hdiv := mul_left_cancel₀ (exp_ne_zero _) he
  exact ⟨(hflat_base q hqa).1, ((div_eq_iff (hfield q hqa).2).mp hdiv).trans (mul_comm _ _)⟩

end TipForm
end
end FiniteJulia
