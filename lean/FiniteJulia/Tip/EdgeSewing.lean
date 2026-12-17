import FiniteJulia.Tip.EdgeGerm
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Sewing the two limiting squared quotients across the regular welding
arcs, with removable singularities at the two tips. -/

open Asymptotics Bornology Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

noncomputable section

abbrev edgeD (l : Ultrafilter ℕ) (X : ℂ → ℂ) (n : ℕ → ℕ) (B : ℕ → ℝ) :=
  germLim l (fun i => edgeResidual X (n i) (B i))

abbrev edgeH (l : Ultrafilter ℕ) (Y : ℂ → ℂ) (n : ℕ → ℕ) (B : ℕ → ℝ) :=
  germLim l (fun i => edgeExterior Y (n i) (B i))

def edgeSquare (l : Ultrafilter ℕ) (X Y : ℂ → ℂ) (n : ℕ → ℕ) (B : ℕ → ℝ) (w : ℂ) : ℂ :=
  if ‖w‖ ≤ 1 then (edgeD l X n B w / deriv X w) ^ 2
  else (edgeH l Y n B w / deriv Y w) ^ 2

namespace EdgeNormalization
variable {l : Ultrafilter ℕ} {δ : ℝ} {Z X Y : ℂ → ℂ} {n : ℕ → ℕ} {B : ℕ → ℝ}
variable (h : EdgeNormalization l δ Z X Y n B)
include h

private theorem tips_distinct : weldingUnit δ ≠ conj (weldingUnit δ) := by
  have hi : 0 < (weldingUnit δ).im := by
    rw [weldingUnit_im]
    exact Real.sin_pos_of_pos_of_lt_pi h.charts.lift.pos h.charts.lift.lt
  intro he
  have hh := congrArg Complex.im he
  rw [conj_im] at hh
  linarith

theorem edgeRatio_eventually_minus {b : ℂ} (hx : AnalyticAt ℂ X b)
    (hd : GermBound l (fun i => edgeResidual X (n i) (B i)) b)
    (hm : ∀ᶠ w in 𝓝 b, 1 ≤ ‖w‖ → Y w = X w) (hcore : exp (X b) ∈ liveCore X) :
    ∀ᶠ w in 𝓝 b, 1 < ‖w‖ →
      edgeH l Y n B w / deriv Y w = -(edgeD l X n B w / deriv X w) := by
  have hc := hx.continuousAt.cexp.eventually_mem (h.liveCore_open.mem_nhds hcore)
  filter_upwards [hx.eventually_analyticAt, hd.eventually, hc, hm, hm.eventually_nhds]
    with w hwX hwD hwc hwm hw' hw₁
  have hy := h.exterior_tendsto_minus (z := fun _ => w) hwD hwX.continuousAt hwc
    tendsto_const_nhds (Eventually.of_forall (fun _ => hw₁.le))
    (Eventually.of_forall (fun _ => hwm hw₁.le))
  have hH : edgeH l Y n B w = -edgeD l X n B w :=
    tendsto_nhds_unique (h.exterior_germ hw₁).tendsto_const hy
  have hY : Y =ᶠ[𝓝 w] X := by
    filter_upwards [hw', continuous_norm.continuousAt.eventually (lt_mem_nhds hw₁)] with z hz hz'
    exact hz hz'.le
  rw [hH, hY.deriv_eq, neg_div]

theorem edgeRatio_eventually_plus {b : ℂ} (hx : AnalyticAt ℂ X b)
    (hd : GermBound l (fun i => edgeResidual X (n i) (B i)) b)
    (hm : ∀ᶠ w in 𝓝 b, 1 ≤ ‖w‖ → Y w = exp (X w)) (hcore : X b ∈ liveCore X) :
    ∀ᶠ w in 𝓝 b, 1 < ‖w‖ →
      edgeH l Y n B w / deriv Y w = edgeD l X n B w / deriv X w := by
  have hc := hx.continuousAt.eventually_mem (h.liveCore_open.mem_nhds hcore)
  filter_upwards [hx.eventually_analyticAt, hd.eventually, hc, hm, hm.eventually_nhds]
    with w hwX hwD hwc hwm hw' hw₁
  have hy := h.exterior_tendsto_plus (z := fun _ => w) hwD hwX.continuousAt hwc
    tendsto_const_nhds (Eventually.of_forall (fun _ => hw₁.le))
    (Eventually.of_forall (fun _ => hwm hw₁.le))
  have hH : edgeH l Y n B w = exp (X w) * edgeD l X n B w :=
    tendsto_nhds_unique (h.exterior_germ hw₁).tendsto_const hy
  have hY : Y =ᶠ[𝓝 w] fun z => exp (X z) := by
    filter_upwards [hw', continuous_norm.continuousAt.eventually (lt_mem_nhds hw₁)] with z hz hz'
    exact hz hz'.le
  have hY' : deriv Y w = exp (X w) * deriv X w :=
    hY.deriv_eq.trans ((Complex.hasDerivAt_exp (X w)).comp w hwX.differentiableAt.hasDerivAt).deriv
  rw [hH, hY', mul_div_mul_left _ _ (exp_ne_zero _)]

private theorem edgeSquare_boundary {b : ℂ} (hb : ‖b‖ = 1)
    (hb₁ : b ≠ weldingUnit δ) (hb₂ : b ≠ conj (weldingUnit δ)) :
    AnalyticAt ℂ (edgeSquare l X Y n B) b := by
  have hx := h.regular.xin b hb.le hb₁ hb₂
  have hd := h.boundary_germ hb hb₁ hb₂
  apply (((hd.analyticAt).fun_div hx.1.deriv hx.2).pow 2).congr
  rcases (h.contact b hb hb₁ hb₂).2 with ⟨hm, hcore⟩ | ⟨hm, hcore⟩
  · filter_upwards [h.edgeRatio_eventually_minus hx.1 hd hm hcore] with w hw
    change (edgeD l X n B w / deriv X w) ^ 2 = edgeSquare l X Y n B w
    by_cases hwi : ‖w‖ ≤ 1
    · exact (if_pos hwi).symm
    rw [edgeSquare, if_neg hwi, hw (lt_of_not_ge hwi), neg_sq]
  · filter_upwards [h.edgeRatio_eventually_plus hx.1 hd hm hcore] with w hw
    change (edgeD l X n B w / deriv X w) ^ 2 = edgeSquare l X Y n B w
    by_cases hwi : ‖w‖ ≤ 1
    · exact (if_pos hwi).symm
    rw [edgeSquare, if_neg hwi, hw (lt_of_not_ge hwi)]

theorem edgeSquare_analyticAt {w : ℂ}
    (hw₁ : w ≠ weldingUnit δ) (hw₂ : w ≠ conj (weldingUnit δ)) :
    AnalyticAt ℂ (edgeSquare l X Y n B) w := by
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
      ‖edgePoly δ w * edgeSquare l X Y n B w‖ ≤ C * ‖(deriv X w)⁻¹‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := h.inside_weight
  refine ⟨C, hC, fun w hw hw₁ hw₂ => ?_⟩
  have ht := (h.closed_disk_germ hw hw₁ hw₂).tendsto_const.norm.pow 2
  have hb' : ‖edgePoly δ w‖ * ‖edgeD l X n B w‖ ^ 2 ≤ C :=
    le_of_tendsto (ht.const_mul ‖edgePoly δ w‖) (Eventually.of_forall (fun i => hb i w hw))
  rw [edgeSquare, if_pos hw, norm_mul, norm_pow, div_eq_mul_inv, norm_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb' (sq_nonneg _)

private theorem weighted_edgeSquare_outer {w : ℂ} (hw : 1 < ‖w‖) :
    ‖edgePoly δ w * edgeSquare l X Y n B w‖ ≤ ‖w‖ ^ 2 * ‖(deriv Y w)⁻¹‖ ^ 2 := by
  have ht := (h.exterior_germ hw).tendsto_const.norm.pow 2
  have hb' : ‖edgePoly δ w‖ * ‖edgeH l Y n B w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    le_of_tendsto (ht.const_mul ‖edgePoly δ w‖)
      (Eventually.of_forall (fun i => h.outside_weight i hw.le))
  rw [edgeSquare, if_neg hw.not_ge, norm_mul, norm_pow, div_eq_mul_inv, norm_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb' (sq_nonneg _)

private theorem weighted_edgeSquare_tip {p p' : ℂ}
    (hp : p ∈ ({weldingUnit δ, conj (weldingUnit δ)} : Set ℂ))
    (hpp' : p ≠ p') (hpair : ∀ w : ℂ, w ≠ p → w ≠ p' →
      w ≠ weldingUnit δ ∧ w ≠ conj (weldingUnit δ)) :
    Tendsto (fun w => edgePoly δ w * edgeSquare l X Y n B w) (𝓝[≠] p) (𝓝 0) := by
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
    AnalyticAt ℂ (Function.update (edgeSquare l X Y n B) p
      (limUnder (𝓝[≠] p) (edgeSquare l X Y n B))) p := by
  let Q := edgeSquare l X Y n B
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
    ∃ C : ℝ, ∀ᶠ w : ℂ in cobounded ℂ, ‖edgeSquare l X Y n B w‖ ≤ C := by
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

/-- The two squared ratios are restrictions of the same constant entire
function after filling the two removable singularities. -/
theorem squared_ratio_constant :
    ∃ c : ℂ,
      (∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ weldingUnit δ → w ≠ conj (weldingUnit δ) →
        (edgeD l X n B w / deriv X w)^2 = c) ∧
      (∀ w : ℂ, 1 < ‖w‖ → (edgeH l Y n B w / deriv Y w)^2 = c) := by
  let u := weldingUnit δ
  let v := conj u
  let Q := edgeSquare l X Y n B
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

end EdgeNormalization
end
end FiniteJulia
