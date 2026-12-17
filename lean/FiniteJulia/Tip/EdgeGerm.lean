import FiniteJulia.Tip.LiveCore
import FiniteJulia.Tip.LimitGerm
import FiniteJulia.Tip.RegularLift
import FiniteJulia.Kneser.GlobalLift

/-! Ultrafilter limits of the normalized residual and exterior polynomial
near the disk and its regular welding arcs. -/

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

structure EdgeNormalization (l : Ultrafilter ℕ) (δ : ℝ) (Z X Y : ℂ → ℂ)
    (n : ℕ → ℕ) (B : ℕ → ℝ) : Prop where
  charts : LiftedCharts δ Z X Y
  regular : RegularLift δ X Y
  contact : ∀ w : ℂ, ‖w‖ = 1 → w ≠ weldingUnit δ → w ≠ conj (weldingUnit δ) →
    ChartContact (liveCore X) X Y w
  weight : ∀ i w, ‖w‖ ≤ 1 →
    ‖edgePoly δ w‖ * ‖juliaEval (n i) (X w) / (B i : ℂ)‖ ^ 2 ≤ 1 ∧
    ‖edgePoly δ w‖ * ‖juliaEval (n i) (exp (X w)) / (B i : ℂ)‖ ^ 2 ≤ 1
  vanishes : ∀ z ∈ liveCore X, GermBound l (fun i v => juliaEval (n i) v / (B i : ℂ)) z ∧
    Tendsto (fun i => juliaEval (n i) z / (B i : ℂ)) (l : Filter ℕ) (𝓝 0)

namespace EdgeNormalization
variable {l : Ultrafilter ℕ} {δ : ℝ} {Z X Y : ℂ → ℂ} {n : ℕ → ℕ} {B : ℕ → ℝ}
variable (h : EdgeNormalization l δ Z X Y n B)
include h

omit h in
private theorem analytic_image_open {F : ℂ → ℂ}
    (hF : ∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℂ F z ∧ deriv F z ≠ 0) :
    IsOpen (F '' ball (0 : ℂ) 1) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, hz, rfl⟩
  exact map_nhds_of_analytic_regular (hF z hz).1 (hF z hz).2
    (Filter.image_mem_map (isOpen_ball.mem_nhds hz))

theorem liveCore_open : IsOpen (liveCore X) := by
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

theorem inside_weight :
    ∃ C : ℝ, 0 < C ∧ ∀ i w, ‖w‖ ≤ 1 →
      ‖edgePoly δ w‖ * ‖edgeResidual X (n i) (B i) w‖ ^ 2 ≤ C := by
  obtain ⟨C, hC, hb⟩ := edge_residual_bound (δ := δ) h.charts.inside h.charts.zero
  exact ⟨C, hC, fun i => hb (n i) (B i) (h.weight i)⟩

theorem outside_weight (i : ℕ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖edgePoly δ w‖ * ‖edgeExterior Y (n i) (B i) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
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
  have hnorm (v : ℂ) : ‖juliaEval (n i) v / ((B i : ℂ) * z ^ n i)‖ =
      ‖juliaEval (n i) v / (B i : ℂ)‖ := by rw [norm_div, norm_mul, norm_pow, hz, one_pow,
    mul_one, norm_div]
  rw [edgeExterior, hnorm]
  rcases hcontact z hz hz₁ hz₂ with he | he
  · rw [he]
    exact (h.weight i z hz.le).1
  · rw [he]
    exact (h.weight i z hz.le).2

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

theorem interior_germ {b : ℂ} (hb : ‖b‖ < 1) :
    GermBound l (fun i => edgeResidual X (n i) (B i)) b := by
  obtain ⟨C, hC, hbound⟩ := h.inside_weight
  have hbu : b ≠ weldingUnit δ := fun he => hb.ne (he ▸ weldingUnit_norm δ)
  have hbu' : b ≠ conj (weldingUnit δ) :=
    fun he => hb.ne (he ▸ (norm_conj _).trans (weldingUnit_norm δ))
  obtain ⟨a, ha, hnear⟩ := edgePoly_lower hbu hbu'
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hnear.and (isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hb)))
  have hs : ball b r ⊆ ball (0 : ℂ) 1 := fun _ hw => (hball hw).2
  refine ⟨r, hr, Real.sqrt (C / a), Eventually.of_forall fun i => ⟨?_, ?_⟩⟩
  · exact (edgeResidual_diffCont h.charts.inside h.charts.zero (n i) (B i)).differentiableOn.mono hs
  · exact fun w hw => norm_le_of_weight ha hC.le (hball hw).1
      (hbound i w (mem_ball_zero_iff.mp (hs hw)).le)

theorem exterior_germ {b : ℂ} (hb : 1 < ‖b‖) :
    GermBound l (fun i => edgeExterior Y (n i) (B i)) b := by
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
    have hp : Differentiable ℂ (fun z => juliaEval (n i) z / (B i : ℂ)) := by
      unfold juliaEval
      fun_prop
    have he := ((hp (Y w)).comp w hY).fun_div (differentiableAt_id.pow (n i)) (pow_ne_zero _ hw0)
    simpa only [Function.comp_apply, edgeExterior, div_div, Pi.pow_apply, id_eq] using he.differentiableWithinAt
  · intro w hw
    obtain ⟨ha', h1, hc⟩ := hball hw
    exact norm_le_of_weight ha (sq_nonneg _) ha'
      ((h.outside_weight i h1.le).trans (pow_le_pow_left₀ (norm_nonneg _) hc 2))

omit h in
private theorem residual_minus_eq {w : ℂ} {i : ℕ} (hw : w ≠ 0) (hm : Y w = X w) :
    edgeResidual X (n i) (B i) w =
      exp (-X w) * ((juliaEval (n i) (exp (X w)) / (B i : ℂ)) / w ^ n i) -
        edgeExterior Y (n i) (B i) w := by
  rw [edgeResidual_eq hw, edgeExterior, residual, hm, sub_div, mul_div_assoc, div_div]
  rw [div_div]

omit h in
private theorem residual_plus_eq {w : ℂ} {i : ℕ} (hw : w ≠ 0) (hm : Y w = exp (X w)) :
    edgeResidual X (n i) (B i) w =
      exp (-X w) * edgeExterior Y (n i) (B i) w -
        (juliaEval (n i) (X w) / (B i : ℂ)) / w ^ n i := by
  rw [edgeResidual_eq hw, edgeExterior, residual, hm, sub_div, mul_div_assoc, div_div]

private theorem seam_bound
    {b : ℂ} {Q : ℂ → ℂ} (hQ : ContinuousAt Q b) (hQb : Q b ∈ liveCore X)
    (hb : ‖b‖ = 1) (hb₁ : b ≠ weldingUnit δ) (hb₂ : b ≠ conj (weldingUnit δ))
    (he : ∀ᶠ w in 𝓝 b, 1 ≤ ‖w‖ → ∀ i,
      ‖edgeResidual X (n i) (B i) w‖ ≤
        (‖exp (-X w)‖ + 1) *
          (‖edgeExterior Y (n i) (B i) w‖ + ‖juliaEval (n i) (Q w) / (B i : ℂ)‖)) :
    GermBound l (fun i => edgeResidual X (n i) (B i)) b := by
  obtain ⟨C, hC, hinside⟩ := h.inside_weight
  obtain ⟨a, ha, hnear⟩ := edgePoly_lower hb₁ hb₂
  obtain ⟨rQ, hrQ, CQ, hCQ⟩ := (h.vanishes (Q b) hQb).1
  let aX := ‖exp (-X b)‖ + 1
  let aY := ‖b‖ + 1
  have haX : 0 ≤ aX + 1 := by dsimp [aX]; positivity
  have hQnear := hQ.eventually_mem (ball_mem_nhds (Q b) hrQ)
  have hX := (h.regular.xin b hb.le hb₁ hb₂).1
  have hXnear : ∀ᶠ w in 𝓝 b, ‖exp (-X w)‖ ≤ aX :=
    hX.continuousAt.neg.cexp.norm.eventually (ge_mem_nhds (lt_add_one _))
  have hYnear : ∀ᶠ w : ℂ in 𝓝 b, ‖w‖ ≤ aY :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_add_one _))
  have hnz : ∀ᶠ w : ℂ in 𝓝 b, w ≠ 0 := isOpen_ne.mem_nhds (norm_ne_zero_iff.mp (hb.trans_ne one_ne_zero))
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

theorem boundary_germ {b : ℂ} (hb : ‖b‖ = 1)
    (hb₁ : b ≠ weldingUnit δ) (hb₂ : b ≠ conj (weldingUnit δ)) :
    GermBound l (fun i => edgeResidual X (n i) (B i)) b := by
  have hc := h.contact b hb hb₁ hb₂
  have hdiv (i : ℕ) (w z : ℂ) (hw : 1 ≤ ‖w‖) :
      ‖(juliaEval (n i) z / (B i : ℂ)) / w ^ n i‖ ≤ ‖juliaEval (n i) z / (B i : ℂ)‖ := by
    rw [norm_div, norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ hw)
  rcases hc.2 with ⟨hm, hq⟩ | ⟨hm, hq⟩
  · apply h.seam_bound (Q := fun w => exp (X w)) hc.1.continuousAt.cexp hq hb hb₁ hb₂
    filter_upwards [hm] with w hm hwn i
    rw [residual_minus_eq (norm_pos_iff.mp (zero_lt_one.trans_le hwn)) (hm hwn)]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have hle := mul_le_mul_of_nonneg_left (hdiv i w (exp (X w)) hwn) (norm_nonneg (exp (-X w)))
    nlinarith only [hle, norm_nonneg (exp (-X w)), norm_nonneg (edgeExterior Y (n i) (B i) w),
      mul_nonneg (norm_nonneg (exp (-X w))) (norm_nonneg (edgeExterior Y (n i) (B i) w)),
      norm_nonneg (juliaEval (n i) (exp (X w)) / (B i : ℂ))]
  · apply h.seam_bound (Q := X) hc.1.continuousAt hq hb hb₁ hb₂
    filter_upwards [hm] with w hm hwn i
    rw [residual_plus_eq (norm_pos_iff.mp (zero_lt_one.trans_le hwn)) (hm hwn)]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have hle := hdiv i w (X w) hwn
    nlinarith only [hle, norm_nonneg (edgeExterior Y (n i) (B i) w),
      mul_nonneg (norm_nonneg (exp (-X w))) (norm_nonneg (juliaEval (n i) (X w) / (B i : ℂ)))]

theorem closed_disk_germ {b : ℂ} (hb : ‖b‖ ≤ 1)
    (hb₁ : b ≠ weldingUnit δ) (hb₂ : b ≠ conj (weldingUnit δ)) :
    GermBound l (fun i => edgeResidual X (n i) (B i)) b := by
  rcases lt_or_eq_of_le hb with hi | he
  · exact h.interior_germ hi
  · exact h.boundary_germ he hb₁ hb₂

private theorem companion_tendsto {b : ℂ} {Q : ℂ → ℂ}
    (hQ : ContinuousAt Q b) (hQb : Q b ∈ liveCore X) {z : ℕ → ℂ}
    (hz : Tendsto z (l : Filter ℕ) (𝓝 b)) (hout : ∀ᶠ i in (l : Filter ℕ), 1 ≤ ‖z i‖) :
    Tendsto (fun i => (juliaEval (n i) (Q (z i)) / (B i : ℂ)) / (z i) ^ n i)
      (l : Filter ℕ) (𝓝 0) := by
  obtain ⟨hg, ht⟩ := h.vanishes (Q b) hQb
  have he := (hg.tendsto_const).limUnder_eq.symm.trans ht.limUnder_eq
  have hq := hg.tendsto (hQ.tendsto.comp hz)
  rw [he] at hq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hq ε hε, hout] with i hi hw
  rw [dist_zero_right, norm_div, norm_pow]
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ hw)).trans_lt (by simpa only [dist_zero_right] using hi)

theorem exterior_tendsto_minus {b : ℂ} {z : ℕ → ℂ}
    (hg : GermBound l (fun i => edgeResidual X (n i) (B i)) b)
    (hx : ContinuousAt X b) (hcore : exp (X b) ∈ liveCore X)
    (hz : Tendsto z (l : Filter ℕ) (𝓝 b)) (hout : ∀ᶠ i in (l : Filter ℕ), 1 ≤ ‖z i‖)
    (hm : ∀ᶠ i in (l : Filter ℕ), Y (z i) = X (z i)) :
    Tendsto (fun i => edgeExterior Y (n i) (B i) (z i)) (l : Filter ℕ)
      (𝓝 (-germLim l (fun i => edgeResidual X (n i) (B i)) b)) := by
  have hf := (hx.tendsto.comp hz).neg.cexp
  have hh := (hf.mul (h.companion_tendsto (Q := fun w => exp (X w)) hx.cexp hcore hz hout)).sub
    (hg.tendsto hz)
  rw [mul_zero, zero_sub] at hh
  apply hh.congr'
  filter_upwards [hout, hm] with i hi he
  simp only [Function.comp_apply]
  rw [residual_minus_eq (norm_pos_iff.mp (zero_lt_one.trans_le hi)) he]
  ring

theorem exterior_tendsto_plus {b : ℂ} {z : ℕ → ℂ}
    (hg : GermBound l (fun i => edgeResidual X (n i) (B i)) b)
    (hx : ContinuousAt X b) (hcore : X b ∈ liveCore X)
    (hz : Tendsto z (l : Filter ℕ) (𝓝 b)) (hout : ∀ᶠ i in (l : Filter ℕ), 1 ≤ ‖z i‖)
    (hm : ∀ᶠ i in (l : Filter ℕ), Y (z i) = exp (X (z i))) :
    Tendsto (fun i => edgeExterior Y (n i) (B i) (z i)) (l : Filter ℕ)
      (𝓝 (exp (X b) * germLim l (fun i => edgeResidual X (n i) (B i)) b)) := by
  have hf := (hx.tendsto.comp hz).cexp
  have hh := hf.mul ((hg.tendsto hz).add (h.companion_tendsto (Q := X) hx hcore hz hout))
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [hout, hm] with i hi he
  simp only [Function.comp_apply]
  rw [residual_plus_eq (norm_pos_iff.mp (zero_lt_one.trans_le hi)) he, sub_add_cancel, ← mul_assoc,
    ← exp_add, add_neg_cancel, exp_zero, one_mul]

end EdgeNormalization
end FiniteJulia
