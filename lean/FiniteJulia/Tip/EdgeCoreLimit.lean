import FiniteJulia.Tip.EdgeGerm

/-! The weighted normalization gives analytic ultrafilter germs on the open
core, and the residual vanishes on its interior-chart image. -/

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

private theorem edge_image_germ {l : Ultrafilter ℕ} {δ : ℝ} {G : ℂ → ℂ}
    {f : ℕ → ℂ → ℂ} (hf : ∀ i, Differentiable ℂ (f i))
    (hb : ∀ i w, ‖w‖ ≤ 1 → ‖edgePoly δ w‖ * ‖f i (G w)‖ ^ 2 ≤ 1)
    {w : ℂ} (hw : ‖w‖ < 1) (hG : AnalyticAt ℂ G w) (hG' : deriv G w ≠ 0) :
    GermBound l f (G w) := by
  have hw₁ : w ≠ weldingUnit δ := fun he => hw.ne (he ▸ weldingUnit_norm δ)
  have hw₂ : w ≠ conj (weldingUnit δ) :=
    fun he => hw.ne (he ▸ (norm_conj _).trans (weldingUnit_norm δ))
  let a := ‖edgePoly δ w‖ / 2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr (edgePoly_ne_zero hw₁ hw₂))
  have hnear : ∀ᶠ u in 𝓝 w, a ≤ ‖edgePoly δ u‖ :=
    (analyticAt_edgePoly δ w).continuousAt.norm.eventually (le_mem_nhds
      (half_lt_self (norm_pos_iff.mpr (edgePoly_ne_zero hw₁ hw₂))))
  have hnear' : ∀ᶠ u : ℂ in 𝓝 w, ‖u‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds hw)
  let U := {u : ℂ | a ≤ ‖edgePoly δ u‖ ∧ ‖u‖ < 1}
  have hU : U ∈ 𝓝 w := hnear.and hnear'
  have himage : G '' U ∈ 𝓝 (G w) :=
    map_nhds_of_analytic_regular hG hG' (Filter.image_mem_map hU)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp himage
  refine ⟨r, hr, Real.sqrt (1 / a), Eventually.of_forall fun i => ⟨(hf i).differentiableOn, ?_⟩⟩
  intro z hz
  obtain ⟨u, ⟨hu, hu'⟩, rfl⟩ := hsub hz
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (div_nonneg zero_le_one ha.le), le_div_iff₀ ha, mul_comm]
  exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans (hb i u hu'.le)

theorem core_germ_of_edge_weight {l : Ultrafilter ℕ} {δ : ℝ} {X Y : ℂ → ℂ}
    (hR : RegularLift δ X Y) {n : ℕ → ℕ} {B : ℕ → ℝ}
    (hb : ∀ i w, ‖w‖ ≤ 1 →
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (X w) / (B i : ℂ)‖ ^ 2 ≤ 1 ∧
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (exp (X w)) / (B i : ℂ)‖ ^ 2 ≤ 1) :
    ∀ z ∈ liveCore X, GermBound l (fun i v => juliaEval (n i) v / (B i : ℂ)) z := by
  let f (i : ℕ) (v : ℂ) := juliaEval (n i) v / (B i : ℂ)
  have hf (i : ℕ) : Differentiable ℂ (f i) := by
    unfold f juliaEval
    fun_prop
  have hX (w : ℂ) (hw : ‖w‖ < 1) : AnalyticAt ℂ X w ∧ deriv X w ≠ 0 :=
    hR.xin w hw.le (fun h => hw.ne (h ▸ weldingUnit_norm δ))
      (fun h => hw.ne (h ▸ (norm_conj _).trans (weldingUnit_norm δ)))
  rintro z (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
  · have hw' := mem_ball_zero_iff.mp hw
    exact edge_image_germ hf (fun i v hv => (hb i v hv).1) hw' (hX w hw').1 (hX w hw').2
  · have hw' := mem_ball_zero_iff.mp hw
    have hx := hX w hw'
    have hE : AnalyticAt ℂ (exp ∘ X) w := analyticAt_cexp.comp hx.1
    have he := (Complex.hasDerivAt_exp (X w)).comp w hx.1.differentiableAt.hasDerivAt
    have hE' : deriv (exp ∘ X) w ≠ 0 := he.deriv ▸ mul_ne_zero (exp_ne_zero _) hx.2
    exact edge_image_germ hf (fun i v hv => (hb i v hv).2) hw' hE hE'

theorem core_julia_of_edge_weight {l : Ultrafilter ℕ} {δ : ℝ} {X Y : ℂ → ℂ}
    (hR : RegularLift δ X Y) (hX : DiffContOnCl ℂ X (ball 0 1)) (hX₀ : X 0 = 0)
    {n : ℕ → ℕ} {B : ℕ → ℝ} (hn : Tendsto n (l : Filter ℕ) atTop)
    (hb : ∀ i w, ‖w‖ ≤ 1 →
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (X w) / (B i : ℂ)‖ ^ 2 ≤ 1 ∧
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (exp (X w)) / (B i : ℂ)‖ ^ 2 ≤ 1) :
    let F := germLim l (fun i v => juliaEval (n i) v / (B i : ℂ))
    ∀ z ∈ X '' ball (0 : ℂ) 1, residual F z = 0 := by
  intro F z hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' := mem_ball_zero_iff.mp hw
  have hx := core_germ_of_edge_weight (l := l) hR hb (X w) (Or.inl ⟨w, hw, rfl⟩)
  have he := core_germ_of_edge_weight (l := l) hR hb (exp (X w)) (Or.inr ⟨w, hw, rfl⟩)
  let p (i : ℕ) (v : ℂ) := juliaEval (n i) v / (B i : ℂ)
  have ht : Tendsto (fun i => residual (p i) (X w)) (l : Filter ℕ) (𝓝 (residual F (X w))) :=
    (he.tendsto_const.const_mul (exp (-X w))).sub hx.tendsto_const
  have hzero : Tendsto (fun i => residual (p i) (X w)) (l : Filter ℕ) (𝓝 0) := by
    by_cases hw0 : w = 0
    · subst w
      apply tendsto_const_nhds.congr'
      filter_upwards [hn.eventually_gt_atTop (0 : ℕ)] with i hi
      have hf := (juliaPoly_system (n i)).2.2.choose_spec.2.self_of_nhds
      rw [hX₀]
      change (0 : ℂ) = residual (p i) 0
      have hlin : residual (p i) 0 = residual (juliaPoly (n i)).eval 0 / (B i : ℂ) := by
        rw [residual, residual, sub_div, mul_div_assoc]
        rfl
      rw [hlin, hf, zero_pow hi.ne', zero_mul, zero_div]
    · obtain ⟨C, hC, hCbound⟩ := edge_residual_bound (δ := δ) hX hX₀
      have hw₁ : w ≠ weldingUnit δ := fun he => hw'.ne (he ▸ weldingUnit_norm δ)
      have hw₂ : w ≠ conj (weldingUnit δ) :=
        fun he => hw'.ne (he ▸ (norm_conj _).trans (weldingUnit_norm δ))
      have hne : 0 < ‖edgePoly δ w‖ := norm_pos_iff.mpr (edgePoly_ne_zero hw₁ hw₂)
      let A := Real.sqrt (C / ‖edgePoly δ w‖)
      have hA (i : ℕ) : ‖edgeResidual X (n i) (B i) w‖ ≤ A := by
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (div_nonneg hC.le hne.le), le_div_iff₀ hne, mul_comm]
        exact hCbound (n i) (B i) (hb i) w hw'.le
      have hbound (i : ℕ) : ‖residual (p i) (X w)‖ ≤ A * ‖w‖ ^ n i := by
        have h := hA i
        rw [edgeResidual_eq hw0, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hw0) _)] at h
        exact h
      have hzero' := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw').comp hn).const_mul A
      rw [mul_zero] at hzero'
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hzero'.eventually (gt_mem_nhds hε)] with i hi
      rw [dist_zero_right]
      exact (hbound i).trans_lt hi
  exact tendsto_nhds_unique ht hzero

end FiniteJulia
