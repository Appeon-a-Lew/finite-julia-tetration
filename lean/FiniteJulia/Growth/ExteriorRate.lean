import FiniteJulia.Growth.ExteriorGrowth
import Mathlib.Topology.Order.LiminfLimsup

/-! Quantitative bounds on the exponential rates of the Julia circle maxima. -/

open Filter Metric Set Topology

namespace FiniteJulia

/-- The real `n`th root of the circle maximum of the `n`th Julia polynomial. -/
noncomputable def juliaRoot (r : ℝ) (n : ℕ) : ℝ :=
  circleMax (juliaPoly n) r ^ ((n : ℝ)⁻¹)

private theorem critRadius_pos : 0 < R := zero_lt_one.trans upperFixedPoint_spec.one_lt

theorem one_le_juliaRoot {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 1 ≤ juliaRoot r n := by
  have hB := norm_eval_le_circleMax (juliaPoly n) (z := 0) (by simpa using hr)
  rw [(juliaPoly_system n).2.1, norm_one] at hB
  exact Real.one_le_rpow hB (by positivity)

private theorem root_pow_cancel {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n) :
    (s ^ n) ^ ((n : ℝ)⁻¹) = s := by
  rw [← Real.rpow_natCast s n, ← Real.rpow_mul hs, mul_inv_cancel₀ (by positivity), Real.rpow_one]

private theorem juliaRoot_upper_bound {v : ℕ → ℕ} (hv : StrictMono v)
    (hs : SlowOn v (juliaEval ∘ v) (closedBall 0 R)) {r s : ℝ} (hr : R ≤ r) (hs₁ : 1 < s) :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 ((r / R) * s)) ∧ (juliaRoot r ∘ v) ≤ᶠ[atTop] g := by
  obtain ⟨C, hC, hb⟩ := hs s hs₁
  have hrpos : 0 < r := critRadius_pos.trans_le hr
  have hspos : 0 < s := zero_lt_one.trans hs₁
  let a := (r / R) * s
  have ha : 0 < a := mul_pos (div_pos hrpos critRadius_pos) hspos
  have hM (k : ℕ) : circleMax (juliaPoly (v k)) r ≤ C * a ^ v k := by
    apply Real.sSup_le
    · rintro _ ⟨z, hz, rfl⟩
      have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
      have hg := polynomial_growth_exterior (juliaPoly_system (v k)).1 critRadius_pos
        (fun w hw => hb k w (mem_closedBall_zero_iff.mpr hw)) (hzr.symm ▸ hr)
      rw [hzr] at hg
      exact hg.trans_eq (by dsimp [a]; rw [mul_pow]; ring)
    · positivity
  let g (k : ℕ) := C ^ (↑(v k) : ℝ)⁻¹ * a
  have hu : Tendsto (fun k => (↑(v k) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hv.tendsto_atTop
  have hcu := (Real.continuous_exp.continuousAt.tendsto.comp (hu.const_mul (Real.log C))).mul_const a
  have hgt : Tendsto g atTop (𝓝 a) := by
    simpa only [g, Real.rpow_def_of_pos hC, Function.comp_apply, mul_zero, Real.exp_zero, one_mul] using hcu
  refine ⟨g, hgt, ?_⟩
  filter_upwards [hv.tendsto_atTop.eventually_gt_atTop (0 : ℕ)] with k hk
  change juliaRoot r (v k) ≤ g k
  unfold juliaRoot
  refine (Real.rpow_le_rpow (circleMax_nonneg _ _) (hM k) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hC.le (pow_nonneg ha.le _), root_pow_cancel ha.le hk]

private theorem juliaRoot_slow_limits {v : ℕ → ℕ} (hv : StrictMono v)
    (hs : SlowOn v (juliaEval ∘ v) (closedBall 0 R)) {r : ℝ} (hr : R ≤ r) :
    let f := juliaRoot r ∘ v;
    IsBoundedUnder (· ≤ ·) atTop f ∧ IsBoundedUnder (· ≥ ·) atTop f ∧
      1 ≤ liminf f atTop ∧ limsup f atTop ≤ r / R := by
  let f := juliaRoot r ∘ v
  have hlo : ∀ᶠ k in atTop, 1 ≤ f k := Eventually.of_forall fun k =>
    one_le_juliaRoot (critRadius_pos.le.trans hr) (v k)
  have hdown : IsBoundedUnder (· ≥ ·) atTop f := ⟨1, hlo⟩
  obtain ⟨g, hg, hfg⟩ := juliaRoot_upper_bound hv hs hr (s := 2) (by norm_num)
  have hup : IsBoundedUnder (· ≤ ·) atTop f := by
    obtain ⟨A, hA⟩ := hg.isBoundedUnder_le
    exact ⟨A, hfg.trans hA⟩
  refine ⟨hup, hdown, le_liminf_of_le hup.isCobounded_flip hlo, ?_⟩
  have hbound (s : ℝ) (hs₁ : 1 < s) : limsup f atTop ≤ (r / R) * s := by
    obtain ⟨g, hg, hfg⟩ := juliaRoot_upper_bound hv hs hr hs₁
    exact (limsup_le_limsup hfg hdown.isCobounded_flip hg.isBoundedUnder_le).trans_eq hg.limsup_eq
  have hrpos : 0 < r / R := div_pos (critRadius_pos.trans_le hr) critRadius_pos
  apply le_of_not_gt
  intro hlt
  have hq : (1 : ℝ) < limsup f atTop / (r / R) := (lt_div_iff₀ hrpos).mpr (by rwa [one_mul])
  obtain ⟨s, hs₁, hs₂⟩ := exists_between hq
  have hlt' := (lt_div_iff₀ hrpos).mp hs₂
  rw [mul_comm s] at hlt'
  exact hlt'.not_ge (hbound s hs₁)

/-- A slow critical subsequence has exterior root rates strictly above one
and bounded above by the exterior-to-critical radius ratio. -/
theorem juliaRoot_exterior_rate {v : ℕ → ℕ} (hv : StrictMono v)
    (hs : SlowOn v (juliaEval ∘ v) (closedBall 0 R)) {r : ℝ} (hr : R < r) :
    1 < liminf (juliaRoot r ∘ v) atTop ∧
      liminf (juliaRoot r ∘ v) atTop ≤ limsup (juliaRoot r ∘ v) atTop ∧
      limsup (juliaRoot r ∘ v) atTop ≤ r / R := by
  obtain ⟨hup, hdown, _, hu⟩ := juliaRoot_slow_limits hv hs hr.le
  obtain ⟨s, hs₁, hM⟩ := julia_circleMax_exponential hr
  have hlo : ∀ᶠ k in atTop, s ≤ (juliaRoot r ∘ v) k := by
    filter_upwards [hv.tendsto_atTop.eventually hM, hv.tendsto_atTop.eventually_gt_atTop (0 : ℕ)]
      with k hk hkpos
    change s ≤ circleMax (juliaPoly (v k)) r ^ ((v k : ℝ)⁻¹)
    rw [← root_pow_cancel (zero_lt_one.trans hs₁).le hkpos]
    exact Real.rpow_le_rpow (by positivity) hk.le (by positivity)
  exact ⟨hs₁.trans_le (le_liminf_of_le hup.isCobounded_flip hlo), liminf_le_limsup hup hdown, hu⟩

/-- On a slow critical subsequence, the critical-circle roots tend to one. -/
theorem juliaRoot_critical_tendsto {v : ℕ → ℕ} (hv : StrictMono v)
    (hs : SlowOn v (juliaEval ∘ v) (closedBall 0 R)) :
    Tendsto (juliaRoot R ∘ v) atTop (𝓝 1) := by
  obtain ⟨hup, hdown, hl, hu⟩ := juliaRoot_slow_limits hv hs (r := R) le_rfl
  exact tendsto_of_le_liminf_of_limsup_le hl (by simpa only [div_self critRadius_pos.ne'] using hu) hup hdown

private theorem radius_ratio_tendsto : Tendsto (fun r : ℝ => r / R) (𝓝[>] R) (𝓝 1) := by
  have hc : ContinuousAt (fun r : ℝ => r / R) R := continuousAt_id.div_const R
  simpa only [div_self critRadius_pos.ne'] using
    hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi R))

/-- The exterior lower root rate tends to one as the radius decreases to the critical radius. -/
theorem juliaRoot_liminf_tendsto_radius {v : ℕ → ℕ} (hv : StrictMono v)
    (hs : SlowOn v (juliaEval ∘ v) (closedBall 0 R)) :
    Tendsto (fun r : ℝ => liminf (juliaRoot r ∘ v) atTop) (𝓝[>] R) (𝓝 1) := by
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] R, R < r := self_mem_nhdsWithin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds radius_ratio_tendsto
  · exact hnear.mono fun r hr => (juliaRoot_exterior_rate hv hs hr).1.le
  · exact hnear.mono fun r hr =>
      (juliaRoot_exterior_rate hv hs hr).2.1.trans (juliaRoot_exterior_rate hv hs hr).2.2

/-- The exterior upper root rate tends to one as the radius decreases to the critical radius. -/
theorem juliaRoot_limsup_tendsto_radius {v : ℕ → ℕ} (hv : StrictMono v)
    (hs : SlowOn v (juliaEval ∘ v) (closedBall 0 R)) :
    Tendsto (fun r : ℝ => limsup (juliaRoot r ∘ v) atTop) (𝓝[>] R) (𝓝 1) := by
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] R, R < r := self_mem_nhdsWithin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds radius_ratio_tendsto
  · exact hnear.mono fun r hr =>
      (juliaRoot_exterior_rate hv hs hr).1.le.trans (juliaRoot_exterior_rate hv hs hr).2.1
  · exact hnear.mono fun r hr => (juliaRoot_exterior_rate hv hs hr).2.2

end FiniteJulia
