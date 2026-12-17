import FiniteJulia.Growth.InteriorGrowth
import FiniteJulia.Growth.ExteriorRate
import FiniteJulia.Coefficients.ExponentialEnvelope

/-! Unconditional bounds and radius continuity for the subsequential root
rates of the Julia circle maxima. -/

open Filter Metric Set Topology

namespace FiniteJulia

private theorem root_pow_cancel_pos {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) :
    (a ^ n) ^ ((n : ℝ)⁻¹) = a := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha, mul_inv_cancel₀ (by positivity), Real.rpow_one]

theorem juliaRoot_mono {r t : ℝ} (hrt : r ≤ t) (n : ℕ) :
    juliaRoot r n ≤ juliaRoot t n :=
  Real.rpow_le_rpow (circleMax_nonneg _ _) (circleMax_mono _ hrt) (by positivity)

theorem juliaRoot_outer {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) {n : ℕ} (hn : 0 < n) :
    juliaRoot t n ≤ (t / r) * juliaRoot r n := by
  have hb : 0 ≤ t / r := div_nonneg (hr.le.trans hrt) hr.le
  unfold juliaRoot
  refine (Real.rpow_le_rpow (circleMax_nonneg _ _)
    (circleMax_outer (juliaPoly_system n).1 hr hrt) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (pow_nonneg hb _) (circleMax_nonneg _ _), root_pow_cancel_pos hb hn]

theorem juliaRoot_bounded {r : ℝ} (hr : 0 ≤ r) (v : ℕ → ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (juliaRoot r ∘ v) ∧
      IsBoundedUnder (· ≥ ·) atTop (juliaRoot r ∘ v) := by
  let t := max 1 r
  have htr : r ≤ t := le_max_right _ _
  have ht : 1 ≤ t := le_max_left _ _
  have hbase : 0 < 1 + 2 * t := by linarith
  have hbd (n : ℕ) : juliaRoot r n ≤ 2 * (1 + 2 * t) := by
    cases n with
    | zero =>
      unfold juliaRoot
      simp
      linarith
    | succ n =>
      have hM : circleMax (juliaPoly (n + 1)) r ≤ (2 * (1 + 2 * t)) ^ (n + 1) := by
        apply Real.sSup_le _ (pow_nonneg (by positivity) _)
        rintro _ ⟨w, hw, rfl⟩
        have hwn : ‖w‖ ≤ t := (mem_sphere_zero_iff_norm.mp hw).trans_le htr
        have h2 : (2 : ℝ) ≤ 2 ^ (n + 1) := le_self_pow₀ (by norm_num) (by omega)
        calc
          _ ≤ 2 * (1 + 2 * t) ^ (n + 1) - 1 := norm_julia_binomial _ ht hwn
          _ ≤ 2 * (1 + 2 * t) ^ (n + 1) := sub_le_self _ zero_le_one
          _ ≤ _ := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hbase.le _)
      change circleMax (juliaPoly (n + 1)) r ^ _ ≤ _
      exact (Real.rpow_le_rpow (circleMax_nonneg _ _) hM (by positivity)).trans_eq
        (root_pow_cancel_pos (by positivity) (Nat.succ_pos n))
  refine ⟨⟨2 * (1 + 2 * t), ?_⟩, ⟨1, ?_⟩⟩
  · change ∀ᶠ n in atTop, juliaRoot r (v n) ≤ _
    exact Eventually.of_forall fun n => hbd (v n)
  · change ∀ᶠ n in atTop, 1 ≤ juliaRoot r (v n)
    exact Eventually.of_forall fun n => one_le_juliaRoot hr (v n)

/-- Every subsequence going to infinity has lower and upper root rates
strictly above one on the critical circle. -/
theorem juliaRoot_critical_rate {v : ℕ → ℕ} (hv : StrictMono v) :
    1 < liminf (juliaRoot R ∘ v) atTop ∧
      liminf (juliaRoot R ∘ v) atTop ≤ limsup (juliaRoot R ∘ v) atTop := by
  obtain ⟨hu, hd⟩ := juliaRoot_bounded (r := R) (norm_nonneg _) v
  obtain ⟨s, hs, hM⟩ := julia_critical_exponential
  have hlo : ∀ᶠ k in atTop, s ≤ (juliaRoot R ∘ v) k := by
    filter_upwards [hv.tendsto_atTop.eventually hM,
      hv.tendsto_atTop.eventually_gt_atTop (0 : ℕ)] with k hk hk'
    change s ≤ circleMax (juliaPoly (v k)) R ^ ((v k : ℝ)⁻¹)
    rw [← root_pow_cancel_pos (zero_le_one.trans hs.le) hk']
    exact Real.rpow_le_rpow (by positivity) hk.le (by positivity)
  exact ⟨hs.trans_le (le_liminf_of_le hu.isCobounded_flip hlo), liminf_le_limsup hu hd⟩

/-- The degree bound controls how both subsequential rates change with radius. -/
theorem juliaRoot_radius_bounds {v : ℕ → ℕ} (hv : StrictMono v)
    {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    (liminf (juliaRoot r ∘ v) atTop ≤ liminf (juliaRoot t ∘ v) atTop ∧
      liminf (juliaRoot t ∘ v) atTop ≤ (t / r) * liminf (juliaRoot r ∘ v) atTop) ∧
    (limsup (juliaRoot r ∘ v) atTop ≤ limsup (juliaRoot t ∘ v) atTop ∧
      limsup (juliaRoot t ∘ v) atTop ≤ (t / r) * limsup (juliaRoot r ∘ v) atTop) := by
  let f := juliaRoot r ∘ v
  let g := juliaRoot t ∘ v
  let b := t / r
  have hb : 0 < b := div_pos (hr.trans_le hrt) hr
  obtain ⟨fu, fd⟩ := juliaRoot_bounded hr.le v
  obtain ⟨gu, gd⟩ := juliaRoot_bounded (hr.le.trans hrt) v
  have hm : f ≤ᶠ[atTop] g := Eventually.of_forall fun n => juliaRoot_mono hrt (v n)
  have hcomp : g ≤ᶠ[atTop] (fun n => b * f n) :=
    (hv.tendsto_atTop.eventually_gt_atTop (0 : ℕ)).mono fun _ hn => juliaRoot_outer hr hrt hn
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun n => b * f n) := by
    obtain ⟨B, hB⟩ := fu
    exact ⟨b * B, hB.mono fun _ h => mul_le_mul_of_nonneg_left h hb.le⟩
  have hd : IsBoundedUnder (· ≥ ·) atTop (fun n => b * f n) := by
    obtain ⟨B, hB⟩ := fd
    exact ⟨b * B, hB.mono fun _ h => mul_le_mul_of_nonneg_left h hb.le⟩
  have hmono : Monotone (fun x : ℝ => b * x) := fun _ _ h => mul_le_mul_of_nonneg_left h hb.le
  have hcont (x : ℝ) : ContinuousAt (fun y : ℝ => b * y) x :=
    continuousAt_const.mul continuousAt_id
  have hi := hmono.map_liminf_of_continuousAt f (hcont _) fu.isCobounded_flip fd
  have hs := hmono.map_limsup_of_continuousAt f (hcont _) fu fd.isCobounded_flip
  exact ⟨⟨liminf_le_liminf hm fd gu.isCobounded_flip,
      (liminf_le_liminf hcomp gd hu.isCobounded_flip).trans_eq hi.symm⟩,
    ⟨limsup_le_limsup hm fd.isCobounded_flip gu,
      (limsup_le_limsup hcomp gd.isCobounded_flip hu).trans_eq hs.symm⟩⟩

private theorem continuousAt_rate_of_radius_bounds {F : ℝ → ℝ}
    (hF : ∀ {r t : ℝ}, 0 < r → r ≤ t → F r ≤ F t ∧ F t ≤ (t / r) * F r)
    {p : ℝ} (hp : 0 < p) : ContinuousAt F p := by
  have hdiv : ContinuousAt (fun r : ℝ => r / p) p := continuousAt_id.div_const _
  have he : Tendsto (fun r : ℝ => r / p) (𝓝 p) (𝓝 1) := by
    simpa only [div_self hp.ne'] using hdiv.tendsto
  have hlo : Tendsto (fun r : ℝ => min (r / p) 1 * F p) (𝓝 p) (𝓝 (F p)) := by
    simpa only [min_self, one_mul] using
      (he.min (tendsto_const_nhds (x := (1 : ℝ)))).mul_const (F p)
  have hhi : Tendsto (fun r : ℝ => max (r / p) 1 * F p) (𝓝 p) (𝓝 (F p)) := by
    simpa only [max_self, one_mul] using
      (he.max (tendsto_const_nhds (x := (1 : ℝ)))).mul_const (F p)
  have horder : ∀ᶠ r : ℝ in 𝓝 p, min (r / p) 1 * F p ≤ F r ∧
      F r ≤ max (r / p) 1 * F p := by
    filter_upwards [Ioi_mem_nhds hp] with r hr
    change 0 < r at hr
    rcases le_total r p with hrp | hpr
    · obtain ⟨hfr, hfp⟩ := hF hr hrp
      have hq : r / p ≤ 1 := (div_le_one hp).mpr hrp
      rw [min_eq_left hq, max_eq_right hq, one_mul]
      refine ⟨?_, hfr⟩
      calc
        r / p * F p ≤ r / p * (p / r * F r) :=
          mul_le_mul_of_nonneg_left hfp (div_nonneg hr.le hp.le)
        _ = F r := by field_simp
    · obtain ⟨hfp, hfr⟩ := hF hp hpr
      have hq : 1 ≤ r / p := (one_le_div hp).mpr hpr
      rw [min_eq_right hq, max_eq_left hq, one_mul]
      exact ⟨hfp, hfr⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (horder.mono fun _ h => h.1) (horder.mono fun _ h => h.2)

theorem continuousAt_juliaRoot_liminf {v : ℕ → ℕ} (hv : StrictMono v) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun t : ℝ => liminf (juliaRoot t ∘ v) atTop) r :=
  continuousAt_rate_of_radius_bounds (fun hr hrt => (juliaRoot_radius_bounds hv hr hrt).1) hr

theorem continuousAt_juliaRoot_limsup {v : ℕ → ℕ} (hv : StrictMono v) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun t : ℝ => limsup (juliaRoot t ∘ v) atTop) r :=
  continuousAt_rate_of_radius_bounds (fun hr hrt => (juliaRoot_radius_bounds hv hr hrt).2) hr

theorem juliaRoot_liminf_tendsto_critical {v : ℕ → ℕ} (hv : StrictMono v) :
    Tendsto (fun r : ℝ => liminf (juliaRoot r ∘ v) atTop) (𝓝[>] R)
      (𝓝 (liminf (juliaRoot R ∘ v) atTop)) :=
  (continuousAt_juliaRoot_liminf hv (zero_lt_one.trans upperFixedPoint_spec.one_lt)).tendsto
    |>.mono_left nhdsWithin_le_nhds

theorem juliaRoot_limsup_tendsto_critical {v : ℕ → ℕ} (hv : StrictMono v) :
    Tendsto (fun r : ℝ => limsup (juliaRoot r ∘ v) atTop) (𝓝[>] R)
      (𝓝 (limsup (juliaRoot R ∘ v) atTop)) :=
  (continuousAt_juliaRoot_limsup hv (zero_lt_one.trans upperFixedPoint_spec.one_lt)).tendsto
    |>.mono_left nhdsWithin_le_nhds

end FiniteJulia
