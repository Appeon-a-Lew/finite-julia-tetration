import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Complex Filter Metric Set
open scoped Topology

namespace FiniteJulia
noncomputable section

def leftHalfStrip (L : ℂ) (r θ δ : ℝ) : Set ℂ :=
  {u | u.re < r ∧ θ < u.im ∧ u.im < θ + L.im + δ}

def stripFrequency (L : ℂ) : ℂ := 2 * (Real.pi : ℂ) * I / L

/-- The exponential coordinate for a horizontal strip with period `L`. -/
def stripExp (L u : ℂ) : ℂ := Complex.exp (stripFrequency L * u)

theorem isOpen_leftHalfStrip (L : ℂ) (r θ δ : ℝ) : IsOpen (leftHalfStrip L r θ δ) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

private theorem stripFrequency_mul {L : ℂ} (hL : L ≠ 0) :
    stripFrequency L * L = 2 * (Real.pi : ℂ) * I := div_mul_cancel₀ _ hL

private theorem stripFrequency_ne_zero {L : ℂ} (hL : L ≠ 0) : stripFrequency L ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero) hL

private theorem stripL_ne_zero {L : ℂ} (hb : 0 < L.im) : L ≠ 0 := by
  intro hL
  rw [hL, Complex.zero_im] at hb
  exact (lt_irrefl 0) hb

private theorem stripExp_add_int_mul {L : ℂ} (hL : L ≠ 0) (u : ℂ) (k : ℤ) :
    stripExp L (u + (k : ℂ) * L) = stripExp L u := by
  have h : stripFrequency L * (u + (k : ℂ) * L) =
      stripFrequency L * u + (k : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    rw [← stripFrequency_mul hL]
    ring
  rw [stripExp, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rfl

private theorem exists_strip_radius {L : ℂ} (ha : 0 < L.re) (hb : 0 < L.im)
    (s H : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ u : ℂ, u.im ≤ H → ‖stripExp L u‖ < ρ → u.re < s := by
  have hNs : 0 < Complex.normSq L := Complex.normSq_pos.mpr (stripL_ne_zero hb)
  have hκr : 0 < (stripFrequency L).re := by
    simpa [stripFrequency, Complex.div_re, Complex.mul_re, Complex.mul_im] using
      (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hb) hNs)
  have hκi : 0 < (stripFrequency L).im := by
    simpa [stripFrequency, Complex.div_im, Complex.mul_re, Complex.mul_im] using
      (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha) hNs)
  let q := (stripFrequency L).re * s - (stripFrequency L).im * H
  refine ⟨Real.exp q, Real.exp_pos _, ?_⟩
  intro u hu hρ
  have hi := mul_le_mul_of_nonneg_left hu hκi.le
  rw [stripExp, Complex.norm_exp, Real.exp_lt_exp, Complex.mul_re] at hρ
  by_contra! hr
  have hr' := mul_le_mul_of_nonneg_left hr hκr.le
  dsimp only [q] at hρ
  linarith

private theorem strip_lift_exists {L : ℂ} (hb : 0 < L.im) {r θ δ ρ : ℝ} (hδ : 0 < δ)
    (hρ : ∀ u : ℂ, u.im ≤ θ + L.im + δ → ‖stripExp L u‖ < ρ → u.re < r)
    {t : ℂ} (ht : t ≠ 0) (htρ : ‖t‖ < ρ) :
    ∃ u ∈ leftHalfStrip L r θ δ, stripExp L u = t := by
  have hL := stripL_ne_zero hb
  let u₀ := (stripFrequency L)⁻¹ * Complex.log t
  have hExp₀ : stripExp L u₀ = t := by
    change Complex.exp (stripFrequency L * ((stripFrequency L)⁻¹ * Complex.log t)) = t
    rw [← mul_assoc, mul_inv_cancel₀ (stripFrequency_ne_zero hL), one_mul,
      Complex.exp_log ht]
  let q := (θ + δ / 2 - u₀.im) / L.im
  let k := ⌈q⌉
  let u := u₀ + (k : ℂ) * L
  have huIm : u.im = u₀.im + (k : ℝ) * L.im := by
    simp [u, Complex.add_im, Complex.mul_im]
  have hlow := (div_le_iff₀ hb).mp (Int.le_ceil q)
  have hhigh := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one q) hb
  have hq : q * L.im = θ + δ / 2 - u₀.im := div_mul_cancel₀ _ hb.ne'
  rw [add_mul, hq, one_mul] at hhigh
  have hu₁ : θ < u.im := by rw [huIm]; dsimp [k, q] at *; linarith
  have hu₂ : u.im < θ + L.im + δ := by rw [huIm]; dsimp [k] at *; linarith
  have hExp : stripExp L u = t := (stripExp_add_int_mul hL u₀ k).trans hExp₀
  have hu₃ : u.re < r := hρ u hu₂.le (hExp.symm ▸ htρ)
  exact ⟨u, ⟨hu₃, hu₁, hu₂⟩, hExp⟩

private theorem strip_lifts_agree {L : ℂ} (hb : 0 < L.im) {r θ δ : ℝ} (hδb : δ < L.im)
    {F : ℂ → ℂ}
    (hper : ∀ u ∈ leftHalfStrip L r θ δ, u + L ∈ leftHalfStrip L r θ δ → F (u + L) = F u)
    {u v : ℂ} (hu : u ∈ leftHalfStrip L r θ δ) (hv : v ∈ leftHalfStrip L r θ δ)
    (hexp : stripExp L v = stripExp L u) : F v = F u := by
  have hL := stripL_ne_zero hb
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hvu : v = u + (k : ℂ) * L := by
    apply mul_left_cancel₀ (stripFrequency_ne_zero hL)
    rw [hk, ← stripFrequency_mul hL]
    ring
  have hIm := congrArg Complex.im hvu
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero] at hIm
  have hkl : (-2 : ℝ) < (k : ℝ) := by
    by_contra! hk₀
    have h := mul_le_mul_of_nonneg_right hk₀ hb.le
    linarith [hu.2.2, hv.2.1]
  have hku : (k : ℝ) < 2 := by
    by_contra! hk₀
    have h := mul_le_mul_of_nonneg_right hk₀ hb.le
    linarith [hu.2.1, hv.2.2]
  have hkl' : (-2 : ℤ) < k := by exact_mod_cast hkl
  have hku' : k < (2 : ℤ) := by exact_mod_cast hku
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk_cases with he | he | he
  · have hvu' : v + L = u := by rw [hvu, he]; push_cast; ring
    exact (by simpa only [hvu'] using hper v hv (hvu'.symm ▸ hu) : F u = F v).symm
  · have h : v = u := by simpa [he] using hvu
    rw [h]
  · have h : v = u + L := by simpa [he] using hvu
    exact h ▸ hper u hu (h ▸ hv)

/-- Small nonzero values of the exponential coordinate lift below any prescribed real part. -/
theorem strip_eventually_lift_below {L : ℂ} (ha : 0 < L.re) (hb : 0 < L.im)
    {r θ δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ u ∈ leftHalfStrip L r θ δ, u.re < s ∧ stripExp L u = t := by
  obtain ⟨ρ, hρ, hρbound⟩ := exists_strip_radius ha hb (min r s) (θ + L.im + δ)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hρ), self_mem_nhdsWithin]
    with t ht ht₀
  obtain ⟨u, hu, hexp⟩ := strip_lift_exists hb hδ hρbound ht₀ (mem_ball_zero_iff.mp ht)
  exact ⟨u, ⟨hu.1.trans_le (min_le_left _ _), hu.2⟩,
    hu.1.trans_le (min_le_right _ _), hexp⟩

private theorem strip_punctured_descent {L : ℂ} (ha : 0 < L.re) (hb : 0 < L.im)
    {r θ δ : ℝ} (hδ : 0 < δ) (hδb : δ < L.im) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (leftHalfStrip L r θ δ))
    (hper : ∀ u ∈ leftHalfStrip L r θ δ, u + L ∈ leftHalfStrip L r θ δ → F (u + L) = F u) :
    ∃ G : ℂ → ℂ, (∀ᶠ t in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ G t) ∧ G 0 = 0 ∧
      ∀ u ∈ leftHalfStrip L r θ δ, G (stripExp L u) = F u := by
  classical
  let U := leftHalfStrip L r θ δ
  let G : ℂ → ℂ := fun t =>
    if h : ∃ u ∈ U, stripExp L u = t then F h.choose else 0
  have hG {u : ℂ} (hu : u ∈ U) : G (stripExp L u) = F u := by
    have hex : ∃ w ∈ U, stripExp L w = stripExp L u := ⟨u, hu, rfl⟩
    simp only [G, dif_pos hex]
    exact strip_lifts_agree hb hδb hper hu hex.choose_spec.1 hex.choose_spec.2
  have hG₀ : G 0 = 0 := by
    have h : ¬ ∃ u ∈ U, stripExp L u = 0 := by
      rintro ⟨u, _, hu⟩
      exact Complex.exp_ne_zero _ hu
    simp only [G, dif_neg h]
  have hU := isOpen_leftHalfStrip L r θ δ
  have hL := stripL_ne_zero hb
  have hκ := stripFrequency_ne_zero hL
  have hGdiff : ∀ᶠ t in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ G t := by
    filter_upwards [strip_eventually_lift_below ha hb (r := r) (θ := θ) hδ r,
      self_mem_nhdsWithin] with t ⟨u, hu, _, hexp⟩ ht₀
    let q : ℂ → ℂ := fun z => u + (stripFrequency L)⁻¹ * Complex.log (z / t)
    have htSlit : t / t ∈ Complex.slitPlane := by rw [div_self ht₀]; exact Complex.one_mem_slitPlane
    have hq : DifferentiableAt ℂ q t :=
      (((differentiableAt_id.div_const t).clog htSlit).const_mul _).const_add u
    have hqt : q t = u := by simp [q, div_self ht₀]
    have hqU : q t ∈ U := hqt.symm ▸ hu
    have hFn : DifferentiableAt ℂ F (q t) := hF.differentiableAt (hU.mem_nhds hqU)
    apply (hFn.comp t hq).congr_of_eventuallyEq
    have hqu : ∀ᶠ z in 𝓝 t, q z ∈ U := hq.continuousAt.preimage_mem_nhds (hU.mem_nhds hqU)
    filter_upwards [hqu, isOpen_ne.mem_nhds ht₀] with z hzU hz₀
    have hqexp : stripExp L (q z) = z := by
      have heq : stripFrequency L * q z = stripFrequency L * u + Complex.log (z / t) := by
        change stripFrequency L * (u + (stripFrequency L)⁻¹ * Complex.log (z / t)) = _
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
      rw [stripExp, heq, Complex.exp_add, Complex.exp_log (div_ne_zero hz₀ ht₀)]
      change stripExp L u * (z / t) = z
      rw [hexp, mul_comm, div_mul_cancel₀ _ ht₀]
    exact (congrArg G hqexp.symm).trans (hG hzU)
  exact ⟨G, hGdiff, hG₀, fun _ hu => hG hu⟩

/-- A periodic holomorphic function that tends to zero at the left end descends to a holomorphic
germ at zero in the exponential coordinate. -/
theorem analytic_descent {L : ℂ} (ha : 0 < L.re) (hb : 0 < L.im)
    {r θ δ : ℝ} (hδ : 0 < δ) (hδb : δ < L.im) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (leftHalfStrip L r θ δ))
    (hper : ∀ u ∈ leftHalfStrip L r θ δ, u + L ∈ leftHalfStrip L r θ δ → F (u + L) = F u)
    (hlim : ∀ ε > 0, ∃ s : ℝ, ∀ u ∈ leftHalfStrip L r θ δ, u.re < s → ‖F u‖ < ε) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ ∃ r' < r,
      ∀ u ∈ leftHalfStrip L r θ δ, u.re < r' → F u = G (stripExp L u) := by
  obtain ⟨G, hGdiff, hG₀, hG⟩ := strip_punctured_descent ha hb hδ hδb hF hper
  have hGcont : ContinuousAt G 0 := by
    rw [← continuousWithinAt_compl_self]
    change Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 (G 0))
    rw [hG₀, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s, hs⟩ := hlim ε hε
    filter_upwards [strip_eventually_lift_below ha hb (r := r) (θ := θ) hδ s]
      with t ⟨u, hu, hus, hexp⟩
    rw [← hexp, hG u hu, dist_zero_right]
    exact hs u hu hus
  refine ⟨G, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hGdiff hGcont,
    hG₀, r - 1, sub_lt_self _ zero_lt_one, ?_⟩
  exact fun u hu _ => (hG u hu).symm

/-- Boundedness at the left end suffices for the descended function to extend holomorphically
across zero. -/
theorem analytic_descent_bounded {L : ℂ} (ha : 0 < L.re) (hb : 0 < L.im)
    {r θ δ : ℝ} (hδ : 0 < δ) (hδb : δ < L.im) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (leftHalfStrip L r θ δ))
    (hper : ∀ u ∈ leftHalfStrip L r θ δ, u + L ∈ leftHalfStrip L r θ δ → F (u + L) = F u)
    (hbnd : ∃ C : ℝ, ∃ s : ℝ, ∀ u ∈ leftHalfStrip L r θ δ, u.re < s → ‖F u‖ ≤ C) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∃ r' < r,
      ∀ u ∈ leftHalfStrip L r θ δ, u.re < r' → F u = G (stripExp L u) := by
  obtain ⟨G, hGdiff, hG₀, hG⟩ := strip_punctured_descent ha hb hδ hδb hF hper
  obtain ⟨C, s, hC⟩ := hbnd
  have hB : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) fun t => ‖G t - G 0‖ := by
    refine ⟨C, eventually_map.mpr ?_⟩
    filter_upwards [strip_eventually_lift_below ha hb (r := r) (θ := θ) hδ s]
      with t ⟨u, hu, hus, hexp⟩
    rw [← hexp, hG u hu, hG₀, sub_zero]
    exact hC u hu hus
  have ht := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hGdiff hB
  classical
  let G' := Function.update G 0 (limUnder (𝓝[≠] (0 : ℂ)) G)
  have hcont : ContinuousAt G' 0 := continuousAt_update_same.mpr ht
  have hdiff : ∀ᶠ t in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ G' t := by
    filter_upwards [hGdiff, self_mem_nhdsWithin] with t ht' ht₀
    apply ht'.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds ht₀] with z hz
    exact Function.update_of_ne hz _ _
  refine ⟨G', Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff hcont,
    r - 1, sub_lt_self _ zero_lt_one, ?_⟩
  intro u hu _
  have hz : stripExp L u ≠ 0 := Complex.exp_ne_zero _
  simpa only [G', Function.update_of_ne hz] using (hG u hu).symm

end
end FiniteJulia
