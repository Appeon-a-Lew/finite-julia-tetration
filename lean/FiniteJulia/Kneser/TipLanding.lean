import FiniteJulia.Kneser.UpperMaps
import FiniteJulia.Estimates.Descent
import FiniteJulia.Constants.SharpFixedPoint

open Complex Filter Set Asymptotics
open scoped Topology

namespace FiniteJulia

/-- Sufficiently near the upper tip, a point in the disk reaches the right half
of the disk after at most two exponential steps through the left domain. -/
theorem UpperFixed.eventually_two_step_right {L : ℂ} (h : UpperFixed L) :
    ∀ᶠ z in 𝓝[disk L] L,
      L.re ≤ z.re ∨ L.re ≤ (Complex.exp z).re ∨ L.re ≤ (Complex.exp (Complex.exp z)).re := by
  let a := L.re
  let b := L.im
  let C := b ^ 2 - 3 * a ^ 2
  have ha : 0 < a := h.re_pos
  have hb : 0 < b := h.pos
  have hA : a < 3 / 5 :=
    (fixedPoint_bounds h.fixed h.pos h.lt).2.1.trans_le (Real.cos_one_le.trans (by norm_num))
  have hB : (1.336 : ℝ) < b := h.im_bounds.1
  have hC : 0 < C := by
    dsimp [C]
    nlinarith [pow_lt_pow_left₀ hA ha.le (by decide : 2 ≠ 0),
      pow_lt_pow_left₀ hB (by norm_num : (0 : ℝ) ≤ 1.336) (by decide : 2 ≠ 0)]
  let ε := C * b / (b + a + C)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεcancel : (b + a + C) * ε = C * b := by
    dsimp [ε]
    rw [mul_comm (b + a + C), div_mul_cancel₀ _ (show b + a + C ≠ 0 by positivity)]
  have hder₁ : HasDerivAt Complex.exp L L := by
    simpa only [h.fixed] using Complex.hasDerivAt_exp L
  have hder₂ : HasDerivAt (fun z : ℂ => Complex.exp (Complex.exp z)) (L ^ 2) L := by
    simpa only [Function.comp_apply, h.fixed, pow_two] using
      (Complex.hasDerivAt_exp (Complex.exp L)).comp L (Complex.hasDerivAt_exp L)
  have hε₁ : ∀ᶠ z in 𝓝 L, ‖Complex.exp z - L - L * (z - L)‖ ≤ ε * ‖z - L‖ := by
    filter_upwards [(hasDerivAt_iff_isLittleO.mp hder₁).bound hε] with z hz
    simpa only [h.fixed, smul_eq_mul, mul_comm (z - L) L] using hz
  have hε₂ : ∀ᶠ z in 𝓝 L, ‖Complex.exp (Complex.exp z) - L - L ^ 2 * (z - L)‖ ≤ ε * ‖z - L‖ := by
    filter_upwards [(hasDerivAt_iff_isLittleO.mp hder₂).bound hε] with z hz
    simpa only [h.fixed, smul_eq_mul, mul_comm (z - L) (L ^ 2)] using hz
  filter_upwards [eventually_mem_nhdsWithin, hε₁.filter_mono nhdsWithin_le_nhds,
    hε₂.filter_mono nhdsWithin_le_nhds] with z hz h₁ h₂
  by_contra! hleft
  let d := z - L
  let x := d.re
  let y := d.im
  have hx₀ : x < 0 := sub_neg.mpr hleft.1
  have hsq₁ : ‖L + d‖ ^ 2 = ‖L‖ ^ 2 + ‖d‖ ^ 2 + 2 * (a * x + b * y) := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, a, b, x, y]
    ring
  have hsq₂ : ‖L + d‖ ^ 2 < ‖L‖ ^ 2 := by
    have hd : L + d = z := by dsimp [d]; ring
    rw [hd]
    exact pow_lt_pow_left₀ (show ‖z‖ < ‖L‖ from hz) (norm_nonneg _) (by decide)
  have hinward : a * x + b * y < 0 := by linarith [sq_nonneg ‖d‖]
  have hreal₁ : a * x - b * y < ε * ‖d‖ := by
    have he := (neg_le_abs (Complex.exp z - L - L * d).re).trans
      ((Complex.abs_re_le_norm _).trans h₁)
    simp only [Complex.sub_re, Complex.mul_re] at he
    change -((Complex.exp z).re - a - (a * x - b * y)) ≤ ε * ‖d‖ at he
    linarith [hleft.2.1]
  have hLsq : (L ^ 2 * d).re = (a ^ 2 - b ^ 2) * x - 2 * a * b * y := by
    simp only [pow_two, Complex.mul_re, Complex.mul_im, a, b, x, y]
    ring
  have hreal₂ : (a ^ 2 - b ^ 2) * x - 2 * a * b * y < ε * ‖d‖ := by
    have he := (neg_le_abs (Complex.exp (Complex.exp z) - L - L ^ 2 * d).re).trans
      ((Complex.abs_re_le_norm _).trans h₂)
    rw [Complex.sub_re, Complex.sub_re, hLsq] at he
    linarith [hleft.2.2]
  have hxb : C * |x| < ε * ‖d‖ := by
    rw [abs_of_neg hx₀]
    dsimp [C]
    nlinarith [mul_neg_of_pos_of_neg (show 0 < 2 * a by positivity) hinward]
  have hyb : b * |y| ≤ a * |x| + ε * ‖d‖ := by
    rw [abs_of_neg hx₀]
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      linarith [mul_nonneg hε.le (norm_nonneg d)]
    · rw [abs_of_neg hy]
      linarith
  have hnorm := mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im d)
    (mul_nonneg hC.le hb.le)
  change C * b * ‖d‖ ≤ C * b * (|x| + |y|) at hnorm
  have hmul₁ := mul_lt_mul_of_pos_left hxb hb
  have hmul₂ := mul_lt_mul_of_pos_left hxb ha
  have hmul₃ := mul_le_mul_of_nonneg_left hyb hC.le
  have hEq := congrArg (fun t : ℝ => t * ‖d‖) hεcancel
  nlinarith only [hnorm, hmul₁, hmul₂, hmul₃, hEq]

/-- Moving to the right cap by the exponential identification preserves values
and keeps points near the upper tip. -/
theorem UpperMap.near_tip_right {L : ℂ} {W : ℂ → ℂ} (h : UpperMap L W)
    {V : Set ℂ} (hV : V ∈ 𝓝 L) :
    ∀ᶠ z in 𝓝[upperDisk L] L, ∃ w ∈ upperCap L ∩ V, W w = W z := by
  have hV₁ : ∀ᶠ z in 𝓝 L, Complex.exp z ∈ V :=
    Complex.continuous_exp.continuousAt.eventually_mem (by simpa only [h.fixed] using hV)
  have hV₂ : ∀ᶠ z in 𝓝 L, Complex.exp (Complex.exp z) ∈ V :=
    (Complex.continuous_exp.comp Complex.continuous_exp).continuousAt.eventually_mem
      (by simpa only [Function.comp_apply, h.fixed] using hV)
  have htwo := h.toUpperFixed.eventually_two_step_right.filter_mono
    (nhdsWithin_mono L (inter_subset_left : upperDisk L ⊆ disk L))
  filter_upwards [eventually_mem_nhdsWithin, htwo, mem_nhdsWithin_of_mem_nhds hV,
    hV₁.filter_mono nhdsWithin_le_nhds, hV₂.filter_mono nhdsWithin_le_nhds]
    with z hz ht hzV hzV₁ hzV₂
  by_cases hzR : L.re ≤ z.re
  · exact ⟨z, ⟨⟨hz, hzR⟩, hzV⟩, rfl⟩
  have hzLeft : z ∈ upperLeft L := ⟨⟨hz.1, lt_of_not_ge hzR⟩, hz.2⟩
  have hE := h.toUpperFixed.exp_upperDisk hzLeft
  by_cases hER : L.re ≤ (Complex.exp z).re
  · exact ⟨_, ⟨⟨hE, hER⟩, hzV₁⟩, h.per _ hzLeft⟩
  have hELeft : Complex.exp z ∈ upperLeft L := ⟨⟨hE.1, lt_of_not_ge hER⟩, hE.2⟩
  have hE₂ := h.toUpperFixed.exp_upperDisk hELeft
  have hE₂R := (ht.resolve_left hzR).resolve_left hER
  exact ⟨_, ⟨⟨hE₂, hE₂R⟩, hzV₂⟩, (h.per _ hELeft).trans (h.per _ hzLeft)⟩

/-- Punctured values near the upper tip's limit are attained in the right cap
arbitrarily close to the tip. -/
theorem CapEmbedding.open_at_tip {L c : ℂ} {W : ℂ → ℂ} (h : CapEmbedding L W)
    (hb : ∀ z ∈ upperDisk L, ‖W z‖ ≤ 1) (hlim : Tendsto W (𝓝[upperDisk L] L) (𝓝 c))
    {V : Set ℂ} (hV : V ∈ 𝓝 L) : W '' (upperCap L ∩ V) ∈ 𝓝[≠] c := by
  haveI : NeBot (𝓝[upperCap L] L) := h.toUpperFixed.nhdsWithin_rightUpper_neBot
  have hn : ¬ ∃ d, EqOn W (fun _ => d) (upperDisk L) := by
    rintro ⟨d, hd⟩
    obtain ⟨z, hz⟩ := Filter.nonempty_of_mem (@self_mem_nhdsWithin ℂ _ L (upperCap L))
    have hsub : upperCap L ⊆ {z} := by
      intro w hw
      exact h.single hw hz ((hd hw.1).trans (hd hz.1).symm)
    have htip : L ∈ closure (upperCap L) := mem_closure_iff_nhdsWithin_neBot.mpr inferInstance
    have he : L = z := by simpa using closure_mono hsub htip
    have hlt : ‖z‖ < ‖L‖ := hz.1.1
    exact (lt_irrefl _) (he ▸ hlt)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (h.toUpperMap.near_tip_right hV)
  have himg := h.toUpperFixed.upper_open_at_tip h.hol (fun z hz hu => h.per z ⟨hz, hu⟩)
    hb hlim hn (Metric.ball_mem_nhds L hr)
  refine mem_of_superset himg ?_
  rintro c' ⟨z, ⟨hz, hzr⟩, rfl⟩
  obtain ⟨w, hw, he⟩ := hball ⟨hzr, hz⟩
  exact ⟨w, hw, he⟩

end FiniteJulia
