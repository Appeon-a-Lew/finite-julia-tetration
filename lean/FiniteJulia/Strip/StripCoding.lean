import FiniteJulia.Strip.SeamNeighborhood

open Complex Filter Metric Set Topology

namespace FiniteJulia

noncomputable section

/-- Model the glued strip in a product, using the interpolated real coordinate
and the exponential of the normalized height. -/
def stripCode (L z : ℂ) : ℝ × ℂ :=
  ((1 - z.im / stripWidth L) * z.re + (z.im / stripWidth L) * seamT L.im z.re,
    exp (((2 * Real.pi * (z.im / stripWidth L) : ℝ) : ℂ) * I))

theorem UpperFixed.stripCode_continuous {L : ℂ} (h : UpperFixed L) :
    Continuous (stripCode L) := by
  have hb : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  have ht : Continuous (seamT L.im) :=
    continuous_iff_continuousAt.mpr fun x => (seamT_analyticAt h.pos hb.le x).continuousAt
  unfold stripCode
  fun_prop

private theorem stripCode_horizontal_strictMono {L : ℂ} (h : UpperFixed L)
    {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ stripWidth L) :
    StrictMono (fun x => (1 - y / stripWidth L) * x +
      (y / stripWidth L) * seamT L.im x) := by
  let a := y / stripWidth L
  have ha₀ : 0 ≤ a := div_nonneg hy₀ h.stripWidth_pos.le
  have ha₁ : a ≤ 1 := (div_le_one h.stripWidth_pos).mpr hy₁
  have hbπ : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  have ht := seamT_strictMono h.pos hbπ
  intro x w hxw
  change (1 - a) * x + a * seamT L.im x < (1 - a) * w + a * seamT L.im w
  rcases ha₁.eq_or_lt with he | he
  · simpa only [he, sub_self, zero_mul, one_mul, zero_add] using ht hxw
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxw (sub_pos.mpr he))
      (mul_le_mul_of_nonneg_left (ht hxw).le ha₀)

theorem UpperFixed.stripCode_left {L : ℂ} (h : UpperFixed L) {z : ℂ}
    (hy₀ : 0 ≤ z.im) (hy₁ : z.im ≤ stripWidth L) :
    (stripCode L z).1 < 0 ↔ z.re < 0 := by
  simpa only [stripCode, seamT_zero, mul_zero, add_zero] using
    (stripCode_horizontal_strictMono h hy₀ hy₁).lt_iff_lt (a := z.re) (b := 0)

theorem UpperFixed.stripCode_inj {L : ℂ} (h : UpperFixed L) :
    InjOn (stripCode L) {z | 0 ≤ z.im ∧ z.im < stripWidth L} := by
  intro z hz w hw he
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Prod.snd he)
  have hi := congrArg Complex.im hk
  simp [Complex.add_im, Complex.mul_im, Complex.mul_re] at hi
  have hi' : z.im / stripWidth L = w.im / stripWidth L + (k : ℝ) := by
    apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    linear_combination hi
  have hz₀ : 0 ≤ z.im / stripWidth L := div_nonneg hz.1 h.stripWidth_pos.le
  have hz₁ : z.im / stripWidth L < 1 := (div_lt_one h.stripWidth_pos).mpr hz.2
  have hw₀ : 0 ≤ w.im / stripWidth L := div_nonneg hw.1 h.stripWidth_pos.le
  have hw₁ : w.im / stripWidth L < 1 := (div_lt_one h.stripWidth_pos).mpr hw.2
  have hk₀ : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith)
  have hk₁ : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have hkz : k = 0 := by omega
  have him : z.im = w.im := (div_left_inj' h.stripWidth_pos.ne').mp
    (by simpa only [hkz, Int.cast_zero, add_zero] using hi')
  have hre := (stripCode_horizontal_strictMono h hz.1 hz.2.le).injective
    (by simpa only [stripCode, ← him] using congrArg Prod.fst he)
  exact Complex.ext hre him

theorem UpperFixed.stripCode_top {L : ℂ} (h : UpperFixed L) (x : ℝ) :
    stripCode L ((x : ℂ) + (stripWidth L : ℂ) * I) = stripCode L (seamT L.im x : ℂ) := by
  have hre : ((x : ℂ) + (stripWidth L : ℂ) * I).re = x := by simp [Complex.mul_re]
  have him : ((x : ℂ) + (stripWidth L : ℂ) * I).im = stripWidth L := by simp [Complex.mul_im]
  apply Prod.ext
  · simp [stripCode, hre, him, div_self h.stripWidth_pos.ne']
  · simp [stripCode, him, div_self h.stripWidth_pos.ne', Complex.exp_two_pi_mul_I]

/-- Represent a point in a seam chart by a point in the half-open strip. -/
def seamProject (L z : ℂ) : ℂ :=
  if z.im < 0 then z + (stripWidth L : ℂ) * I else seamC L.im z

/-- The code of a point in a seam chart. -/
def seamCode (L z : ℂ) : ℝ × ℂ := stripCode L (seamProject L z)

theorem SeamPatch.project {L p : ℂ} {r : ℝ} (hp : SeamPatch L p r) (h : UpperFixed L)
    {z : ℂ} (hz : z ∈ ball p r) :
    0 ≤ (seamProject L z).im ∧ (seamProject L z).im < stripWidth L ∧
      ((seamProject L z).re < 0 ↔ z.re < 0) := by
  by_cases hn : z.im < 0
  · have hlow := (abs_lt.mp (hp.small z hz).1).1
    simp only [seamProject, if_pos hn, Complex.add_im, Complex.add_re, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im, mul_one, mul_zero,
      add_zero, sub_zero]
    exact ⟨by linarith [h.stripWidth_pos], by linarith, trivial⟩
  · rw [seamProject, if_neg hn]
    exact ⟨le_of_not_gt ((hp.im_neg z hz).not.mpr hn),
      (abs_lt.mp (hp.small z hz).2).2.trans (by linarith [h.stripWidth_pos]), hp.re_neg z hz⟩

theorem SeamPatch.seamProject_im_zero_iff {L p : ℂ} {r : ℝ} (hp : SeamPatch L p r)
    (h : UpperFixed L) {z : ℂ} (hz : z ∈ ball p r) :
    (seamProject L z).im = 0 ↔ z.im = 0 := by
  by_cases hn : z.im < 0
  · have hlow := (abs_lt.mp (hp.small z hz).1).1
    rw [seamProject, if_pos hn]
    have he : (z + (stripWidth L : ℂ) * I).im = z.im + stripWidth L := by
      simp [Complex.mul_im]
    rw [he]
    have hsum : 0 < z.im + stripWidth L := calc
      _ < stripWidth L - stripWidth L / 3 := by linarith only [h.stripWidth_pos]
      _ < _ := by linarith only [hlow]
    exact iff_of_false hsum.ne' hn.ne
  · rw [seamProject, if_neg hn]
    constructor
    · intro he
      have hn' : ¬ 0 < z.im := fun hpos => (hp.im_pos z hz).mpr hpos |>.ne' he
      exact le_antisymm (le_of_not_gt hn') (le_of_not_gt hn)
    · intro he
      have hn' : ¬ 0 < (seamC L.im z).im := fun hpos => (hp.im_pos z hz).mp hpos |>.ne' he
      exact le_antisymm (le_of_not_gt hn') (le_of_not_gt ((hp.im_neg z hz).not.mpr hn))

private theorem SeamPatch.seamProject_im_gt_half_iff {L p : ℂ} {r : ℝ}
    (hp : SeamPatch L p r) (h : UpperFixed L) {z : ℂ} (hz : z ∈ ball p r) :
    stripWidth L / 2 < (seamProject L z).im ↔ z.im < 0 := by
  by_cases hn : z.im < 0
  · have hlow := (abs_lt.mp (hp.small z hz).1).1
    have he : (seamProject L z).im = z.im + stripWidth L := by
      simp [seamProject, hn, Complex.mul_im]
    exact iff_of_true (by rw [he]; linarith [h.stripWidth_pos]) hn
  · have hhigh := (abs_lt.mp (hp.small z hz).2).2
    rw [seamProject, if_neg hn]
    exact iff_of_false (by linarith [h.stripWidth_pos]) hn

theorem SeamPatch.code_inj {L p : ℂ} {r : ℝ} (hp : SeamPatch L p r) (h : UpperFixed L) :
    InjOn (seamCode L) (ball p r) := by
  intro z hz w hw he
  obtain ⟨hz₁, hz₂, _⟩ := hp.project h hz
  obtain ⟨hw₁, hw₂, _⟩ := hp.project h hw
  have hproj : seamProject L z = seamProject L w :=
    h.stripCode_inj ⟨hz₁, hz₂⟩ ⟨hw₁, hw₂⟩ he
  have hside : z.im < 0 ↔ w.im < 0 := by
    rw [← hp.seamProject_im_gt_half_iff h hz, ← hp.seamProject_im_gt_half_iff h hw, hproj]
  by_cases hn : z.im < 0
  · simpa only [seamProject, if_pos hn, if_pos (hside.mp hn), add_right_cancel_iff] using hproj
  · exact hp.inj hz hw (by simpa only [seamProject, if_neg hn, if_neg (hside.not.mp hn)] using hproj)

theorem SeamPatch.code_cont {L p : ℂ} {r : ℝ} (hp : SeamPatch L p r) (h : UpperFixed L) :
    ContinuousOn (seamCode L) (ball p r) := by
  intro z hz
  let A (v : ℂ) := stripCode L (v + (stripWidth L : ℂ) * I)
  let B (v : ℂ) := stripCode L (seamC L.im v)
  have hA : Continuous A := h.stripCode_continuous.comp (continuous_id.add continuous_const)
  have hB : ContinuousAt B z := h.stripCode_continuous.continuousAt.comp (hp.hol z hz).continuousAt
  have hC : ContinuousAt (seamCode L) z := by
    rcases lt_trichotomy z.im 0 with hn | hz₀ | hpos
    · have hnNear : ∀ᶠ v in 𝓝 z, v.im < 0 :=
        continuous_im.continuousAt.eventually_lt continuousAt_const hn
      exact hA.continuousAt.congr (hnNear.mono fun v hv => by simp [seamCode, seamProject, A, hv])
    · have hreal : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz₀])
      have he : A z = B z := by
        rw [← hreal]
        simp only [A, B, h.stripCode_top, h.seamC_ofReal]
      change Tendsto (seamCode L) (𝓝 z) (𝓝 (seamCode L z))
      have he' : seamCode L z = B z := by simp [seamCode, seamProject, B, hz₀]
      have hifeq : seamCode L = fun v => if v.im < 0 then A v else B v := by
        funext v
        by_cases hv : v.im < 0 <;> simp [seamCode, seamProject, A, B, hv]
      rw [he', hifeq]
      exact Filter.Tendsto.if (p := fun v : ℂ => v.im < 0)
        (he ▸ hA.continuousAt.tendsto.mono_left inf_le_left)
        (hB.tendsto.mono_left inf_le_left)
    · have hposNear : ∀ᶠ v in 𝓝 z, 0 < v.im :=
        continuousAt_const.eventually_lt continuous_im.continuousAt hpos
      exact hB.congr (hposNear.mono fun v hv => by simp [seamCode, seamProject, B, not_lt_of_gt hv])
  exact hC.continuousWithinAt

end

end FiniteJulia
