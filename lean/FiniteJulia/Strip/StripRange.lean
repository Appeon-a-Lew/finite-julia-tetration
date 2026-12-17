import FiniteJulia.Strip.StripSlices
import FiniteJulia.Strip.SeamRealBounds
import FiniteJulia.Strip.StripSeamLimit

/-! The exponential image of the half-open strip cut out by a real level. -/

open Complex Filter Set Topology

namespace FiniteJulia

/-- The part of the strip below the given image level, including its lower seam. -/
def levelDomain (L : ℂ) (F : ℂ → ℂ) (c t : ℝ) : Set ℂ :=
  {z | z.re < c ∧ 0 ≤ z.im ∧ z.im < stripWidth L ∧ (F z).re < t}

/-- At a fixed real image level, the image heights traverse a half-open
interval of length `2 * π`. -/
theorem StripLevels.slice_bijOn {L : ℂ} (hL : UpperFixed L) {F : ℂ → ℂ} {c t s : ℝ}
    (h : StripLevels L F c t) (hs : s < t)
    (hsmall : ∀ x : ℝ, x < c → (F (atHeight x (stripWidth L))).re < t → seamT L.im x < c)
    (he : ∀ x : ℝ, x < c → F (atHeight x (stripWidth L)) =
      F (seamT L.im x) + 2 * (Real.pi : ℂ) * I) :
    ∃ g : ℝ → ℝ,
      (∀ y ∈ Icc 0 (stripWidth L), g y < c ∧ (F (atHeight (g y) y)).re = s ∧
        ∀ x ≤ c, (F (atHeight x y)).re = s → x = g y) ∧
      BijOn (fun y => (F (atHeight (g y) y)).im) (Ico 0 (stripWidth L))
        (Ico ((F (atHeight (g 0) 0)).im) ((F (atHeight (g 0) 0)).im + 2 * Real.pi)) := by
  obtain ⟨g, hgc, hg, hgmono⟩ := h.slice hL hs
  let W := stripWidth L
  let H (y : ℝ) := (F (atHeight (g y) y)).im
  have hW : 0 < W := hL.stripWidth_pos
  have h0J : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl, hW.le⟩
  have hWJ : W ∈ Icc 0 W := ⟨hW.le, le_rfl⟩
  have htop := hg W hWJ
  have hseam : seamT L.im (g W) < c := hsmall _ htop.1 (htop.2.1.trans_lt hs)
  have hFeq := he _ htop.1
  have hseamRe : (F (atHeight (seamT L.im (g W)) 0)).re = s := by
    have hr := congrArg Complex.re hFeq
    simp [atHeight, Complex.mul_re] at hr ⊢
    exact hr.symm.trans htop.2.1
  have hgEq := (hg 0 h0J).2.2 _ hseam.le hseamRe
  have hTop : H W = H 0 + 2 * Real.pi := by
    have hi := congrArg Complex.im hFeq
    simpa [H, atHeight, hgEq, Complex.mul_im] using hi
  have hHcont : ContinuousOn H (Icc 0 W) := by
    have hc : ContinuousOn (fun y => atHeight (g y) y) (Icc 0 W) :=
      (continuous_ofReal.comp_continuousOn hgc).add
        (continuous_ofReal.mul continuous_const).continuousOn
    intro y hy
    exact continuous_im.continuousAt.comp_continuousWithinAt
      ((h.hol (g y) y (hg y hy).1.le hy.1 hy.2).continuousAt.comp_continuousWithinAt
        (f := fun y => atHeight (g y) y) (hc y hy))
  refine ⟨g, hg, ?_, hgmono.injOn.mono Ico_subset_Icc_self, ?_⟩
  · intro y hy
    have hyJ := Ico_subset_Icc_self hy
    change H y ∈ Ico (H 0) (H 0 + 2 * Real.pi)
    rw [← hTop]
    exact ⟨hgmono.monotoneOn h0J hyJ hy.1, hgmono hyJ hWJ hy.2⟩
  · intro v hv
    change v ∈ Ico (H 0) (H 0 + 2 * Real.pi) at hv
    rw [← hTop] at hv
    obtain ⟨y, hy, heq⟩ := intermediate_value_Icc hW.le hHcont (Ico_subset_Icc_self hv)
    have hyW : y < W := hy.2.lt_of_ne (fun hyW => hv.2.ne' (by simpa [hyW] using heq))
    exact ⟨y, ⟨hy.1, hyW⟩, heq⟩

theorem exp_injOn_im_Ico (a : ℝ) :
    InjOn exp {z | z.im ∈ Ico a (a + 2 * Real.pi)} := by
  intro z hz w hw he
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp he
  have him : z.im = w.im + n • (2 * Real.pi) := by
    simpa [Complex.mul_im, zsmul_eq_mul, mul_assoc] using congrArg Complex.im hn
  obtain ⟨m, _, huniq⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) w.im a
  have hnm : n = m := huniq n (show w.im + n • (2 * Real.pi) ∈ Ico a (a + 2 * Real.pi) from him ▸ hz)
  have h0m : 0 = m := huniq 0 (by simpa using hw)
  rw [hnm.trans h0m.symm] at hn
  simpa using hn

theorem exists_log_im_Ico (a : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ∃ z : ℂ, z.re = Real.log ‖w‖ ∧ z.im ∈ Ico a (a + 2 * Real.pi) ∧ exp z = w := by
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) (log w).im a
  let z := log w + (n : ℂ) * (2 * (Real.pi : ℂ) * I)
  have hre : z.re = Real.log ‖w‖ := by simp [z, Complex.mul_re, Complex.mul_im, log_re]
  have him : z.im ∈ Ico a (a + 2 * Real.pi) := by
    simpa [z, Complex.mul_im, zsmul_eq_mul, mul_assoc] using hn
  exact ⟨z, hre, him, by simp [z, exp_add, exp_int_mul, exp_two_pi_mul_I, exp_log hw]⟩

/-- Exponentiating the strip map gives a bijection onto the punctured disk
of radius `exp t`. -/
theorem StripLevels.exp_bijOn_levelDomain {L : ℂ} (hL : UpperFixed L) {F : ℂ → ℂ} {c t : ℝ}
    (h : StripLevels L F c t) (_hc : c ≤ 0)
    (hsmall : ∀ x : ℝ, x < c → (F (atHeight x (stripWidth L))).re < t → seamT L.im x < c)
    (he : ∀ x : ℝ, x < c → F (atHeight x (stripWidth L)) =
      F (seamT L.im x) + 2 * (Real.pi : ℂ) * I) :
    BijOn (fun z => exp (F z)) (levelDomain L F c t) {w | w ≠ 0 ∧ ‖w‖ < Real.exp t} := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact ⟨exp_ne_zero _, norm_exp (F z) ▸ Real.exp_lt_exp.mpr hz.2.2.2⟩
  · intro z hz w hw hzw
    have hre : (F z).re = (F w).re := by
      have herr := congrArg norm hzw
      exact Real.exp_injective (by simpa only [norm_exp] using herr)
    obtain ⟨g, hg, hb⟩ := h.slice_bijOn hL hz.2.2.2 hsmall he
    have hzI : z.im ∈ Ico 0 (stripWidth L) := ⟨hz.2.1, hz.2.2.1⟩
    have hwI : w.im ∈ Ico 0 (stripWidth L) := ⟨hw.2.1, hw.2.2.1⟩
    have hzEq : z.re = g z.im := (hg z.im (Ico_subset_Icc_self hzI)).2.2 z.re hz.1.le (by simp)
    have hwEq : w.re = g w.im := (hg w.im (Ico_subset_Icc_self hwI)).2.2 w.re hw.1.le (by simpa using hre.symm)
    have hzG : atHeight (g z.im) z.im = z := by rw [← hzEq, atHeight_re_im]
    have hwG : atHeight (g w.im) w.im = w := by rw [← hwEq, atHeight_re_im]
    have hzF := hb.mapsTo hzI
    have hwF := hb.mapsTo hwI
    simp only [hzG] at hzF
    simp only [hwG] at hwF
    have hFw := exp_injOn_im_Ico ((F (atHeight (g 0) 0)).im) hzF hwF hzw
    have hy : z.im = w.im := hb.injOn hzI hwI (by rw [hzG, hwG, hFw])
    exact Complex.ext (by rw [hzEq, hwEq, hy]) hy
  · intro w hw
    obtain ⟨hw₀, hwR⟩ := hw
    let s := Real.log ‖w‖
    have hs : s < t := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hw₀)).mpr hwR
    obtain ⟨g, hg, hb⟩ := h.slice_bijOn hL hs hsmall he
    obtain ⟨u, huR, huI, huexp⟩ := exists_log_im_Ico ((F (atHeight (g 0) 0)).im) hw₀
    obtain ⟨y, hy, hyI⟩ := hb.surjOn huI
    let z := atHeight (g y) y
    have hyJ := hg y (Ico_subset_Icc_self hy)
    have hzR : (F z).re = s := hyJ.2.1
    have hzF : F z = u := Complex.ext (hzR.trans huR.symm) hyI
    refine ⟨z, ?_, ?_⟩
    · exact ⟨by simpa [z] using hyJ.1, by simpa [z] using hy.1,
        by simpa [z] using hy.2, hzR.trans_lt hs⟩
    · change exp (F z) = w
      rwa [hzF]

end FiniteJulia
