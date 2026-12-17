import FiniteJulia.Estimates.Contours
import FiniteJulia.Estimates.Corner
import FiniteJulia.Systems.JuliaPolynomials

open Filter MeasureTheory Set
open scoped Topology

namespace FiniteJulia
noncomputable section

private theorem integral_fold {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun y => f (b - |y|)) (Ioo (-b) b) ∧
      (∫ y in Ioo (-b) b, f (b - |y|)) = 2 * ∫ s in Ioo 0 b, f s := by
  have hleft : -b ≤ 0 := neg_nonpos.mpr hb.le
  have hspan := hleft.trans hb.le
  have hInt : IntervalIntegrable f volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr (hf.mono_set Ioo_subset_Ioi_self)
  have hPlus : IntervalIntegrable (fun y => f (b + y)) volume (-b) 0 := by
    simpa only [zero_sub, sub_self] using hInt.comp_add_left b
  have hMinus : IntervalIntegrable (fun y => f (b - y)) volume 0 b := by
    simpa only [sub_zero, sub_self] using (hInt.comp_sub_left b).symm
  have hA : IntervalIntegrable (fun y => f (b - |y|)) volume (-b) 0 := by
    apply hPlus.congr
    intro y hy
    rw [uIoc_of_le hleft] at hy
    simp only [abs_of_nonpos hy.2, sub_neg_eq_add]
  have hB : IntervalIntegrable (fun y => f (b - |y|)) volume 0 b := by
    apply hMinus.congr
    intro y hy
    rw [uIoc_of_le hb.le] at hy
    simp only [abs_of_nonneg hy.1.le]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hspan).mp (hA.trans hB), ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hspan,
    ← intervalIntegral.integral_add_adjacent_intervals hA hB]
  have h1 : (∫ y in -b..0, f (b - |y|)) = ∫ y in -b..0, f (b + y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hleft] at hy
    simp only [abs_of_nonpos hy.2, sub_neg_eq_add]
  have h2 : (∫ y in 0..b, f (b - |y|)) = ∫ y in 0..b, f (b - y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hb.le] at hy
    simp only [abs_of_nonneg hy.1]
  rw [h1, h2, intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_sub_left,
    add_neg_cancel, add_zero, sub_self, sub_zero, intervalIntegral.integral_of_le hb.le,
    integral_Ioc_eq_integral_Ioo, two_mul]

/-- Folding the seam parameter gives at most twice the full positive-axis moment. -/
theorem folded_moment {β ν c b : ℝ} {n : ℕ}
    (hβ : 1 < β) (hν : 0 < ν) (hc : 0 < c) (hb : 0 < b) (hn : 0 < n) :
    let F := fun s : ℝ => s ^ (β - 2) * Real.exp (-(c * (n : ℝ)) * s ^ ν)
    IntegrableOn (fun y => F (b - |y|)) (Ioo (-b) b) ∧
      (∫ y in Ioo (-b) b, F (b - |y|)) ≤ 2 * moment β ν c n := by
  let F := fun s : ℝ => s ^ (β - 2) * Real.exp (-(c * (n : ℝ)) * s ^ ν)
  have hF : IntegrableOn F (Ioi 0) := by
    by_contra h
    have hz : moment β ν c n = 0 := integral_undef h
    rw [moment_eq hβ hν hc hn] at hz
    have hr : 0 < rho β ν := div_pos (by linarith) hν
    have hg := Real.Gamma_pos_of_pos hr
    exact (ne_of_gt (by positivity)) hz
  obtain ⟨hfold, hfoldIntegral⟩ := integral_fold hb hF
  have hFcut : (∫ s in Ioo 0 b, F s) ≤ moment β ν c n := by
    apply setIntegral_mono_set hF ?_ Ioo_subset_Ioi_self.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_nonneg _)
  refine ⟨hfold, ?_⟩
  rw [hfoldIntegral]
  exact mul_le_mul_of_nonneg_left hFcut (by norm_num)

/-- The two halves of the seam are bounded by the same Gamma moment. -/
theorem seam_residual_moment {L : ℂ} (hb : 0 < L.im) (hπ : L.im < Real.pi / 2)
    {β c C ε : ℝ} (hβ : 1 < β) (hc : 0 < c) (hC : 0 ≤ C)
    {p : Polynomial ℂ} {n : ℕ} (hn : 0 < n)
    (hdecay : ∀ y : ℝ, |y| < L.im →
      ‖residual p.eval (seam L ε y)‖ ≤ (1 + Real.exp ‖L‖) * circleMax p ‖L‖ *
        Real.exp (-(c * (n : ℝ)) * (L.im - |y|) ^ sectorExponent L)) :
    let g := fun t : ℝ => C * (L.im - |t|) ^ (β - 2) * ‖residual p.eval (seam L ε t)‖
    IntegrableOn g (Ioo (-L.im) L.im) ∧
      (∫ t in Ioo (-L.im) L.im, g t) ≤
        (2 * C * (1 + Real.exp ‖L‖)) * moment β (sectorExponent L) c n * circleMax p ‖L‖ := by
  let g := fun t : ℝ => C * (L.im - |t|) ^ (β - 2) * ‖residual p.eval (seam L ε t)‖
  let S := Ioo (-L.im) L.im
  let F := fun s : ℝ => s ^ (β - 2) * Real.exp (-(c * (n : ℝ)) * s ^ sectorExponent L)
  let M := C * (1 + Real.exp ‖L‖) * circleMax p ‖L‖
  have hM₀ : 0 ≤ circleMax p ‖L‖ := by
    apply Real.sSup_nonneg
    rintro _ ⟨w, _, rfl⟩
    exact norm_nonneg (p.eval w)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hC (by positivity)) hM₀
  obtain ⟨hfold,hfoldIntegral⟩ := folded_moment hβ (sectorExponent_pos hπ) hc hb hn
  have hFInt : IntegrableOn (fun y => M * F (L.im - |y|)) S := hfold.const_mul M
  have hres : Continuous (residual p.eval) := by unfold residual; fun_prop
  have hseam : Continuous (seam L ε) := by unfold seam; fun_prop
  have hgMeas : AEStronglyMeasurable g (volume.restrict S) := by
    have hp : Measurable (fun t : ℝ => Real.exp (Real.log (L.im - |t|) * (β - 2))) :=
      Real.measurable_exp.comp ((Real.measurable_log.comp
        (continuous_const.sub continuous_abs).measurable).mul_const _)
    have hm := ((measurable_const (a := C)).mul hp).mul ((hres.comp hseam).norm.measurable)
    apply hm.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [g, Function.comp_apply, Real.rpow_def_of_pos (sub_pos.mpr (abs_lt.mpr ht))]
  have hg₀ (y : ℝ) (hy : y ∈ S) : 0 ≤ C * (L.im - |y|) ^ (β - 2) :=
    mul_nonneg hC (Real.rpow_nonneg (sub_nonneg.mpr (abs_lt.mpr hy).le) _)
  have hbound (y : ℝ) (hy : y ∈ S) : g y ≤ M * F (L.im - |y|) := by
    calc
      g y ≤ C * (L.im - |y|) ^ (β - 2) * _ :=
        mul_le_mul_of_nonneg_left (hdecay y (abs_lt.mpr hy)) (hg₀ y hy)
      _ = _ := by dsimp only [M, F]; ring
  have hg : IntegrableOn g S := by
    apply hFInt.mono' hgMeas
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (hg₀ y hy) (norm_nonneg _))]
    exact hbound y hy
  refine ⟨hg, ?_⟩
  calc
    (∫ y in S, g y) ≤ ∫ y in S, M * F (L.im - |y|) :=
      setIntegral_mono_on hg hFInt measurableSet_Ioo hbound
    _ = M * (∫ y in S, F (L.im - |y|)) := by rw [integral_const_mul]
    _ ≤ M * (2 * moment β (sectorExponent L) c n) :=
      mul_le_mul_of_nonneg_left hfoldIntegral hM
    _ = _ := by dsimp only [M]; ring

/-- On a neighborhood of every point of the left domain, the disk coordinate has a uniform gap
from unit norm. -/
theorem juliaPoly_local_residual_decay {L : ℂ} (hL : Complex.exp L = L) (hre : 0 < L.re)
    (hb : 0 < L.im) (hπ : L.im < Real.pi / 2) :
    ∀ x ∈ leftDomain L, ∃ S ∈ 𝓝 x, ∃ D c : ℝ, 0 ≤ D ∧ 0 < c ∧
      ∀ n : ℕ, 0 < n → ∀ z ∈ S, ‖residual (juliaPoly n).eval z‖ ≤
        D * Real.exp (-c * n) * circleMax (juliaPoly n) ‖L‖ := by
  intro x hx
  have hOpen : IsOpen (leftDomain L) :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hnx := hOpen.mem_nhds hx
  have hc : ContinuousAt (sectorMap L) x :=
    ((sectorMap_diffContOnCl hL hre hb hπ).continuousOn.mono subset_closure).continuousAt hnx
  have hxlt := sectorMap_norm_lt_one hL hre hb hπ hx
  let r := (‖sectorMap L x‖ + 1) / 2
  have hxr : ‖sectorMap L x‖ < r := by dsimp [r]; linarith
  have hr : r < 1 := by dsimp [r]; linarith
  have hVr : {z : ℂ | ‖sectorMap L z‖ < r} ∈ 𝓝 x :=
    hc.norm.preimage_mem_nhds (Iio_mem_nhds hxr)
  refine ⟨leftDomain L ∩ {z : ℂ | ‖sectorMap L z‖ < r}, inter_mem hnx hVr,
    1 + Real.exp ‖L‖, 1 - r, by positivity, sub_pos.mpr hr, ?_⟩
  intro n _ z hz
  have hp : ‖sectorMap L z‖ ^ n ≤ Real.exp (-(1 - r) * (n : ℝ)) := by
    have h := pow_le_pow_left₀ (norm_nonneg (sectorMap L z))
      (hz.2.le.trans (by simpa using Real.one_sub_le_exp_neg (1 - r))) n
    rw [← Real.exp_nat_mul] at h
    convert h using 2
    ring
  have hM : 0 ≤ circleMax (juliaPoly n) ‖L‖ := by
    apply Real.sSup_nonneg
    rintro _ ⟨w, _, rfl⟩
    exact norm_nonneg ((juliaPoly n).eval w)
  calc
    ‖residual (juliaPoly n).eval z‖ ≤
        (1 + Real.exp ‖L‖) * circleMax (juliaPoly n) ‖L‖ * ‖sectorMap L z‖ ^ n :=
      residual_schwarz_sector hL hre hb hπ (juliaPoly_system n) hz.1
    _ ≤ (1 + Real.exp ‖L‖) * circleMax (juliaPoly n) ‖L‖ * Real.exp (-(1 - r) * n) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end
end FiniteJulia
