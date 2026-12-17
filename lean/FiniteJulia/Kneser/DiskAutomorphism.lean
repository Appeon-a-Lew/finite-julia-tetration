import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic

/-! The disk shift and the derivative improvement in the extremal argument. -/
open Complex Filter Metric Set
open scoped ComplexConjugate Topology

namespace FiniteJulia

noncomputable section

/-- The fractional linear transformation taking `a` to the origin. -/
def diskShift (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

@[simp] theorem diskShift_self (a : ℂ) : diskShift a a = 0 := by simp [diskShift]

@[simp] theorem diskShift_zero (a : ℂ) : diskShift a 0 = -a := by simp [diskShift]

variable {a z : ℂ}

private theorem diskShift_denom_norm_lower (a z : ℂ) :
    1 - ‖a‖ * ‖z‖ ≤ ‖1 - conj a * z‖ := by
  simpa only [norm_one, norm_mul, norm_conj] using norm_sub_norm_le (1 : ℂ) (conj a * z)

private theorem diskShift_denom_ne_zero_of_mul_lt (h : ‖a‖ * ‖z‖ < 1) :
    1 - conj a * z ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr h).trans_le (diskShift_denom_norm_lower a z))

theorem diskShift_denom_ne_zero (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  apply diskShift_denom_ne_zero_of_mul_lt
  exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ha

private theorem diskShift_numerator_norm (a : ℂ) (ha : ‖a‖ < 1) :
    ‖1 - conj a * a‖ = 1 - ‖a‖ ^ 2 := by
  have hsq : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsq.le)]

theorem diskShift_analyticAt (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    AnalyticAt ℂ (diskShift a) z := by
  unfold diskShift
  exact (analyticAt_id.fun_sub analyticAt_const).div
    (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)) (diskShift_denom_ne_zero ha hz)

theorem hasDerivAt_diskShift (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    HasDerivAt (diskShift a) ((1 - conj a * a) / (1 - conj a * z) ^ 2) z := by
  have hnum : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
  have hden : HasDerivAt (fun w : ℂ => 1 - conj a * w) (0 - conj a * 1) z :=
    HasDerivAt.fun_sub (hasDerivAt_const z (1 : ℂ)) ((hasDerivAt_id z).const_mul (conj a))
  convert hnum.fun_div hden (diskShift_denom_ne_zero ha hz) using 1
  ring

theorem diskShift_deriv (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    deriv (diskShift a) z = (1 - conj a * a) / (1 - conj a * z) ^ 2 :=
  (hasDerivAt_diskShift ha hz).deriv

theorem diskShift_deriv_ne_zero (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    deriv (diskShift a) z ≠ 0 := by
  rw [diskShift_deriv ha hz]
  exact div_ne_zero (diskShift_denom_ne_zero ha ha.le) (pow_ne_zero _ (diskShift_denom_ne_zero ha hz))

private theorem diskShift_sq_identity (a z : ℂ) :
    ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im,
    conj_re, conj_im]
  ring

theorem diskShift_norm_lt_one (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskShift a z‖ < 1 := by
  rw [diskShift, norm_div, div_lt_one (norm_pos_iff.mpr (diskShift_denom_ne_zero ha hz.le))]
  have ha' : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hz' : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsq : ‖z - a‖ ^ 2 < ‖1 - conj a * z‖ ^ 2 := by
    linarith [diskShift_sq_identity a z, mul_pos ha' hz']
  by_contra! h
  exact hsq.not_ge (pow_le_pow_left₀ (norm_nonneg _) h 2)

theorem diskShift_mapsTo (ha : ‖a‖ < 1) :
    MapsTo (diskShift a) (ball 0 1) (ball 0 1) := fun _ hz =>
  mem_ball_zero_iff.mpr (diskShift_norm_lt_one ha (mem_ball_zero_iff.mp hz))

theorem diskShift_neg_comp (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    diskShift (-a) (diskShift a z) = z := by
  have hden := diskShift_denom_ne_zero ha hz.le
  have hden' := diskShift_denom_ne_zero (by simpa using ha : ‖-a‖ < 1)
    (diskShift_norm_lt_one ha hz).le
  change (diskShift a z - (-a)) / (1 - conj (-a) * diskShift a z) = z
  apply (div_eq_iff hden').mpr
  rw [map_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add]
  let d := 1 - conj a * z
  have hmul : d * diskShift a z = z - a := by
    change d * ((z - a) / d) = z - a
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hden]
  have hpre : d * (1 + conj a * diskShift a z) = d + conj a * (z - a) := by
    rw [mul_add, mul_one, mul_left_comm d (conj a), hmul]
  apply mul_left_cancel₀ (show d ≠ 0 from hden)
  calc
    _ = (z - a) + d * a := by rw [mul_add, hmul]
    _ = (d + conj a * (z - a)) * z := by dsimp only [d]; ring
    _ = _ := by rw [← hpre, mul_assoc]; ac_rfl

theorem diskShift_injOn (ha : ‖a‖ < 1) : InjOn (diskShift a) (ball 0 1) := by
  intro z hz w hw he
  rw [← diskShift_neg_comp ha (mem_ball_zero_iff.mp hz), ← diskShift_neg_comp ha (mem_ball_zero_iff.mp hw),
    he]

theorem diskShift_surjOn (ha : ‖a‖ < 1) : SurjOn (diskShift a) (ball 0 1) (ball 0 1) := by
  intro z hz
  have hneg : ‖-a‖ < 1 := by simpa using ha
  exact ⟨diskShift (-a) z, diskShift_mapsTo hneg hz,
    by simpa only [neg_neg] using diskShift_neg_comp hneg (mem_ball_zero_iff.mp hz)⟩

/-- The disk shift preserves convergence of the norm to one, without
requiring convergence of the points themselves. -/
theorem tendsto_norm_diskShift_of_tendsto_norm {ι : Type*} {l : Filter ι} {Z : ι → ℂ}
    (ha : ‖a‖ < 1) (hZ : Tendsto (fun i => ‖Z i‖) l (𝓝 1)) :
    Tendsto (fun i => ‖diskShift a (Z i)‖) l (𝓝 1) := by
  let c := (1 - ‖a‖) / 2
  have hc : 0 < c := div_pos (sub_pos.mpr ha) (by norm_num)
  have hcl : ∀ᶠ i in l, c ≤ ‖1 - conj a * Z i‖ := by
    have lim : Tendsto (fun i => ‖a‖ * ‖Z i‖) l (𝓝 ‖a‖) := by
      simpa only [mul_one] using hZ.const_mul ‖a‖
    filter_upwards [lim.eventually (Iio_mem_nhds (show ‖a‖ < 1 - c by dsimp [c]; linarith))]
      with i hi
    exact (by linarith [show ‖a‖ * ‖Z i‖ < 1 - c from hi] :
      c ≤ 1 - ‖a‖ * ‖Z i‖).trans (diskShift_denom_norm_lower a (Z i))
  have hs : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have ht : Tendsto (fun i => (1 - ‖a‖ ^ 2) * |1 - ‖Z i‖ ^ 2| / c ^ 2) l (𝓝 0) := by
    simpa [Real.norm_eq_abs] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hZ.pow 2)).norm.const_mul
        (1 - ‖a‖ ^ 2)).div_const (c ^ 2)
  have hdiff : Tendsto (fun i => ‖diskShift a (Z i)‖ - 1) l (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [hcl] with i hi
    let s := ‖diskShift a (Z i)‖
    have hcpos := hc.trans_le hi
    have hd : 1 - s ^ 2 =
        (1 - ‖a‖ ^ 2) * (1 - ‖Z i‖ ^ 2) / ‖1 - conj a * Z i‖ ^ 2 := by
      dsimp [s, diskShift]
      rw [norm_div, div_pow, sub_div' (pow_ne_zero _ hcpos.ne'), one_mul, diskShift_sq_identity]
    calc
      ‖s - 1‖ = |1 - s| := by rw [Real.norm_eq_abs, abs_sub_comm]
      _ ≤ |1 - s| * (1 + s) := by
        have hs₀ : 0 ≤ s := norm_nonneg _
        exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      _ = |1 - s ^ 2| := by
        rw [← abs_of_nonneg (show 0 ≤ 1 + s by positivity), ← abs_mul]
        congr 1
        ring
      _ = (1 - ‖a‖ ^ 2) * |1 - ‖Z i‖ ^ 2| / ‖1 - conj a * Z i‖ ^ 2 := by
        rw [hd, abs_div, abs_mul, abs_of_nonneg hs,
          abs_of_nonneg (sq_nonneg ‖1 - conj a * Z i‖)]
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hs (abs_nonneg _)) (sq_pos_of_pos hc)
        (pow_le_pow_left₀ hc.le hi 2)
  simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- Taking a square root after a disk shift and renormalizing at the
puncture strictly increases the norm of the derivative there. -/
theorem norm_deriv_improves {F H : ℂ → ℂ} {a p : ℂ}
    (hp : F p = 0) (hd : deriv F p ≠ 0) (hf : AnalyticAt ℂ F p)
    (hh : AnalyticAt ℂ H p) (ha : ‖a‖ < 1)
    (he : ∀ᶠ z in 𝓝 p, H z ^ 2 = diskShift a (F z)) :
    ‖deriv F p‖ < ‖deriv (fun z => diskShift (H p) (H z)) p‖ := by
  let u := H p
  have hu_sq : ‖u‖ ^ 2 = ‖a‖ := by
    have hh₀ : H p ^ 2 = -a := by simpa only [hp, diskShift_zero] using he.self_of_nhds
    simpa only [u, norm_pow, norm_neg] using congrArg norm hh₀
  have hu : ‖u‖ < 1 := by nlinarith [norm_nonneg u]
  have hF : HasDerivAt (fun z => diskShift a (F z)) ((1 - conj a * a) * deriv F p) p := by
    have h := (hasDerivAt_diskShift ha (by rw [hp, norm_zero]; exact zero_le_one)).comp p
      hf.differentiableAt.hasDerivAt
    simpa [Function.comp_def, hp] using h
  have hH : HasDerivAt (fun z => H z ^ 2) (2 * u * deriv H p) p := by
    simpa [u] using hh.differentiableAt.hasDerivAt.pow 2
  have heq := (hF.congr_of_eventuallyEq he).unique hH
  have hu₀ : 0 < ‖u‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hn := mul_ne_zero (diskShift_denom_ne_zero ha ha.le) hd
    exact hn (by simpa [hz] using heq)
  have hnorm : (1 - ‖a‖ ^ 2) * ‖deriv F p‖ = 2 * ‖u‖ * ‖deriv H p‖ := by
    simpa only [norm_mul, diskShift_numerator_norm a ha, norm_ofNat] using congrArg norm heq
  have hcomp : ‖deriv (fun z => diskShift (H p) (H z)) p‖ = ‖deriv H p‖ / (1 - ‖u‖ ^ 2) := by
    have hder := ((hasDerivAt_diskShift hu hu.le).comp p hh.differentiableAt.hasDerivAt).deriv
    change deriv (fun z => diskShift u (H z)) p =
      ((1 - conj u * u) / (1 - conj u * u) ^ 2) * deriv H p at hder
    rw [hder, norm_mul, norm_div, norm_pow, diskShift_numerator_norm u hu]
    have hpos : 1 - ‖u‖ ^ 2 ≠ 0 := by
      have hlt : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
      exact sub_ne_zero.mpr hlt.ne'
    field_simp
  have hupos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  rw [hcomp]
  apply (lt_div_iff₀ hupos).mpr
  apply (mul_lt_mul_iff_left₀ (show 0 < (2 : ℝ) * ‖u‖ by positivity)).mp
  rw [mul_comm ‖deriv H p‖, ← hnorm, ← hu_sq]
  calc
    _ = (2 * ‖u‖) * ((1 - ‖u‖ ^ 2) * ‖deriv F p‖) := by ring
    _ < (1 + ‖u‖ ^ 2) * ((1 - ‖u‖ ^ 2) * ‖deriv F p‖) := by
      apply mul_lt_mul_of_pos_right _ (mul_pos hupos (norm_pos_iff.mpr hd))
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne')]
    _ = _ := by ring

end

end FiniteJulia
