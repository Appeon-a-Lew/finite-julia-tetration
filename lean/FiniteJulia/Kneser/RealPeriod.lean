import FiniteJulia.Kneser.GlobalLift
import Mathlib.Analysis.Calculus.Deriv.Slope

open Complex Filter Set
open scoped Topology

namespace FiniteJulia

private theorem axis_im_zero {L : ℂ} {A : ℂ → ℂ}
    (hsym : ∀ z ∈ disk L, A (starRingEnd ℂ z) = starRingEnd ℂ (A z))
    {x : ℝ} (hx : (x : ℂ) ∈ disk L) : (A (x : ℂ)).im = 0 := by
  have he := congrArg Complex.im (hsym (x : ℂ) hx)
  simp only [Complex.conj_ofReal, Complex.conj_im] at he
  linarith

private theorem axis_deriv_im_zero {L : ℂ} {A : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ A (disk L))
    (hsym : ∀ z ∈ disk L, A (starRingEnd ℂ z) = starRingEnd ℂ (A z))
    {x : ℝ} (hx : (x : ℂ) ∈ disk L) : (deriv A (x : ℂ)).im = 0 := by
  have hder := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
    (ha _ hx).differentiableAt.hasDerivAt.comp_ofReal
  have hmem : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ disk L :=
    Complex.continuous_ofReal.continuousAt.eventually_mem ((disk_open L).mem_nhds hx)
  have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] fun t => (A (t : ℂ)).im :=
    hmem.mono fun _ ht => (axis_im_zero hsym ht).symm
  exact (hder.congr_of_eventuallyEq he).unique (hasDerivAt_const x (0 : ℝ))

private theorem axis_deriv_re_nonneg {L : ℂ} {A : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ A (disk L))
    (hsym : ∀ z ∈ disk L, A (starRingEnd ℂ z) = starRingEnd ℂ (A z))
    (hpos : ∀ z ∈ upperDisk L, 0 < (A z).im)
    {x : ℝ} (hx : (x : ℂ) ∈ disk L) : 0 ≤ (deriv A (x : ℂ)).re := by
  let v (t : ℂ) := (x : ℂ) + t * I
  let g (t : ℝ) := (A (v t)).im
  have hv₀ : v 0 = (x : ℂ) := by simp [v]
  have hg₀ : g 0 = 0 := by simpa only [g, Complex.ofReal_zero, hv₀] using axis_im_zero hsym hx
  have hv : HasDerivAt v I 0 := by
    simpa only [one_mul] using ((hasDerivAt_id (0 : ℂ)).mul_const I).const_add (x : ℂ)
  have hD := (ha _ hx).differentiableAt.hasDerivAt.comp_of_eq 0 hv hv₀.symm
  have hg := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hD.comp_ofReal
  change HasDerivAt g ((deriv A (x : ℂ) * I).im) 0 at hg
  rw [Complex.mul_I_im] at hg
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ (fun t (ht : 0 < t) => ne_of_gt ht)
  have hvC : Continuous (fun y : ℝ => v y) := by dsimp [v]; fun_prop
  have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), v t ∈ disk L :=
    hvC.continuousAt.eventually_mem ((disk_open L).mem_nhds (by
      simpa only [Complex.ofReal_zero, hv₀] using hx))
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hg).mono_left hmono)
  filter_upwards [self_mem_nhdsWithin, hmem.filter_mono nhdsWithin_le_nhds] with t ht htD
  have ht₀ : 0 < t := ht
  have hvi : v t ∈ upperPlane := by
    change 0 < (v t).im
    simpa [v, Complex.add_im] using ht₀
  have hgpos : 0 < g t := hpos _ ⟨htD, hvi⟩
  rw [slope_def_module, smul_eq_mul, hg₀, sub_zero, sub_zero]
  exact mul_nonneg (inv_nonneg.mpr ht₀.le) hgpos.le

private theorem axis_deriv_re_pos {L : ℂ} {A : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ A (disk L))
    (hsym : ∀ z ∈ disk L, A (starRingEnd ℂ z) = starRingEnd ℂ (A z))
    (hpos : ∀ z ∈ upperDisk L, 0 < (A z).im)
    (hreg : ∀ z ∈ disk L, deriv A z ≠ 0)
    {x : ℝ} (hx : (x : ℂ) ∈ disk L) : 0 < (deriv A (x : ℂ)).re := by
  have hi := axis_deriv_im_zero ha hsym hx
  apply lt_of_le_of_ne (axis_deriv_re_nonneg ha hsym hpos hx)
  intro he
  exact hreg _ hx (Complex.ext (by simpa using he.symm) (by simpa using hi))

private theorem cylinder_axis_ne_one {L : ℂ} {A : ℂ → ℂ} (h : UpperFixed L)
    (hper : ∀ z ∈ leftDomain L, cylinder A (Complex.exp z) = cylinder A z)
    (hsingle : InjOn (cylinder A) {z | ‖z‖ < ‖L‖ ∧ L.re ≤ z.re})
    {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) : cylinder A (x : ℂ) ≠ cylinder A 1 := by
  have h₁ : (1 : ℂ) ∈ {z | ‖z‖ < ‖L‖ ∧ L.re ≤ z.re} := by
    simpa only [Set.mem_setOf_eq, norm_one, Complex.one_re] using ⟨h.one_lt, h.re_lt_one.le⟩
  have hxR : ‖(x : ℂ)‖ < ‖L‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx₀]
    exact hx₁.trans h.one_lt
  intro he
  by_cases hx : L.re ≤ x
  · have hz : (x : ℂ) ∈ {z | ‖z‖ < ‖L‖ ∧ L.re ≤ z.re} :=
      ⟨hxR, by simpa only [Complex.ofReal_re] using hx⟩
    have hEq := congrArg Complex.re (hsingle hz h₁ he)
    simpa only [Complex.ofReal_re, Complex.one_re] using (hx₁.ne hEq)
  have hz : (x : ℂ) ∈ leftDomain L :=
    ⟨hxR, by simpa only [Complex.ofReal_re] using lt_of_not_ge hx⟩
  have hExpR : 1 < (Complex.exp (x : ℂ)).re := by
    rw [← Complex.ofReal_exp, Complex.ofReal_re]
    exact Real.one_lt_exp_iff.mpr hx₀
  have hExp : Complex.exp (x : ℂ) ∈ {z | ‖z‖ < ‖L‖ ∧ L.re ≤ z.re} :=
    ⟨h.exp_norm_lt hz, h.re_lt_one.le.trans hExpR.le⟩
  have hEq := congrArg Complex.re (hsingle hExp h₁ ((hper _ hz).trans he))
  exact hExpR.ne' (by simpa only [Complex.one_re] using hEq)

private theorem axis_at_one_eq {L : ℂ} {A : ℂ → ℂ} (h : UpperFixed L)
    (hol : AnalyticOnNhd ℂ A (disk L))
    (hsym : ∀ z ∈ disk L, A (starRingEnd ℂ z) = starRingEnd ℂ (A z))
    (hpos : ∀ z ∈ upperDisk L, 0 < (A z).im)
    (hper : ∀ z ∈ leftDomain L, cylinder A (Complex.exp z) = cylinder A z)
    (hsingle : InjOn (cylinder A) {z | ‖z‖ < ‖L‖ ∧ L.re ≤ z.re})
    (hreg : ∀ z ∈ disk L, deriv A z ≠ 0) :
    A 1 = A 0 + 1 := by
  let κ : ℂ := 2 * (Real.pi : ℂ) * I
  have hκ : κ ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  let ar (x : ℝ) := (A (x : ℂ)).re
  have haxis {x : ℝ} (hx : x ∈ Icc 0 1) : (x : ℂ) ∈ disk L := by
    change ‖(x : ℂ)‖ < ‖L‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.trans_lt h.one_lt
  have hDeriv (x : ℝ) (hx : x ∈ Icc 0 1) : HasDerivAt ar (deriv A (x : ℂ)).re x :=
    (hol _ (haxis hx)).differentiableAt.hasDerivAt.real_of_complex
  have hCont : ContinuousOn ar (Icc 0 1) :=
    fun x hx => (hDeriv x hx).continuousAt.continuousWithinAt
  have hMono : StrictMonoOn ar (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..) hCont ?_
    intro x hx
    have hx' := interior_subset hx
    rw [(hDeriv x hx').deriv]
    exact axis_deriv_re_pos hol hsym hpos hreg (haxis hx')
  have h01 : ar 0 < ar 1 :=
    hMono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hzero : (0 : ℂ) ∈ leftDomain L := ⟨by
    simpa only [norm_zero] using zero_lt_one.trans h.one_lt, by
    simpa only [Complex.zero_re] using h.re_pos⟩
  have hCyl := hper 0 hzero
  rw [Complex.exp_zero] at hCyl
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hCyl
  have hInt : A 1 = A 0 + (k : ℂ) := by
    apply mul_left_cancel₀ hκ
    change κ * A 1 = κ * (A 0 + (k : ℂ))
    change κ * A 1 = κ * A 0 + (k : ℂ) * (2 * (Real.pi : ℂ) * I) at hk
    rw [hk, mul_add, mul_comm (k : ℂ)]
  have hIntRe : ar 1 = ar 0 + (k : ℝ) := by
    simpa only [ar, Complex.ofReal_one, Complex.ofReal_zero, Complex.add_re, Complex.intCast_re]
      using congrArg Complex.re hInt
  have hk₀ : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
  have hk₁ : k ≤ 1 := by
    by_contra! hk'
    have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk'
    have ht : ar 0 + 1 ∈ Icc (ar 0) (ar 1) := ⟨by linarith, by linarith⟩
    obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hCont ht
    have hx₀ : 0 < x := lt_of_le_of_ne hx.1 (by intro hr; rw [← hr] at hxeq; linarith)
    have hx₁ : x < 1 := lt_of_le_of_ne hx.2 (by intro hr; rw [hr] at hxeq; linarith)
    have hA0 : (A 0).im = 0 := by
      simpa only [Complex.ofReal_zero] using axis_im_zero hsym (haxis (left_mem_Icc.mpr zero_le_one))
    have hAx : A (x : ℂ) = A 0 + 1 := by
      apply Complex.ext
      · simpa only [ar, Complex.ofReal_zero, Complex.add_re, Complex.one_re] using hxeq
      · rw [axis_im_zero hsym (haxis hx), Complex.add_im, hA0, Complex.one_im, add_zero]
    have hEq : cylinder A (x : ℂ) = cylinder A 0 := by
      unfold cylinder
      rw [hAx, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact cylinder_axis_ne_one h hper hsingle hx₀ hx₁ (hEq.trans hCyl.symm)
  have hk' : k = 1 := by omega
  simpa only [hk', Int.cast_one] using hInt

/-- Positivity above the real axis and injectivity of the Abel cylinder
normalize its integer translation to one. -/
theorem UpperFixed.unit_period {L : ℂ} {A : ℂ → ℂ} (h : UpperFixed L)
    (hol : AnalyticOnNhd ℂ A (disk L))
    (hsym : ∀ z ∈ disk L, A (starRingEnd ℂ z) = starRingEnd ℂ (A z))
    (hpos : ∀ z ∈ upperDisk L, 0 < (A z).im)
    (hper : ∀ z ∈ leftDomain L, cylinder A (Complex.exp z) = cylinder A z)
    (hsingle : InjOn (cylinder A) {z | ‖z‖ < ‖L‖ ∧ L.re ≤ z.re})
    (hreg : ∀ z ∈ disk L, deriv A z ≠ 0) :
    ∀ z ∈ leftDomain L, A (Complex.exp z) = A z + 1 := by
  let κ : ℂ := 2 * (Real.pi : ℂ) * I
  let F (z : ℂ) := κ * A (Complex.exp z)
  let G (z : ℂ) := κ * (A z + 1)
  have hκ : κ ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have ho : IsOpen (leftDomain L) :=
    (disk_open L).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hc : IsPreconnected (leftDomain L) :=
    ((disk_convex L).inter (convex_halfSpace_lt ⟨Complex.add_re, Complex.smul_re⟩ _)).isPreconnected
  have hf : AnalyticOnNhd ℂ F (leftDomain L) :=
    fun z hz => analyticAt_const.fun_mul ((hol _ (h.exp_norm_lt hz)).comp' analyticAt_cexp)
  have hg : AnalyticOnNhd ℂ G (leftDomain L) :=
    fun z hz => analyticAt_const.fun_mul ((hol z hz.1).add analyticAt_const)
  have hzero : (0 : ℂ) ∈ leftDomain L := ⟨by
    simpa only [norm_zero] using zero_lt_one.trans h.one_lt, by
    simpa only [Complex.zero_re] using h.re_pos⟩
  have he₀ : F 0 = G 0 := by
    simp only [F, G, Complex.exp_zero, axis_at_one_eq h hol hsym hpos hper hsingle hreg]
  have he : ∀ z ∈ leftDomain L, Complex.exp (F z) = Complex.exp (G z) := by
    intro z hz
    change Complex.exp (κ * A (Complex.exp z)) = Complex.exp (κ * (A z + 1))
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact hper z hz
  intro z hz
  exact mul_left_cancel₀ hκ (eqOn_of_exp_eq ho hc hf hg hzero he₀ he hz)

private def cylinderSlice (L : ℂ) (t : ℝ) : Set ℂ :=
  {z | z ∈ disk L ∧ ‖z‖ < t ∧ t < ‖Complex.exp z‖ ∧ L.re < (Complex.exp z).re}

private theorem cylinder_injOn_slice {L : ℂ} {A : ℂ → ℂ} (h : UpperFixed L)
    (hper : ∀ z ∈ leftDomain L, cylinder A (Complex.exp z) = cylinder A z)
    (hsingle : InjOn (cylinder A) {z | ‖z‖ < ‖L‖ ∧ L.re ≤ z.re}) (t : ℝ) :
    InjOn (cylinder A) (cylinderSlice L t) := by
  intro z hz w hw heq
  have onLeft {v : ℂ} (hv : v ∈ cylinderSlice L t) (hvr : v.re < L.re) :
      Complex.exp v ∈ {u | ‖u‖ < ‖L‖ ∧ L.re ≤ u.re} ∧
        cylinder A (Complex.exp v) = cylinder A v :=
    ⟨⟨h.exp_norm_lt ⟨hv.1, hvr⟩, hv.2.2.2.le⟩, hper _ ⟨hv.1, hvr⟩⟩
  by_cases hzr : z.re < L.re
  · obtain ⟨hez, hfz⟩ := onLeft hz hzr
    by_cases hwr : w.re < L.re
    · obtain ⟨hew, hfw⟩ := onLeft hw hwr
      have hh := congrArg Complex.log (hsingle hez hew (hfz.trans (heq.trans hfw.symm)))
      rwa [h.log_exp_disk hz.1, h.log_exp_disk hw.1] at hh
    · have he := hsingle hez ⟨hw.1, le_of_not_gt hwr⟩ (hfz.trans heq)
      exact ((ne_of_gt (hw.2.1.trans hz.2.2.1)) (congrArg norm he)).elim
  · by_cases hwr : w.re < L.re
    · obtain ⟨hew, hfw⟩ := onLeft hw hwr
      have he := hsingle ⟨hz.1, le_of_not_gt hzr⟩ hew (heq.trans hfw.symm)
      exact ((ne_of_lt (hz.2.1.trans hw.2.2.1)) (congrArg norm he)).elim
    · exact hsingle ⟨hz.1, le_of_not_gt hzr⟩ ⟨hw.1, le_of_not_gt hwr⟩ heq

/-- Periodicity and injectivity of the cylinder force the Abel derivative to be nonzero. -/
theorem UpperFixed.deriv_ne_zero_of_cylinder_periodic {L : ℂ} {A : ℂ → ℂ}
    (h : UpperFixed L) (hol : AnalyticOnNhd ℂ A (disk L))
    (hper : ∀ z ∈ leftDomain L, cylinder A (Complex.exp z) = cylinder A z)
    (hsingle : InjOn (cylinder A) {z | ‖z‖ < ‖L‖ ∧ L.re ≤ z.re}) :
    ∀ z ∈ disk L, deriv A z ≠ 0 := by
  have hCyl (z : ℂ) (hz : z ∈ disk L) : AnalyticAt ℂ (cylinder A) z :=
    (analyticAt_const.fun_mul (hol z hz)).cexp
  have hright (z : ℂ) (hz : z ∈ disk L) (hre : L.re ≤ z.re) : deriv (cylinder A) z ≠ 0 := by
    obtain ⟨t, ht, ht'⟩ := exists_between (show ‖z‖ < ‖L‖ from hz)
    have hExp := h.exp_right hz hre
    have hS : z ∈ cylinderSlice L t := ⟨hz, ht, ht'.trans_le hExp.1, hExp.2⟩
    have ho : IsOpen (cylinderSlice L t) :=
      (disk_open L).inter ((isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt continuous_const (Complex.continuous_exp.norm)).inter
          (isOpen_lt continuous_const (Complex.continuous_re.comp Complex.continuous_exp))))
    exact deriv_ne_zero_of_analyticAt_injOn_nhds (hCyl z hz) (ho.mem_nhds hS)
      (cylinder_injOn_slice h hper hsingle t)
  have hstep (z : ℂ) (hz : z ∈ leftDomain L) :
      deriv (cylinder A) z = deriv (cylinder A) (Complex.exp z) * Complex.exp z := by
    have hd := (hCyl _ (h.exp_norm_lt hz)).differentiableAt.hasDerivAt.comp z (Complex.hasDerivAt_exp z)
    have ho : IsOpen (leftDomain L) :=
      (disk_open L).inter (isOpen_lt Complex.continuous_re continuous_const)
    have he : cylinder A =ᶠ[𝓝 z] cylinder A ∘ Complex.exp := by
      filter_upwards [ho.mem_nhds hz] with w hw
      exact (hper w hw).symm
    exact (hd.congr_of_eventuallyEq he).deriv
  intro z hz hab
  have hCd : deriv (cylinder A) z = 0 := by
    have hder := (((hol _ hz).differentiableAt.hasDerivAt.const_mul
      (2 * (Real.pi : ℂ) * I)).cexp).deriv
    change deriv (cylinder A) z = _ at hder
    simpa only [hab, mul_zero] using hder
  obtain ⟨a, hcos, hnorm⟩ := fixedPoint_bounds h.fixed h.pos h.lt
  obtain ⟨n, hn, hnr, hprev⟩ := finiteOrbit h.fixed a hcos h.pos hnorm hz
  have hforward (k : ℕ) (hk : k ≤ n) : deriv (cylinder A) (Complex.exp^[k] z) = 0 := by
    induction k with
    | zero => exact hCd
    | succ k ih =>
      have he := hstep _ (hprev k (by omega))
      rw [ih (by omega)] at he
      rw [Function.iterate_succ_apply']
      exact (mul_eq_zero.mp he.symm).resolve_right (Complex.exp_ne_zero _)
  exact hright _ hn hnr (hforward n le_rfl)

end FiniteJulia
