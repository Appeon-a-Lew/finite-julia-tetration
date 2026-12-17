import FiniteJulia.Estimates.LogSector
import FiniteJulia.Estimates.StripDescent
import FiniteJulia.Estimates.EndBounds
import FiniteJulia.Estimates.TipLog
import FiniteJulia.Kneser.AnalyticLog
import Mathlib.Analysis.Complex.OpenMapping

open Filter Set
open scoped Topology

namespace FiniteJulia

private theorem disk_eq_norm_ball (L : ℂ) : disk L = Metric.ball 0 ‖L‖ := by
  ext z
  exact mem_ball_zero_iff.symm

private theorem upperDisk_isOpen (L : ℂ) : IsOpen (upperDisk L) :=
  (disk_eq_norm_ball L ▸ Metric.isOpen_ball).inter isOpen_upperPlane

private theorem upperDisk_convex (L : ℂ) : Convex ℝ (upperDisk L) :=
  (disk_eq_norm_ball L ▸ convex_ball 0 ‖L‖).inter
    (convex_halfSpace_gt ⟨Complex.add_im, Complex.smul_im⟩ 0)

private theorem disk_nhds_neBot {L : ℂ} (h : UpperFixed L) : NeBot (𝓝[disk L] L) := by
  rw [disk_eq_norm_ball, ← mem_closure_iff_nhdsWithin_neBot,
    closure_ball _ (zero_lt_one.trans h.one_lt).ne']
  exact mem_closedBall_zero_iff.mpr le_rfl

theorem UpperFixed.nhdsWithin_upperDisk_neBot {L : ℂ} (h : UpperFixed L) :
    NeBot (𝓝[upperDisk L] L) := by
  rw [upperDisk, nhdsWithin_inter_of_mem'
    (nhdsWithin_le_nhds (isOpen_upperPlane.mem_nhds (show L ∈ upperPlane from h.pos)))]
  exact disk_nhds_neBot h

theorem UpperFixed.nhdsWithin_leftUpper_neBot {L : ℂ} (h : UpperFixed L) :
    NeBot (𝓝[leftDomain L ∩ upperPlane] L) := by
  let p (t : ℝ) : ℂ := (t : ℂ) * L
  have hp : Continuous p := Complex.continuous_ofReal.mul continuous_const
  have hp₁ : p 1 = L := by simp [p]
  have hpath : Tendsto p (𝓝[<] (1 : ℝ)) (𝓝[leftDomain L ∩ upperPlane] L) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hp₁ ▸
      hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hR : 0 < ‖L‖ := zero_lt_one.trans h.one_lt
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change ‖(t : ℂ) * L‖ < ‖L‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact mul_lt_of_lt_one_left hR ht.2
    · change ((t : ℂ) * L).re < L.re
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_lt_of_lt_one_left h.re_pos ht.2
    · change 0 < ((t : ℂ) * L).im
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos ht.1 h.pos
  exact hpath.neBot

theorem UpperFixed.nhdsWithin_rightUpper_neBot {L : ℂ} (h : UpperFixed L) :
    NeBot (𝓝[{z | z ∈ upperDisk L ∧ L.re ≤ z.re}] L) := by
  let p (t : ℝ) : ℂ := (L.re : ℂ) + ((t * L.im : ℝ) : ℂ) * Complex.I
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hp₁ : p 1 = L := by simp [p, Complex.re_add_im]
  have hpath : Tendsto p (𝓝[<] (1 : ℝ)) (𝓝[{z | z ∈ upperDisk L ∧ L.re ≤ z.re}] L) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hp₁ ▸
      hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hre : (p t).re = L.re := by simp [p, Complex.add_re]
    have him : (p t).im = t * L.im := by simp [p, Complex.add_im]
    refine ⟨⟨?_, ?_⟩, hre.ge⟩
    · change ‖p t‖ < ‖L‖
      have hsq := Complex.sq_norm_sub_sq_re (p t)
      rw [hre, him] at hsq
      have hi : t * L.im < L.im := mul_lt_of_lt_one_left h.pos ht.2
      have hsq' := pow_lt_pow_left₀ hi (mul_nonneg ht.1.le h.pos.le) (by decide : 2 ≠ 0)
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
        (by linarith [hsq, hsq', Complex.sq_norm_sub_sq_re L])
    · change 0 < (p t).im
      rw [him]
      exact mul_pos ht.1 h.pos
  exact hpath.neBot

/-- Any finite upper-tip limit of the Abel cylinder is zero. -/
theorem AbelChart.eq_zero_of_cylinder_tendsto {L c : ℂ} {A : ℂ → ℂ} (h : AbelChart L A)
    (hl : Tendsto (cylinder A) (𝓝[disk L] L) (𝓝 c)) : c = 0 := by
  by_contra hc
  have hdiv : Tendsto (fun z => cylinder A z / c) (𝓝[disk L] L) (𝓝 1) := by
    simpa only [div_self hc] using hl.div_const c
  have hpos : ∀ᶠ z in 𝓝[disk L] L, 0 < (cylinder A z / c).re := by
    have h₁ : 0 < (1 : ℂ).re := by simp
    exact hdiv.eventually (Complex.continuous_re.continuousAt.eventually_mem (Ioi_mem_nhds h₁))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpos
  let D := Metric.ball L r ∩ disk L
  let α : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  -- This branch cancels the varying part of the Abel coordinate on the lens.
  let B (z : ℂ) := α * A z - Complex.log (cylinder A z / c)
  have hexp (z : ℂ) : Complex.exp (B z) = c := by
    have hz := cylinder_ne_zero A z
    change Complex.exp (α * A z - Complex.log (cylinder A z / c)) = c
    rw [Complex.exp_sub, Complex.exp_log (div_ne_zero hz hc)]
    change cylinder A z / (cylinder A z / c) = c
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hz]
  have hB (z : ℂ) (hz : z ∈ D) : AnalyticAt ℂ B z :=
    (analyticAt_const.fun_mul (h.holo z hz.2)).sub
      (((h.cylinder_holo hz.2).fun_div (g := fun _ : ℂ => c) analyticAt_const hc).clog
        (Complex.mem_slitPlane_iff.mpr (Or.inl (hball hz))))
  have hBderiv (z : ℂ) (hz : z ∈ D) : deriv B z = 0 := by
    have he := (hB z hz).differentiableAt.hasDerivAt.cexp
    have hh : (fun x => Complex.exp (B x)) = (fun _ => c) := funext hexp
    rw [hh] at he
    have hzder := he.unique (hasDerivAt_const z c)
    exact (mul_eq_zero.mp hzder).resolve_left (Complex.exp_ne_zero _)
  have hDconvex : Convex ℝ D := by
    have hd : disk L = Metric.ball 0 ‖L‖ := by ext z; exact mem_ball_zero_iff.symm
    exact (convex_ball L r).inter (hd ▸ convex_ball 0 ‖L‖)
  have hBconst {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D) : B y = B x := by
    have he := hDconvex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun z hz => (hB z hz).differentiableAt.hasDerivAt.hasDerivWithinAt)
      (fun z hz => by simp [hBderiv z hz]) hx hy
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using he)
      (norm_nonneg _)))
  let v (t : ℝ) : ℂ := (t : ℂ) * L
  have hv : Continuous v := Complex.continuous_ofReal.mul continuous_const
  have hv₁ : v 1 = L := by simp [v]
  have hvn : ∀ᶠ t in 𝓝 (1 : ℝ), v t ∈ Metric.ball L r ∧ Complex.exp (v t) ∈ Metric.ball L r := by
    have hvb := hv.continuousAt.eventually_mem (show Metric.ball L r ∈ 𝓝 (v 1) by
      rw [hv₁]; exact Metric.ball_mem_nhds _ hr)
    have he := (Complex.continuous_exp.comp hv).continuousAt.eventually_mem
      (show Metric.ball L r ∈ 𝓝 (Complex.exp (v 1)) by
        rw [hv₁, h.fixed]; exact Metric.ball_mem_nhds _ hr)
    exact hvb.and he
  have hleft : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t ∧ t < 1 ∧
      v t ∈ Metric.ball L r ∧ Complex.exp (v t) ∈ Metric.ball L r := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num),
      hvn.filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact ⟨ht.1, ht.2, ht'⟩
  obtain ⟨t, ht₀, ht₁, htv, htev⟩ := hleft.exists
  have hR : 0 < ‖L‖ := zero_lt_one.trans h.toUpperFixed.one_lt
  have hz : v t ∈ leftDomain L := by
    constructor
    · change ‖(t : ℂ) * L‖ < ‖L‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]
      exact mul_lt_of_lt_one_left hR ht₁
    · change ((t : ℂ) * L).re < L.re
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_lt_of_lt_one_left h.toUpperFixed.re_pos ht₁
  have hEq := hBconst ⟨htv, hz.1⟩ ⟨htev, h.toUpperFixed.exp_norm_lt hz⟩
  have hstep : B (Complex.exp (v t)) = B (v t) + α := by
    change α * A (Complex.exp (v t)) - Complex.log (cylinder A (Complex.exp (v t)) / c) =
      α * A (v t) - Complex.log (cylinder A (v t) / c) + α
    rw [h.translate _ hz, h.cylinder_eq hz]
    ring
  have hα : α ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [hstep, add_eq_left] at hEq
  exact hα hEq

private theorem logStrip_lands_in {ψ : ℂ → ℂ} {L : ℂ} (hψ : ContinuousAt ψ 0)
    (hψ₀ : ψ 0 = L) {S : Set ℂ} (hS : S ∈ 𝓝 L) :
    ∃ s : ℝ, ∀ u : ℂ, u.re < s → ψ (Complex.exp u) ∈ S := by
  have hp : ψ ⁻¹' S ∈ 𝓝 (0 : ℂ) := hψ.preimage_mem_nhds (hψ₀.symm ▸ hS)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hp
  refine ⟨Real.log r, fun u hu => hball ?_⟩
  rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_log hr]
  exact Real.exp_lt_exp.mpr hu

private theorem descends_of_logarithm {L : ℂ} {W χ T : ℂ → ℂ} (h : UpperFixed L)
    {D₀ : Set ℂ} (hD₀ : IsOpen D₀) (hconv : Convex ℝ D₀) (hupper : upperDisk L ⊆ D₀)
    (hol : AnalyticOnNhd ℂ W D₀)
    (per : ∀ z ∈ leftDomain L, z ∈ upperPlane → W (Complex.exp z) = W z)
    (hbnd : ∃ C : ℝ, ∀ᶠ z in 𝓝[D₀] L, ‖W z‖ ≤ C)
    (hχ : AnalyticAt ℂ χ L) (hχ₀ : χ L = 0) (hχ' : deriv χ L = 1)
    (hχexp : ∀ᶠ z in 𝓝 L, χ (Complex.exp z) = L * χ z)
    (hTan : ∀ᶠ z in 𝓝[D₀] L, AnalyticAt ℂ T z)
    (hTexp : ∀ᶠ z in 𝓝[D₀] L, Complex.exp (T z) = χ z)
    (hTlift : ∀ᶠ z in 𝓝[D₀] L, ∀ u : ℂ,
      -Real.pi < u.im → u.im < 0 → χ z = Complex.exp u → T z = u)
    (hTlim : Tendsto (fun z => stripExp L (T z)) (𝓝[D₀] L) (𝓝 0)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      (∀ᶠ z in 𝓝[D₀] L, W z = G (stripExp L (T z))) ∧
      ∀ V ∈ 𝓝 L, ∀ᶠ t in 𝓝[≠] (0 : ℂ), G t ∈ W '' (upperDisk L ∩ V) := by
  obtain ⟨θ, δ, hδ, hδb, hθ, hθtop, ψ, hψ, hinv, r, hsector⟩ :=
    h.exists_logSector hχ hχ₀ hχ' hχexp
  have hψ₀ : ψ 0 = L := by simpa only [hχ₀] using hinv.self_of_nhds
  let U := leftHalfStrip L r θ δ
  let F (u : ℂ) := W (ψ (Complex.exp u))
  have hF : DifferentiableOn ℂ F U := by
    intro u hu
    have hs := hsector u hu.1 hu.2.1 hu.2.2
    have ha : AnalyticAt ℂ (fun z : ℂ => ψ (Complex.exp z)) u :=
      hs.2.2.1.comp' analyticAt_cexp
    have hWa : AnalyticAt ℂ F u :=
      AnalyticAt.comp' (f := fun z => ψ (Complex.exp z)) (g := W) (hol _ (hupper ⟨hs.1, hs.2.1⟩)) ha
    exact hWa.differentiableAt.differentiableWithinAt
  have hper : ∀ u ∈ U, u + L ∈ U → F (u + L) = F u := by
    intro u hu huL
    have huIm : u.im < θ + δ := by
      have ht := huL.2.2
      rw [Complex.add_im] at ht
      linarith
    have hs := hsector u hu.1 hu.2.1 hu.2.2
    have hshift := hs.2.2.2.2 huIm
    change W (ψ (Complex.exp (u + L))) = W (ψ (Complex.exp u))
    rw [← hshift.1]
    exact per _ ⟨hs.1, hshift.2⟩ hs.2.1
  have hFbound : ∃ C : ℝ, ∃ s : ℝ, ∀ u ∈ U, u.re < s → ‖F u‖ ≤ C := by
    obtain ⟨C, hnear⟩ := hbnd
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    obtain ⟨s, hs⟩ := logStrip_lands_in hψ.continuousAt hψ₀ (Metric.ball_mem_nhds L hr₀)
    refine ⟨C, s, fun u hu hus => ?_⟩
    have hs' := hsector u hu.1 hu.2.1 hu.2.2
    exact hball ⟨hs u hus, hupper ⟨hs'.1, hs'.2.1⟩⟩
  obtain ⟨G, hG, r', hr', hGstrip⟩ :=
    analytic_descent_bounded h.re_pos h.pos hδ hδb hF hper hFbound
  let R (z : ℂ) := G (stripExp L (T z))
  have hProp : ∀ᶠ z in 𝓝[D₀] L,
      AnalyticAt ℂ T z ∧ AnalyticAt ℂ G (stripExp L (T z)) ∧
      Complex.exp (T z) = χ z ∧ ψ (χ z) = z ∧
      (∀ u : ℂ, -Real.pi < u.im → u.im < 0 → χ z = Complex.exp u → T z = u) := by
    filter_upwards [hTan, hTlim.eventually hG.eventually_analyticAt, hTexp,
      hinv.filter_mono nhdsWithin_le_nhds, hTlift] with z hz₁ hz₂ hz₃ hz₄ hz₅
    exact ⟨hz₁, hz₂, hz₃, hz₄, hz₅⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hProp
  let D := Metric.ball L ρ ∩ D₀
  have hDOpen : IsOpen D := Metric.isOpen_ball.inter hD₀
  have hDConnected : IsPreconnected D := by
    exact ((convex_ball L ρ).inter hconv).isPreconnected
  have hRA : AnalyticOnNhd ℂ R D := by
    intro z hz
    obtain ⟨hT, hGz, _, _, _⟩ := hball hz
    have hS : AnalyticAt ℂ (fun y => stripExp L (T y)) z :=
      (analyticAt_const.fun_mul hT).cexp
    exact AnalyticAt.comp' (f := fun y => stripExp L (T y)) (g := G) hGz hS
  -- A point well inside the strip and far to the left lies in the disk neighborhood.
  obtain ⟨s, hs⟩ := logStrip_lands_in hψ.continuousAt hψ₀ (Metric.ball_mem_nhds L hρ)
  let u : ℂ := ⟨min s r' - 1, θ + (L.im + δ) / 2⟩
  have hu₀ : u.re < s := by
    change min s r' - 1 < s
    linarith [min_le_left s r']
  have hu₁ : u.re < r' := by
    change min s r' - 1 < r'
    linarith [min_le_right s r']
  have hu₂ : θ < u.im := by
    change θ < θ + (L.im + δ) / 2
    linarith [h.pos]
  have hu₃ : u.im < θ + L.im + δ := by
    change θ + (L.im + δ) / 2 < θ + L.im + δ
    linarith [h.pos]
  let z₀ := ψ (Complex.exp u)
  have huSector := hsector u (hu₁.trans hr') hu₂ hu₃
  have hz₀ : z₀ ∈ D := ⟨hs u hu₀, hupper ⟨huSector.1, huSector.2.1⟩⟩
  have hχz : χ z₀ = Complex.exp u := huSector.2.2.2.1
  have hTz : T z₀ = u := (hball hz₀).2.2.2.2 u (hθ.trans hu₂) (hu₃.trans hθtop) hχz
  have hStripOpen : IsOpen (U ∩ {v : ℂ | v.re < r'}) :=
    (isOpen_leftHalfStrip L r θ δ).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hzStrip : T z₀ ∈ U ∩ {v : ℂ | v.re < r'} := by
    rw [hTz]
    exact ⟨⟨hu₁.trans hr', hu₂, hu₃⟩, hu₁⟩
  -- The selected logarithm stays in the strip near this point, giving an open overlap.
  have heq : W =ᶠ[𝓝 z₀] R := by
    have ht := (hball hz₀).1.continuousAt.eventually_mem (hStripOpen.mem_nhds hzStrip)
    filter_upwards [hDOpen.mem_nhds hz₀, ht] with z hz htz
    obtain ⟨_, _, hExp, hInv, _⟩ := hball hz
    calc
      W z = F (T z) := by change W z = W (ψ (Complex.exp (T z))); rw [hExp, hInv]
      _ = R z := hGstrip _ htz.1 htz.2
  have hWA : AnalyticOnNhd ℂ W D := fun z hz => hol z hz.2
  have hEqOn := hWA.eqOn_of_preconnected_of_eventuallyEq hRA hDConnected hz₀ heq
  refine ⟨G, hG, ?_, ?_⟩
  · have hD : D ∈ 𝓝[D₀] L :=
      Metric.mem_nhdsWithin_iff.mpr ⟨ρ, hρ, subset_rfl⟩
    filter_upwards [hD] with z hz
    exact hEqOn hz
  · intro V hV
    obtain ⟨s, hs⟩ := logStrip_lands_in hψ.continuousAt hψ₀ hV
    filter_upwards [strip_eventually_lift_below (r := r) (θ := θ) h.re_pos h.pos hδ
      (min s r')] with t ht
    obtain ⟨v, hv, hvs, hvt⟩ := ht
    have hside := hsector v hv.1 hv.2.1 hv.2.2
    refine ⟨ψ (Complex.exp v), ⟨⟨hside.1, hside.2.1⟩, hs v (hvs.trans_le (min_le_left _ _))⟩, ?_⟩
    change F v = G t
    rw [← hvt]
    exact hGstrip v hv (hvs.trans_le (min_le_right _ _))

private theorem descends_bounded_on {L : ℂ} {W : ℂ → ℂ} (h : UpperFixed L)
    {D : Set ℂ} (hD : IsOpen D) (hconv : Convex ℝ D)
    (hupper : upperDisk L ⊆ D) (hdisk : D ⊆ disk L) (hol : AnalyticOnNhd ℂ W D)
    (per : ∀ z ∈ leftDomain L, z ∈ upperPlane → W (Complex.exp z) = W z)
    (hbnd : ∃ C : ℝ, ∀ᶠ z in 𝓝[D] L, ‖W z‖ ≤ C) :
    ∃ χ G : ℂ → ℂ, AnalyticAt ℂ χ L ∧ χ L = 0 ∧ deriv χ L = 1 ∧ AnalyticAt ℂ G 0 ∧
      (∀ᶠ z in 𝓝[D] L, W z = G (stripExp L (tipLog L χ z))) ∧
      ∀ V ∈ 𝓝 L, ∀ᶠ t in 𝓝[≠] (0 : ℂ), G t ∈ W '' (upperDisk L ∩ V) := by
  obtain ⟨χ, hχ, hχ₀, hχ', hχexp⟩ := exists_koenigs h.fixed h.one_lt h.pos h.lt
  have hm := nhdsWithin_mono L hdisk
  obtain ⟨G, hG, hW, himage⟩ := descends_of_logarithm h hD hconv hupper hol per hbnd hχ hχ₀ hχ' hχexp
    ((tipLog_analytic h hχ hχ').filter_mono hm) ((tipLog_exp h hχ hχ₀ hχ').filter_mono hm)
    ((tipLog_eq_of_lift h hχ hχ₀ hχ').filter_mono hm) ((tipLog_stripExp_tendsto h hχ hχ').mono_left hm)
  exact ⟨χ, G, hχ, hχ₀, hχ', hG, hW, himage⟩

/-- A periodic holomorphic function bounded near the upper tip descends
to an analytic germ in the strip coordinate. -/
theorem UpperFixed.descends_bounded {L : ℂ} {W : ℂ → ℂ} (h : UpperFixed L)
    (hol : ∀ z ∈ disk L, AnalyticAt ℂ W z) (per : ∀ z ∈ leftDomain L, W (Complex.exp z) = W z)
    (hbnd : ∃ C : ℝ, ∀ᶠ z in 𝓝[disk L] L, ‖W z‖ ≤ C) :
    ∃ χ G : ℂ → ℂ, AnalyticAt ℂ χ L ∧ χ L = 0 ∧ deriv χ L = 1 ∧
      AnalyticAt ℂ G 0 ∧
      ∀ᶠ z in 𝓝[disk L] L, W z = G (stripExp L (tipLog L χ z)) := by
  have ho : IsOpen (disk L) := disk_eq_norm_ball L ▸ Metric.isOpen_ball
  have hc : Convex ℝ (disk L) := disk_eq_norm_ball L ▸ convex_ball 0 ‖L‖
  obtain ⟨χ, G, hχ, hχ₀, hχ', hG, hW, _⟩ :=
    descends_bounded_on h ho hc inter_subset_left subset_rfl hol (fun z hz _ => per z hz) hbnd
  exact ⟨χ, G, hχ, hχ₀, hχ', hG, hW⟩

private theorem upper_descends {L : ℂ} {W : ℂ → ℂ} (h : UpperFixed L)
    (hol : AnalyticOnNhd ℂ W (upperDisk L))
    (per : ∀ z ∈ leftDomain L, z ∈ upperPlane → W (Complex.exp z) = W z)
    (hb : ∀ z ∈ upperDisk L, ‖W z‖ ≤ 1) :
    ∃ G Q : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ Tendsto Q (𝓝[upperDisk L] L) (𝓝 0) ∧
      W =ᶠ[𝓝[upperDisk L] L] (G ∘ Q) ∧
      ∀ V ∈ 𝓝 L, ∀ᶠ t in 𝓝[≠] (0 : ℂ), G t ∈ W '' (upperDisk L ∩ V) := by
  have hnear : ∀ᶠ z in 𝓝[upperDisk L] L, ‖W z‖ ≤ 1 := by
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    exact hb z hz
  obtain ⟨χ, G, hχ, _, hχ', hG, hW, himage⟩ :=
    descends_bounded_on h (upperDisk_isOpen L) (upperDisk_convex L)
      subset_rfl inter_subset_left hol per ⟨1, hnear⟩
  have hcoord := (tipLog_stripExp_tendsto h hχ hχ').mono_left
    (nhdsWithin_mono L (inter_subset_left : upperDisk L ⊆ disk L))
  exact ⟨G, _, hG, hcoord, hW, himage⟩

/-- Bounded periodic holomorphic functions on the upper norm disk have a finite tip limit. -/
theorem UpperFixed.upper_limit {L : ℂ} {W : ℂ → ℂ} (h : UpperFixed L)
    (hol : AnalyticOnNhd ℂ W (upperDisk L))
    (per : ∀ z ∈ leftDomain L, z ∈ upperPlane → W (Complex.exp z) = W z)
    (hb : ∀ z ∈ upperDisk L, ‖W z‖ ≤ 1) : ∃ c : ℂ, Tendsto W (𝓝[upperDisk L] L) (𝓝 c) := by
  obtain ⟨G, Q, hG, hQ, hW, _⟩ := upper_descends h hol per hb
  exact ⟨G 0, (hG.continuousAt.tendsto.comp hQ).congr' hW.symm⟩

/-- Every punctured neighborhood value of a nonconstant descended function is attained
arbitrarily near the tip in the upper disk. -/
theorem UpperFixed.upper_open_at_tip {L c : ℂ} {W : ℂ → ℂ} (h : UpperFixed L)
    (hol : AnalyticOnNhd ℂ W (upperDisk L))
    (per : ∀ z ∈ leftDomain L, z ∈ upperPlane → W (Complex.exp z) = W z)
    (hb : ∀ z ∈ upperDisk L, ‖W z‖ ≤ 1)
    (hlim : Tendsto W (𝓝[upperDisk L] L) (𝓝 c))
    (hnc : ¬ ∃ d, EqOn W (fun _ => d) (upperDisk L))
    {V : Set ℂ} (hV : V ∈ 𝓝 L) : W '' (upperDisk L ∩ V) ∈ 𝓝[≠] c := by
  haveI := h.nhdsWithin_upperDisk_neBot
  obtain ⟨G, Q, hG, hQ, hW, himage⟩ := upper_descends h hol per hb
  have hGc : G 0 = c := tendsto_nhds_unique
    ((hG.continuousAt.tendsto.comp hQ).congr' hW.symm) hlim
  have hGnc : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), G t = G 0 := by
    intro he
    have hw : ∀ᶠ z in 𝓝[upperDisk L] L, W z = G 0 := by
      filter_upwards [hW, hQ.eventually he] with z hz hz'
      exact hz.trans hz'
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hw
    have hnear : Metric.ball L r ∩ upperDisk L ∈ 𝓝[upperDisk L] L :=
      Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, subset_rfl⟩
    obtain ⟨z, hz⟩ := Filter.nonempty_of_mem hnear
    have heq : W =ᶠ[𝓝 z] fun _ => G 0 := by
      filter_upwards [(Metric.isOpen_ball.inter (upperDisk_isOpen L)).mem_nhds hz] with v hv
      exact hball hv
    exact hnc ⟨G 0, hol.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (upperDisk_convex L).isPreconnected hz.2 heq⟩
  have hopen : 𝓝 c ≤ map G (𝓝 0) :=
    hGc ▸ hG.eventually_constant_or_nhds_le_map_nhds_aux.resolve_left hGnc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (himage V hV)
  have hGo : G '' Metric.ball 0 r ∈ 𝓝 c := hopen (image_mem_map (Metric.ball_mem_nhds 0 hr))
  filter_upwards [nhdsWithin_le_nhds hGo, self_mem_nhdsWithin] with y hy hyc
  obtain ⟨t, ht, rfl⟩ := hy
  have ht₀ : t ≠ 0 := fun e => hyc (e ▸ hGc)
  exact hball ⟨ht, ht₀⟩

/-- A periodic holomorphic function vanishing at the upper tip descends
to an analytic germ vanishing at zero. -/
theorem UpperFixed.descends {L : ℂ} {W : ℂ → ℂ} (h : UpperFixed L)
    (hol : ∀ z ∈ disk L, AnalyticAt ℂ W z) (per : ∀ z ∈ leftDomain L, W (Complex.exp z) = W z)
    (lim : Tendsto W (𝓝[disk L] L) (𝓝 0)) :
    ∃ χ G : ℂ → ℂ, AnalyticAt ℂ χ L ∧ χ L = 0 ∧ deriv χ L = 1 ∧
      AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧
      ∀ᶠ z in 𝓝[disk L] L, W z = G (stripExp L (tipLog L χ z)) := by
  haveI := disk_nhds_neBot h
  have hbnd : ∃ C : ℝ, ∀ᶠ z in 𝓝[disk L] L, ‖W z‖ ≤ C := by
    refine ⟨1, ?_⟩
    filter_upwards [lim.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with z hz
    exact (mem_ball_zero_iff.mp hz).le
  obtain ⟨χ, G, hχ, hχ₀, hχ', hG, hW⟩ := h.descends_bounded hol per hbnd
  have hGlim := hG.continuousAt.tendsto.comp (tipLog_stripExp_tendsto h hχ hχ')
  have hEq : W =ᶠ[𝓝[disk L] L] fun z => G (stripExp L (tipLog L χ z)) := hW
  exact ⟨χ, G, hχ, hχ₀, hχ', hG, tendsto_nhds_unique (hGlim.congr' hEq.symm) lim, hW⟩

/-- Boundedness of the cylinder at the upper tip gives a descended germ
vanishing at zero. -/
theorem AbelChart.descends_cylinder {L : ℂ} {A : ℂ → ℂ} (h : AbelChart L A)
    (hbnd : ∃ C : ℝ, ∀ᶠ z in 𝓝[disk L] L, ‖cylinder A z‖ ≤ C) :
    ∃ χ G : ℂ → ℂ, AnalyticAt ℂ χ L ∧ χ L = 0 ∧ deriv χ L = 1 ∧
      AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧
      ∀ᶠ z in 𝓝[disk L] L, cylinder A z = G (stripExp L (tipLog L χ z)) := by
  obtain ⟨χ, G, hχ, hχ₀, hχ', hG, hW⟩ :=
    h.toUpperFixed.descends_bounded (fun _ hz => h.cylinder_holo hz) (fun _ hz => h.cylinder_eq hz)
      hbnd
  have hGlim := hG.continuousAt.tendsto.comp (tipLog_stripExp_tendsto h.toUpperFixed hχ hχ')
  have hEq : cylinder A =ᶠ[𝓝[disk L] L] fun z => G (stripExp L (tipLog L χ z)) := hW
  exact ⟨χ, G, hχ, hχ₀, hχ', hG, h.eq_zero_of_cylinder_tendsto (hGlim.congr' hEq.symm), hW⟩

end FiniteJulia
