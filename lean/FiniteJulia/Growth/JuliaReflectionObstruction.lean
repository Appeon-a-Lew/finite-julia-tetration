import FiniteJulia.Kneser.UpperMaps
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! A real Julia germ cannot agree above the real axis with a holomorphic
logarithmic solution that has precisely one zero at the upper fixed point.
Continuation of the germ through the negative real axis would reflect that
zero across the line of height π. -/

namespace FiniteJulia
open Set Filter Complex Metric
open scoped ComplexConjugate Real Topology
noncomputable section

private def mirrorPi (z : ℂ) : ℂ := conj z + 2 * π * I

private theorem mirrorPi_im (z : ℂ) : (mirrorPi z).im = 2 * π - z.im := by
  simp [mirrorPi,mul_im]
  ring

private theorem exp_mirrorPi (z : ℂ) : exp (mirrorPi z) = conj (exp z) := by
  rw [mirrorPi, exp_periodic, exp_conj]

private def doubleStrip := {z : ℂ | 0 < z.im ∧ z.im < 2 * π}

private theorem doubleStrip_open : IsOpen doubleStrip :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

private theorem doubleStrip_pre : IsPreconnected doubleStrip :=
  (upperPlane_convex.inter (convex_halfSpace_lt
    ⟨Complex.add_im, Complex.smul_im⟩ (2 * π))).isPreconnected

private theorem mirrorPi_maps {z : ℂ} (hz : z ∈ doubleStrip) : mirrorPi z ∈ doubleStrip := by
  change 0 < z.im ∧ z.im < 2 * π at hz
  unfold doubleStrip
  simp only [mem_setOf_eq,mirrorPi_im]
  constructor <;> linarith

private theorem reflected_holomorphic {G : ℂ → ℂ} (hg : AnalyticOnNhd ℂ G upperPlane) :
    AnalyticOnNhd ℂ (fun z => conj (G (mirrorPi z))) doubleStrip := by
  apply DifferentiableOn.analyticOnNhd _ doubleStrip_open
  intro z hz
  have hh : DifferentiableAt ℂ (fun w => G (w + 2 * π * I)) (conj z) :=
    (hg _ (mirrorPi_maps hz).1).differentiableAt.comp (conj z)
      (differentiableAt_id.add_const _)
  have he := hh.conj_conj
  rw [conj_conj] at he
  exact he.differentiableWithinAt

private def leftUpper := {z : ℂ | 0 < z.im ∧ z.re < 0}

private theorem leftUpper_open : IsOpen leftUpper :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_re continuous_const)

private theorem leftUpper_pre : IsPreconnected leftUpper :=
  (upperPlane_convex.inter (convex_halfSpace_lt ⟨Complex.add_re, Complex.smul_re⟩ 0)).isPreconnected

private theorem leftUpper_exp {z : ℂ} (hz : z ∈ leftUpper) {L : ℂ} (h : UpperFixed L) :
    exp z ∈ disk L := by
  change ‖exp z‖ < ‖L‖
  rw [norm_exp]
  exact (Real.exp_lt_one_iff.mpr hz.2).trans h.one_lt

private theorem leftUpper_continuation {L : ℂ} (h : UpperFixed L)
    {F G : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F (disk L))
    (hg : AnalyticOnNhd ℂ G upperPlane)
    (hlog : ∀ z ∈ upperPlane, G z = z * G (log z))
    (hfg : EqOn F G (upperDisk L)) :
    ∀ z ∈ leftUpper, F (exp z) = exp z * G z := by
  have hf' : AnalyticOnNhd ℂ (fun z => F (exp z)) leftUpper :=
    fun z hz => (hf (exp z) (leftUpper_exp hz h)).comp' analyticAt_cexp
  have hg' : AnalyticOnNhd ℂ (fun z => exp z * G z) leftUpper :=
    fun z hz => analyticAt_cexp.fun_mul (hg z hz.1)
  let z₀ := (-1:ℂ) + I
  have hz₀ : z₀ ∈ leftUpper := by norm_num [leftUpper,z₀]
  have hπ : z₀.im < π := by simp [z₀]; linarith [Real.pi_gt_three]
  apply hf'.eqOn_of_preconnected_of_eventuallyEq hg' leftUpper_pre hz₀
  filter_upwards [leftUpper_open.eventually_mem hz₀,
    (isOpen_lt continuous_im continuous_const).eventually_mem hπ] with z hz hzp
  have hz' : 0 < z.im := hz.1
  have hei : exp z ∈ upperPlane := by
    change 0 < (exp z).im
    rw [exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz' hzp)
  change F (exp z) = exp z * G z
  rw [hfg ⟨leftUpper_exp hz h,hei⟩,hlog _ hei, log_exp (by linarith [Real.pi_pos]) hzp.le]

/-- The real symmetry at zero is incompatible with the unique simple zero
of a global Koenigs field in the upper half-plane. -/
theorem julia_reflection_obstruction {L : ℂ} (h : UpperFixed L)
    {F G : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F (disk L))
    (hreal : ∀ z ∈ disk L, F (conj z) = conj (F z))
    (hg : AnalyticOnNhd ℂ G upperPlane)
    (hlog : ∀ z ∈ upperPlane, G z = z * G (log z))
    (hz : G L = 0) (huniq : ∀ z ∈ upperPlane, G z = 0 → z = L)
    (hfg : EqOn F G (upperDisk L)) : False := by
  have he := leftUpper_continuation h hf hg hlog hfg
  have hg' : AnalyticOnNhd ℂ G doubleStrip := fun z hx => hg z hx.1
  let z₀ := (-1:ℂ) + I
  have hz₀ : z₀ ∈ doubleStrip := by
    norm_num [doubleStrip,z₀]
    linarith [Real.pi_gt_three]
  have hx₀ : z₀.re < 0 := by norm_num [z₀]
  have heq : EqOn G (fun z => conj (G (mirrorPi z))) doubleStrip := by
    apply hg'.eqOn_of_preconnected_of_eventuallyEq (reflected_holomorphic hg)
      doubleStrip_pre hz₀
    filter_upwards [doubleStrip_open.eventually_mem hz₀,
      (isOpen_lt continuous_re continuous_const).eventually_mem hx₀] with z hzs hx
    have hzL : z ∈ leftUpper := ⟨hzs.1,hx⟩
    have hm : mirrorPi z ∈ leftUpper :=
      ⟨(mirrorPi_maps hzs).1, by simpa [mirrorPi,mul_re] using hx⟩
    have hmir := he _ hm
    rw [exp_mirrorPi, hreal _ (leftUpper_exp hzL h), he _ hzL, map_mul] at hmir
    have hv := mul_left_cancel₀ (show conj (exp z) ≠ 0 by simp [exp_ne_zero]) hmir
    simpa using congrArg conj hv
  have hLs : L ∈ doubleStrip := ⟨h.pos,by linarith [h.lt, Real.pi_pos]⟩
  have hzero : G (mirrorPi L) = 0 := by
    have he' : G L = conj (G (mirrorPi L)) := heq hLs
    simpa [hz] using he'.symm
  have heL := congrArg Complex.im (huniq _ (mirrorPi_maps hLs).1 hzero)
  rw [mirrorPi_im] at heL
  linarith [h.lt,Real.pi_pos]

end
end FiniteJulia
