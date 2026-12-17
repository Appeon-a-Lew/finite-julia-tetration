import FiniteJulia.Constants.SharpFixedPoint
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The real parametrization of the exponential seam and its derivatives. -/

open Filter Set Topology

namespace FiniteJulia

noncomputable section

def seamT (b x : ℝ) : ℝ :=
  Real.log (Real.sin (b * Real.exp x / (1 + Real.exp x)) / Real.sin (b / (1 + Real.exp x)))

def seamP (b x : ℝ) : ℝ := b * Real.exp x / (1 + Real.exp x)

def seamQ (b x : ℝ) : ℝ := b / (1 + Real.exp x)

def seamSpeed (b x : ℝ) : ℝ := b * Real.exp x / (1 + Real.exp x) ^ 2

def seamLogSlope (t : ℝ) : ℝ := 1 / t - Real.cos t / Real.sin t

theorem seamP_pos {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 < seamP b x := by
  unfold seamP
  positivity

theorem seamQ_pos {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 < seamQ b x := by
  unfold seamQ
  positivity

theorem seamP_add_seamQ (b x : ℝ) : seamP b x + seamQ b x = b := by
  unfold seamP seamQ
  field_simp
  ring

theorem seamSpeed_pos {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 < seamSpeed b x := by
  unfold seamSpeed
  positivity

theorem seamP_lt {b : ℝ} (hb : 0 < b) (x : ℝ) : seamP b x < b := by
  linarith [seamP_add_seamQ b x, seamQ_pos hb x]

theorem seamQ_lt {b : ℝ} (hb : 0 < b) (x : ℝ) : seamQ b x < b := by
  linarith [seamP_add_seamQ b x, seamP_pos hb x]

theorem seamP_div_seamQ {b : ℝ} (hb : 0 < b) (x : ℝ) : seamP b x / seamQ b x = Real.exp x := by
  unfold seamP seamQ
  field_simp

theorem seamSpeed_eq {b : ℝ} (hb : 0 < b) (x : ℝ) :
    seamSpeed b x = seamP b x * seamQ b x / b := by
  unfold seamSpeed seamP seamQ
  field_simp

private theorem hasDerivAt_seamP (b x : ℝ) : HasDerivAt (seamP b) (seamSpeed b x) x := by
  have hd := ((Real.hasDerivAt_exp x).const_mul b).div
    ((Real.hasDerivAt_exp x).const_add 1) (by positivity)
  convert hd using 1
  unfold seamSpeed
  ring

private theorem hasDerivAt_seamQ (b x : ℝ) : HasDerivAt (seamQ b) (-seamSpeed b x) x := by
  have hd := (hasDerivAt_const x b).div ((Real.hasDerivAt_exp x).const_add 1) (by positivity)
  convert hd using 1
  unfold seamSpeed
  ring

private theorem sin_seamP_pos {b : ℝ} (hb : 0 < b) (hbπ : b ≤ Real.pi) (x : ℝ) :
    0 < Real.sin (seamP b x) :=
  Real.sin_pos_of_pos_of_lt_pi (seamP_pos hb x) ((seamP_lt hb x).trans_le hbπ)

private theorem sin_seamQ_pos {b : ℝ} (hb : 0 < b) (hbπ : b ≤ Real.pi) (x : ℝ) :
    0 < Real.sin (seamQ b x) :=
  Real.sin_pos_of_pos_of_lt_pi (seamQ_pos hb x) ((seamQ_lt hb x).trans_le hbπ)

@[simp] theorem seamT_zero (b : ℝ) : seamT b 0 = 0 := by
  by_cases h : Real.sin (b / (1 + 1)) = 0
  · simp [seamT, h]
  · simp [seamT, div_self h]

theorem seamT_analyticAt {b : ℝ} (hb : 0 < b) (hbπ : b ≤ Real.pi) (x : ℝ) :
    AnalyticAt ℝ (seamT b) x := by
  change AnalyticAt ℝ (fun t => Real.log (Real.sin (seamP b t) / Real.sin (seamQ b t))) x
  have hanP : AnalyticAt ℝ (fun t => Real.sin (seamP b t)) x := by
    unfold seamP
    fun_prop (disch := positivity)
  have hanQ : AnalyticAt ℝ (fun t => Real.sin (seamQ b t)) x := by
    unfold seamQ
    fun_prop (disch := positivity)
  exact (hanP.div hanQ (sin_seamQ_pos hb hbπ x).ne').log
    (div_pos (sin_seamP_pos hb hbπ x) (sin_seamQ_pos hb hbπ x))

theorem seamT_deriv_eq {b : ℝ} (hb : 0 < b) (hbπ : b ≤ Real.pi) (x : ℝ) :
    deriv (seamT b) x = seamSpeed b x *
      (Real.cos (seamP b x) / Real.sin (seamP b x) + Real.cos (seamQ b x) / Real.sin (seamQ b x)) := by
  have hp := (sin_seamP_pos hb hbπ x).ne'
  have hq := (sin_seamQ_pos hb hbπ x).ne'
  have hdp := (Real.hasDerivAt_log hp).comp x
    ((Real.hasDerivAt_sin (seamP b x)).comp x (hasDerivAt_seamP b x))
  have hdq := (Real.hasDerivAt_log hq).comp x
    ((Real.hasDerivAt_sin (seamQ b x)).comp x (hasDerivAt_seamQ b x))
  have heq : (Real.log ∘ Real.sin ∘ seamP b) - (Real.log ∘ Real.sin ∘ seamQ b) = seamT b := by
    funext t
    simp only [Function.comp_def, Pi.sub_apply]
    exact (Real.log_div (sin_seamP_pos hb hbπ t).ne' (sin_seamQ_pos hb hbπ t).ne').symm
  have hd := (hdp.sub hdq).deriv
  rw [heq] at hd
  rw [hd]
  ring

theorem seamT_deriv_prod {b : ℝ} (hb : 0 < b) (hbπ : b ≤ Real.pi) (x : ℝ) :
    deriv (seamT b) x = (Real.sin b / b) *
      (seamP b x / Real.sin (seamP b x)) * (seamQ b x / Real.sin (seamQ b x)) := by
  rw [seamT_deriv_eq hb hbπ, seamSpeed_eq hb]
  have hp := (sin_seamP_pos hb hbπ x).ne'
  have hq := (sin_seamQ_pos hb hbπ x).ne'
  have hsin : Real.sin b = Real.sin (seamP b x) * Real.cos (seamQ b x) +
      Real.cos (seamP b x) * Real.sin (seamQ b x) := by
    rw [← Real.sin_add, seamP_add_seamQ]
  rw [hsin]
  field_simp
  ring

theorem seamT_deriv_pos {b : ℝ} (hb : 0 < b) (hbπ : b < Real.pi) (x : ℝ) :
    0 < deriv (seamT b) x := by
  rw [seamT_deriv_prod hb hbπ.le]
  exact mul_pos (mul_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi hb hbπ) hb)
    (div_pos (seamP_pos hb x) (sin_seamP_pos hb hbπ.le x)))
    (div_pos (seamQ_pos hb x) (sin_seamQ_pos hb hbπ.le x))

theorem seamT_log_deriv_eq {b : ℝ} (hb : 0 < b) (hbπ : b < Real.pi) (x : ℝ) :
    deriv (fun t => Real.log (deriv (seamT b) t)) x =
      seamSpeed b x * (seamLogSlope (seamP b x) - seamLogSlope (seamQ b x)) := by
  let g (t : ℝ) := Real.log (Real.sin b / b) +
    (Real.log (seamP b t) - Real.log (Real.sin (seamP b t))) +
    (Real.log (seamQ b t) - Real.log (Real.sin (seamQ b t)))
  have hG (t : ℝ) : Real.log (deriv (seamT b) t) = g t := by
    have hp := (seamP_pos hb t).ne'
    have hq := (seamQ_pos hb t).ne'
    have hsp := (sin_seamP_pos hb hbπ.le t).ne'
    have hsq := (sin_seamQ_pos hb hbπ.le t).ne'
    have hsb := (div_pos (Real.sin_pos_of_pos_of_lt_pi hb hbπ) hb).ne'
    rw [seamT_deriv_prod hb hbπ.le, Real.log_mul (mul_ne_zero hsb (div_ne_zero hp hsp))
      (div_ne_zero hq hsq), Real.log_mul hsb (div_ne_zero hp hsp),
      Real.log_div hp hsp, Real.log_div hq hsq]
  have hp := (Real.hasDerivAt_log (seamP_pos hb x).ne').comp x (hasDerivAt_seamP b x)
  have hq := (Real.hasDerivAt_log (seamQ_pos hb x).ne').comp x (hasDerivAt_seamQ b x)
  have hsp := (Real.hasDerivAt_log (sin_seamP_pos hb hbπ.le x).ne').comp x
    ((Real.hasDerivAt_sin (seamP b x)).comp x (hasDerivAt_seamP b x))
  have hsq := (Real.hasDerivAt_log (sin_seamQ_pos hb hbπ.le x).ne').comp x
    ((Real.hasDerivAt_sin (seamQ b x)).comp x (hasDerivAt_seamQ b x))
  have hd : HasDerivAt g _ x := ((hp.sub hsp).const_add _).add (hq.sub hsq)
  rw [funext hG, hd.deriv]
  unfold seamLogSlope
  ring

end

end FiniteJulia
