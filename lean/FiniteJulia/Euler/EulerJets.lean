import FiniteJulia.Euler.EulerOperator
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! For a holomorphic test function, the change of variable
x ↦ x (1-w)^a turns Euler differentiation into a combination of two
successive Taylor coefficients. Under the rank condition this is a convex
combination. -/

open Filter Topology Complex
namespace FiniteJulia
noncomputable section

def stepJets (c : ℂ) (h : ℂ → ℂ) (w : ℂ) :=
  (1-c) * h w + c * (1-w) * deriv h w

private theorem hasDeriv_iter {h : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z) (m : ℕ) :
    HasDerivAt (iteratedDeriv m h) (iteratedDeriv (m+1) h z) z := by
  have ha : AnalyticAt ℂ (iteratedDeriv m h) z := by
    induction m with
    | zero => simpa only [iteratedDeriv_zero] using hh
    | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv
  rw [iteratedDeriv_succ (n := m)]
  exact ha.differentiableAt.hasDerivAt

private theorem stepJets_deriv (c : ℂ) {h : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z) (m : ℕ) :
    iteratedDeriv m (stepJets c h) z =
      (1-(m+1:ℂ)*c) * iteratedDeriv m h z +
        c * (1-z) * iteratedDeriv (m+1) h z := by
  induction m generalizing z with
  | zero => simp [stepJets]
  | succ m ih =>
    have he : iteratedDeriv m (stepJets c h) =ᶠ[𝓝 z]
        fun w => (1-(m+1:ℂ)*c) * iteratedDeriv m h w +
          c * (1-w) * iteratedDeriv (m+1) h w := by
      filter_upwards [hh.eventually_analyticAt] with w hw
      exact ih hw
    have hd := ((hasDeriv_iter hh m).const_mul (1-(m+1:ℂ)*c)).add
      ((((hasDerivAt_id' z).const_sub (1:ℂ)).const_mul c).mul (hasDeriv_iter hh (m+1)))
    rw [iteratedDeriv_succ (n := m) (f := stepJets c h), he.deriv_eq]
    refine hd.deriv.trans ?_
    push_cast
    ring

def jetValue (h : ℂ → ℂ) (m : ℕ) := iteratedDeriv m h 0 / (m.factorial:ℂ)

theorem stepJets_coefficient (c : ℝ) {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (m : ℕ) :
    jetValue (stepJets c h) m =
      ((1-(m+1:ℝ)*c : ℝ) : ℂ) * jetValue h m +
      (((m+1:ℝ)*c : ℝ) : ℂ) * jetValue h (m+1) := by
  unfold jetValue
  rw [stepJets_deriv _ hh,Nat.factorial_succ]
  push_cast
  have hn : (m:ℂ)+1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have hf : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp
  ring

theorem stepJets_bound {c B : ℝ} {m : ℕ} {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hc : 0 ≤ c) (hmc : (m+1:ℝ)*c ≤ 1) (hb : ‖jetValue h m‖ ≤ B)
    (hb' : ‖jetValue h (m+1)‖ ≤ B) : ‖jetValue (stepJets c h) m‖ ≤ B := by
  rw [stepJets_coefficient c hh]
  apply (norm_add_le _ _).trans
  have h0 : 0 ≤ (m+1:ℝ)*c := by positivity
  have h1 := sub_nonneg.mpr hmc
  rw [norm_mul,norm_mul, norm_real,norm_real, Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg h1,abs_of_nonneg h0]
  apply (add_le_add (mul_le_mul_of_nonneg_left hb h1)
    (mul_le_mul_of_nonneg_left hb' h0)).trans_eq
  ring

def sectorPower (a : ℝ) (w : ℂ) := exp (a * log (1-w))

def eulerTestSeries (a x : ℝ) (f : ℂ → ℂ) (w : ℂ) :=
  f (x * sectorPower a w) / (1-w)

theorem sectorPower_deriv {a : ℝ} {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (sectorPower a) (-(a * sectorPower a w) / (1-w)) w := by
  have hr : 0 < (1-w).re := by rw [sub_re,one_re]; linarith [re_le_norm w]
  have hs := mem_slitPlane_iff.mpr (Or.inl hr)
  have hd := ((((hasDerivAt_id' w).const_sub (1:ℂ)).clog hs).const_mul (a:ℂ)).cexp
  convert hd using 1
  unfold sectorPower
  ring

theorem sectorPower_holo {a : ℝ} {w : ℂ} (hw : ‖w‖ < 1) :
    AnalyticAt ℂ (sectorPower a) w := by
  have hd : DifferentiableOn ℂ (sectorPower a) (Metric.ball (0:ℂ) 1) := by
    intro z hz
    exact (sectorPower_deriv (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd Metric.isOpen_ball w (mem_ball_zero_iff.mpr hw)

theorem eulerTestSeries_holo (a x : ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    AnalyticAt ℂ (eulerTestSeries a x f) 0 := by
  have hsp : AnalyticAt ℂ (sectorPower a) 0 := sectorPower_holo (by simp)
  exact ((hf.analyticAt _).comp ((analyticAt_const (v := (x:ℂ))).fun_mul hsp)).fun_div
    (analyticAt_const.sub analyticAt_id) (by simp)

def complexEulerStep (e : ℕ) (f : ℂ → ℂ) (z : ℂ) :=
  f z - (z / (e : ℂ)) * deriv f z

theorem complexEulerStep_diff (e : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (complexEulerStep e f) := by
  have hd : Differentiable ℂ (deriv f) := fun z => (hf.analyticAt z).deriv.differentiableAt
  exact hf.sub ((differentiable_id.div_const _).mul hd)

theorem eulerTestSeries_step {a : ℝ} (ha : 0 < a) (x : ℝ) {e : ℕ} (he : 0 < e)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    eulerTestSeries a x (complexEulerStep e f) =ᶠ[𝓝 0]
      stepJets ((1 / (a*e) : ℝ) : ℂ) (eulerTestSeries a x f) := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with w hw
  have hn := mem_ball_zero_iff.mp hw
  have hw1 : 1-w ≠ 0 := sub_ne_zero.mpr (by intro h; rw [← h,norm_one] at hn; exact lt_irrefl _ hn)
  have hd : HasDerivAt (eulerTestSeries a x f) _ w :=
    (((hf _).hasDerivAt.comp w ((sectorPower_deriv (a := a) hn).const_mul (x:ℂ))).div
      ((hasDerivAt_id' w).const_sub (1:ℂ)) hw1)
  have he' : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [stepJets, hd.deriv]
  simp only [eulerTestSeries, complexEulerStep, Function.comp_apply]
  push_cast
  field_simp
  ring

theorem analytic_real_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (x : ℝ) :
    AnalyticAt ℝ (fun y : ℝ => (f y).re) x :=
  (reCLM.analyticAt _).comp (((hf.analyticAt _).restrictScalars (𝕜 := ℝ)).comp
    (ofRealCLM.analyticAt x))

theorem eulerStep_real_of_entire (e : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    eulerStep e (fun y : ℝ => (f y).re) = fun y : ℝ => (complexEulerStep e f y).re := by
  funext y
  have hd : HasDerivAt (fun y : ℝ => (f y).re) (deriv f (y:ℂ)).re y :=
    (hf (y:ℂ)).hasDerivAt.real_of_complex
  rw [eulerStep, hd.deriv, complexEulerStep, sub_re, ← ofReal_natCast, ← ofReal_div,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

def EulerSpaced (a : ℝ) : List ℕ → Prop
  | [] => True
  | e :: E => (E.length+1:ℝ) ≤ a * e ∧ EulerSpaced a E

theorem eulerApply_of_jets {E : List ℕ} {a x B : ℝ} (ha : 0 < a)
    (he : EulerSpaced a E) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : ∀ m, m ≤ E.length → ‖jetValue (eulerTestSeries a x f) m‖ ≤ B) :
    |eulerApply E (fun y : ℝ => (f y).re) x| ≤ B := by
  induction E generalizing f with
  | nil =>
    have hb0 := hb 0 (Nat.zero_le _)
    simp [jetValue,eulerTestSeries,sectorPower] at hb0
    exact (abs_re_le_norm _).trans hb0
  | cons e E ih =>
    obtain ⟨hℓ,he'⟩ := he
    have hp : 0 < a * e := lt_of_lt_of_le (by positivity) hℓ
    have he0 : 0 < e := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hp)
    rw [eulerApply,eulerStep_real_of_entire e hf]
    apply ih he' (complexEulerStep_diff e hf)
    intro m hm
    have hk : (m+1:ℝ) * (1 / (a*e)) ≤ 1 := by
      rw [← mul_div_assoc,mul_one,div_le_one hp]
      exact le_trans (by exact_mod_cast Nat.succ_le_succ hm) hℓ
    unfold jetValue
    rw [Filter.EventuallyEq.iteratedDeriv_eq m (eulerTestSeries_step ha x he0 hf)]
    exact stepJets_bound (eulerTestSeries_holo a x hf) (by positivity) hk
      (hb m (by simp; omega)) (hb (m+1) (by simpa))

end
end FiniteJulia
