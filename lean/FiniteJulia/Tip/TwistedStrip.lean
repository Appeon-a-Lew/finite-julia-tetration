import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Algebra.Order.Floor.Ring

/-! Bounded entire descent of a holomorphic function with a twisted period. -/

namespace FiniteJulia
open Complex Filter Set Topology
noncomputable section

def horizontalStrip (a b : ℝ) : Set ℂ := {z | a < z.im ∧ z.im < b}

def stripTwist (D m : ℂ) : ℂ :=
  1 / 2 + ((((Real.log ‖m‖ + D.re / 2) / D.im : ℝ) : ℂ) * I)

private theorem isOpen_horizontalStrip (a b : ℝ) : IsOpen (horizontalStrip a b) :=
  isOpen_Ioo.preimage continuous_im

private theorem shift_im (D z : ℂ) (n : ℤ) :
    (z + (n : ℂ) * D).im = z.im + (n : ℝ) * D.im := by
  simp [Complex.mul_im]

private theorem exists_shift_mem_horizontal {a b : ℝ} {D : ℂ}
    (hd : 0 < D.im) (hw : D.im < b - a) (z : ℂ) :
    ∃ n : ℤ, z + (n : ℂ) * D ∈ horizontalStrip a b := by
  let c := (a + b - D.im) / 2
  let r := (z.im - c) / D.im
  let k : ℤ := ⌊r⌋
  have h₀ : (k : ℝ) * D.im ≤ z.im - c := (le_div_iff₀ hd).mp (Int.floor_le r)
  have h₁ : z.im - c < ((k : ℝ) + 1) * D.im := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one r)
  refine ⟨-k, ?_⟩
  change a < (z + ((-k : ℤ) : ℂ) * D).im ∧ (z + ((-k : ℤ) : ℂ) * D).im < b
  rw [shift_im, Int.cast_neg]
  dsimp only [c] at h₀ h₁
  constructor <;> nlinarith

theorem stripTwist_re (D m : ℂ) : (stripTwist D m).re = 1 / 2 := by
  simp [stripTwist, Complex.div_re, Complex.normSq_apply]

theorem stripTwist_im (D m : ℂ) :
    (stripTwist D m).im = (Real.log ‖m‖ + D.re / 2) / D.im := by
  simp [stripTwist, Complex.div_im, Complex.normSq_apply]

private theorem unit_twist {D m : ℂ} (hd : 0 < D.im) (hm : m ≠ 0) :
    ‖exp (stripTwist D m * D) * m‖ = 1 := by
  have hmid : (stripTwist D m * D).re = -Real.log ‖m‖ := by
    rw [mul_re, stripTwist_re, stripTwist_im]
    field_simp
    ring
  rw [norm_mul, norm_exp, hmid, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hm),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]

private theorem twist_power_shift {a b : ℝ} {D μ : ℂ} {V : ℂ → ℂ} (hd : 0 < D.im)
    (hshift : ∀ z ∈ horizontalStrip a b, z + D ∈ horizontalStrip a b → V (z + D) = μ * V z)
    (z : ℂ) (n : ℤ) (k : ℕ) (hn : z + (n : ℂ) * D ∈ horizontalStrip a b)
    (hnk : z + ((n + k : ℤ) : ℂ) * D ∈ horizontalStrip a b) :
    V (z + ((n + k : ℤ) : ℂ) * D) = μ ^ k * V (z + (n : ℂ) * D) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : z + ((n + (k + 1 : ℕ) : ℤ) : ℂ) * D =
        z + ((n + k : ℤ) : ℂ) * D + D := by
      push_cast
      ring
    have hmid : z + ((n + k : ℤ) : ℂ) * D ∈ horizontalStrip a b := by
      have h₀ : (z + (n : ℂ) * D).im ≤ (z + ((n + k : ℤ) : ℂ) * D).im := by
        rw [shift_im, shift_im]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h₁ : (z + ((n + k : ℤ) : ℂ) * D).im ≤ (z + ((n + (k + 1 : ℕ) : ℤ) : ℂ) * D).im := by
        rw [shift_im, shift_im]
        push_cast
        linarith
      exact ⟨hn.1.trans_le h₀, h₁.trans_lt hnk.2⟩
    rw [he] at hnk ⊢
    rw [hshift _ hmid hnk, ih hmid, pow_succ', mul_assoc]

private theorem twisted_unit_extension {a b : ℝ} {D μ : ℂ} {V : ℂ → ℂ} (hd : 0 < D.im)
    (hw : D.im < b - a) (hμ : ‖μ‖ = 1)
    (hV : AnalyticOnNhd ℂ V (horizontalStrip a b))
    (hshift : ∀ z ∈ horizontalStrip a b, z + D ∈ horizontalStrip a b → V (z + D) = μ * V z)
    {C : ℝ} (hbound : ∀ z ∈ horizontalStrip a b, ‖V z‖ ≤ C) :
    ∃ c : ℂ, ∀ z ∈ horizontalStrip a b, V z = c := by
  have hμ₀ : μ ≠ 0 := norm_ne_zero_iff.mp (hμ.trans_ne one_ne_zero)
  let T (z : ℂ) (n : ℤ) := z + (n : ℂ) * D
  have hx (z : ℂ) : ∃ n : ℤ, T z n ∈ horizontalStrip a b := exists_shift_mem_horizontal hd hw z
  let k (z : ℂ) : ℤ := (hx z).choose
  have hk (z : ℂ) : T z (k z) ∈ horizontalStrip a b := (hx z).choose_spec
  let W (z : ℂ) := μ ^ (-k z) * V (T z (k z))
  have hsame (z : ℂ) (n m : ℤ) (hn : T z n ∈ horizontalStrip a b) (hm : T z m ∈ horizontalStrip a b) :
      μ ^ (-n) * V (T z n) = μ ^ (-m) * V (T z m) := by
    have horder (i j : ℤ) (hij : i ≤ j) (hi : T z i ∈ horizontalStrip a b)
        (hj : T z j ∈ horizontalStrip a b) :
        μ ^ (-i) * V (T z i) = μ ^ (-j) * V (T z j) := by
      obtain ⟨r, rfl⟩ := Int.le.dest hij
      have hv := twist_power_shift hd hshift z i r hi hj
      change V (T z (i + (r : ℤ))) = μ ^ r * V (T z i) at hv
      have hpow : μ ^ (-(i + (r : ℤ))) * μ ^ r = μ ^ (-i) := by
        rw [← zpow_natCast, ← zpow_add₀ hμ₀]
        congr 1
        omega
      rw [hv, ← mul_assoc, hpow]
    rcases le_total n m with hnm | hmn
    · exact horder n m hnm hn hm
    · exact (horder m n hmn hm hn).symm
  have hW : Differentiable ℂ W := by
    intro z
    let n := k z
    have hN : AnalyticAt ℂ (fun w => μ ^ (-n) * V (T w n)) z :=
      analyticAt_const.fun_mul ((hV _ (hk z)).comp' (f := fun w => T w n) (analyticAt_id.fun_add analyticAt_const))
    apply (hN.congr ?_).differentiableAt
    have htn : ContinuousAt (fun w => T w n) z := continuous_id.continuousAt.add continuousAt_const
    filter_upwards [htn.eventually_mem ((isOpen_horizontalStrip a b).mem_nhds (hk z))] with w hw
    exact hsame w n (k w) hw (hk w)
  have hBW : Bornology.IsBounded (range W) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    change ‖μ ^ (-k z) * V (T z (k z))‖ ≤ C
    rw [norm_mul, norm_zpow, hμ, one_zpow, one_mul]
    exact hbound _ (hk z)
  obtain ⟨c,hc⟩ := hW.exists_const_forall_eq_of_bounded hBW
  refine ⟨c, fun z hz => ?_⟩
  have he := hsame z 0 (k z) (by simpa [T] using hz) (hk z)
  rw [← hc z]
  simpa [T, W] using he

/-- A holomorphic function with a nontrivial normalized multiplier and the
indicated two-sided exponential growth bound vanishes throughout the strip. -/
theorem twisted_strip_vanish {U : ℂ → ℂ} {D m : ℂ} {a b C : ℝ}
    (hd : 0 < D.im) (hw : D.im < b - a) (hm : m ≠ 0)
    (hU : AnalyticOnNhd ℂ U (horizontalStrip a b))
    (hshift : ∀ z ∈ horizontalStrip a b, z + D ∈ horizontalStrip a b → U (z + D) = m * U z)
    (hbound : ∀ z ∈ horizontalStrip a b, ‖U z‖ ≤ C * Real.exp (-z.re / 2))
    (hμ : exp (stripTwist D m * D) * m ≠ 1) :
    EqOn U 0 (horizontalStrip a b) := by
  let κ := stripTwist D m
  let μ := exp (κ * D) * m
  let V (z : ℂ) := exp (κ * z) * U z
  have hκ : κ.re = (1 / 2 : ℝ) := stripTwist_re D m
  have hV : AnalyticOnNhd ℂ V (horizontalStrip a b) := by
    intro z hz
    have he : AnalyticAt ℂ (fun z => exp (κ * z)) z := by fun_prop
    exact he.fun_mul (hU z hz)
  have hVshift : ∀ z ∈ horizontalStrip a b, z + D ∈ horizontalStrip a b → V (z + D) = μ * V z := by
    intro z hz hD
    simp only [V, μ, mul_add, exp_add, hshift z hz hD]
    ring
  have hVB (z : ℂ) (hz : z ∈ horizontalStrip a b) :
      ‖V z‖ ≤ max C 0 * Real.exp (|κ.im| * (|a| + |b|)) := by
    have hzI : |z.im| ≤ |a| + |b| := by
      apply abs_le.mpr
      constructor <;> linarith [hz.1, hz.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
    have hp : -(κ.im * z.im) ≤ |κ.im| * (|a| + |b|) := by
      calc
        _ ≤ |κ.im * z.im| := neg_le_abs _
        _ = |κ.im| * |z.im| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hzI (abs_nonneg _)
    calc
      ‖V z‖ ≤ Real.exp ((κ * z).re) * (max C 0 * Real.exp (-z.re / 2)) := by
        change ‖exp (κ * z) * U z‖ ≤ _
        rw [norm_mul, norm_exp]
        exact mul_le_mul_of_nonneg_left ((hbound z hz).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) (Real.exp_pos _).le
      _ = max C 0 * Real.exp (-(κ.im * z.im)) := by
        rw [mul_left_comm, ← Real.exp_add, mul_re, hκ]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp) (le_max_right _ _)
  obtain ⟨c,hc⟩ := twisted_unit_extension hd hw (unit_twist hd hm) hV hVshift hVB
  let z : ℂ := ⟨0, (a + b - D.im) / 2⟩
  have hz : z ∈ horizontalStrip a b := by
    change a < (a + b - D.im) / 2 ∧ (a + b - D.im) / 2 < b
    constructor <;> linarith
  have hzD : z + D ∈ horizontalStrip a b := by
    change a < (z + D).im ∧ (z + D).im < b
    rw [add_im]
    change a < (a + b - D.im) / 2 + D.im ∧ (a + b - D.im) / 2 + D.im < b
    constructor <;> linarith
  have he : c = μ * c := calc
    c = V (z + D) := (hc (z + D) hzD).symm
    _ = μ * V z := hVshift z hz hzD
    _ = μ * c := by rw [hc z hz]
  have hcz : c = 0 := by
    have hz := mul_eq_zero.mp (show (μ - 1) * c = 0 by linear_combination -he)
    exact hz.resolve_left (sub_ne_zero.mpr hμ)
  intro w hw
  have hz := hc w hw
  change exp (κ * w) * U w = c at hz
  rw [hcz] at hz
  exact (mul_eq_zero.mp hz).resolve_left (exp_ne_zero _)

end
end FiniteJulia
