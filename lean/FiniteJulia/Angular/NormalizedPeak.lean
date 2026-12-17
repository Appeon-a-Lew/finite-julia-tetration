import FiniteJulia.Angular.AngularGrowth
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The normalized nth root on the unit disk. Its pointwise Poisson
bound follows from the logarithmic estimate by Bernoulli's inequality. -/

namespace FiniteJulia
open Filter Metric Set Topology
noncomputable section

def normalizedRoot (p : Polynomial ℂ) (r : ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  (‖p.eval ((r:ℂ) * z)‖ / circleMax p r) ^ ((n:ℝ)⁻¹)

theorem normalizedRoot_le_one {p : Polynomial ℂ} {r : ℝ} (hr : 0 < r)
    (hM : 0 < circleMax p r) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    normalizedRoot p r n z ≤ 1 := by
  apply Real.rpow_le_one (div_nonneg (norm_nonneg _) hM.le) _ (by positivity)
  apply (div_le_one hM).mpr
  apply norm_eval_le_circleMax
  rw [norm_mul,Complex.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le hz

theorem normalizedRoot_off_peak {p : Polynomial ℂ} {r b q : ℝ} {n : ℕ}
    (hn : 0 < n) (hb : 0 < b) (hq : 0 < q) (hM : q^n < circleMax p r)
    {θ : ℝ} (hθ : ‖p.eval (circleMap 0 r θ)‖ < b^n) :
    normalizedRoot p r n (Complex.exp ((θ:ℂ) * Complex.I)) ≤ b/q := by
  have hM₀ := (pow_pos hq n).trans hM
  rw [normalizedRoot,← circleMap_zero,← Real.pow_rpow_inv_natCast
    (div_nonneg hb.le hq.le) hn.ne',div_pow]
  exact Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hM₀.le)
    ((div_le_div_of_nonneg_right hθ.le hM₀.le).trans
      (div_le_div_of_nonneg_left (pow_nonneg hb.le _) (pow_pos hq _) hM.le)) (by positivity)

/-- The polynomial degree bound forces the maximum normalized root to
be at least t on the circle of radius t. -/
theorem normalizedRoot_inner_max {p : Polynomial ℂ} {r t : ℝ} {n : ℕ}
    (hp : p.natDegree ≤ n) (hn : 0 < n) (hr : 0 < r) (ht : 0 < t) (ht' : t < 1)
    (hM : 0 < circleMax p r) :
    ∃ z : ℂ, ‖z‖ = t ∧ t ≤ normalizedRoot p r n z ∧
      ∀ w : ℂ, ‖w‖ ≤ t → normalizedRoot p r n w ≤ normalizedRoot p r n z := by
  have htr := mul_pos ht hr
  obtain ⟨u,hu,he⟩ := circleMax_attained p htr
  have hm := circleMax_outer hp htr (mul_lt_of_lt_one_left hr ht').le
  rw [he,show r/(t*r) = t⁻¹ by field_simp, inv_pow,inv_mul_eq_div] at hm
  have hr₀ : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ⟨u / (r:ℂ),?_,?_,?_⟩
  · rw [norm_div,hu,Complex.norm_of_nonneg hr.le,mul_div_cancel_right₀ _ hr.ne']
  · rw [normalizedRoot,mul_div_cancel₀ _ hr₀,← Real.pow_rpow_inv_natCast ht.le hn.ne']
    apply Real.rpow_le_rpow (pow_nonneg ht.le _) _ (by positivity)
    rw [le_div_iff₀ hM,mul_comm]
    exact (le_div_iff₀ (pow_pos ht _)).mp hm
  · intro w hw
    rw [normalizedRoot,normalizedRoot,mul_div_cancel₀ _ hr₀,← he]
    refine Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hM.le)
      (div_le_div_of_nonneg_right (norm_eval_le_circleMax _ ?_) hM.le) (by positivity)
    rw [norm_mul,Complex.norm_of_nonneg hr.le,mul_comm]
    exact mul_le_mul_of_nonneg_right hw hr.le

private theorem nth_root_interpolation {A M b q m : ℝ} {n : ℕ}
    (hn : 0 < n) (hb : 0 < b) (hq : b < q) (hM : q^n < M)
    (hA : 0 ≤ A) (hA' : A ≤ M) (hm : 0 ≤ m)
    (h : Real.log (max 1 (A / b^n)) ≤ m * Real.log (M / b^n)) :
    (A/M) ^ ((n:ℝ)⁻¹) ≤ b/q + (1-b/q)*m := by
  have hq₀ := hb.trans hq
  have hM₀ := (pow_pos hq₀ n).trans hM
  have hx := div_pos hb hq₀
  have hx' := (div_lt_one hq₀).mpr hq
  rcases le_total 1 m with hm' | hm'
  · apply (Real.rpow_le_one (div_nonneg hA hM₀.le) ((div_le_one hM₀).mpr hA') (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_left hm' (sub_nonneg.mpr hx'.le)]
  rcases hA.eq_or_lt with h₀ | h₀
  · rw [← h₀,zero_div,Real.zero_rpow (by positivity)]
    exact add_nonneg hx.le (mul_nonneg (sub_nonneg.mpr hx'.le) hm)
  have hlo := Real.log_le_log (pow_pos hq₀ n) hM.le
  rw [Real.log_pow] at hlo
  have hlog := (Real.log_le_log (div_pos h₀ (pow_pos hb n)) (le_max_right _ _)).trans h
  rw [Real.log_div h₀.ne' (pow_pos hb n).ne',Real.log_div hM₀.ne' (pow_pos hb n).ne',
    Real.log_pow] at hlog
  have hno : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (b/q) ^ (1-m) := by
      apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (div_pos h₀ hM₀) _)
        (Real.rpow_pos_of_pos hx _)).mp
      rw [Real.log_rpow (div_pos h₀ hM₀),Real.log_rpow hx,
        Real.log_div h₀.ne' hM₀.ne',Real.log_div hb.ne' hq₀.ne',
        inv_mul_eq_div,div_le_iff₀ hno]
      linarith only [hlog,mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hm')]
    _ ≤ 1 + (1-m) * (b/q-1) := by
      simpa only [add_sub_cancel] using
        rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ b/q-1)
          (sub_nonneg.mpr hm') (sub_le_self 1 hm)
    _ = _ := by ring

/-- Root-form Poisson bound with the angular fraction of the peak set. -/
theorem normalizedRoot_poisson {p : Polynomial ℂ} {r b q t : ℝ} {n : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hb : 0 < b) (hq : b < q) (ht : 0 < t) (ht' : t < 1)
    (hM : q^n < circleMax p r) {z : ℂ} (hz : ‖z‖ ≤ t) :
    normalizedRoot p r n z ≤ b/q + (1-b/q) * ((1+t)/(1-t)) *
      angularMeasure {θ : ℝ | b^n ≤ ‖p.eval (circleMap 0 r θ)‖} := by
  have hw : ‖(r:ℂ)*z‖ ≤ t*r := by
    rw [norm_mul,Complex.norm_of_nonneg hr.le,mul_comm]
    exact mul_le_mul_of_nonneg_right hz hr.le
  rw [mul_assoc (1-b/q)]
  apply nth_root_interpolation hn hb hq hM (norm_nonneg _)
    (norm_eval_le_circleMax _ (hw.trans (mul_lt_of_lt_one_left hr ht').le))
    (mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr ht'.le)) (angularMeasure_nonneg _))
  have he := polynomial_log_threshold hr ht ht' (pow_pos hb _) p
    ((pow_le_pow_left₀ hb.le hq.le n).trans hM.le) hw
  exact he.trans_eq (by ring)

/-- The proposed inequality at the maximizing point of the smaller circle. -/
theorem polynomial_poisson_peak {p : Polynomial ℂ} {r b q t : ℝ} {n : ℕ}
    (hp : p.natDegree ≤ n) (hn : 0 < n) (hr : 0 < r) (hb : 0 < b) (hq : b < q)
    (ht : 0 < t) (ht' : t < 1) (hM : q^n < circleMax p r) :
    t ≤ b/q + (1-b/q) * ((1+t)/(1-t)) *
      angularMeasure {θ : ℝ | b^n ≤ ‖p.eval (circleMap 0 r θ)‖} := by
  obtain ⟨z,hz,h,_⟩ := normalizedRoot_inner_max hp hn hr ht ht'
    ((pow_pos (hb.trans hq) _).trans hM)
  exact h.trans (normalizedRoot_poisson hn hr hb hq ht ht' hM hz.le)

end
end FiniteJulia
