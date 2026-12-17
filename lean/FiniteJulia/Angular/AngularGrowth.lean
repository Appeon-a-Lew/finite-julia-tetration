import FiniteJulia.Angular.AngularMeasure
import FiniteJulia.Growth.InteriorGrowth
import FiniteJulia.Angular.LogMajorant

/-! A quantitative angular lower bound for any polynomial. The key
comparison uses the positive part of the logarithm after normalizing
by the prescribed threshold. -/

namespace FiniteJulia
open Filter Metric Set Topology

theorem circleMax_attained (p : Polynomial ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ z : ℂ, ‖z‖ = r ∧ circleMax p r = ‖p.eval z‖ := by
  have hne : (sphere (0:ℂ) r).Nonempty := ⟨(r:ℂ),mem_sphere_zero_iff_norm.mpr
    (Complex.norm_of_nonneg hr.le)⟩
  obtain ⟨z,hz,h⟩ := (isCompact_sphere (0:ℂ) r).exists_isMaxOn hne p.continuous.norm.continuousOn
  have he := mem_sphere_zero_iff_norm.mp hz
  refine ⟨z,he,le_antisymm (Real.sSup_le ?_ (norm_nonneg _)) (norm_eval_le_circleMax p he.le)⟩
  rintro _ ⟨w,hw,rfl⟩
  exact h hw

theorem polynomial_log_threshold {r t B : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t < 1)
    (hB : 0 < B) (p : Polynomial ℂ) (hM : B ≤ circleMax p r) {z : ℂ} (hz : ‖z‖ ≤ t * r) :
    Real.log (max 1 (‖p.eval z‖ / B)) ≤ (1+t)/(1-t) * (Real.log (circleMax p r / B) *
      angularMeasure {θ : ℝ | B ≤ ‖p.eval (circleMap 0 r θ)‖}) := by
  let P := Polynomial.C (B : ℂ)⁻¹ * p
  have he (w : ℂ) : ‖P.eval w‖ = ‖p.eval w‖ / B := by
    rw [show P = _ from rfl,Polynomial.eval_mul,Polynomial.eval_C,norm_mul,norm_inv,
      Complex.norm_of_nonneg hB.le,div_eq_inv_mul]
  have hl := polynomial_log_majorant (mul_pos ht hr) (mul_lt_of_lt_one_left hr ht') P hz
  simp_rw [he] at hl
  have hK : (r + t*r) / (r - t*r) = (1+t)/(1-t) := by
    rw [show r+t*r=(1+t)*r by ring,show r-t*r=(1-t)*r by ring,mul_div_mul_right _ _ hr.ne']
  rw [hK] at hl
  apply hl.trans
  exact mul_le_mul_of_nonneg_left
    (angular_log_average hr hB hM p.continuous (fun w hw =>
      norm_eval_le_circleMax _ (mem_sphere_zero_iff_norm.mp hw).le))
    (div_nonneg (by positivity) (sub_nonneg.mpr ht'.le))

private theorem interior_half_log {r t B : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t < 1)
    (hB : 0 < B) {p : Polynomial ℂ} {n : ℕ} (hp : p.natDegree ≤ n)
    (hb : B < (t ^ n)^2 * circleMax p r) :
    ∃ z : ℂ, ‖z‖ = t*r ∧
      Real.log (circleMax p r / B) / 2 < Real.log (max 1 (‖p.eval z‖ / B)) := by
  have htr := mul_pos ht hr
  obtain ⟨z,hz,he⟩ := circleMax_attained p htr
  have hm := circleMax_outer hp htr (mul_lt_of_lt_one_left hr ht').le
  rw [he,show r / (t*r) = t⁻¹ by field_simp, inv_pow,inv_mul_eq_div] at hm
  have hlow : t^n * circleMax p r ≤ ‖p.eval z‖ := by
    simpa only [mul_comm] using (le_div_iff₀ (pow_pos ht _)).mp hm
  have hM : 0 < circleMax p r :=
    pos_of_mul_pos_right (hB.trans hb) (sq_nonneg _)
  have hsq : circleMax p r / B < (max 1 (‖p.eval z‖ / B))^2 := by
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hB.le)
      (le_max_right 1 (‖p.eval z‖ / B)) 2)
    rw [div_pow,div_lt_div_iff₀ hB (pow_pos hB _)]
    calc
      _ = (B * circleMax p r) * B := by ring
      _ < ((t^n * circleMax p r)^2) * B := by
        rw [mul_pow, sq (circleMax p r),← mul_assoc]
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hb hM) hB
      _ ≤ ‖p.eval z‖ ^ 2 * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlow _) hB.le
  have hlog := Real.log_lt_log (div_pos hM hB) hsq
  rw [Real.log_pow] at hlog
  norm_num at hlog
  exact ⟨z,hz,by linarith⟩

/-- A polynomial with maximum M on the circle exceeds the threshold B
on a fixed fraction of angles whenever B is less than t^(2n) M. -/
theorem polynomial_peak_measure {r t B : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t < 1)
    (hB : 0 < B) {p : Polynomial ℂ} {n : ℕ} (hp : p.natDegree ≤ n)
    (hb : B < (t ^ n)^2 * circleMax p r) :
    (1-t) / (2*(1+t)) <
      angularMeasure {θ : ℝ | B ≤ ‖p.eval (circleMap 0 r θ)‖} := by
  have hM := hb.trans_le (mul_le_of_le_one_left (circleMax_nonneg _ _)
    (pow_le_one₀ (pow_nonneg ht.le _) (pow_le_one₀ ht.le ht'.le) : (t^n)^2 ≤ 1))
  have hlog := Real.log_pos ((one_lt_div hB).mpr hM)
  obtain ⟨z,hz,hlt⟩ := interior_half_log hr ht ht' hB hp hb
  have h := hlt.trans_le (polynomial_log_threshold hr ht ht' hB p hM.le hz.le)
  have ht₀ : 0 < 1-t := sub_pos.mpr ht'
  have ht₁ : 0 < 1+t := by positivity
  rw [div_lt_iff₀ (by positivity : 0 < 2*(1+t))]
  field_simp at h
  linarith only [h]

theorem polynomial_exponential_peak_measure {r t b q : ℝ} (hr : 0 < r)
    (ht : 0 < t) (ht' : t < 1) (hb : 0 < b) (hbq : b ≤ t^2 * q)
    {p : Polynomial ℂ} {n : ℕ} (hp : p.natDegree ≤ n) (hM : q^n < circleMax p r) :
    (1-t) / (2*(1+t)) <
      angularMeasure {θ : ℝ | b^n ≤ ‖p.eval (circleMap 0 r θ)‖} := by
  refine polynomial_peak_measure hr ht ht' (pow_pos hb _) hp ?_
  calc
    b^n ≤ (t^2*q)^n := pow_le_pow_left₀ hb.le hbq n
    _ = (t^n)^2 * q^n := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm 2 n]
    _ < _ := mul_lt_mul_of_pos_left hM (by positivity)

end FiniteJulia
