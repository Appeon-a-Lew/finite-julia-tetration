import FiniteJulia.Kneser.Uniqueness

/-! The Julia equation and the two normalizations allow distinct analytic
solutions on the disk. Each positive integer frequency in the Abel coordinate
gives one such solution. These are alternatives allowed by the local equation,
with no claim that any is a subsequential limit of the polynomials. -/

open Complex Set Filter Metric Topology
open scoped ComplexConjugate
namespace FiniteJulia
noncomputable section

def juliaHarmonic (k : ℕ) (z : ℂ) : ℂ :=
  P z * (1 + sin (k * (2 * Real.pi : ℂ) * kneser z) / 2)

theorem juliaHarmonic_analytic (k : ℕ) : AnalyticOnNhd ℂ (juliaHarmonic k) (ball 0 R) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  have h := (kneser_chart.holo z (mem_ball_zero_iff.mp hz)).differentiableAt
  have hp := (P_analytic z hz).differentiableAt
  unfold juliaHarmonic
  apply DifferentiableAt.differentiableWithinAt
  fun_prop

theorem juliaHarmonic_julia (k : ℕ) {z : ℂ} (hz : z ∈ leftDomain upperFixedPoint) :
    residual (juliaHarmonic k) z = 0 := by
  have h := P_julia hz
  unfold residual at *
  unfold juliaHarmonic
  rw [kneser_chart.translate z hz,mul_add _ (kneser z) 1,mul_one,sin_add_nat_mul_two_pi,← mul_assoc,sub_eq_zero.mp h,sub_self]

theorem juliaHarmonic_normal (k : ℕ) :
    juliaHarmonic k 0 = 1 ∧ juliaHarmonic k 1 = 1 := by
  have h₁ : juliaHarmonic k 1 = 1 := by simp [juliaHarmonic,kneser_chart.normal,P_one]
  have h := juliaHarmonic_julia k (z := 0)
    ⟨by rw [norm_zero]; exact zero_lt_one.trans upperFixedPoint_spec.one_lt,
     by rw [zero_re]; exact upperFixedPoint_spec.re_pos⟩
  simp only [residual,neg_zero,exp_zero,one_mul,h₁,sub_eq_zero] at h
  exact ⟨h.symm,h₁⟩

private theorem kneser_deriv_conj {z : ℂ} (hz : z ∈ disk upperFixedPoint) :
    deriv kneser (conj z) = conj (deriv kneser z) := by
  have hd := (kneser_chart.holo z hz).differentiableAt.hasDerivAt.conj_conj
  have he : kneser =ᶠ[𝓝 (conj z)] conj ∘ kneser ∘ conj := by
    have hconj : conj z ∈ disk upperFixedPoint := by
      change ‖conj z‖ < ‖upperFixedPoint‖
      rw [norm_conj]
      exact hz
    filter_upwards [(disk_open upperFixedPoint).eventually_mem hconj] with w hw
    simp [Function.comp_def,kneser_chart.conj_eq w hw]
  exact (hd.congr_of_eventuallyEq he).deriv

theorem juliaHarmonic_conj (k : ℕ) {z : ℂ} (hz : z ∈ disk upperFixedPoint) :
    juliaHarmonic k (conj z) = conj (juliaHarmonic k z) := by
  have h₁ : (1:ℂ) ∈ disk upperFixedPoint := by
    change ‖(1:ℂ)‖ < ‖upperFixedPoint‖
    rw [norm_one]
    exact upperFixedPoint_spec.one_lt
  have h := (kneser_deriv_conj h₁).symm
  rw [map_one] at h
  simp [juliaHarmonic,P,target,kneser_deriv_conj hz,kneser_chart.conj_eq z hz,h,← sin_conj,map_ofNat]

theorem juliaHarmonic_deriv (k : ℕ) :
    deriv (juliaHarmonic k) 1 = deriv P 1 + k * Real.pi * deriv kneser 1 := by
  have h₁ : ‖(1:ℂ)‖ < R := by rw [norm_one]; exact upperFixedPoint_spec.one_lt
  have h := (kneser_chart.holo 1 h₁).differentiableAt.hasDerivAt
  have hp := (P_analytic 1 (mem_ball_zero_iff.mpr h₁)).differentiableAt.hasDerivAt
  have hd := hp.mul (((h.const_mul ((k:ℂ) * (2 * Real.pi))).csin.div_const 2).const_add 1)
  unfold juliaHarmonic
  apply hd.deriv.trans
  simp only [P_one,kneser_chart.normal,mul_zero,Complex.cos_zero,Complex.sin_zero]
  ring

theorem juliaHarmonic_distinct {k l : ℕ}
    (he : juliaHarmonic k =ᶠ[𝓝 (1 : ℂ)] juliaHarmonic l) : k = l := by
  have h := he.deriv_eq
  rw [juliaHarmonic_deriv,juliaHarmonic_deriv, add_right_inj] at h
  have hd := kneser_chart.conformal 1 (by rw [norm_one]; exact upperFixedPoint_spec.one_lt)
  exact_mod_cast mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (mul_right_cancel₀ hd h)

end
end FiniteJulia
