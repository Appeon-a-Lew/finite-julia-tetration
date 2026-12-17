import FiniteJulia.Welding.StripLogIterate
import FiniteJulia.Welding.StripTurnChoice
import FiniteJulia.Welding.StripSphere
import FiniteJulia.Welding.StripRepresentatives

open Complex Metric Set
open scoped ComplexConjugate

namespace FiniteJulia

/-- All exterior points on one small sphere at the tip have an orbit
representative in the desired open band of the strip. -/
theorem StripMap.sphere_turn_cover {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F) (hL : UpperFixed L) :
    ∃ r > 0, ∀ z ∈ sphere L r, ‖L‖ < ‖z‖ → ∃ n : ℕ, ∃ v ∈ halfStrip L, v.re < 0 ∧
      (stripMid L F < (F v).im - (n : ℝ) * (2 * Real.pi) ∧
        (F v).im - (n : ℝ) * (2 * Real.pi) < stripMid L F + Real.pi) ∧
      (z = Complex.exp^[n] (stripBase L v) ∨ z = Complex.exp^[n + 1] (stripBase L v)) := by
  obtain ⟨n, x, φ, hx, _, hφ, ⟨j, hj⟩, hleft, hright⟩ := h.turn_choice hL
  let r := ‖L - conj L‖ * Real.exp x
  have hr : 0 < r := by
    rw [show r = ‖L - conj L‖ * Real.exp x from rfl, sub_conj_fixed_norm, abs_of_pos hL.pos]
    exact mul_pos (mul_pos zero_lt_two hL.pos) (Real.exp_pos _)
  refine ⟨r, hr, fun z hz hExt => ?_⟩
  obtain ⟨u, huEq, hu₀, hu₁, huX⟩ := hL.stripBase_sphere_exterior hx hz hExt
  have huRe : u.re < -9 := by linarith only [hx, (abs_lt.mp huX).2]
  have hrep (k : ℕ) : ∃ v : ℂ, |v.re - (x - (k : ℝ) * L.re)| < 0.04 ∧
      |v.im - (u.im + φ + (n : ℝ) * L.im - (k : ℝ) * L.im)| < 0.015 ∧
      z = Complex.exp^[k] (stripBase L v) := by
    obtain ⟨w, _, hw, hwExp⟩ := hL.stripBase_log_iterate huRe k
    let v := w + (j : ℂ) * (2 * (Real.pi : ℂ) * I)
    have hvRe : v.re = w.re := by simp [v, Complex.mul_re, Complex.mul_im]
    have hvIm : v.im = w.im + 2 * Real.pi * (j : ℝ) := by
      simp [v, Complex.mul_re, Complex.mul_im]
      ring
    have hwRe : |w.re - (u.re - (k : ℝ) * L.re)| < 0.015 := by
      simpa [Complex.mul_re] using (abs_re_le_norm _).trans_lt hw
    have hwIm : |w.im - (u.im - (k : ℝ) * L.im)| < 0.015 := by
      simpa [Complex.mul_im] using (abs_im_le_norm _).trans_lt hw
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [hvRe, show w.re - (x - (k : ℝ) * L.re) =
        (w.re - (u.re - (k : ℝ) * L.re)) + (u.re - x) by ring]
      exact (abs_add_le _ _).trans_lt (by linarith only [hwRe, huX])
    · rw [hvIm, hj, show w.im + 2 * Real.pi * (j : ℝ) -
        (u.im + (2 * Real.pi * (j : ℝ) - (n : ℝ) * L.im) + (n : ℝ) * L.im - (k : ℝ) * L.im) =
          w.im - (u.im - (k : ℝ) * L.im) by ring]
      exact hwIm
    · rw [show stripBase L v = stripBase L w from stripBase_add_full_turns L w j, hwExp, huEq]
  have finish (v : ℂ) (hv : v ∈ closedStrip L) (hNeg : v.re < 0) (hvTop : v.im < stripWidth L)
      (hheight₀ : stripMid L F + 2 * Real.pi * (n : ℝ) < stripHeight F v)
      (hheight₁ : stripHeight F v < stripMid L F + Real.pi + 2 * Real.pi * (n : ℝ))
      (hImage : z = Complex.exp^[n] (stripBase L v) ∨
        z = Complex.exp^[n + 1] (stripBase L v)) :
      ∃ k : ℕ, ∃ v ∈ halfStrip L, v.re < 0 ∧
        (stripMid L F < (F v).im - (k : ℝ) * (2 * Real.pi) ∧
          (F v).im - (k : ℝ) * (2 * Real.pi) < stripMid L F + Real.pi) ∧
        (z = Complex.exp^[k] (stripBase L v) ∨ z = Complex.exp^[k + 1] (stripBase L v)) := by
    change stripMid L F + 2 * Real.pi * (n : ℝ) < (F v).im at hheight₀
    change (F v).im < stripMid L F + Real.pi + 2 * Real.pi * (n : ℝ) at hheight₁
    exact ⟨n, v, ⟨hv.1, hv.2.1, hvTop⟩, hNeg,
      ⟨by linarith only [hheight₀], by linarith only [hheight₁]⟩, hImage⟩
  by_cases hlow : u.im ≤ Real.pi / 2
  · obtain ⟨v, hvX, hvI, hvExp⟩ := hrep n
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hvI
    have hv₀ : φ - 0.02 < v.im := by linarith only [hlo, hu₀]
    have hv₁ : v.im < φ + Real.pi / 2 + 0.02 := by linarith only [hhi, hlow]
    obtain ⟨hv, hvNeg, hheight₀, hheight₁⟩ := hleft v hvX hv₀ hv₁
    have hvTop : v.im < stripWidth L := by
      rw [stripWidth]
      linarith only [hv₁, hφ, hL.lt, Real.pi_gt_three]
    exact finish v hv hvNeg hvTop hheight₀ hheight₁ (Or.inl hvExp)
  · obtain ⟨v, hvX, hvI, hvExp⟩ := hrep (n + 1)
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hvI
    simp only [Nat.cast_succ] at hlo hhi
    have hv₀ : φ + Real.pi / 2 - L.im - 0.02 < v.im :=
      by linarith only [hlo, lt_of_not_ge hlow]
    have hv₁ : v.im < φ + Real.pi - L.im + 0.02 := by linarith only [hhi, hu₁]
    obtain ⟨hv, hvNeg, hheight₀, hheight₁⟩ := hright v hvX hv₀ hv₁
    have hvTop : v.im < stripWidth L := by
      rw [stripWidth]
      linarith only [hv₁, hφ, Real.pi_gt_three]
    exact finish v hv hvNeg hvTop hheight₀ hheight₁ (Or.inr hvExp)

end FiniteJulia
