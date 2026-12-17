import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set MeasureTheory
open scoped Topology
namespace FiniteJulia
noncomputable section

def residual (p : ℂ → ℂ) (z : ℂ) := Complex.exp (-z) * p (Complex.exp z) - p z

def JuliaSystem (p : Polynomial ℂ) (n : ℕ) : Prop :=
  p.natDegree ≤ n ∧ p.eval 0 = 1 ∧
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), residual p.eval z = z ^ n * g z

theorem normalized {p : Polynomial ℂ} {n : ℕ} (hn : 0 < n) (h : JuliaSystem p n) :
    p.eval 1 = 1 := by
  obtain ⟨_, h0, g, _, hg⟩ := h
  simpa [residual, h0, zero_pow hn.ne', sub_eq_zero] using hg.self_of_nhds

theorem jump (p B : ℂ → ℂ) (z : ℂ)
    (h : B (Complex.exp z) * Complex.exp z = B z) :
    B (Complex.exp z) * p (Complex.exp z) - B z * p z = B z * residual p z := by
  unfold residual
  rw [← h, mul_sub, ← mul_assoc, Complex.exp_neg, mul_assoc (B _) (Complex.exp z) (Complex.exp z)⁻¹,
    mul_inv_cancel₀ (Complex.exp_ne_zero z), mul_one]

def rho (β ν : ℝ) := (β - 1) / ν

def moment (β ν c : ℝ) (n : ℕ) :=
  ∫ s in Ioi (0 : ℝ), s ^ (β - 2) * Real.exp (-(c * n) * s ^ ν)

theorem moment_eq {β ν c : ℝ} (hb : 1 < β) (hv : 0 < ν) (hc : 0 < c)
    {n : ℕ} (hn : 0 < n) :
    moment β ν c n =
      (c ^ (-rho β ν) * (1 / ν) * Real.Gamma (rho β ν)) * (n : ℝ) ^ (-rho β ν) := by
  unfold moment rho
  rw [integral_rpow_mul_exp_neg_mul_rpow hv (by linarith) (by positivity),
    show β - 2 + 1 = β - 1 by ring, neg_div, Real.mul_rpow hc.le (by positivity)]
  ring

variable {p : ℕ → ℂ → ℂ} {P : ℂ → ℂ} {M : ℕ → ℝ} {β ν : ℝ} {K : Set ℂ}

/-- Pieces on which the contour majorant is available, and their finite
    unions and pullbacks through the residual domain. -/
inductive Covered (p : ℕ → ℂ → ℂ) (P : ℂ → ℂ) (M : ℕ → ℝ) (β ν : ℝ) :
    Set ℂ → Prop where
  | cap {S : Set ℂ} (C c : ℝ) (hc : 0 < c)
      (bound : ∀ n : ℕ, 0 < n → ∀ x ∈ S,
        ‖p n x - P x‖ ≤ C * moment β ν c n * M n) : Covered p P M β ν S
  | union {S T} : Covered p P M β ν S → Covered p P M β ν T → Covered p P M β ν (S ∪ T)
  | pull {S : Set ℂ} (B D c : ℝ) (hb : 0 ≤ B) (hd : 0 ≤ D) (hc : 0 < c)
      (fac : ∀ x ∈ S, ‖Complex.exp (-x)‖ ≤ B)
      (eqn : ∀ x ∈ S, residual P x = 0)
      (decay : ∀ n : ℕ, 0 < n → ∀ x ∈ S,
        ‖residual (p n) x‖ ≤ D * Real.exp (-c * n) * M n)
      (next : Covered p P M β ν (Complex.exp '' S)) : Covered p P M β ν S

theorem estimate (hb : 1 < β) (hv : 0 < ν) (hm : ∀ n, 0 ≤ M n)
    (h : Covered p P M β ν K) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ x ∈ K,
      ‖p n x - P x‖ ≤ C * (n : ℝ) ^ (-rho β ν) * M n := by
  induction h with
  | cap C c hc bound =>
    refine ⟨C * (c ^ (-rho β ν) * (1 / ν) * Real.Gamma (rho β ν)), ?_⟩
    intro n hn x hx
    simpa only [moment_eq hb hv hc hn, mul_assoc] using bound n hn x hx
  | union _ _ ih jh =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨D, hD⟩ := jh
    refine ⟨max C D, ?_⟩
    intro n hn x hx
    have hM := hm n
    rcases hx with hx | hx
    · exact (hC n hn x hx).trans (by gcongr; exact le_max_left _ _)
    · exact (hD n hn x hx).trans (by gcongr; exact le_max_right _ _)
  | pull B D c hB hD hc fac eqn decay _ ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨A, hA⟩ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (rho β ν) c hc).comp tendsto_natCast_atTop_atTop).bddAbove_range
    refine ⟨B * C + D * A, ?_⟩
    intro n hn x hx
    have hM := hm n
    have ha : (n : ℝ) ^ rho β ν * Real.exp (-c * n) ≤ A := hA ⟨n, rfl⟩
    have he : Real.exp (-c * n) ≤ A * (n : ℝ) ^ (-rho β ν) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact ha
    have ex := sub_eq_zero.mp (eqn x hx)
    change Complex.exp (-x) * P (Complex.exp x) = P x at ex
    calc
      _ = ‖Complex.exp (-x) * (p n (Complex.exp x) - P (Complex.exp x)) -
          residual (p n) x‖ := by unfold residual; rw [mul_sub, ex]; congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ B * (C * (n : ℝ) ^ (-rho β ν) * M n) + D * (A * (n : ℝ) ^ (-rho β ν)) * M n := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul (fac x hx) (hC n hn _ ⟨x, hx, rfl⟩) (norm_nonneg _) hB)
          ((decay n hn x hx).trans (by gcongr))
      _ = _ := by ring

theorem convergence (hb : 1 < β) (hv : 0 < ν) (hm : ∀ n, 0 ≤ M n)
    (h : Covered p P M β ν K)
    (growth : Tendsto (fun n : ℕ => M n / (n : ℝ) ^ rho β ν) atTop (𝓝 0)) :
    TendstoUniformlyOn p P atTop K := by
  obtain ⟨C, hC⟩ := estimate hb hv hm h
  have ht := growth.const_mul C
  rw [mul_zero] at ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with n hn hn'
  intro x hx
  rw [dist_comm, dist_eq_norm]
  apply (hC n hn' x hx).trans_lt
  change C * (M n / (n : ℝ) ^ rho β ν) < ε at hn
  rw [Real.rpow_neg (by positivity), mul_right_comm, mul_assoc, ← div_eq_mul_inv]
  exact hn

end
end FiniteJulia
