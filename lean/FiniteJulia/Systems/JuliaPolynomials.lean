import FiniteJulia.Systems.JuliaJets
import FiniteJulia.Systems.LinearSystem

/-! Unconditional existence, rationality and uniqueness for every finite degree. -/
namespace FiniteJulia

theorem juliaPoly_system (n : ℕ) : JuliaSystem (juliaPoly n) n :=
  system_of_det (linearSystem_det_ne_zero n)

theorem juliaPoly_unique {n : ℕ} {p : Polynomial ℂ} (h : JuliaSystem p n) :
    p = juliaPoly n :=
  unique_of_det (linearSystem_det_ne_zero n) h

theorem julia_existsUnique (n : ℕ) : ∃! p : Polynomial ℂ, JuliaSystem p n :=
  ⟨juliaPoly n, juliaPoly_system n, fun _ h => juliaPoly_unique h⟩

theorem JuliaSystem.rational {n : ℕ} {p : Polynomial ℂ} (h : JuliaSystem p n) (i : ℕ) :
    ∃ a : ℚ, p.coeff i = (a : ℂ) := by
  rw [juliaPoly_unique h]
  exact juliaPoly_rational _ _

@[simp] theorem juliaPoly_eval_one (n : ℕ) : (juliaPoly n).eval 1 = 1 := by
  cases n with
  | zero => simp [juliaPoly, fromTail_eval]
  | succ n => exact normalized (Nat.succ_pos _) (juliaPoly_system _)

end FiniteJulia
