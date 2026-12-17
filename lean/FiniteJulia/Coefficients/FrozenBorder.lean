import FiniteJulia.Coefficients.FrozenFischer

/-! Retain the first m columns, move the last node to t, and use pure
shift columns everywhere in between. -/

open Matrix Finset
namespace FiniteJulia
noncomputable section

def frozenBorder {m : ℕ} (s : Finset (Fin m)) (t : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  (frozen (s.map Fin.castSuccEmb)).updateCol (Fin.last m)
    (fun i => (t:ℝ)^i.val / (i.val.factorial:ℝ))

def shiftSuffix (m n : ℕ) : Finset (Fin n) := univ.filter fun i => m ≤ i.val ∧ i.val+1 < n

theorem mem_shiftSuffix {m n : ℕ} {i : Fin n} :
    i ∈ shiftSuffix m n ↔ m ≤ i.val ∧ i.val+1 < n := by simp [shiftSuffix]

end
end FiniteJulia
