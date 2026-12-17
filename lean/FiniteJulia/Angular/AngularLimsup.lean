import FiniteJulia.Angular.AngularMeasure
import Mathlib.Order.LiminfLimsup

/-! The angular measure of a set limsup bounds the limsup of the measures. -/

namespace FiniteJulia

open Filter Set

theorem angularMeasure_limsup {E : ℕ → Set ℝ} (hm : ∀ n, MeasurableSet (E n)) :
    limsup (fun n => angularMeasure (E n)) atTop ≤
      angularMeasure {θ : ℝ | ∃ᶠ n in atTop, θ ∈ E n} := by
  by_contra! h
  obtain ⟨c, hrec_c, hc⟩ := exists_between h
  have hco : atTop.IsCoboundedUnder (· ≤ ·) (fun n => angularMeasure (E n)) :=
    isCoboundedUnder_le_of_le atTop (fun n => angularMeasure_nonneg (E n))
  obtain ⟨v, hv, hvc⟩ := extraction_of_frequently_atTop (frequently_lt_of_lt_limsup hco hc)
  have hrec : c ≤ angularMeasure {θ : ℝ | ∃ᶠ n in atTop, θ ∈ E (v n)} :=
    angularMeasure_recurring (fun n => hm (v n)) (Eventually.of_forall fun n => (hvc n).le)
  have hsub : {θ : ℝ | ∃ᶠ n in atTop, θ ∈ E (v n)} ⊆
      {θ : ℝ | ∃ᶠ n in atTop, θ ∈ E n} := by
    intro θ hθ
    exact hv.tendsto_atTop.frequently hθ
  exact hrec_c.not_ge (hrec.trans (angularMeasure_mono hsub))

end FiniteJulia
