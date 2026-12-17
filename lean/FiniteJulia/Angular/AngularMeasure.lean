import FiniteJulia.Angular.RecurringMeasure
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Normalized Lebesgue measure of angles and a bound on a logarithmic
circle average by the proportion of directions over a threshold. -/

namespace FiniteJulia
open MeasureTheory Metric Set Filter Topology
noncomputable section

/-- Angles in one full turn, with total measure one. -/
def angularMeasure (E : Set ℝ) : ℝ :=
  volume.real (Ioc 0 (2 * Real.pi) ∩ E) / (2 * Real.pi)

theorem angularMeasure_mono {E F : Set ℝ} (he : E ⊆ F) :
    angularMeasure E ≤ angularMeasure F := by
  have hfin : volume (Ioc 0 (2 * Real.pi) ∩ F) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  exact div_le_div_of_nonneg_right
    (measureReal_mono (inter_subset_inter_right _ he) hfin) (by positivity)

theorem angularMeasure_nonneg (E : Set ℝ) : 0 ≤ angularMeasure E :=
  div_nonneg measureReal_nonneg (by positivity)

theorem angularMeasure_recurring {E : ℕ → Set ℝ} {c : ℝ}
    (hm : ∀ n, MeasurableSet (E n)) (hc : ∀ᶠ n in atTop, c ≤ angularMeasure (E n)) :
    c ≤ angularMeasure {θ : ℝ | ∃ᶠ n in atTop, θ ∈ E n} := by
  let I := Ioc 0 (2 * Real.pi)
  have hT : 0 < 2 * Real.pi := by positivity
  have he : I ∩ {θ : ℝ | ∃ᶠ n in atTop, θ ∈ E n} =
      {θ : ℝ | ∃ᶠ n in atTop, θ ∈ I ∩ E n} := by
    ext θ
    constructor
    · exact fun ⟨hθ,h⟩ => (show ∃ᶠ n in atTop, θ ∈ E n from h).mono fun _ hx => ⟨hθ,hx⟩
    · intro h
      change ∃ᶠ n in atTop, θ ∈ I ∩ E n at h
      obtain ⟨_,hθ,_⟩ := h.exists
      exact ⟨hθ,h.mono fun _ hx => hx.2⟩
  rw [angularMeasure,le_div_iff₀ hT,he]
  apply recurring_measureReal_lower (fun n => measurableSet_Ioc.inter (hm n)) (fun _ => inter_subset_left)
  exact hc.mono fun _ h => (le_div_iff₀ hT).mp h

theorem angular_log_average {r B M : ℝ} (hr : 0 < r) (hB : 0 < B) (hM : B ≤ M)
    {f : ℂ → ℂ} (hf : Continuous f) (hb : ∀ w ∈ sphere (0:ℂ) r, ‖f w‖ ≤ M) :
    Real.circleAverage (fun w => Real.log (max 1 (‖f w‖ / B))) 0 r ≤
      Real.log (M / B) * angularMeasure {θ : ℝ | B ≤ ‖f (circleMap 0 r θ)‖} := by
  let S : Set ℝ := {θ | B ≤ ‖f (circleMap 0 r θ)‖}
  let D := Real.log (M / B)
  let G (θ : ℝ) := Real.log (max 1 (‖f (circleMap 0 r θ)‖ / B))
  have hcont := (hf.comp (continuous_circleMap 0 r)).norm
  have hS : MeasurableSet S := (isClosed_le continuous_const hcont).measurableSet
  have hG : Continuous G :=
    (continuous_const.max (hcont.div_const B)).log (fun x =>
      (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) _)).ne')
  have hle : G ≤ S.indicator (fun _ => D) := by
    intro θ
    by_cases hθ : θ ∈ S
    · rw [indicator_of_mem hθ]
      apply Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
      exact max_le ((one_le_div hB).mpr hM)
        (div_le_div_of_nonneg_right (hb _ (circleMap_mem_sphere _ hr.le _)) hB.le)
    · rw [indicator_of_notMem hθ]
      have hx := (div_lt_one hB).mpr (lt_of_not_ge (show ¬B ≤ ‖f (circleMap 0 r θ)‖ from hθ))
      simp [G,max_eq_left hx.le]
  have ht : 0 < 2 * Real.pi := by positivity
  have hInt : Integrable G (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    (hG.intervalIntegrable 0 _).1
  have he := integral_mono hInt ((integrable_const D).indicator hS) hle
  rw [setIntegral_indicator hS,setIntegral_const,smul_eq_mul] at he
  rw [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le ht.le]
  exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr ht.le)).trans_eq (by
    change (2 * Real.pi)⁻¹ * (volume.real (Ioc 0 (2 * Real.pi) ∩ S) * D) = D * angularMeasure S
    rw [angularMeasure]
    ring)

end
end FiniteJulia
