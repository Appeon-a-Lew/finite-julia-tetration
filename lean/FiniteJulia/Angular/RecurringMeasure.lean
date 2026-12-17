import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! A uniform measure lower bound survives in the set of points that
belong to infinitely many members of a sequence in a bounded interval. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace FiniteJulia

theorem recurring_measure_lower {E : ℕ → Set ℝ} {c : ℝ≥0∞}
    (hm : ∀ n, MeasurableSet (E n)) (hb : ∀ n, E n ⊆ Ioc (0 : ℝ) (2 * Real.pi))
    (hc : ∀ᶠ n in atTop, c ≤ volume (E n)) :
    c ≤ volume {θ : ℝ | ∃ᶠ n in atTop, θ ∈ E n} := by
  let tail (n : ℕ) := ⋃ k : {k : ℕ // n ≤ k}, E k
  have hsub (n : ℕ) : tail n ⊆ Ioc (0 : ℝ) (2 * Real.pi) := by
    apply iUnion_subset
    intro k
    exact hb k
  have htail_m (n : ℕ) : MeasurableSet (tail n) := MeasurableSet.iUnion fun k => hm k
  have htail_a : Antitone tail := by
    intro n m hnm θ hθ
    obtain ⟨k, hk⟩ := mem_iUnion.mp hθ
    exact mem_iUnion.mpr ⟨⟨k.val, hnm.trans k.property⟩, hk⟩
  have hfin : volume (tail 0) ≠ ∞ :=
    measure_ne_top_of_subset (hsub 0) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hrec : {θ : ℝ | ∃ᶠ n in atTop, θ ∈ E n} = ⋂ n, tail n := by
    ext θ
    simp only [mem_setOf_eq, frequently_atTop, mem_iInter, tail, mem_iUnion]
    exact forall_congr' fun n => ⟨fun ⟨k, hkn, hk⟩ => ⟨⟨k, hkn⟩, hk⟩,
      fun ⟨k, hk⟩ => ⟨k.val, k.property, hk⟩⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  rw [hrec, htail_a.measure_iInter (fun n => (htail_m n).nullMeasurableSet) ⟨0, hfin⟩]
  refine le_iInf fun n => (hN (max n N) (le_max_right _ _)).trans (measure_mono ?_)
  intro θ hθ
  exact mem_iUnion.mpr ⟨⟨max n N, le_max_left _ _⟩, hθ⟩

theorem recurring_measureReal_lower {E : ℕ → Set ℝ} {c : ℝ}
    (hm : ∀ n, MeasurableSet (E n)) (hb : ∀ n, E n ⊆ Ioc (0 : ℝ) (2 * Real.pi))
    (hc : ∀ᶠ n in atTop, c ≤ volume.real (E n)) :
    c ≤ volume.real {θ : ℝ | ∃ᶠ n in atTop, θ ∈ E n} := by
  have hfin : volume (Ioc (0 : ℝ) (2 * Real.pi)) ≠ ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hrec : {θ : ℝ | ∃ᶠ n in atTop, θ ∈ E n} ⊆ Ioc (0 : ℝ) (2 * Real.pi) := by
    intro θ hθ
    obtain ⟨n, hn⟩ := (show ∃ᶠ n in atTop, θ ∈ E n from hθ).exists
    exact hb n hn
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top_of_subset hrec hfin)).mp
  apply recurring_measure_lower hm hb
  filter_upwards [hc] with n hn
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top_of_subset (hb n) hfin)).mpr hn

end FiniteJulia
