import FiniteJulia.Estimates.Schwarz

open Bornology Filter Set
open scoped Topology

namespace FiniteJulia

/-- Divide by the power of a function with a simple zero at the origin and unit norm on the
boundary, then apply the maximum modulus principle to the extended quotient. -/
theorem norm_le_mul_norm_pow_of_boundary {D : Set ℂ} (hD : IsOpen D) (hb : IsBounded D)
    (h0 : (0 : ℂ) ∈ D) {f φ g : ℂ → ℂ} {n : ℕ} {C : ℝ}
    (hf : DiffContOnCl ℂ f D) (hφ : DiffContOnCl ℂ φ D) (hφ₀ : φ 0 = 0)
    (hφ' : deriv φ 0 ≠ 0) (hφne : ∀ w ∈ D, w ≠ 0 → φ w ≠ 0)
    (hφboundary : ∀ w ∈ frontier D, ‖φ w‖ = 1) (hg : DifferentiableAt ℂ g 0)
    (hfactor : ∀ᶠ w in 𝓝 (0 : ℂ), f w = w ^ n * g w)
    (hfboundary : ∀ w ∈ frontier D, ‖f w‖ ≤ C) {z : ℂ} (hz : z ∈ D) :
    ‖f z‖ ≤ C * ‖φ z‖ ^ n := by
  let s := dslope φ 0
  have hs := (Complex.differentiableOn_dslope (hD.mem_nhds h0)).mpr hφ.differentiableOn
  have hs₀ : s 0 ≠ 0 := by simpa [s] using hφ'
  have hφeq (w : ℂ) : φ w = w * s w := by
    simpa [s, hφ₀, smul_eq_mul] using (sub_smul_dslope φ 0 w).symm
  let q : ℂ → ℂ := fun w => if w = 0 then g 0 / s 0 ^ n else f w / φ w ^ n
  have hqdiff₀ : DifferentiableAt ℂ q 0 := by
    have hd : DifferentiableAt ℂ (fun w => g w / s w ^ n) 0 :=
      hg.div ((hs.differentiableAt (hD.mem_nhds h0)).pow n) (pow_ne_zero n hs₀)
    apply hd.congr_of_eventuallyEq
    filter_upwards [hfactor] with w hw
    by_cases hw₀ : w = 0
    · simp [q, hw₀]
    · simp only [q, if_neg hw₀, hw, hφeq w, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero n hw₀)
  have hq_ne {w : ℂ} (hw₀ : w ≠ 0) :
      q =ᶠ[𝓝 w] fun v => f v / φ v ^ n := by
    filter_upwards [isOpen_ne.mem_nhds hw₀] with v hv
    simp [q, hv]
  have hφne_cl {w : ℂ} (hw : w ∈ closure D) (hw₀ : w ≠ 0) : φ w ≠ 0 := by
    rw [closure_eq_self_union_frontier] at hw
    rcases hw with hw | hw
    · exact hφne w hw hw₀
    · exact norm_pos_iff.mp (by rw [hφboundary w hw]; exact zero_lt_one)
  have hq : DiffContOnCl ℂ q D := by
    constructor
    · intro w hw
      by_cases hw₀ : w = 0
      · simpa only [hw₀] using hqdiff₀.differentiableWithinAt
      · exact (((hf.differentiableAt hD hw).div ((hφ.differentiableAt hD hw).pow n)
          (pow_ne_zero n (hφne w hw hw₀))).congr_of_eventuallyEq
          (hq_ne hw₀)).differentiableWithinAt
    · intro w hw
      by_cases hw₀ : w = 0
      · simpa only [hw₀] using hqdiff₀.continuousAt.continuousWithinAt
      · exact (((hf.continuousOn w hw).div ((hφ.continuousOn w hw).pow n)
          (pow_ne_zero n (hφne_cl hw hw₀))).congr_of_eventuallyEq_of_mem
          ((hq_ne hw₀).filter_mono nhdsWithin_le_nhds) hw)
  have hqz : ‖q z‖ ≤ C := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hb hq ?_ (subset_closure hz)
    intro w hw
    have hφw := hφboundary w hw
    have hw₀ : w ≠ 0 := by
      rintro rfl
      simp [hφ₀] at hφw
    simpa [q, hw₀, norm_div, norm_pow, hφw] using hfboundary w hw
  have hz_eq : f z = φ z ^ n * q z := by
    by_cases hz₀ : z = 0
    · subst z
      have hf₀ := hfactor.self_of_nhds
      cases n <;> simpa [q, hφ₀] using hf₀
    · simp only [q, if_neg hz₀, mul_comm (φ z ^ n),
        div_mul_cancel₀ _ (pow_ne_zero n (hφne z hz hz₀))]
  rw [hz_eq, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hqz (by positivity)

/-- The residual bound on a bounded domain with a unit-norm function on its boundary. -/
theorem residual_schwarz_of_boundary {p : Polynomial ℂ} {n : ℕ} {R : ℝ}
    (h : JuliaSystem p n) {D : Set ℂ} (hD : IsOpen D) (hb : IsBounded D)
    (h0 : (0 : ℂ) ∈ D) {φ : ℂ → ℂ} (hφ : DiffContOnCl ℂ φ D)
    (hφ₀ : φ 0 = 0) (hφ' : deriv φ 0 ≠ 0) (hφne : ∀ w ∈ D, w ≠ 0 → φ w ≠ 0)
    (hφboundary : ∀ w ∈ frontier D, ‖φ w‖ = 1)
    (hbound : ∀ w ∈ closure D, ‖w‖ ≤ R ∧ ‖Complex.exp w‖ ≤ R)
    {z : ℂ} (hz : z ∈ D) :
    ‖residual p.eval z‖ ≤ (1 + Real.exp R) * circleMax p R * ‖φ z‖ ^ n := by
  obtain ⟨_, _, g, hg, hfactor⟩ := h
  have hd : Differentiable ℂ (residual p.eval) := by
    unfold residual
    fun_prop
  refine norm_le_mul_norm_pow_of_boundary hD hb h0 hd.diffContOnCl hφ hφ₀ hφ' hφne
    hφboundary hg.differentiableAt hfactor ?_ hz
  intro w hw
  obtain ⟨hwr, hwe⟩ := hbound w (frontier_subset_closure hw)
  exact norm_residual_le_circleMax p hwr hwe

end FiniteJulia
