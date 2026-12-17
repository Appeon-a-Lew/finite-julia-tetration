import FiniteJulia.Estimates.Paired
import FiniteJulia.Systems.JuliaPolynomials

/-! Removing the two specified principal parts of the cylinder differential.
No global residue theorem or assumption about the value of an integral is used. -/
open Complex Set Filter Topology
namespace FiniteJulia
noncomputable section

variable {F W : ℂ → ℂ} {x y z : ℂ}

theorem analyticAt_dslope (h : AnalyticAt ℂ F z) (x : ℂ) :
    AnalyticAt ℂ (dslope F x) z := by
  by_cases hz : z = x
  · subst z
    obtain ⟨p, hp⟩ := h
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  have hd : AnalyticAt ℂ (fun t => (F t - F x) / (t - x)) z :=
    (h.fun_sub analyticAt_const).fun_div (analyticAt_id.fun_sub analyticAt_const)
      (sub_ne_zero.mpr hz)
  apply hd.congr
  filter_upwards [eventually_ne_nhds hz] with t ht
  rw [dslope_of_ne _ ht, slope_def_module, smul_eq_mul, div_eq_inv_mul]

/-- In local coordinate W remove F(x)/(z−x) by two divided differences. -/
def regular (F W : ℂ → ℂ) (x : ℂ) : ℂ → ℂ :=
  dslope (fun z => F z * deriv W z / dslope W x z) x

theorem regular_analytic (hF : AnalyticAt ℂ F z) (hW : AnalyticAt ℂ W z)
    (hw : deriv W x ≠ 0) (hinj : W z = W x → z = x) :
    AnalyticAt ℂ (regular F W x) z := by
  apply analyticAt_dslope
  apply (hF.fun_mul hW.deriv).fun_div (analyticAt_dslope hW x)
  by_cases hz : z = x
  · rwa [hz, dslope_same]
  rw [dslope_of_ne _ hz, slope_def_module, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hz))
    (sub_ne_zero.mpr (mt hinj hz))

theorem regular_identity (F : ℂ → ℂ) (hw : deriv W x ≠ 0) (hne : W z ≠ W x) :
    regular F W x z + F x * (z - x)⁻¹ = F z * (W z - W x)⁻¹ * deriv W z := by
  have hz : z ≠ x := mt (congrArg W) hne
  rw [regular, dslope_of_ne _ hz, slope_def_module, smul_eq_mul, dslope_same,
    dslope_of_ne _ hz, slope_def_module, smul_eq_mul]
  have hzx := sub_ne_zero.mpr hz
  have hwx := sub_ne_zero.mpr hne
  field_simp
  ring

def regularPair (F W : ℂ → ℂ) (x y z : ℂ) :=
  regular F W x z - regular F W y z

def kernel (W : ℂ → ℂ) (x y z : ℂ) :=
  (W z - W x)⁻¹ - (W z - W y)⁻¹

theorem regularPair_identity (F : ℂ → ℂ) (hwx : deriv W x ≠ 0) (hwy : deriv W y ≠ 0)
    (hx : W z ≠ W x) (hy : W z ≠ W y) :
    regularPair F W x y z + F x * (z - x)⁻¹ - F y * (z - y)⁻¹ =
    F z * kernel W x y z * deriv W z := by
  unfold regularPair kernel
  linear_combination regular_identity F hwx hx - regular_identity F hwy hy

theorem regularPair_analytic (hF : AnalyticAt ℂ F z) (hW : AnalyticAt ℂ W z)
    (hwx : deriv W x ≠ 0) (hwy : deriv W y ≠ 0)
    (hx : W z = W x → z = x) (hy : W z = W y → z = y) :
    AnalyticAt ℂ (regularPair F W x y) z :=
  (regular_analytic hF hW hwx hx).fun_sub (regular_analytic hF hW hwy hy)

/-- Local bounds on the closure give one bound on the original set, even
when values at the omitted tips are undefined analytically. -/
theorem bound_on_of_locally_bounded {X : Type*} [TopologicalSpace X] {S : Set X}
    {f : X → ℝ} (hS : IsCompact (closure S))
    (h : ∀ z ∈ closure S, ∃ C : ℝ, ∀ᶠ w in 𝓝[S] z, f w ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ S, f w ≤ C := by
  classical
  have aux : ∀ z ∈ closure S, ∃ U ∈ 𝓝 z, ∃ C : ℝ, ∀ w ∈ U, w ∈ S → f w ≤ C := by
    intro z hz
    obtain ⟨C,hC⟩ := h z hz
    exact ⟨_, eventually_nhdsWithin_iff.mp hC, C, fun _ hw => hw⟩
  choose U hU C hC using aux
  obtain ⟨t, ht⟩ := hS.elim_nhds_subcover' U hU
  obtain ⟨D,hD⟩ := (t.finite_toSet.image (fun u : closure S => C u u.property)).bddAbove
  refine ⟨max 1 D, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro w hw
  obtain ⟨z,hz,hwz⟩ := mem_iUnion₂.mp (ht (subset_closure hw))
  exact (hC z z.property w hwz hw).trans ((hD ⟨z,hz,rfl⟩).trans (le_max_right ..))

end
end FiniteJulia
