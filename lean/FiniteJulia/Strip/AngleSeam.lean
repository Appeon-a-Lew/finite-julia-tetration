import FiniteJulia.Strip.ClosedStrip
import Mathlib.Topology.LocallyConstant.Basic

/-! The additive seam jump of a primitive of the exponentiated strip angle. -/

open Complex Filter Metric Set Topology

namespace FiniteJulia

/-- A primitive of the exponential of the strip angle has the same additive
jump across every seam germ, including the right endpoint. -/
theorem UpperFixed.primitive_strip_seam {L : ℂ} (h : UpperFixed L) {F σ : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (closedStrip L)) (hσ : AnalyticOnNhd ℂ σ (closedStrip L))
    (hder : ∀ z ∈ closedStrip L, deriv F z = exp (σ z))
    (hseam : ∀ x : ℝ, x ≤ 0 → ∀ᶠ w in 𝓝 (x : ℂ),
      σ (w + (stripWidth L : ℂ) * I) = σ (seamC L.im w) + log (deriv (seamC L.im) w)) :
    ∀ x : ℝ, x ≤ 0 → ∀ᶠ w in 𝓝 (x : ℂ),
      F (w + (stripWidth L : ℂ) * I) = F (seamC L.im w) +
        (F ((stripWidth L : ℂ) * I) - F 0) := by
  let E := seamC L.im
  let d := (stripWidth L : ℂ) * I
  let Q (z : ℂ) := F (z + d) - F (E z)
  have hW := h.stripWidth_pos
  have hbπ : L.im < Real.pi := by linarith [h.lt, Real.pi_pos]
  have hder' (z : ℂ) (hz : z ∈ closedStrip L) :
      deriv F =ᶠ[𝓝 z] fun w => exp (σ w) :=
    analytic_germs_agree_of_within (angleStrip_open L) (closure_angleStrip h ▸ hz)
      (hF z hz).deriv (hσ z hz).cexp
      (eventually_of_mem self_mem_nhdsWithin fun w hw => hder w (angleStrip_subset_closedStrip L hw))
  have hloc (x : ℝ) (hx : x ≤ 0) : Q =ᶠ[𝓝 (x : ℂ)] fun _ => Q x := by
    have htop : (x : ℂ) + d ∈ closedStrip L := by
      simpa [closedStrip, d, mul_re, mul_im] using And.intro hx hW.le
    have hbot : E (x : ℂ) ∈ closedStrip L := by
      have hb : seamT L.im x ≤ 0 := by
        simpa only [seamT_zero] using (seamT_strictMono h.pos hbπ).monotone hx
      simpa [closedStrip, E, h.seamC_ofReal] using And.intro hb hW.le
    have htend : Tendsto (fun w : ℂ => w + d) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) + d)) :=
      (continuousAt_id.add continuousAt_const).tendsto
    have hE := h.seamC_analyticAt x
    have hend := hE.continuousAt.tendsto
    have hQa : AnalyticAt ℂ Q (x : ℂ) :=
      ((hF _ htop).comp' (f := fun w : ℂ => w + d) (analyticAt_id.fun_add analyticAt_const)).fun_sub
        ((hF _ hbot).comp' hE)
    have hslit : deriv E (x : ℂ) ∈ slitPlane := by
      change deriv (seamC L.im) (x : ℂ) ∈ slitPlane
      rw [h.seamC_deriv_ofReal]
      exact ofReal_mem_slitPlane.mpr (seamT_deriv_pos h.pos hbπ x)
    have hslot := hE.deriv.continuousAt.tendsto.eventually (isOpen_slitPlane.mem_nhds hslit)
    have hzero : ∀ᶠ z in 𝓝 (x : ℂ), deriv Q z = 0 := by
      filter_upwards [htend.eventually (hder' _ htop), hend.eventually (hder' _ hbot),
        htend.eventually (hF _ htop).eventually_analyticAt, hend.eventually (hF _ hbot).eventually_analyticAt,
        hE.eventually_analyticAt, hslot, hseam x hx] with z hzT hzB hzTa hzBa hzE hzS hzEq
      have hT : HasDerivAt (fun w : ℂ => F (w + d)) (deriv F (z + d)) z := by
        simpa only [Function.comp_apply, id_eq, mul_one] using
          hzTa.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const d)
      have hB : HasDerivAt (fun w => F (E w)) (deriv F (E z) * deriv E z) z :=
        hzBa.differentiableAt.hasDerivAt.comp z hzE.differentiableAt.hasDerivAt
      change σ (z + d) = σ (E z) + log (deriv E z) at hzEq
      have hQd : HasDerivAt Q _ z := hT.sub hB
      rw [hQd.deriv, hzT, hzB, hzEq, exp_add, exp_log (slitPlane_ne_zero hzS), sub_self]
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (hQa.eventually_analyticAt.and hzero)
    have hconst : ∀ z ∈ ball (x : ℂ) r, Q z = Q x := fun z hz =>
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
        (fun u hu => (hrB hu).1.differentiableAt.differentiableWithinAt)
        (fun u hu => (hrB hu).2) hz (mem_ball_self hr)
    exact eventually_of_mem (ball_mem_nhds _ hr) hconst
  let g (x : Iic (0 : ℝ)) := Q (x.val : ℂ)
  have hg : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq g).mpr
    intro x
    have ht : Tendsto (fun x : Iic (0 : ℝ) => (x.val : ℂ)) (𝓝 x) (𝓝 (x.val : ℂ)) :=
      (continuous_ofReal.comp continuous_subtype_val).continuousAt.tendsto
    exact ht.eventually (hloc x.val x.property)
  letI : PreconnectedSpace (Iic (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Iic (0 : ℝ)).isPreconnected
  obtain ⟨A, hA⟩ := hg.exists_eq_const
  have hEq (x : ℝ) (hx : x ≤ 0) : Q x = Q 0 := by
    have h0 : (0 : ℝ) ∈ Iic 0 := mem_Iic.mpr le_rfl
    simpa only [g, Complex.ofReal_zero] using
      (congrFun hA ⟨x, hx⟩).trans (congrFun hA ⟨0, h0⟩).symm
  intro x hx
  filter_upwards [hloc x hx] with w hw
  have hw' := hw.trans (hEq x hx)
  have hz : E 0 = 0 := by simpa only [E, ofReal_zero, seamT_zero] using h.seamC_ofReal 0
  have hQ0 : Q 0 = F d - F 0 := by simp [Q, hz]
  change F (w + d) = F (E w) + (F d - F 0)
  exact sub_eq_iff_eq_add'.mp (hw'.trans hQ0)

end FiniteJulia
