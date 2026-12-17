import FiniteJulia.Strip.StripExtension
import FiniteJulia.Strip.StripPrimitive
import FiniteJulia.Strip.ClosedStrip

/-! Holomorphic primitives up to and across the boundary of the closed strip. -/

open Complex Filter Metric Set Topology

namespace FiniteJulia

/-- A holomorphic function on a neighborhood of the closed strip admits a
holomorphic primitive on a neighborhood of the same strip. -/
theorem UpperFixed.closed_strip_primitive {L : ℂ} (h : UpperFixed L) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedStrip L)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedStrip L) ∧ ∀ z ∈ closedStrip L, deriv F z = f z := by
  let D := angleStrip L
  let S := closedStrip L
  have ho : IsOpen D := angleStrip_open L
  have hDS : D ⊆ S := angleStrip_subset_closedStrip L
  have hSD : S ⊆ closure D := (closure_angleStrip h).ge
  obtain ⟨F, hF⟩ := h.strip_primitive (hf.mono hDS)
  have hFd : DifferentiableOn ℂ F D := fun z hz => (hF z hz).differentiableAt.differentiableWithinAt
  have hlocal (p : ℂ) (hp : p ∈ S) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G p ∧ G =ᶠ[𝓝[D] p] F := by
    obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (hf p hp).eventually_analyticAt
    have hfa : AnalyticOnNhd ℂ f (ball p r) := fun _ hz => hB hz
    obtain ⟨G, hG⟩ := hfa.differentiableOn.isExactOn_ball
    have hGd : DifferentiableOn ℂ G (ball p r) := fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
    have hGa := hGd.analyticOnNhd isOpen_ball
    have hV : IsOpen (ball p r ∩ D) := isOpen_ball.inter ho
    have hconn : IsPreconnected (ball p r ∩ D) :=
      ((convex_ball p r).inter (angleStrip_convex L)).isPreconnected
    obtain ⟨b, hb⟩ := hV.exists_eq_add_of_deriv_eq hconn
      (hFd.mono inter_subset_right) (hGd.mono inter_subset_left)
      (fun z hz => (hF z hz.2).deriv.trans (hG z hz.1).deriv.symm)
    refine ⟨fun z => G z + b, (hGa p (mem_ball_self hr)).fun_add analyticAt_const, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr), self_mem_nhdsWithin (s := D)]
      with z hzB hzD
    exact (hb ⟨hzB, hzD⟩).symm
  obtain ⟨G, hGa, hGe⟩ := analytic_extension_on_convex ho (closedStrip_convex L) hDS hSD hlocal
  refine ⟨G, hGa, fun p hp => ?_⟩
  have hderiv : EqOn (deriv G) f D := by
    intro z hz
    have he : G =ᶠ[𝓝 z] F := (ho.eventually_mem hz).mono fun w hw => hGe hw
    exact he.deriv_eq.trans (hF z hz).deriv
  exact (analytic_germs_agree_of_within ho (hSD hp) (hGa p hp).deriv (hf p hp)
    (eventually_of_mem self_mem_nhdsWithin hderiv)).self_of_nhds

end FiniteJulia
