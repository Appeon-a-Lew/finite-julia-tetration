import FiniteJulia.Estimates.Main
import FiniteJulia.Kneser.ChartOnto
import FiniteJulia.Kneser.ChartComparison
import FiniteJulia.Estimates.CapExtension

/-! Uniqueness of the real, normalized Abel coordinate and of its Julia
function. The comparison is intrinsic to the upper half disk and hence
independent of the choices used to construct the chart. -/
open Complex Set Filter Metric Topology
namespace FiniteJulia
noncomputable section

variable {L z : ℂ} {A B : ℂ → ℂ}

theorem RealAbelChart.unique (h : RealAbelChart L A) (j : RealAbelChart L B) :
    EqOn A B (disk L) := by
  let G := fun w => A w - B w
  have ha : AnalyticOnNhd ℂ G (disk L) := fun w hw => (h.holo w hw).sub (j.holo w hw)
  have hi : I ∈ upperDisk L :=
    ⟨by change ‖I‖ < ‖L‖; rw [norm_I]; exact h.one_lt,by simp [upperPlane]⟩
  have hz : ∀ w ∈ upperDisk L, (G w).im = 0 := by
    intro w hw
    dsimp [G]
    rw [log_cylinder_norm A,log_cylinder_norm B,h.punctured.norm_eq j.punctured hw,
      sub_self]
  have hc : G =ᶠ[𝓝 I] fun _ => G I := by
    rcases (ha I hi.1).eventually_constant_or_nhds_le_map_nhds with he|ho
    · exact he
    have him : G '' upperDisk L ∈ 𝓝 (G I) :=
      ho (image_mem_map ((upperDisk_open L).mem_nhds hi))
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp him
    have hin : G I + ((r / 2 : ℝ) : ℂ) * I ∈ ball (G I) r := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,mul_one,
        norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    obtain ⟨w,hw,hew⟩ := hb hin
    have hh := hz w hw
    rw [hew, add_im, hz I hi,zero_add,mul_I_im,ofReal_re] at hh
    exact ((half_pos hr).ne' hh).elim
  have heq := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (disk_convex L).isPreconnected hi.1 hc
  have h₁ : (1 : ℂ) ∈ disk L := by change ‖(1 : ℂ)‖ < ‖L‖; rw [norm_one]; exact h.one_lt
  intro z hze
  apply sub_eq_zero.mp
  exact (heq hze).trans ((heq h₁).symm.trans (by simp [G,h.normal,j.normal]))

theorem RealAbelChart.eq_kneser (h : RealAbelChart upperFixedPoint A) :
    EqOn A kneser (disk upperFixedPoint) := h.unique kneser_chart

theorem RealAbelChart.target_unique (h : RealAbelChart L A) (j : RealAbelChart L B) :
    EqOn (target A) (target B) (disk L) := by
  have hd : ∀ w ∈ disk L, deriv A w = deriv B w := by
    intro w hw
    exact EventuallyEq.deriv_eq (((disk_open L).eventually_mem hw).mono fun _ hu => h.unique j hu)
  have h₁ : (1 : ℂ) ∈ disk L := by change ‖(1 : ℂ)‖ < ‖L‖; rw [norm_one]; exact h.one_lt
  intro z hz
  rw [target,target,hd 1 h₁,hd z hz]

theorem InitialAbel.eq_kneser (h : InitialAbel upperFixedPoint A) :
    EqOn A kneser {z | ‖z‖ < R ∧ upperFixedPoint.re ≤ z.re} := by
  obtain ⟨B,hb,hs,he⟩ := h.extend
  have hB : RealAbelChart upperFixedPoint B := ⟨hb,hs⟩
  exact fun _ hz => (he hz).symm.trans (hB.eq_kneser hz.1)

private lemma left_zero : 0 ∈ leftDomain upperFixedPoint :=
  ⟨by rw [norm_zero]; exact zero_lt_one.trans upperFixedPoint_spec.one_lt,
   by rw [zero_re]; exact upperFixedPoint_spec.re_pos⟩

theorem kneser_zero : kneser 0 = -1 := by
  have h := kneser_chart.translate 0 left_zero
  rw [exp_zero,kneser_chart.normal] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem P_one : P 1 = 1 := div_self (kneser_chart.conformal 1 (by
  rw [norm_one]; exact upperFixedPoint_spec.one_lt))

theorem P_zero : P 0 = 1 := by
  have h := kneser_chart.deriv_eq left_zero
  rw [exp_zero, mul_one] at h
  rw [P,target,← h]
  exact P_one

theorem P_analytic : AnalyticOnNhd ℂ P (ball 0 R) :=
  fun _ hz => kneser_chart.target_analytic (mem_ball_zero_iff.mp hz)

theorem P_julia (hz : z ∈ leftDomain upperFixedPoint) : residual P z = 0 :=
  kneser_chart.target_eq z hz

end
end FiniteJulia
