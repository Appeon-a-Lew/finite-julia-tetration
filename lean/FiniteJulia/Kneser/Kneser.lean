import FiniteJulia.Kneser.DiskReflection
import FiniteJulia.Kneser.Uniformization
import FiniteJulia.Kneser.CapInjectivity
import FiniteJulia.Kneser.RealPeriod
import FiniteJulia.Estimates.Conditional

/-! Construction of the normalized real chart with *no* geometric input
beyond the fixed point of the exponential. -/
open Complex Filter Set Metric Topology
open scoped ComplexConjugate Real
namespace FiniteJulia
noncomputable section

variable {L : ℂ} {A : ℂ → ℂ}

private theorem full_period (h : UpperFixed L) (ha : AnalyticOnNhd ℂ A (disk L))
    (hu : CapEmbedding L (cylinder A)) :
    ∀ z ∈ leftDomain L, cylinder A (exp z) = cylinder A z := by
  have hc : AnalyticOnNhd ℂ (cylinder A) (disk L) :=
    fun _ hz => (analyticAt_const.fun_mul (ha _ hz)).cexp
  have hi : I ∈ upperLeft L :=
    ⟨⟨by rw [norm_I]; exact h.one_lt,by rw [I_re]; exact h.re_pos⟩,by simp [upperPlane]⟩
  have h₁ : AnalyticOnNhd ℂ (fun z => cylinder A (exp z)) (leftDomain L) :=
    fun _ hz => (hc _ (h.exp_norm_lt hz)).comp' analyticAt_cexp
  have h₂ : AnalyticOnNhd ℂ (cylinder A) (leftDomain L) := fun _ hz => hc _ hz.1
  have hco : Convex ℝ (leftDomain L) :=
    (disk_convex _).inter (convex_halfSpace_lt ⟨Complex.add_re, Complex.smul_re⟩ L.re)
  have he : (fun z => cylinder A (exp z)) =ᶠ[𝓝 I] cylinder A :=
    ((upperLeft_open L).eventually_mem hi).mono fun _ hz => hu.per _ hz
  exact fun _ hz => h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hco.isPreconnected hi.1 he hz

theorem UpperFixed.normalize_reflection (h : UpperFixed L)
    (ha : AnalyticOnNhd ℂ A (disk L)) (hs : ∀ z ∈ disk L, A (conj z) = conj (A z))
    (hp : ∀ z ∈ upperDisk L, 0 < (A z).im) (hu : CapEmbedding L (cylinder A)) :
    RealAbelChart L (fun z => A z - A 1) := by
  have he := full_period h ha hu
  have hi := h.cylinder_single ha hs hp hu
  have hd := h.deriv_ne_zero_of_cylinder_periodic ha he hi
  have ht := h.unit_period ha hs hp he hi hd
  have h1 : A 1 = conj (A 1) := by
    simpa using hs 1 (show 1 ∈ disk L by simpa [disk] using h.one_lt)
  refine ⟨⟨h,sub_self _,fun z hz => (ha z hz).fun_sub analyticAt_const,?_,?_,?_⟩,?_⟩
  · intro z hz
    rw [deriv_sub_const]
    exact hd z hz
  · intro z hz
    rw [ht z hz]
    ring
  · intro z hz w hw heq
    have hh (v : ℂ) :
        cylinder (fun z => A z - A 1) v = cylinder A v / cylinder A 1 := by
      simp only [cylinder,mul_sub,exp_sub]
    rw [hh,hh] at heq
    exact hi hz hw ((div_left_inj' (cylinder_ne_zero _ _)).mp heq)
  · intro z hz
    rw [hs z hz,map_sub,← h1]

/-- Existence of a normalized real Abel chart for the exponential. -/
theorem UpperFixed.exists_realAbelChart (h : UpperFixed L) :
    ∃ A : ℂ → ℂ, RealAbelChart L A := by
  obtain ⟨U,hu,hc,hp,hi⟩ := h.upper_abel
  obtain ⟨B,hb,hs,he⟩ := h.reflect_disk hu hi
  have hcb : PuncturedDiskChart L (cylinder B) := by
    apply hc.congr
    intro z hz
    simp only [cylinder,he hz]
  have hpos : ∀ z ∈ upperDisk L, 0 < (B z).im := by
    intro z hz
    rw [he hz]
    exact hp z hz
  exact ⟨_,h.normalize_reflection hb hs hpos hcb.toCapEmbedding⟩

/-- Kneser's real Abel coordinate, used only on the open norm disk. -/
def kneser : ℂ → ℂ := upperFixedPoint_spec.exists_realAbelChart.choose

theorem kneser_chart : RealAbelChart upperFixedPoint kneser :=
  upperFixedPoint_spec.exists_realAbelChart.choose_spec

end
end FiniteJulia
