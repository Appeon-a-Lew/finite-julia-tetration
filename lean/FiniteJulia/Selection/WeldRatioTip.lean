import FiniteJulia.Selection.WeldSystem

/-! The comparison field stays bounded at the upper welding tip. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology

namespace WeldSystem
variable (s : WeldSystem)

private theorem trace_ratio_bound {f G : ℂ → ℂ}
    (hf : CoreJulia s.δ s.X f) (hG : WeldField s.u s.X f G) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝[s.V] s.u,
      ‖G w / (s.X w - upperFixedPoint)‖ ≤ C := by
  obtain ⟨d⟩ := s.strip.tipForm
  obtain ⟨B,hweight⟩ := hf.weight
  obtain ⟨C,hC,hCi⟩ := d.weldInterior_ratio_bound s.charts hf.hol hf.step hweight
  let H (w : ℂ) := G w / (s.X w - upperFixedPoint)
  have hlo : ∀ᶠ w in 𝓝[weldInterior] s.u, ‖H w‖ ≤ C := by
    filter_upwards [hCi,eventually_mem_nhdsWithin (s := weldInterior)] with w hw hwi
    simpa only [H,hG.eq_interior s.unit hwi] using hw
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hlo)
  refine ⟨C,hC,?_⟩
  have hnear₀ : ∀ᶠ w in 𝓝 s.u, w ∈ ball s.u r := ball_mem_nhds s.u hr
  have hnear : ∀ᶠ w in 𝓝[s.V] s.u, w ∈ ball s.u r :=
    hnear₀.filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear,eventually_mem_nhdsWithin (s := s.V)] with w hwr hw
  have hrs := s.regular hw
  have hc : ContinuousAt H w := (hG.hol w hrs).continuousAt.div
    ((s.Xreg hrs).1.continuousAt.sub continuousAt_const)
    (sub_ne_zero.mpr (s.geometry hw).2.2.1)
  haveI : (𝓝[weldInterior] w).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (weldClosed_closure hrs.1)
  apply le_of_tendsto (hc.norm.tendsto.mono_left
    (nhdsWithin_le_nhds (s := weldInterior)))
  have hnear₁ : ∀ᶠ z in 𝓝 w, z ∈ ball s.u r := isOpen_ball.mem_nhds hwr
  filter_upwards [eventually_mem_nhdsWithin (s := weldInterior),
    hnear₁.filter_mono nhdsWithin_le_nhds]
    with z hz hzb
  exact hball hzb hz

private theorem uniformizer_logarithmic_deriv_tip :
    Tendsto (fun w => s.η w * deriv s.κ (s.η w) / s.κ (s.η w)) (𝓝[s.V] s.u) (𝓝 1) := by
  let D := dslope s.κ 0
  have hκ := s.kh 0 s.zero_mem
  have hD := analyticAt_dslope hκ 0
  have hD₀ : D 0 = deriv s.κ 0 := dslope_same _ _
  have hd : D 0 ≠ 0 := by rw [hD₀]; exact s.kd 0 s.zero_mem
  have hη := s.η_tip
  have hDt := hD.continuousAt.tendsto.comp hη
  have hquot := (hκ.deriv.continuousAt.tendsto.comp hη).div hDt hd
  rw [dslope_same,div_self (s.kd 0 s.zero_mem)] at hquot
  apply hquot.congr'
  exact Eventually.of_forall fun w => by
    have hfac : s.η w * D (s.η w) = s.κ (s.η w) := by
      simpa only [D, sub_zero, s.k0, smul_eq_mul] using sub_smul_dslope s.κ 0 (s.η w)
    change deriv s.κ (s.η w) / D (s.η w) = s.η w * deriv s.κ (s.η w) / s.κ (s.η w)
    rw [← hfac,mul_div_mul_left _ _ (s.η_ne w)]

/-- Boundedness of the comparison field follows from its product formula
and the bounds for the three normalized factors. -/
theorem J_tip_of_formula {f G : ℂ → ℂ} (hf : CoreJulia s.δ s.X f)
    (hG : WeldField s.u s.X f G)
    (hJ : ∀ w ∈ s.V, s.J G w = (G w / (s.X w - upperFixedPoint)) *
      ((s.X w - upperFixedPoint) * deriv s.g (s.X w) + 1) *
      (s.η w * deriv s.κ (s.η w) / s.κ (s.η w)) / upperFixedPoint) :
    ∃ B : ℝ, ∀ᶠ w in 𝓝[s.V] s.u, ‖s.J G w‖ ≤ B := by
  let L := upperFixedPoint
  let l := 𝓝[s.V] s.u
  obtain ⟨C,hC,htrace⟩ := s.trace_ratio_bound hf hG
  have hXu : s.X s.u = L := s.charts.tip.1
  have hXt : Tendsto s.X l (𝓝 L) := by
    have hu : s.u ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr s.unit.le
    have hXc := (s.charts.inside.continuousOn_ball s.u hu).mono
      (show s.V ⊆ closedBall (0 : ℂ) 1 from fun _ hw => mem_closedBall_zero_iff.mpr hw.2.1)
    have ht : Tendsto s.X l (𝓝 (s.X s.u)) := hXc
    simpa only [hXu] using ht
  have hgt := (s.gh L upperFixedPoint_spec.pos).deriv.continuousAt.tendsto.comp hXt
  let A (w : ℂ) := (s.X w - L) * deriv s.g (s.X w) + 1
  have hA : Tendsto A l (𝓝 1) := by
    simpa only [A,sub_self,zero_mul,zero_add] using
      ((hXt.sub_const L).mul hgt).add_const 1
  let D (w : ℂ) := s.η w * deriv s.κ (s.η w) / s.κ (s.η w)
  have hD : Tendsto D l (𝓝 1) := s.uniformizer_logarithmic_deriv_tip
  have hprod : Tendsto (fun w => A w * D w / L) l (𝓝 (1 / L)) := by
    simpa only [one_mul] using (hA.mul hD).div_const L
  have hnear : ∀ᶠ w in l, ‖A w * D w / L‖ ≤ ‖(1 : ℂ) / L‖ + 1 :=
    hprod.norm.eventually (ge_mem_nhds (lt_add_one _))
  refine ⟨C * (‖(1 : ℂ) / L‖ + 1),?_⟩
  filter_upwards [htrace,hnear,eventually_mem_nhdsWithin (s := s.V)] with w hw₁ hw₂ hw
  have he : s.J G w = (G w / (s.X w - L)) * (A w * D w / L) := by
    rw [hJ w hw]
    dsimp only [A,D,L]
    ring
  rw [he,norm_mul]
  exact mul_le_mul hw₁ hw₂ (norm_nonneg _) hC.le

end WeldSystem
end FiniteJulia
