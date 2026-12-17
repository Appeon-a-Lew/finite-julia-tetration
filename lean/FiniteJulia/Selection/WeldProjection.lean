import FiniteJulia.Selection.WeldSystem

/-! The continued angular projection stays in the first cylinder.
Any part outside it would be a compact, relatively open subset of its
complement. The regular-arc identification is what makes that part open. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology
noncomputable section
namespace WeldSystem
variable (s : WeldSystem)

theorem χ_deriv {z : ℂ} (hz : z ∈ upperPlane) :
    HasDerivAt s.χ (exp (s.g z) * ((z-upperFixedPoint) * deriv s.g z + 1)) z := by
  have he : s.χ =ᶠ[𝓝 z] fun w => exp (s.g w) * (w-upperFixedPoint) :=
    (isOpen_upperPlane.eventually_mem hz).mono fun w hw => (s.lift.factor w hw).symm
  have hd := (s.gh z hz).differentiableAt.hasDerivAt.cexp.mul
    ((hasDerivAt_id' z).sub_const upperFixedPoint)
  convert hd.congr_of_eventuallyEq he using 1
  ring

theorem χ_reg {z : ℂ} (hz : z ∈ upperPlane) :
    (z-upperFixedPoint) * deriv s.g z + 1 ≠ 0 := by
  have he : (fun w => exp (s.g w) * (w-upperFixedPoint)) =ᶠ[𝓝 z] s.χ :=
    (isOpen_upperPlane.eventually_mem hz).mono fun w hw => s.lift.factor w hw
  have ha : AnalyticAt ℂ s.χ z :=
    ((s.gh z hz).cexp.fun_mul (analyticAt_id.fun_sub analyticAt_const)).congr he
  have hd := deriv_ne_zero_of_analyticAt_injOn_nhds ha (isOpen_upperPlane.mem_nhds hz) s.lift.inj
  rw [(s.χ_deriv hz).deriv] at hd
  exact (mul_ne_zero_iff.mp hd).2

theorem r_deriv {w : ℂ} (hw : w ∈ s.V) :
    deriv s.r w = deriv s.X w / (s.X w - upperFixedPoint) := by
  have hr := s.branch.hol _ (s.regular hw)
  have hx := (s.Xreg (s.regular hw)).1
  have he : (fun v => exp (s.r v)) =ᶠ[𝓝 w] fun v => s.X v - upperFixedPoint := by
    apply analytic_germs_agree_of_within weldInterior_open
      (weldClosed_closure (s.regular hw).1) hr.cexp (hx.fun_sub analyticAt_const)
    exact eventually_mem_nhdsWithin.mono fun v hv => s.branch.lift v (s.regular (s.sub hv))
  have hd := (hr.differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq he.symm).unique
    (hx.differentiableAt.hasDerivAt.sub_const upperFixedPoint)
  rw [s.branch.lift _ (s.regular hw)] at hd
  exact (eq_div_iff (sub_ne_zero.mpr (s.geometry hw).2.2.1)).mpr ((mul_comm _ _).trans hd)

theorem η_deriv {w : ℂ} (hw : w ∈ s.V) :
    deriv s.η w = s.η w * (stripFrequency upperFixedPoint *
      ((s.X w - upperFixedPoint) * deriv s.g (s.X w) + 1) *
        deriv s.X w / (s.X w - upperFixedPoint)) := by
  have hx := (s.Xreg (s.regular hw)).1.differentiableAt.hasDerivAt
  have hr := (s.branch.hol w (s.regular hw)).differentiableAt.hasDerivAt
  have hg := (s.gh _ (s.geometry hw).1).differentiableAt.hasDerivAt
  have hh := (((hg.comp w hx).add hr).const_mul (stripFrequency upperFixedPoint)).cexp
  have h := hh.deriv
  rw [s.r_deriv hw] at h
  apply h.trans
  apply congrArg (fun a => s.η w * a)
  have hn := sub_ne_zero.mpr (s.geometry hw).2.2.1
  field_simp

theorem η_reg {w : ℂ} (hw : w ∈ s.V) : deriv s.η w ≠ 0 := by
  rw [s.η_deriv hw]
  exact mul_ne_zero (s.η_ne _) (div_ne_zero (mul_ne_zero (mul_ne_zero
    (div_ne_zero two_pi_I_ne_zero upperFixedPoint_spec.ne_zero') (s.χ_reg (s.geometry hw).1))
    (s.Xreg (s.regular hw)).2) (sub_ne_zero.mpr (s.geometry hw).2.2.1))

theorem η_image_open : IsOpen (s.η '' s.V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨v,hv,he⟩ : ∃ v ∈ weldInterior, s.η v = s.η w := by
    rcases hw.2.1.lt_or_eq with hn|hn
    · exact ⟨w,⟨hw.1,hn⟩,rfl⟩
    · exact s.η_seam w hw hn
  rw [← he]
  apply map_nhds_of_analytic_regular (s.η_hol _ (s.sub hv)) (s.η_reg (s.sub hv))
  exact Filter.image_mem_map (mem_of_superset (weldInterior_open.mem_nhds hv) s.sub)

theorem η_real_eventually {w : ℂ} (hw : w ∈ weldClosed) (hi : w.im = 0) :
    ∀ᶠ v in 𝓝[s.V] w, s.η v ∈ s.Ω := by
  obtain ⟨b,_,_,he⟩ := s.real_chart hw hi
  filter_upwards [he] with v hv
  exact Or.inr ⟨_,hv.1,hv.2.symm⟩

private theorem bad_compact : IsCompact {w ∈ s.V | s.η w ∉ s.Ω} := by
  let B := {w ∈ s.V | s.η w ∉ s.Ω}
  have hB : B ⊆ weldClosed := fun _ hw => (s.regular hw.1).1
  refine weldClosed_compact.of_isClosed_subset (isClosed_of_closure_subset ?_) hB
  intro w hw
  have hc : w ∈ weldClosed := closure_minimal hB weldClosed_compact.isClosed hw
  have hi : ¬ ∀ᶠ v in 𝓝[s.V] w, s.η v ∈ s.Ω := by
    intro he
    haveI : (𝓝[B] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
    obtain ⟨v,hv,hv'⟩ := (eventually_mem_nhdsWithin.and (he.filter_mono
      (nhdsWithin_mono w (show B ⊆ s.V from fun _ hv => hv.1)))).exists
    exact hv.2 hv'
  have hh : 0 < w.im := hc.1.lt_of_ne (fun he => hi (s.η_real_eventually hc he.symm))
  have hne : w ≠ s.u := by
    rintro rfl
    exact hi (s.η_tip.eventually (s.op.eventually_mem s.zero_mem))
  have hv : w ∈ s.V := ⟨hh,hc.2,hne⟩
  refine ⟨hv,fun hm => hi ?_⟩
  exact ((s.η_hol w hv).continuousAt.eventually (s.op.eventually_mem hm)).filter_mono
    nhdsWithin_le_nhds

theorem η_mem {w : ℂ} (hw : w ∈ s.V) : s.η w ∈ s.Ω := by
  have he : s.η '' {w ∈ s.V | s.η w ∉ s.Ω} = s.Ωᶜ ∩ (s.η '' s.V) := by
    ext z
    constructor
    · rintro ⟨v,⟨hv,hn⟩,rfl⟩
      exact ⟨hn,v,hv,rfl⟩
    · rintro ⟨hn,v,hv,rfl⟩
      exact ⟨v,⟨hv,hn⟩,rfl⟩
  have hk := s.bad_compact.image_of_continuousOn
    (s.η_hol.continuousOn.mono (show {w ∈ s.V | s.η w ∉ s.Ω} ⊆ s.V from fun _ h => h.1))
  have hn := s.lift.no_compact_open_complement s.gh hk ⟨_,s.η_image_open,he⟩
  by_contra h
  have hb : s.η w ∈ s.η '' {w ∈ s.V | s.η w ∉ s.Ω} := ⟨w,⟨hw,h⟩,rfl⟩
  rw [hn] at hb
  exact hb

theorem Λ_hol : AnalyticOnNhd ℂ s.Λ s.V :=
  fun _ hw => (s.kh _ (s.η_mem hw)).comp (s.η_hol _ hw)

theorem Λ_ne (w : ℂ) (hw : w ∈ s.V) : s.Λ w ≠ 0 :=
  fun he => s.η_ne w (s.bij.injOn (s.η_mem hw) s.zero_mem (he.trans s.k0.symm))

theorem Λ_tip : Tendsto s.Λ (𝓝[s.V] s.u) (𝓝 0) := by
  have ht := (s.kh _ s.zero_mem).continuousAt.tendsto.comp s.η_tip
  rw [s.k0] at ht
  exact ht

theorem J_hol {f G : ℂ → ℂ} (hG : WeldField s.u s.X f G) :
    AnalyticOnNhd ℂ (s.J G) s.V := by
  intro w hw
  have hx := s.Xreg (s.regular hw)
  have hΛ := s.Λ_hol w hw
  exact ((hG.hol _ (s.regular hw)).fun_mul hΛ.deriv).fun_div
    ((analyticAt_const.fun_mul hΛ).fun_mul hx.1.deriv)
    (mul_ne_zero (mul_ne_zero two_pi_I_ne_zero (s.Λ_ne _ hw)) hx.2)

end WeldSystem
end
end FiniteJulia
