import FiniteJulia.Welding.StripLift

/-! Analytic germs of the lifted map, including its pole on the
vertical edge of the logarithmic half-strip. -/

namespace FiniteJulia
open Complex Filter Set Topology
noncomputable section

namespace StripMap
variable {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F) (hL : UpperFixed L)
include h hL

private theorem local_lift {n : ℕ} {u q : ℂ} (hu : u ∈ halfStrip L)
    (he : turnPoint F n u = q + stripShift L F) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g q ∧ g q = u ∧ deriv g q ≠ 0 ∧
      ∀ᶠ p in 𝓝 q, p.re ≤ 0 → stripLift L F p = turnValue L n (g p) := by
  let T (v : ℂ) := turnPoint F n v - stripShift L F
  have ha := h.hol _ (halfStrip_subset _ hu)
  have hg : AnalyticAt ℂ T u := ((ha.fun_add analyticAt_const).fun_sub
    analyticAt_const).fun_sub analyticAt_const
  have hd : HasDerivAt T (deriv F u) u :=
    ((ha.differentiableAt.hasDerivAt.add_const _).sub_const _).sub_const _
  have hd₀ : deriv T u ≠ 0 := by
    rw [hd.deriv]
    exact fun hn => (h.pos _ (halfStrip_subset _ hu)).ne (by simp [hn])
  have heq : T u = q := by dsimp only [T]; rw [he,add_sub_cancel_right]
  obtain ⟨g,hgq,hgu,_,hTg⟩ := analytic_local_inverse_of_deriv_ne hg hd₀
  rw [heq] at hgq hgu hTg
  have hgt : Tendsto g (𝓝 q) (𝓝 u) := by simpa only [hgu] using hgq.continuousAt.tendsto
  have hgd : deriv g q ≠ 0 := by
    have ht : HasDerivAt T (deriv F u) (g q) := by rwa [hgu]
    have hh : HasDerivAt id (deriv F u * deriv g q) q :=
      (ht.comp q hgq.differentiableAt.hasDerivAt).congr_of_eventuallyEq (hTg.mono fun _ he => he.symm)
    intro hh₀
    simpa [hh₀] using hh.unique (hasDerivAt_id q)
  refine ⟨g,hgq,hgu,hgd,?_⟩
  filter_upwards [hTg,hgt.eventually (h.representative_near hL hu n)] with p hp hh
  intro hpr
  have hp' : turnPoint F n (g p) = p + stripShift L F := sub_eq_iff_eq_add.mp hp
  have ht : (F (g p)).re = p.re := by simpa using congrArg Complex.re hp'
  rw [stripLift,← hp']
  exact hh (ht.trans_le hpr)

private theorem no_other_pole {n : ℕ} {u q : ℂ} (hu : u ∈ halfStrip L)
    (he : turnPoint F n u = q + stripShift L F) (hq : q ∈ leftBand)
    (hne : q ≠ liftPole (stripLiftAngle L F)) : stripBaseExp L u ≠ 1 := by
  intro hξ
  have hue := (hL.stripBaseExp_eq_one_iff (halfStrip_subset _ hu)).mp hξ
  have he' := congrArg Complex.im he
  rw [turnPoint_im,hue,← h.shift_pole hL,add_im,add_im,liftPole,mul_I_im,neg_re,ofReal_re] at he'
  obtain ⟨hd,hd'⟩ := h.angle_bounds hL
  cases n with
  | zero =>
    norm_num at he'
    linarith [hq.2.2]
  | succ n =>
    cases n with
    | zero =>
      simp only [turnPoint_succ,Nat.cast_zero,zero_mul,sub_zero,hue,← h.shift_pole hL] at he
      exact hne (add_right_cancel he.symm)
    | succ n =>
      push_cast at he'
      nlinarith [hq.2.1,mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le]

omit h hL in
private theorem iterate_exp_deriv_ne_zero (n : ℕ) (z : ℂ) :
    deriv (exp^[n]) z ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ']
    rw [((Complex.hasDerivAt_exp _).comp z
      (analyticAt_iterate_exp n z).differentiableAt.hasDerivAt).deriv]
    exact mul_ne_zero (exp_ne_zero _) ih

/-- The analytic germ of the lifted strip is locally univalent away from its pole. -/
theorem lift_hol_regular (q : ℂ) (hq : q ∈ leftBand)
    (hne : q ≠ liftPole (stripLiftAngle L F)) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f q ∧ deriv f q ≠ 0 ∧
      ∀ᶠ p in 𝓝 q, p.re ≤ 0 → stripLift L F p = f p := by
  have hb := shift_into_band hq L F
  obtain ⟨n,u,hu,he⟩ := h.exists_turn hL hb
  obtain ⟨g,hg,hg₀,hgd,heq⟩ := h.local_lift hL hu he
  have hξ := h.no_other_pole hL hu he hq hne
  have hZ := stripBase_analyticAt hξ
  have hz := hL.stripBase_deriv_ne hξ
  have ht : AnalyticAt ℂ (turnValue L n) u ∧ deriv (turnValue L n) u ≠ 0 := by
    cases n with
    | zero =>
      have hpos := h.low_turn_positive hL hu (he.symm ▸ hb)
      have hs : stripBase L u ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hpos)
      refine ⟨(analyticAt_clog hs).comp hZ, ?_⟩
      change deriv (log ∘ stripBase L) u ≠ 0
      rw [((Complex.hasDerivAt_log hs).comp u hZ.differentiableAt.hasDerivAt).deriv]
      exact mul_ne_zero (inv_ne_zero (slitPlane_ne_zero hs)) hz
    | succ n =>
      refine ⟨(analyticAt_iterate_exp n _).comp hZ, ?_⟩
      change deriv (exp^[n] ∘ stripBase L) u ≠ 0
      rw [(((analyticAt_iterate_exp n _).differentiableAt.hasDerivAt).comp u
        hZ.differentiableAt.hasDerivAt).deriv]
      exact mul_ne_zero (iterate_exp_deriv_ne_zero n _) hz
  refine ⟨turnValue L n ∘ g, ht.1.comp_of_eq hg hg₀, ?_, heq⟩
  have hd : HasDerivAt (turnValue L n) (deriv (turnValue L n) u) (g q) := by
    rw [hg₀]
    exact ht.1.differentiableAt.hasDerivAt
  rw [(hd.comp q hg.differentiableAt.hasDerivAt).deriv]
  exact mul_ne_zero ht.2 hgd

theorem lift_hol (q : ℂ) (hq : q ∈ leftBand) (hne : q ≠ liftPole (stripLiftAngle L F)) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f q ∧ ∀ᶠ p in 𝓝 q, p.re ≤ 0 → stripLift L F p = f p := by
  obtain ⟨f,hf,_,he⟩ := h.lift_hol_regular hL q hq hne
  exact ⟨f,hf,he⟩

theorem lift_pole :
    let q := liftPole (stripLiftAngle L F)
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f q ∧ f q = 0 ∧ deriv f q ≠ 0 ∧
      ∀ᶠ p in 𝓝 q, p.re ≤ 0 → stripLift L F p = (f p)⁻¹ := by
  let q := liftPole (stripLiftAngle L F)
  let a := atHeight 0 (Real.pi - L.im)
  have he : turnPoint F (0+1) a = q + stripShift L F := by
    rw [turnPoint_succ,Nat.cast_zero,zero_mul,sub_zero]
    exact (h.shift_pole hL).symm
  obtain ⟨g,hg,hg₀,hgd,heq⟩ := h.local_lift hL hL.pole_mem he
  let J (u : ℂ) := (stripBase L u)⁻¹
  obtain ⟨hj,hj₀,hjd⟩ := hL.stripBase_simple_pole
  have hj' : AnalyticAt ℂ J a := hj
  refine ⟨J ∘ g,hj'.comp_of_eq hg hg₀,by rw [Function.comp_apply,hg₀]; exact hj₀,?_,?_⟩
  · have hd : HasDerivAt J (deriv J a) (g q) := by rw [hg₀]; exact hj'.differentiableAt.hasDerivAt
    rw [(hd.comp q hg.differentiableAt.hasDerivAt).deriv]
    exact mul_ne_zero hjd hgd
  · filter_upwards [heq] with p hp hr
    simpa [Function.comp_apply,J,turnValue] using hp hr

end StripMap
end
end FiniteJulia
