import FiniteJulia.Strip.StripRange
import FiniteJulia.Strip.StripExtension
import FiniteJulia.Strip.StripEnd
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Descent of a holomorphic function through a strip with a matched seam.
The representation uses unique points of the half-open strip. At the lower
edge holomorphicity follows from the upper representative of the same germ. -/

namespace FiniteJulia
open Complex Metric Set Filter Topology
noncomputable section

theorem analytic_of_representatives {W J : ℂ → ℂ} {D S : Set ℂ}
    (hW : BijOn W D S) (ha : AnalyticOnNhd ℂ W D) (hd : ∀ z ∈ D, deriv W z ≠ 0)
    (hJ : AnalyticOnNhd ℂ J D)
    (hrep : ∀ z ∈ D, ∀ᶠ y in 𝓝 z, ∃ u ∈ D, W u = W y ∧ J u = J y) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H S ∧ ∀ z ∈ D, H (W z) = J z := by
  let H := J ∘ Function.invFunOn W D
  have he (z : ℂ) (hz : z ∈ D) : H (W z) = J z :=
    congrArg J (hW.injOn.leftInvOn_invFunOn hz)
  refine ⟨H, ?_,he⟩
  intro w hw
  obtain ⟨z,hz,rfl⟩ := hW.surjOn hw
  obtain ⟨ψ,hψ,hzψ,_,hr⟩ := analytic_local_inverse_of_deriv_ne (ha z hz) (hd z hz)
  have ht : Tendsto ψ (𝓝 (W z)) (𝓝 z) := by simpa only [hzψ] using hψ.continuousAt.tendsto
  have hJa : AnalyticAt ℂ J (ψ (W z)) := hzψ.symm ▸ hJ z hz
  apply (hJa.comp hψ).congr
  filter_upwards [hr,ht.eventually (hrep z hz)] with y hy h
  obtain ⟨u,hu,hw,hj⟩ := h
  exact hj.symm.trans ((he u hu).symm.trans (congrArg H (hw.trans hy)))

variable {L : ℂ} {F J : ℂ → ℂ} {c t : ℝ}

private theorem level_representatives (h : UpperFixed L)
    (hl : StripLevels L F c t) (hc : c ≤ 0)
    (hf : ∀ x : ℝ, x < c → ∀ᶠ w in 𝓝 (x : ℂ),
      F (w + (stripWidth L : ℂ) * I) = F (seamC L.im w) + 2 * (Real.pi : ℂ) * I)
    (hj : ∀ x : ℝ, x < c → ∀ᶠ w in 𝓝 (x : ℂ),
      J (w + (stripWidth L : ℂ) * I) = J (seamC L.im w))
    (z : ℂ) (hz : z ∈ levelDomain L F c t) : ∀ᶠ y in 𝓝 z,
      ∃ u ∈ levelDomain L F c t, exp (F u) = exp (F y) ∧ J u = J y := by
  obtain ⟨hx,hy,hyd,hzt⟩ := hz
  have ha : AnalyticAt ℂ F z := by
    simpa using hl.hol z.re z.im hx.le hy hyd.le
  have hnear : ∀ᶠ y in 𝓝 z, y.re < c ∧ y.im < stripWidth L ∧ (F y).re < t :=
    (continuous_re.continuousAt.eventually_lt continuousAt_const hx).and
      ((continuous_im.continuousAt.eventually_lt continuousAt_const hyd).and
        ((continuous_re.continuousAt.comp ha.continuousAt).eventually_lt continuousAt_const hzt))
  rcases hy.eq_or_lt with hzero | hpos
  · obtain ⟨x,hx₀,ht⟩ := seamT_onto_negative h (hx.trans_le hc)
    have hx' := (seamT_position_bounds h hx₀).1.trans_eq ht |>.trans_lt hx
    have hzx : seamC L.im (x : ℂ) = z := by
      rw [h.seamC_ofReal, ht]
      exact Complex.ext rfl hzero
    obtain ⟨r,hr⟩ := h.seamPatch x hx₀.le
    have hd := slitPlane_ne_zero (hr.der _ (mem_ball_self hr.pos))
    obtain ⟨ψ,hψ,hxψ,_,hrψ⟩ := analytic_local_inverse_of_deriv_ne (h.seamC_analyticAt x) hd
    rw [hzx] at hψ hxψ hrψ
    have hψt : Tendsto ψ (𝓝 z) (𝓝 (x : ℂ)) := hxψ ▸ hψ.continuousAt.tendsto
    have hxnear : ∀ᶠ w in 𝓝 (x : ℂ), w.re < c :=
      continuous_re.continuousAt.eventually_lt continuousAt_const hx'
    filter_upwards [hnear,hrψ,hψt.eventually (hf x hx'),hψt.eventually (hj x hx'),
      hψt.eventually hxnear,hψt.eventually_mem (ball_mem_nhds _ hr.pos)]
      with y hy' hr' hf' hj' hx'' hb
    rcases le_or_gt 0 y.im with hn|hn
    · exact ⟨y,⟨hy'.1,hn,hy'.2⟩,rfl,rfl⟩
    have hw : (ψ y).im < 0 := (hr.im_neg _ hb).mp (by rwa [hr'])
    have hyb := (abs_lt.mp (hr.small _ hb).1).1
    rw [hr'] at hf' hj'
    refine ⟨ψ y + (stripWidth L : ℂ) * I, ⟨?_,?_,?_,?_⟩,?_,hj'⟩
    · simpa [add_re] using hx''
    · simp only [add_im,mul_I_im,ofReal_re]
      linarith [h.stripWidth_pos]
    · simp only [add_im,mul_I_im,ofReal_re]
      linarith
    · simpa [hf',add_re] using hy'.2.2
    · rw [hf',exp_periodic]
  filter_upwards [hnear,continuousAt_const.eventually_lt continuous_im.continuousAt hpos] with y a b
  exact ⟨y,⟨a.1,b.le,a.2⟩,rfl,rfl⟩

theorem StripLevels.descend (h : UpperFixed L)
    (hl : StripLevels L F c t) (hc : c ≤ 0)
    (hsmall : ∀ x : ℝ, x < c → (F (atHeight x (stripWidth L))).re < t → seamT L.im x < c)
    (hf : ∀ x : ℝ, x < c → ∀ᶠ w in 𝓝 (x : ℂ),
      F (w + (stripWidth L : ℂ) * I) = F (seamC L.im w) + 2 * (Real.pi : ℂ) * I)
    (hJ : AnalyticOnNhd ℂ J (levelDomain L F c t))
    (hj : ∀ x : ℝ, x < c → ∀ᶠ w in 𝓝 (x : ℂ),
      J (w + (stripWidth L : ℂ) * I) = J (seamC L.im w)) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {w | w ≠ 0 ∧ ‖w‖ < Real.exp t} ∧
      ∀ z ∈ levelDomain L F c t, H (exp (F z)) = J z := by
  have he (x : ℝ) (hx : x < c) : F (atHeight x (stripWidth L)) =
      F (seamT L.im x) + 2 * (Real.pi : ℂ) * I := by
    simpa only [atHeight,h.seamC_ofReal] using (hf x hx).self_of_nhds
  have hb := hl.exp_bijOn_levelDomain h hc hsmall he
  have ha (z : ℂ) (hz : z ∈ levelDomain L F c t) : AnalyticAt ℂ F z := by
    simpa using hl.hol z.re z.im hz.1.le hz.2.1 hz.2.2.1.le
  apply analytic_of_representatives hb (fun z hz => (ha z hz).cexp) _ hJ
    (level_representatives h hl hc hf hj)
  intro z hz
  have hp : 0 < (deriv F z).re := by
    simpa using hl.pos z.re z.im hz.1.le hz.2.1 hz.2.2.1.le
  have hne : deriv F z ≠ 0 := fun he => hp.ne (congrArg Complex.re he).symm
  rw [deriv_cexp (ha z hz).differentiableAt]
  exact mul_ne_zero (exp_ne_zero _) hne

end
end FiniteJulia
