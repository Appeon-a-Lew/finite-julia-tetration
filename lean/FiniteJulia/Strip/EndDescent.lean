import FiniteJulia.Strip.LevelDescent
import FiniteJulia.Strip.TailLevels

/-! At the end of the glued strip, a bounded holomorphic function invariant
under the identification descends through the Koenigs-corrected parameter.
In particular it has a limit uniform in the closed transverse interval. -/

namespace FiniteJulia
open Complex Metric Set Filter Topology
noncomputable section

variable {L : ℂ} {F J : ℂ → ℂ} {c t : ℝ}

theorem StripLevels.shrink (hL : UpperFixed L) (hl : StripLevels L F c t) (hc : c ≤ 0) :
    ∃ s : ℝ, StripLevels L F c s ∧
      ∀ x : ℝ, x < c → (F (atHeight x (stripWidth L))).re < s → seamT L.im x < c := by
  let d := c - |L.re| - 1
  have hd : d < c := by dsimp only [d]; linarith [abs_nonneg L.re]
  let s := min t (F (atHeight d (stripWidth L))).re
  refine ⟨s,⟨hl.hol,hl.pos,fun y h₁ h₂ => (min_le_left _ _).trans (hl.right y h₁ h₂),hl.left⟩,
    fun x hx hF => ?_⟩
  have hxd : x < d := by
    by_contra! hn
    have hm := (hl.strictMono_re hL.stripWidth_pos.le le_rfl).monotoneOn hd.le hx.le hn
    exact (hF.trans_le (min_le_right _ _)).not_ge hm
  refine (seamT_position_bounds hL (hx.trans_le hc)).2.trans_lt ?_
  dsimp only [d] at hxd
  linarith [le_abs_self L.re]

private theorem StripLevels.descend_end (h : UpperFixed L) (hl : StripLevels L F c t)
    (hc : c ≤ 0)
    (hsmall : ∀ x : ℝ, x < c → (F (atHeight x (stripWidth L))).re < t → seamT L.im x < c)
    (hf : ∀ x : ℝ, x < c → ∀ᶠ w in 𝓝 (x : ℂ),
      F (w + (stripWidth L : ℂ) * I) = F (seamC L.im w) + 2 * (Real.pi : ℂ) * I)
    (ht : Tendsto (fun z => (F z).re) (stripEnd L) atBot)
    {B : ℝ} (hJ : ∀ z ∈ levelDomain L F c t, AnalyticAt ℂ J z ∧ ‖J z‖ ≤ B)
    (hj : ∀ x : ℝ, x < c → ∀ᶠ w in 𝓝 (x : ℂ),
      J (w + (stripWidth L : ℂ) * I) = J (seamC L.im w)) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ z in stripEnd L, H (exp (F z)) = J z := by
  obtain ⟨H,ha,he⟩ := hl.descend h hc hsmall hf (fun z hz => (hJ z hz).1) hj
  have hF (x : ℝ) (hx : x < c) : F (atHeight x (stripWidth L)) =
      F (seamT L.im x) + 2 * (Real.pi : ℂ) * I := by
    simpa only [atHeight,h.seamC_ofReal] using (hf x hx).self_of_nhds
  have hb := hl.exp_bijOn_levelDomain h hc hsmall hF
  let D := ball (0 : ℂ) (Real.exp t)
  have hD : D ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (Real.exp_pos _)
  have hbd : BddAbove ((norm ∘ H) '' (D \ {0})) := by
    refine ⟨B,?_⟩
    rintro _ ⟨w,⟨hw,hw₀⟩,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hb.surjOn (show w ∈ _ from ⟨hw₀,mem_ball_zero_iff.mp hw⟩)
    exact (congrArg norm (he z hz)).trans_le (hJ z hz).2
  have hd := Complex.differentiableOn_update_limUnder_of_bddAbove hD
    (fun w hw => (ha w ⟨hw.2,mem_ball_zero_iff.mp hw.1⟩).differentiableAt.differentiableWithinAt) hbd
  refine ⟨_,hd.analyticAt hD,?_⟩
  have him : ∀ᶠ z in stripEnd L, 0 ≤ z.im ∧ z.im ≤ stripWidth L :=
    eventually_stripEnd.mpr ⟨0,fun _ _ hy hy' => ⟨hy,hy'⟩⟩
  filter_upwards [(stripEnd_left L).eventually_lt_atBot c,ht.eventually_lt_atBot t,him]
    with z hx hz hy
  rw [Function.update_of_ne (exp_ne_zero _)]
  rcases hy.2.eq_or_lt with htop | hlt
  · have hze : atHeight z.re (stripWidth L) = z := by rw [← htop,atHeight_re_im]
    have hsz : (F (atHeight z.re (stripWidth L))).re < t := by rwa [hze]
    have hst : (F (seamT L.im z.re)).re < t := by
      simpa [hF _ hx, add_re] using hsz
    have he' := he (seamT L.im z.re)
      ⟨hsmall _ hx hsz, le_rfl,h.stripWidth_pos,hst⟩
    have hj' : J (atHeight z.re (stripWidth L)) = J (seamT L.im z.re) := by
      simpa only [atHeight,h.seamC_ofReal] using (hj _ hx).self_of_nhds
    have hf' := hF _ hx
    rw [hze] at hj' hf'
    rw [hj',hf',exp_periodic]
    exact he'
  exact he z ⟨hx,hy.1,hlt,hz⟩

/-- A bounded analytic function on the strip with matching seam values
has one limit at the tip, independent of the direction of approach. -/
theorem UpperFixed.limit_of_strip_invariant (h : UpperFixed L) {B : ℝ}
    (hJ : ∀ᶠ z in stripEnd L, AnalyticAt ℂ J z ∧ ‖J z‖ ≤ B)
    (hj : ∀ᶠ x : ℝ in atBot, ∀ᶠ w in 𝓝 (x : ℂ),
      J (w + (stripWidth L : ℂ) * I) = J (seamC L.im w)) :
    ∃ a, Tendsto J (stripEnd L) (𝓝 a) := by
  obtain ⟨g,k,hg,hg₀,hstep⟩ := h.strip_linearization
  let F (z : ℂ) := stripGamma L * straightLog g z
  have ht : Tendsto (fun z => (F z).re) (stripEnd L) atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    obtain ⟨m,hm⟩ := h.straightLog_re_lt hg hg₀ b
    exact eventually_stripEnd.mpr ⟨m,fun z hx h₁ h₂ => (hm z hx h₁ h₂).le⟩
  have hn : stripPeriod L ≠ 0 := by
    have hi : (stripPeriod L).im = stripWidth L := by simp [stripPeriod]
    intro he
    rw [he,zero_im] at hi
    exact h.stripWidth_pos.ne hi
  have hf (x : ℝ) (hx : x < k) : ∀ᶠ w in 𝓝 (x : ℂ),
      F (w + (stripWidth L : ℂ) * I) = F (seamC L.im w) + 2 * (Real.pi : ℂ) * I := by
    filter_upwards [hstep x hx] with w hw
    change straightLog g _ = straightLog g _ + stripPeriod L at hw
    dsimp only [F]
    rw [hw,mul_add,stripGamma,div_mul_cancel₀ _ hn]
  obtain ⟨c₁, hc₁⟩ := eventually_stripEnd.mp hJ
  obtain ⟨c₂, hc₂⟩ := eventually_atBot.mp hj
  obtain ⟨c,t,hc,hl,_⟩ := h.straightLog_levels hg hg₀ (min (min k 0) (min c₁ c₂))
  obtain ⟨⟨hck,hc₀⟩,hc₁',hc₂'⟩ := (show (c < k ∧ c < 0) ∧ c < c₁ ∧ c < c₂ by
    simpa only [lt_min_iff] using hc)
  obtain ⟨s,hs,hsmall⟩ := hl.shrink h hc₀.le
  obtain ⟨H,hH,hhe⟩ := hs.descend_end h hc₀.le hsmall (fun x hx => hf x (hx.trans hck)) ht
    (fun z hz => hc₁ z (hz.1.trans hc₁') hz.2.1 hz.2.2.1.le)
    (fun x hx => hc₂ x (hx.trans hc₂').le)
  have ht' : Tendsto (fun z => exp (F z)) (stripEnd L) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (Real.tendsto_exp_atBot.comp ht).congr' (Eventually.of_forall fun _ => (norm_exp _).symm)
  exact ⟨H 0,(hH.continuousAt.tendsto.comp ht').congr' hhe⟩

end
end FiniteJulia
