import FiniteJulia.Strip.StripAtlas
import FiniteJulia.Strip.PerronSolution
import FiniteJulia.Strip.SeamRealBounds

/-! The harmonic derivative angle on the strip with the exponential identification.
The inequalities on T' and its logarithmic derivative give global barriers.
Harmonicity in the coordinates at the seam is part of the construction. -/

namespace FiniteJulia

open Complex Metric Set Filter Topology
noncomputable section

variable {L : ℂ}

/-- The initial minorant on the coded surface. -/
def angleSeed (L : ℂ) (s : ℝ × ℂ) : ℝ :=
  max (-(1/4) : ℝ) (min 0 (stripMinorant L
    (Function.invFunOn (stripCode L) {z | 0 ≤ z.im ∧ z.im < stripWidth L} s)))

theorem angleSeed_lower (L : ℂ) (s : ℝ × ℂ) : -(1/4 : ℝ) ≤ angleSeed L s :=
  le_max_left _ _

private theorem angleSeed_eq (h : UpperFixed L) {z : ℂ} (hx : z.re < 0)
    (hy : 0 ≤ z.im) (hz : z.im < stripWidth L) :
    angleSeed L (stripCode L z) = stripMinorant L z := by
  rw [angleSeed,h.stripCode_inj.leftInvOn_invFunOn (show z ∈
    {z : ℂ | 0 ≤ z.im ∧ z.im < stripWidth L} from ⟨hy,hz⟩),
    min_eq_right (stripMinorant_nonpos h hx.le), max_eq_right (stripMinorant_lower h hy hz.le)]

private theorem angleSeed_seam (h : UpperFixed L)
    (s : {s : ℝ × ℝ // SeamPatch L (s.1 : ℂ) s.2}) :
    EqOn ((stripAtlas h).view (some s) (angleSeed L)) (joinAcross L (stripMinorant L))
      ((stripAtlas h).domain (some s)) := by
  intro z hz
  have hp := s.property.project h (z := z) hz.1
  have he := angleSeed_eq h (hp.2.2.mpr hz.2) hp.1 hp.2.1
  change angleSeed L (stripCode L (seamProject L z)) + joinAcross L (fun _ => 0) z = _
  rw [he]
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · simp only [seamProject, joinAcross, if_pos hneg, if_pos hneg.le, add_zero]
  · have hzreal : (z.re : ℂ) = z := Complex.ext rfl (by simp [hzero])
    simp only [seamProject, joinAcross, if_neg hzero.not_lt, if_pos hzero.le,add_zero]
    rw [← hzreal, h.seamC_ofReal, stripMinorant_ofReal, stripMinorant_top h]
  · simp only [seamProject, joinAcross, if_neg (not_lt_of_gt hpos),if_neg hpos.not_ge,zero_add]

private theorem joined_regular {u : ℂ → ℝ} (hu : ∀ z, RealPartAt u z)
    {p z : ℂ} {r : ℝ} (hs : SeamPatch L p r) (hz : z ∈ ball p r) (hn : z.im ≠ 0) :
    RealPartAt (joinAcross L u) z := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · let g (w : ℂ) := w + (stripWidth L : ℂ) * I
    have hg : AnalyticAt ℂ g z := analyticAt_id.fun_add analyticAt_const
    apply ((hu _).comp hg).congr
    filter_upwards [continuous_im.continuousAt.eventually_lt continuousAt_const hneg] with w hw
    exact (if_pos hw.le).symm
  · have ha := hs.hol z hz
    have hd : AnalyticAt ℂ (fun w => log (deriv (seamC L.im) w)) z :=
      (analyticAt_clog (hs.der z hz)).comp' ha.deriv
    have hr : RealPartAt (seamAngle L) z := by
      refine ⟨_, hd.fun_mul (analyticAt_const (v := -I)), ?_⟩
      exact Eventually.of_forall fun w => by simp [seamAngle,mul_re]
    apply (((hu _).comp ha).add hr).congr
    filter_upwards [continuousAt_const.eventually_lt continuous_im.continuousAt hpos] with w hw
    exact (if_neg hw.not_ge).symm

theorem strip_ceiling (h : UpperFixed L) : (stripAtlas h).Ceiling := by
  constructor
  · rintro (_|s)
    · exact continuousOn_const
    intro z hz
    change ContinuousWithinAt (joinAcross L (fun _ => 0)) _ z
    apply ContinuousAt.continuousWithinAt
    by_cases hn : z.im = 0
    · have he : (z.re : ℂ) = z := Complex.ext rfl (by simp [hn])
      exact he ▸ continuousAt_joinAcross_zero h z.re
    exact (joined_regular (realPartAt_const 0) s.property hz.1 hn).continuousAt
  · rintro (_|s) z hz
    · exact (realPartAt_const 0 z).neg.lower
    change LowerAt (-(joinAcross L (fun _ => 0))) z
    by_cases hn : z.im = 0
    · have he : (z.re : ℂ) = z := Complex.ext rfl (by simp [hn])
      exact he ▸ lowerAt_neg_joinAcross_zero h z.re (seamT_log_deriv_bounds h hz.2).2
    exact (joined_regular (realPartAt_const 0) s.property hz.1 hn).neg.lower

theorem strip_seed (h : UpperFixed L) : (stripAtlas h).Minorant (angleSeed L) := by
  have hseed : EqOn ((stripAtlas h).view none (angleSeed L)) (stripMinorant L)
      ((stripAtlas h).domain none) := by
    intro z hz
    change angleSeed L (stripCode L z) + 0 = _
    rw [add_zero,angleSeed_eq h hz.1 hz.2.1.le hz.2.2]
  constructor
  · intro s
    exact max_le (by norm_num) (min_le_left _ _)
  · rintro (_|s)
    · exact (continuousOn_of_forall_continuousAt
        (fun z _ => (realPartAt_stripMinorant L z).continuousAt)).congr hseed
    apply ContinuousOn.congr _ (angleSeed_seam h s)
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases hn : z.im = 0
    · have he : (z.re : ℂ) = z := Complex.ext rfl (by simp [hn])
      exact he ▸ continuousAt_joinAcross_stripMinorant h z.re
    exact (joined_regular (realPartAt_stripMinorant L) s.property hz.1 hn).continuousAt
  · rintro (_|s) z hz
    · exact (realPartAt_stripMinorant L z).lower.congr
        ((((stripAtlas h).op none).eventually_mem hz).mono fun _ hw => (hseed hw).symm)
    apply LowerAt.congr (u := joinAcross L (stripMinorant L)) _
      ((((stripAtlas h).op (some s)).eventually_mem hz).mono fun _ hw => (angleSeed_seam h s hw).symm)
    by_cases hn : z.im = 0
    · have he : (z.re : ℂ) = z := Complex.ext rfl (by simp [hn])
      exact he ▸ lowerAt_joinAcross_stripMinorant h z.re (seamT_log_deriv_bounds h hz.2).1
    exact (joined_regular (realPartAt_stripMinorant L) s.property hz.1 hn).lower

def stripAngle (h : UpperFixed L) (z : ℂ) : ℝ := (stripAtlas h).solution (stripCode L z)

theorem stripAngle_bounds (h : UpperFixed L) (z : ℂ) :
    -(1/4 : ℝ) ≤ stripAngle h z ∧ stripAngle h z ≤ 0 := by
  obtain ⟨hl,hu⟩ := (strip_seed h).solution_bounds (stripCode L z)
  exact ⟨(angleSeed_lower L _).trans hl,hu⟩

theorem stripAngle_harmonic (h : UpperFixed L) (z : ℂ) (hz : z ∈ angleStrip L) :
    RealPartAt (stripAngle h) z := by
  apply ((strip_ceiling h).harmonic (strip_seed h) none z hz).congr
  exact Eventually.of_forall fun w => add_zero _

theorem stripAngle_seam (h : UpperFixed L) (x : ℝ) (hx : x < 0) :
    RealPartAt (joinAcross L (stripAngle h)) (x : ℂ) := by
  obtain ⟨r, hr⟩ := h.seamPatch x hx.le
  let s : {s : ℝ × ℝ // SeamPatch L (s.1 : ℂ) s.2} := ⟨(x,r),hr⟩
  have hx' : (x : ℂ) ∈ (stripAtlas h).domain (some s) := ⟨mem_ball_self hr.pos,hx⟩
  apply ((strip_ceiling h).harmonic (strip_seed h) (some s) _ hx').congr
  filter_upwards [((stripAtlas h).op (some s)).eventually_mem hx'] with z hz
  exact stripAtlas_view h _ s z hz

end
end FiniteJulia
