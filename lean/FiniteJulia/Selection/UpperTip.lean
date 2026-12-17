import FiniteJulia.Tip.TipSeams
import FiniteJulia.Tip.EdgeBound
import FiniteJulia.Selection.RegularLiftProof
import FiniteJulia.Selection.WeldingLiveContact

/-! Pass from the two logarithmic-scale arguments to the original weighted
maximum problem for all the finite Julia systems. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

private theorem real_axis_scale {s : ℂ} (hs : s.im = 0) (hn : s ≠ 0) :
    exp ((Real.log ‖s‖ : ℂ) + 0) = s ∨
      exp ((Real.log ‖s‖ : ℂ) + (Real.pi : ℂ) * I) = s := by
  have hs' : (s.re : ℂ) = s := Complex.ext (ofReal_re _) (by rw [ofReal_im,hs])
  rw [add_zero,exp_add,exp_pi_mul_I,← ofReal_exp,Real.exp_log (norm_pos_iff.mpr hn)]
  have hn' : ‖s‖ = |s.re| := by
    calc
      _ = ‖(s.re : ℂ)‖ := by rw [hs']
      _ = _ := by rw [norm_real,Real.norm_eq_abs]
  rcases le_total 0 s.re with h|h
  · exact Or.inl (by rw [hn',abs_of_nonneg h, hs'])
  · exact Or.inr (by rw [hn',abs_of_nonpos h, ofReal_neg, hs']; ring)

private theorem TipZoom.norm_weighted (t : TipZoom) {w : ℕ → ℂ}
    (hw : Tendsto w t.filt (𝓝 (weldingUnit t.δ)))
    (ha : ∀ᶠ i in t.filt,
      ‖edgePoly t.δ (w i)‖ = Real.exp (t.a i) * ‖w i - conj (weldingUnit t.δ)‖^2)
    {z : ℕ → ℂ} (hz : Tendsto (fun i => t.p i (z i)) t.filt (𝓝 0)) :
    Tendsto (fun i => ‖edgePoly t.δ (w i)‖ * ‖juliaEval (t.n i) (z i) / (t.B i : ℂ)‖^2)
      t.filt (𝓝 0) := by
  have ht := ((hw.sub_const (conj (weldingUnit t.δ))).norm.pow 2).mul (hz.norm.pow 2)
  rw [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at ht
  apply ht.congr'
  filter_upwards [ha] with i hi
  rw [hi, TipZoom.p,norm_mul,mul_pow,t.norm_scale_sq]
  ring

private theorem TipZoom.circle (t : TipZoom) {w : ℕ → ℂ}
    (hw : Tendsto w t.filt (𝓝 (weldingUnit t.δ)))
    (hr : ∀ᶠ i in t.filt, ‖weldingMobius t.δ (w i)‖ = Real.exp (t.a i))
    {v : ℂ} (hv : v.im ∈ Icc 0 Real.pi)
    (he : ∀ᶠ i in t.filt, t.s i v = weldingMobius t.δ (w i)) :
    Tendsto (fun i => ‖edgePoly t.δ (w i)‖ * ‖juliaEval (t.n i) (t.X (w i)) / (t.B i : ℂ)‖^2)
      t.filt (𝓝 0) ∧
    Tendsto (fun i => ‖edgePoly t.δ (w i)‖ *
      ‖juliaEval (t.n i) (exp (t.X (w i))) / (t.B i : ℂ)‖^2) t.filt (𝓝 0) := by
  have hu : 0 < (weldingUnit t.δ).im := by
    rw [weldingUnit_im]
    exact Real.sin_pos_of_pos_of_lt_pi t.edge.charts.lift.pos t.edge.charts.lift.lt
  have hw' : ∀ᶠ i in t.filt, t.W i v = w i := by
    filter_upwards [he,(continuous_im.continuousAt.tendsto.comp hw).eventually (lt_mem_nhds hu)]
      with i hi hw₀
    have hp : 0 < (w i).im := hw₀
    rw [W,hi]
    apply weldingMobius_invol _ (weldingMobius_ne_conj t.edge.charts.lift.pos
      t.edge.charts.lift.lt hp.le)
    intro h
    rw [h,conj_im] at hp
    linarith
  have ha : ∀ᶠ i in t.filt,
      ‖edgePoly t.δ (w i)‖ = Real.exp (t.a i) * ‖w i - conj (weldingUnit t.δ)‖^2 := by
    filter_upwards [he,hr,hw',prod_at_point (t.near_chart v)] with i hi hh hi' hc
    have hz : TipWindow t.δ (t.s i v) := hc.1
    rw [← hh,← hi,← hi']
    exact hz.weight
  have hx : ∀ᶠ i in t.filt, t.X (w i) = t.U i v ∧ exp (t.X (w i)) = t.U i (v-fullTurn) := by
    filter_upwards [hw',prod_at_point (t.near_chart v)] with i hi hc
    obtain ⟨hw₀,hz,hs⟩ := hc
    have ha' : t.X (w i) = t.U i v := by
      rw [← hi]
      exact (hw₀.x_chart t.edge.charts (by rw [t.q_im]; exact hv)).trans
        (hz ⟨by linarith [hv.1, Real.pi_pos],hv.2⟩)
    exact ⟨ha',by rw [ha']; exact hs.symm⟩
  exact ⟨t.norm_weighted hw ha ((t.vanish hv).1.congr' (hx.mono fun i hi =>
      congrArg (t.p i) hi.1.symm)),
    t.norm_weighted hw ha ((t.vanish hv).2.congr' (hx.mono fun i hi =>
      congrArg (t.p i) hi.2.symm))⟩

theorem TipForm.upper_tip_vanishes {δ : ℝ} {Z X Y : ℂ → ℂ} (d : TipForm Z) :
    UpperTipVanishes δ Z X Y := by
  intro l n B edge _ w hnorm hw
  have hp := edge.charts.lift.pos
  have hπ := edge.charts.lift.lt
  have hu : 0 < (weldingUnit δ).im := by
    rw [weldingUnit_im]
    exact Real.sin_pos_of_pos_of_lt_pi hp hπ
  rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun i => eq_or_ne (w i) (weldingUnit δ))
    with he|hne
  · constructor <;> apply tendsto_const_nhds.congr' <;>
      filter_upwards [he] with i hi <;> simp [edgePoly,hi]
  let s := fun i => weldingMobius δ (w i)
  have hs : Tendsto s (l : Filter ℕ) (𝓝 0) := by
    have ht := (weldingMobius_analyticAt hp hπ hu.le).continuousAt.tendsto.comp hw
    rw [(weldingMobius_eq_zero_iff hp hπ hu.le).mpr rfl] at ht
    exact ht
  have hne' : ∀ᶠ i in (l : Filter ℕ), s i ≠ 0 := by
    filter_upwards [hne,(continuous_im.continuousAt.tendsto.comp hw).eventually (lt_mem_nhds hu)]
      with i hi hh
    exact (weldingMobius_eq_zero_iff hp hπ (show 0 < (w i).im from hh).le).not.mpr hi
  let a := fun i => Real.log ‖s i‖
  have ha : Tendsto a (l : Filter ℕ) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hs,hne'⟩))
  let t : TipZoom := ⟨l,δ,Z,X,Y,n,B,a,edge,d,ha⟩
  have hr : ∀ᶠ i in (l : Filter ℕ), ‖s i‖ = Real.exp (a i) :=
    hne'.mono fun _ hi => (Real.exp_log (norm_pos_iff.mpr hi)).symm
  have hh : ∀ᶠ i in (l : Filter ℕ), t.s i 0 = s i ∨ t.s i (Real.pi * I) = s i := by
    filter_upwards [hnorm,hne'] with i hi hi'
    apply real_axis_scale _ hi'
    simp [s,weldingMobius_im,hi]
  rcases Ultrafilter.eventually_or.mp hh with h|h
  · exact t.circle hw hr (v := 0) ⟨le_rfl,Real.pi_pos.le⟩ h
  · exact t.circle hw hr (v := Real.pi * I) (by simp [Real.pi_pos.le]) h

/-- Uniform control of both interior traces, with the only allowed growth
at the two fixed points measured by the explicit quadratic weight. -/
theorem LiftedCharts.uniform_edge_bound {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y) :
    ∃ B : ℝ, 0 < B ∧ ∀ n w, ‖w‖ ≤ 1 →
      ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ * ‖juliaEval n (X w) / (B : ℂ)‖ ^ 2 ≤ 1 ∧
      ‖edgePoly (stripLiftAngle upperFixedPoint F) w‖ *
        ‖juliaEval n (exp (X w)) / (B : ℂ)‖ ^ 2 ≤ 1 := by
  obtain ⟨d⟩ := h.tipForm
  exact uniform_edge_bound_of_tip_vanishing hc (hc.regular h) (hc.strict_match_circle h)
    d.upper_tip_vanishes

end
end FiniteJulia
