import FiniteJulia.Tip.TipForm
import FiniteJulia.Tip.TipMobius
import FiniteJulia.Tip.EdgeGerm

/-! Compactness in logarithmic coordinates at an arbitrary sequence of scales.
We work on the product of the degree filter and a neighborhood in the zoomed
variable. Bounds in this filter hold on a fixed neighborhood for all sufficiently
late indices. -/

namespace FiniteJulia
open Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

variable {l : Ultrafilter ℕ} {f : ℕ → ℂ → ℂ} {z : ℂ}

theorem GermBound.prod_bound (hf : GermBound l f z) :
    ∃ C : ℝ, ∀ᶠ p in (l : Filter ℕ) ×ˢ 𝓝 z, ‖f p.1 p.2‖ ≤ C := by
  obtain ⟨r,hr,C,h⟩ := hf
  refine ⟨C, ?_⟩
  filter_upwards [h.prod_mk (eventually_mem_set.mpr (ball_mem_nhds z hr))] with p hp
  exact hp.1.2 _ hp.2

theorem GermBound.of_prod
    (hd : ∀ᶠ p in (l : Filter ℕ) ×ˢ 𝓝 z, DifferentiableAt ℂ (f p.1) p.2)
    {C : ℝ} (hb : ∀ᶠ p in (l : Filter ℕ) ×ˢ 𝓝 z, ‖f p.1 p.2‖ ≤ C) :
    GermBound l f z := by
  obtain ⟨a,ha,b,hb,h⟩ := eventually_prod_iff.mp (hd.and hb)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨r,hr,C,ha.mono fun i hi => ⟨?_,?_⟩⟩
  · exact fun w hw => (h hi (hs hw)).1.differentiableWithinAt
  · exact fun w hw => (h hi (hs hw)).2

theorem GermBound.of_majorant
    (hd : ∀ᶠ p in (l : Filter ℕ) ×ˢ 𝓝 z, DifferentiableAt ℂ (f p.1) p.2)
    {b : ℂ → ℝ} (hc : ContinuousAt b z)
    (hb : ∀ᶠ p in (l : Filter ℕ) ×ˢ 𝓝 z, ‖f p.1 p.2‖ ≤ b p.2) :
    GermBound l f z := by
  apply GermBound.of_prod hd (C := b z + 1)
  filter_upwards [hb, tendsto_snd.eventually
    (hc.tendsto.eventually_le_const (lt_add_one (b z)))] with p hp h
  exact hp.trans h

theorem prod_at_point {D : ℕ × ℂ → Prop} (h : ∀ᶠ p in (l : Filter ℕ) ×ˢ 𝓝 z, D p) :
    ∀ᶠ i in (l : Filter ℕ), D (i,z) :=
  (tendsto_id.prodMk tendsto_const_nhds).eventually h

theorem prod_lim {D : ℕ × ℂ → ℂ} {c : ℂ}
    (h : Tendsto D ((l : Filter ℕ) ×ˢ 𝓝 z) (𝓝 c)) {x : ℕ → ℂ}
    (hx : Tendsto x (l : Filter ℕ) (𝓝 z)) :
    Tendsto (fun i => D (i,x i)) (l : Filter ℕ) (𝓝 c) :=
  h.comp (tendsto_id.prodMk hx)

/-- Common data for a blow-up at distance exp(aᵢ) in the Möbius coordinate. -/
structure TipZoom where
  l : Ultrafilter ℕ
  δ : ℝ
  Z : ℂ → ℂ
  X : ℂ → ℂ
  Y : ℂ → ℂ
  n : ℕ → ℕ
  B : ℕ → ℝ
  a : ℕ → ℝ
  edge : EdgeNormalization l δ Z X Y n B
  d : TipForm Z
  left : Tendsto a (l : Filter ℕ) atBot

namespace TipZoom
variable (t : TipZoom)

abbrev filt := (t.l : Filter ℕ)
abbrev near (z : ℂ) := t.filt ×ˢ 𝓝 z
def q (i : ℕ) (v : ℂ) := (t.a i : ℂ) + v
def s (i : ℕ) (v : ℂ) := exp (t.q i v)
def W (i : ℕ) (v : ℂ) := weldingMobius t.δ (t.s i v)
def U (i : ℕ) (v : ℂ) := t.d.raw (t.q i v)
def A (i : ℕ) (v : ℂ) := exp (-t.U i v)
def scale (i : ℕ) : ℂ := Real.exp (t.a i / 2)
def p (i : ℕ) (z : ℂ) := t.scale i * (juliaEval (t.n i) z / (t.B i : ℂ))
def P (i : ℕ) (v : ℂ) := t.p i (t.U i v)
def Q (i : ℕ) (v : ℂ) := t.p i (t.d.flat (t.q i v))
def power (i : ℕ) (v : ℂ) := t.W i v ^ t.n i
def C (i : ℕ) (v : ℂ) := (t.P i v - t.A i v * t.P i (v-fullTurn)) / t.power i v
def H (i : ℕ) (v : ℂ) := t.P i v / t.power i v
def profile := germLim t.l t.Q

@[simp] theorem q_im (i : ℕ) (v : ℂ) : (t.q i v).im = v.im := by simp [q]
@[simp] theorem q_re (i : ℕ) (v : ℂ) : (t.q i v).re = t.a i + v.re := by simp [q]
theorem q_sub (i : ℕ) (v : ℂ) : t.q i (v-fullTurn) = t.q i v-fullTurn :=
  (add_sub_assoc _ _ _).symm
theorem s_conj (i : ℕ) (v : ℂ) : t.s i (conj v) = conj (t.s i v) := by
  rw [s, s, ← exp_conj, q, q, map_add, conj_ofReal]
theorem s_sub (i : ℕ) (v : ℂ) : t.s i (v-fullTurn) = t.s i v := by
  rw [s, s, t.q_sub, exp_sub, exp_fullTurn, div_one]
theorem power_sub (i : ℕ) (v : ℂ) : t.power i (v-fullTurn) = t.power i v := by
  rw [power, power, W, W, t.s_sub]
theorem Q_periodic (i : ℕ) : Function.Periodic (t.Q i) tipPeriod := by
  intro v
  rw [Q, Q, q, q, ← add_assoc, t.d.flat_periodic]
theorem profile_periodic (v : ℂ) : t.profile (v+tipPeriod) = t.profile v := by
  simp only [profile,germLim,t.Q_periodic _ v]

theorem near_left (v : ℂ) : Tendsto (fun p => (t.q p.1 p.2).re) (t.near v) atBot := by
  simp only [q_re]
  exact (t.left.comp tendsto_fst).atBot_add (continuous_re.continuousAt.tendsto.comp tendsto_snd)

theorem near_s (v : ℂ) : Tendsto (fun p => t.s p.1 p.2) (t.near v) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [s, norm_exp]
  exact Real.tendsto_exp_atBot.comp (t.near_left v)

theorem near_power_arg (v : ℂ) :
    Tendsto (fun p => exp (tipLambda * t.q p.1 p.2)) (t.near v) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [norm_exp, mul_re, q_im, sub_eq_add_neg]
  apply Real.tendsto_exp_atBot.comp
  exact ((t.near_left v).const_mul_atBot (by linarith [tipLambda_re.1] : 0 < tipLambda.re)).atBot_add
    (((continuous_im.continuousAt (x := v)).tendsto.comp tendsto_snd).const_mul tipLambda.im).neg

theorem near_arg (v : ℂ) :
    Tendsto (fun p => exp (tipLambda * t.q p.1 p.2) * t.d.g (t.s p.1 p.2)) (t.near v) (𝓝 0) := by
  simpa only [zero_mul] using (t.near_power_arg v).mul
    (t.d.unitHol.continuousAt.tendsto.comp (t.near_s v))

theorem near_U (v : ℂ) :
    Tendsto (fun p => t.U p.1 p.2) (t.near v) (𝓝 upperFixedPoint) := by
  rw [← t.d.base]
  exact t.d.hol.continuousAt.tendsto.comp (t.near_arg v)

theorem near_A (v : ℂ) :
    Tendsto (fun p => t.A p.1 p.2) (t.near v) (𝓝 upperFixedPoint⁻¹) := by
  simpa only [A, exp_neg, upperFixedPoint_spec.fixed] using (t.near_U v).neg.cexp

theorem lim_A (v : ℂ) : Tendsto (fun i => t.A i v) t.filt (𝓝 upperFixedPoint⁻¹) :=
  prod_lim (t.near_A v) (x := fun _ => v) tendsto_const_nhds

theorem near_chart (v : ℂ) :
    ∀ᶠ p in t.near v, TipWindow t.δ (t.s p.1 p.2) ∧
      (p.2.im ∈ Icc (-Real.pi) Real.pi → t.Z (t.q p.1 p.2) = t.U p.1 p.2) ∧
      t.U p.1 (p.2-fullTurn) = exp (t.U p.1 p.2) := by
  filter_upwards [(t.near_s v).eventually (tipWindow_nhds t.edge.charts.lift.pos t.edge.charts.lift.lt),
    (t.near_left v).eventually (eventually_lt_atBot t.d.A),
    (t.near_left v).eventually (eventually_le_atBot 0),
    (t.near_arg v).eventually t.d.koenigs] with p hw ha hq he
  refine ⟨hw, fun hy => t.d.chart _ ⟨hq, by rw [t.q_im]; exact hy⟩ ha, ?_⟩
  rw [U, t.q_sub]
  exact t.d.raw_step he

theorem p_diff (i : ℕ) : Differentiable ℂ (t.p i) := by
  unfold p juliaEval
  fun_prop

theorem near_U_diff (v : ℂ) :
    ∀ᶠ p in t.near v, DifferentiableAt ℂ (t.U p.1) p.2 := by
  filter_upwards [(t.near_s v).eventually t.d.unitHol.eventually_analyticAt,
    (t.near_arg v).eventually t.d.hol.eventually_analyticAt] with p hg hψ
  have hq : DifferentiableAt ℂ (t.q p.1) p.2 := by unfold q; fun_prop
  exact hψ.differentiableAt.comp p.2 (f := fun x => exp (tipLambda * t.q p.1 x) * t.d.g (t.s p.1 x)) ((hq.const_mul tipLambda).cexp.mul
    (hg.differentiableAt.comp _ hq.cexp))

theorem near_P_diff (v : ℂ) :
    ∀ᶠ p in t.near v, DifferentiableAt ℂ (t.P p.1) p.2 := by
  filter_upwards [t.near_U_diff v] with p h
  exact (t.p_diff p.1 _).comp _ h

theorem near_Q_diff (v : ℂ) :
    ∀ᶠ p in t.near v, DifferentiableAt ℂ (t.Q p.1) p.2 := by
  have ht := (t.near_power_arg v).mul_const (t.d.g 0)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually t.d.hol.eventually_analyticAt] with p h
  have hq : DifferentiableAt ℂ (t.q p.1) p.2 := by unfold q; fun_prop
  exact (t.p_diff p.1 _).comp _ (h.differentiableAt.comp p.2 (f := fun x => exp (tipLambda * t.q p.1 x) * t.d.g 0)
    ((hq.const_mul tipLambda).cexp.mul_const _))

theorem near_power (v : ℂ) :
    ∀ᶠ p in t.near v, DifferentiableAt ℂ (t.power p.1) p.2 ∧ t.power p.1 p.2 ≠ 0 := by
  have ha := weldingMobius_analyticAt t.edge.charts.lift.pos t.edge.charts.lift.lt (w := 0) le_rfl
  filter_upwards [(t.near_s v).eventually ha.eventually_analyticAt, t.near_chart v] with p h hc
  have hq : DifferentiableAt ℂ (t.q p.1) p.2 := by unfold q; fun_prop
  exact ⟨(h.differentiableAt.comp _ hq.cexp).pow _, pow_ne_zero _ hc.1.ne⟩

theorem near_C_diff (v : ℂ) :
    ∀ᶠ p in t.near v, DifferentiableAt ℂ (t.C p.1) p.2 := by
  have ht : Tendsto (fun p : ℕ × ℂ => (p.1, p.2-fullTurn)) (t.near v) (t.near (v-fullTurn)) :=
    tendsto_fst.prodMk (tendsto_snd.sub_const _)
  filter_upwards [t.near_P_diff v, t.near_U_diff v, ht.eventually (t.near_P_diff _),
    t.near_power v] with p hp hu hq hw
  have hsub := hq.comp p.2 (differentiableAt_id.sub_const fullTurn)
  exact (hp.sub (hu.neg.cexp.mul hsub)).div hw.1 hw.2

theorem near_H_diff (v : ℂ) :
    ∀ᶠ p in t.near v, DifferentiableAt ℂ (t.H p.1) p.2 := by
  filter_upwards [t.near_P_diff v, t.near_power v] with p hp hw
  exact hp.div hw.1 hw.2


theorem hold_Q {v : ℂ} (h : GermBound t.l t.P v) : GermBound t.l t.Q v := by
  obtain ⟨C,hC⟩ := h.prod_bound
  have hb : Tendsto (fun p => t.d.back (t.s p.1 p.2)) (t.near v) (𝓝 0) := by
    simpa only [t.d.back_zero] using t.d.back_hol.continuousAt.tendsto.comp (t.near_s v)
  have ht : Tendsto (fun p => (p.1,p.2 + t.d.back (t.s p.1 p.2))) (t.near v) (t.near v) := by
    simpa only [add_zero] using (tendsto_fst.prodMk (tendsto_snd.add hb))
  apply GermBound.of_prod (t.near_Q_diff v) (C := C)
  filter_upwards [ht.eventually hC, (t.near_s v).eventually t.d.flat_raw] with p hp he
  change ‖t.P p.1 (p.2 + t.d.back (t.s p.1 p.2))‖ ≤ C at hp
  rw [Q, he (t.q _ _) rfl]
  simpa only [P,U,q,add_assoc] using hp

theorem move_P {v : ℂ} {x : ℕ → ℂ} (hv : GermBound t.l t.Q v)
    (hx : Tendsto x t.filt (𝓝 v)) :
    Tendsto (fun i => t.P i (x i)) t.filt (𝓝 (t.profile v)) := by
  have hs : Tendsto (fun i => t.s i (x i)) t.filt (𝓝 0) := prod_lim (t.near_s v) hx
  have hc : Tendsto (fun i => t.d.corr (t.s i (x i))) t.filt (𝓝 0) := by
    simpa only [t.d.corr_zero] using t.d.corr_hol.continuousAt.tendsto.comp hs
  have hxc := hx.add hc
  rw [add_zero] at hxc
  apply (hv.tendsto hxc).congr'
  filter_upwards [hs.eventually (t.d.unitHol.continuousAt.eventually_ne t.d.unit)] with i hi
  dsimp only [P,U,Q]
  rw [t.d.raw_flat hi]
  simp only [s,q,add_assoc]

theorem lim_P {v : ℂ} (hv : GermBound t.l t.Q v) :
    Tendsto (fun i => t.P i v) t.filt (𝓝 (t.profile v)) :=
  t.move_P hv tendsto_const_nhds

theorem hold_P {v : ℂ} (h : GermBound t.l t.Q v) : GermBound t.l t.P v := by
  obtain ⟨C,hC⟩ := h.prod_bound
  have hb : Tendsto (fun p => t.d.corr (t.s p.1 p.2)) (t.near v) (𝓝 0) := by
    simpa only [t.d.corr_zero] using t.d.corr_hol.continuousAt.tendsto.comp (t.near_s v)
  have ht : Tendsto (fun p => (p.1,p.2 + t.d.corr (t.s p.1 p.2))) (t.near v) (t.near v) := by
    simpa only [add_zero] using (tendsto_fst.prodMk (tendsto_snd.add hb))
  apply GermBound.of_prod (t.near_P_diff v) (C := C)
  filter_upwards [ht.eventually hC, (t.near_s v).eventually
    (t.d.unitHol.continuousAt.eventually_ne t.d.unit)] with p hp he
  change ‖t.Q p.1 (p.2 + t.d.corr (t.s p.1 p.2))‖ ≤ C at hp
  rw [P, U, t.d.raw_flat he]
  simpa only [Q,q,add_assoc] using hp

theorem hold_period {v w : ℂ} (h : GermBound t.l t.Q v)
    (he : ∀ i, Function.Periodic (t.Q i) w) : GermBound t.l t.Q (v+w) := by
  obtain ⟨C,hC⟩ := h.prod_bound
  have ht : Tendsto (fun p => (p.1,p.2-w)) (t.near (v+w)) (t.near v) := by
    have hv : Tendsto Prod.snd (t.near (v+w)) (𝓝 (v+w)) := tendsto_snd
    simpa only [add_sub_cancel_right] using (tendsto_fst.prodMk (hv.sub_const w))
  apply GermBound.of_prod (t.near_Q_diff _) (C := C)
  filter_upwards [ht.eventually hC] with p hp
  change ‖t.Q p.1 (p.2-w)‖ ≤ C at hp
  rwa [(he p.1).sub_eq] at hp

end TipZoom
end
end FiniteJulia
