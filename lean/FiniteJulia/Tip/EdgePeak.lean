import FiniteJulia.Tip.EdgeSewing
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Topology.Connected.TotallyDisconnected

/-! The welding signs at the real endpoints eliminate the constant
squared quotient and rule out peaks on the regular arcs. -/

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

private theorem constant_of_square {S : Set ℂ} (hS : IsPreconnected S) {F : ℂ → ℂ}
    (hF : ContinuousOn F S) {c a : ℂ} (ha : a ∈ S)
    (he : ∀ z ∈ S, F z ^ 2 = c) :
    ∀ z ∈ S, F z = F a := by
  classical
  let T : Finset ℂ := {F a, -F a}
  letI : Finite (↑(T : Set ℂ)) := T.finite_toSet
  have hmap : MapsTo F S (T : Set ℂ) := by
    intro z hz
    have hh := sq_eq_sq_iff_eq_or_eq_neg.mp ((he z hz).trans (he a ha).symm)
    simpa [T] using hh
  exact fun z hz => hS.constant_of_mapsTo hF hmap hz ha

private theorem exterior_preconnected : IsPreconnected {w : ℂ | 1 < ‖w‖} := by
  let f (p : ℝ × ℂ) := p.1 • p.2
  have hf : Continuous f := continuous_fst.smul continuous_snd
  have hRank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hConn : IsConnected (Ioi (1 : ℝ)) := isConnected_Ioi
  have hSphere := isConnected_sphere hRank (0 : ℂ) (r := 1) zero_le_one
  have he : f '' (Ioi 1 ×ˢ sphere 0 1) = {w : ℂ | 1 < ‖w‖} := by
    ext w
    constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      have hrpos := zero_lt_one.trans (show 1 < r from hr)
      have hnorm : ‖f (r, u)‖ = r := by
        rw [show f (r, u) = r • u from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos,
          mem_sphere_zero_iff_norm.mp hu, mul_one]
      simpa only [mem_setOf_eq, hnorm] using hr
    · intro hw
      have hwp : 0 < ‖w‖ := zero_lt_one.trans hw
      let u := ‖w‖⁻¹ • w
      have hu : u ∈ sphere 0 1 := by
        rw [mem_sphere_zero_iff_norm, show u = _ from rfl, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hwp.le), inv_mul_cancel₀ hwp.ne']
      refine ⟨(‖w‖, u), ⟨hw, hu⟩, ?_⟩
      change ‖w‖ • (‖w‖⁻¹ • w) = w
      rw [smul_smul, mul_inv_cancel₀ hwp.ne', one_smul]
  rw [← he]
  exact ((hConn.prod hSphere).image _ hf.continuousOn).isPreconnected

private theorem sphere_in_exterior_closure {b : ℂ} (hb : ‖b‖ = 1) :
    b ∈ closure {w : ℂ | 1 < ‖w‖} := by
  let f (t : ℝ) := (t : ℂ) * b
  have hcont : Continuous f := continuous_ofReal.mul continuous_const
  have ht : Tendsto f (𝓝[>] (1 : ℝ)) (𝓝 b) := by
    simpa only [f, Complex.ofReal_one, one_mul] using
      (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
  apply mem_closure_of_tendsto ht
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))] with t ht
  have ht' : 1 < t := ht
  change 1 < ‖(t : ℂ) * b‖
  rwa [norm_mul, Complex.norm_of_nonneg ((zero_lt_one.trans ht').le), hb, mul_one]

private theorem eq_of_frequent_const {G : ℂ → ℂ} {b c : ℂ} (hG : ContinuousAt G b)
    (he : ∃ᶠ w in 𝓝 b, G w = c) : G b = c := by
  have hh : G b ∈ closure ({c} : Set ℂ) :=
    mem_closure_iff_frequently.mpr (hG.tendsto.frequently he)
  rwa [isClosed_singleton.closure_eq, mem_singleton_iff] at hh

namespace EdgeNormalization
variable {l : Ultrafilter ℕ} {δ : ℝ} {Z X Y : ℂ → ℂ} {n : ℕ → ℕ} {B : ℕ → ℝ}
variable (h : EdgeNormalization l δ Z X Y n B)
include h

private theorem corner_regular {b : ℂ} (hb : b.im = 0) :
    b ≠ weldingUnit δ ∧ b ≠ conj (weldingUnit δ) := by
  have hi : 0 < (weldingUnit δ).im := by
    rw [weldingUnit_im]
    exact Real.sin_pos_of_pos_of_lt_pi h.charts.lift.pos h.charts.lift.lt
  constructor
  · rintro rfl
    linarith
  · rintro rfl
    rw [conj_im] at hb
    linarith

private theorem exp_corner_ne {b : ℂ} (hb : b.im = 0) (hn : ‖b‖ = 1) :
    exp (X b) ≠ X b := by
  have hi : (X b).im = 0 := by
    rw [h.charts.xu b hb.ge hn.le]
    exact h.charts.lift.upper_real hb hn.le
  have hre := conj_eq_iff_re.mp (conj_eq_iff_im.mpr hi)
  intro he
  have hh := congrArg Complex.re he
  rw [← hre, exp_ofReal_re, ofReal_re] at hh
  linarith [Real.add_one_le_exp (X b).re]

private theorem corner_minus :
    (∀ᶠ w in 𝓝 (-1 : ℂ), 1 ≤ ‖w‖ → Y w = X w) ∧ exp (X (-1)) ∈ liveCore X := by
  have hi : (-1 : ℂ).im = 0 := by simp
  have hn : ‖(-1 : ℂ)‖ = 1 := by simp
  have hj : 0 < (weldingMobius δ (-1)).re := by
    rw [weldingMobius_at_neg_one h.charts.lift.pos h.charts.lift.lt]
    simp
  have hY : Y (-1) = X (-1) := by
    rw [h.charts.yu _ hi.ge hn.ge, h.charts.xu _ hi.ge hn.le]
    exact (h.charts.lift.seam_pos hi.ge hn hj).choose_spec.2.2
  obtain ⟨hb₁, hb₂⟩ := h.corner_regular hi
  rcases (h.contact _ hn hb₁ hb₂).2 with hm | ⟨hm, _⟩
  · exact hm
  · exact (h.exp_corner_ne hi hn ((hm.self_of_nhds hn.ge).symm.trans hY)).elim

private theorem corner_plus :
    (∀ᶠ w in 𝓝 (1 : ℂ), 1 ≤ ‖w‖ → Y w = exp (X w)) ∧ X 1 ∈ liveCore X := by
  have hi : (1 : ℂ).im = 0 := by simp
  have hn : ‖(1 : ℂ)‖ = 1 := by simp
  have hj : (weldingMobius δ 1).re < 0 := by
    rw [weldingMobius_at_one h.charts.lift.pos h.charts.lift.lt]
    simp
  have hY : Y 1 = exp (X 1) := by
    rw [h.charts.yu _ hi.ge hn.ge, h.charts.xu _ hi.ge hn.le]
    exact (h.charts.lift.seam_neg hi.ge hn hj).choose_spec.2.2
  obtain ⟨hb₁, hb₂⟩ := h.corner_regular hi
  rcases (h.contact _ hn hb₁ hb₂).2 with ⟨hm, _⟩ | hm
  · exact (h.exp_corner_ne hi hn (hY.symm.trans (hm.self_of_nhds hn.ge))).elim
  · exact hm

private theorem residual_limit_zero {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hw₁ : w ≠ weldingUnit δ) (hw₂ : w ≠ conj (weldingUnit δ)) : edgeD l X n B w = 0 := by
  obtain ⟨c, hdc, hhc⟩ := h.squared_ratio_constant
  let d (w : ℂ) := edgeD l X n B w / deriv X w
  let e (w : ℂ) := edgeH l Y n B w / deriv Y w
  have hdAt (b : ℂ) (hb : ‖b‖ ≤ 1) (hb₁ : b ≠ weldingUnit δ)
      (hb₂ : b ≠ conj (weldingUnit δ)) : ContinuousAt d b :=
    ((h.closed_disk_germ hb hb₁ hb₂).analyticAt.fun_div
      (h.regular.xin b hb hb₁ hb₂).1.deriv (h.regular.xin b hb hb₁ hb₂).2).continuousAt
  have hdAtInside (b : ℂ) (hb : b ∈ ball (0 : ℂ) 1) : ContinuousAt d b := by
    have hn := mem_ball_zero_iff.mp hb
    exact hdAt b hn.le (fun h => hn.ne (h ▸ weldingUnit_norm δ))
      (fun h => hn.ne (h ▸ (norm_conj _).trans (weldingUnit_norm δ)))
  have hdi : ∀ z ∈ ball (0 : ℂ) 1, d z = d 0 := by
    apply constant_of_square (convex_ball (0 : ℂ) 1).isPreconnected
      (fun z hz => (hdAtInside z hz).continuousWithinAt) (mem_ball_self zero_lt_one)
    intro z hz
    have hn := mem_ball_zero_iff.mp hz
    exact hdc z hn.le (fun h => hn.ne (h ▸ weldingUnit_norm δ))
      (fun h => hn.ne (h ▸ (norm_conj _).trans (weldingUnit_norm δ)))
  have hdb (b : ℂ) (hb : ‖b‖ ≤ 1) (hb₁ : b ≠ weldingUnit δ)
      (hb₂ : b ≠ conj (weldingUnit δ)) : d b = d 0 := by
    have hbcl : b ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.mpr hb
    exact eq_of_frequent_const (hdAt b hb hb₁ hb₂)
      ((mem_closure_iff_frequently.mp hbcl).mono fun _ hz => hdi _ hz)
  have hec : ∀ z : ℂ, 1 < ‖z‖ → e z = e 2 := by
    apply constant_of_square exterior_preconnected _ (show 1 < ‖(2 : ℂ)‖ by norm_num) hhc
    intro z hz
    have hY := h.regular.yout z hz
    exact ((h.exterior_germ hz).analyticAt.fun_div hY.1.deriv hY.2).continuousAt.continuousWithinAt
  have hcorner (b : ℂ) (hi : b.im = 0) (hb : ‖b‖ = 1) :
      AnalyticAt ℂ X b ∧ GermBound l (fun i => edgeResidual X (n i) (B i)) b ∧ d b = d 0 := by
    obtain ⟨hbu, hbv⟩ := h.corner_regular hi
    exact ⟨(h.regular.xin b hb.le hbu hbv).1, h.boundary_germ hb hbu hbv,
      hdb b hb.le hbu hbv⟩
  obtain ⟨hx₁, hg₁, hd₁⟩ := hcorner (-1) (by simp) (by simp)
  obtain ⟨hx₂, hg₂, hd₂⟩ := hcorner 1 (by simp) (by simp)
  have hminus := h.edgeRatio_eventually_minus hx₁ hg₁ h.corner_minus.1 h.corner_minus.2
  have hplus := h.edgeRatio_eventually_plus hx₂ hg₂ h.corner_plus.1 h.corner_plus.2
  have hfreq (b : ℂ) (hb : ‖b‖ = 1) : ∃ᶠ z in 𝓝 b, 1 < ‖z‖ :=
    mem_closure_iff_frequently.mp (sphere_in_exterior_closure hb)
  have hneg : d (-1) = -e 2 := by
    apply eq_of_frequent_const (hdAt (-1) (by simp) (h.corner_regular (b := -1) (by simp)).1
      (h.corner_regular (b := -1) (by simp)).2)
    refine ((hfreq (-1) (by simp)).and_eventually hminus).mono ?_
    rintro z ⟨hz, hrel⟩
    have he := hrel hz
    change e z = -d z at he
    rw [hec z hz] at he
    rw [he, neg_neg]
  have hpos : d 1 = e 2 := by
    apply eq_of_frequent_const (hdAt 1 (by simp) (h.corner_regular (b := 1) (by simp)).1
      (h.corner_regular (b := 1) (by simp)).2)
    refine ((hfreq 1 (by simp)).and_eventually hplus).mono ?_
    rintro z ⟨hz, hrel⟩
    exact (hrel hz).symm.trans (hec z hz)
  have hzero : d 0 = 0 := by
    rw [hd₁] at hneg
    rw [hd₂] at hpos
    linear_combination (hneg + hpos) / 2
  have hz := (hdb w hw hw₁ hw₂).trans hzero
  exact (div_eq_zero_iff.mp hz).resolve_right (h.regular.xin w hw hw₁ hw₂).2

/-- The normalized exterior evaluation tends to zero along every sequence of
circle points approaching a regular boundary point. -/
theorem regular_peak {b : ℂ} (hb : ‖b‖ = 1)
    (hb₁ : b ≠ weldingUnit δ) (hb₂ : b ≠ conj (weldingUnit δ))
    {w : ℕ → ℂ} (hw : Tendsto w (l : Filter ℕ) (𝓝 b))
    (hw₁ : ∀ᶠ i in (l : Filter ℕ), ‖w i‖ = 1) :
    Tendsto (fun i => juliaEval (n i) (Y (w i)) / (B i : ℂ)) (l : Filter ℕ) (𝓝 0) := by
  have hg := h.boundary_germ hb hb₁ hb₂
  have hz := h.residual_limit_zero hb.le hb₁ hb₂
  have hx := (h.regular.xin b hb.le hb₁ hb₂).1.continuousAt
  have hout := hw₁.mono (fun _ hi => hi.ge)
  have ht : Tendsto (fun i => edgeExterior Y (n i) (B i) (w i)) (l : Filter ℕ) (𝓝 0) := by
    rcases (h.contact b hb hb₁ hb₂).2 with ⟨hm, hcore⟩ | ⟨hm, hcore⟩
    · have hh := h.exterior_tendsto_minus hg hx hcore hw hout
        (((hw.eventually hm).and hout).mono (fun _ hi => hi.1 hi.2))
      simpa only [hz, neg_zero] using hh
    · have hh := h.exterior_tendsto_plus hg hx hcore hw hout
        (((hw.eventually hm).and hout).mono (fun _ hi => hi.1 hi.2))
      simpa only [hz, mul_zero] using hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε, hw₁] with i hi hwi
  rw [dist_zero_right, edgeExterior, norm_div, norm_mul, norm_pow, hwi, one_pow, mul_one] at hi
  rw [dist_zero_right, norm_div]
  exact hi

end EdgeNormalization
end FiniteJulia
