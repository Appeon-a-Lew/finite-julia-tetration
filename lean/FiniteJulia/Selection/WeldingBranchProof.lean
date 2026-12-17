import FiniteJulia.Selection.WeldingBranch
import FiniteJulia.Selection.WeldingBranchLift
import FiniteJulia.Selection.StripBranchContact

/-! Transfer the strip's displacement logarithm and its seam identities to
the upper welding chart. -/

open Complex Filter Metric Set Topology

namespace FiniteJulia

/-- Every open upper-band point is the exact logarithmic coordinate of a
point in the open upper unit disk. -/
theorem WeldingLift.upper_preimage_log {L : ℂ} {δ : ℝ} {Z : ℂ → ℂ}
    (h : WeldingLift L δ Z) {q : ℂ} (hq : q ∈ openUpperBand) :
    ∃ w ∈ weldInterior, weldingLogUpper δ w w = q := by
  obtain ⟨w, hwi, hwn, hM, _⟩ := h.upper_preimage hq
  have hw0 : w ≠ weldingUnit δ := fun he => hwn.ne (he ▸ weldingUnit_norm δ)
  have he := (weldingMobius_logs h.pos h.lt hwi.le hw0).2.2.self_of_nhds
  obtain ⟨hlo, hhi⟩ := he.2.2.1 hwn.le
  refine ⟨w, ⟨hwi, hwn⟩, ?_⟩
  apply exp_inj_of_neg_pi_lt_of_le_pi (by linarith [Real.pi_pos, hlo]) hhi
    (by linarith [Real.pi_pos, hq.2.1]) hq.2.2.le
  exact he.1.trans hM

private theorem weldingLogUpper_circle {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    {w : ℂ} (hwi : 0 < w.im) (hwn : ‖w‖ = 1) (hw0 : w ≠ weldingUnit δ) :
    ∃ x : ℝ, x < 0 ∧ (weldingLogUpper δ w w = (x : ℂ) ∨
      weldingLogUpper δ w w = (x : ℂ) + (Real.pi : ℂ) * I) := by
  let q := weldingLogUpper δ w w
  have he := (weldingMobius_logs hδ hπ hwi.le hw0).2.2.self_of_nhds
  have hqE : exp q = weldingMobius δ w := he.1
  obtain ⟨hlo, hhi⟩ := he.2.2.1 hwn.le
  have hqr : q.re < 0 := by
    have h := weldingMobius_norm_lt_one hδ hπ hwi
    rw [← hqE, norm_exp] at h
    exact Real.exp_lt_one_iff.mp h
  have hsin : Real.sin q.im = 0 := by
    have hqI := congrArg Complex.im hqE
    rw [exp_im, weldingMobius_im, hwn, one_pow, sub_self, mul_zero, zero_div] at hqI
    exact (mul_eq_zero.mp hqI).resolve_left (Real.exp_pos _).ne'
  refine ⟨q.re, hqr, ?_⟩
  rcases eq_or_ne q.im 0 with h0 | h0
  · exact Or.inl (Complex.ext rfl (by simpa only [ofReal_im] using h0))
  have hπ : q.im = Real.pi := by
    by_contra hn
    exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hlo h0.symm)
      (lt_of_le_of_ne hhi hn)).ne' hsin
  exact Or.inr (Complex.ext (by change q.re = _; simp) (by simpa using hπ))

private theorem WeldingBranch.exists_of_strip_contacts {F X Y : ℂ → ℂ}
    (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y)
    (hlo : ∀ x : ℝ, x < 0 → ∃ q ∈ openUpperBand,
      stripLift upperFixedPoint F q = exp (stripLift upperFixedPoint F (x : ℂ)) ∧
      stripLiftLog upperFixedPoint F (x : ℂ) = stripLiftLog upperFixedPoint F q +
        logSlope upperFixedPoint (stripLift upperFixedPoint F q))
    (hhi : ∀ x : ℝ, x < 0 → ∃ q ∈ openUpperBand,
      exp (stripLift upperFixedPoint F q) = stripLift upperFixedPoint F ((x : ℂ) + Real.pi * I) ∧
      stripLiftLog upperFixedPoint F q = stripLiftLog upperFixedPoint F ((x : ℂ) + Real.pi * I) +
        logSlope upperFixedPoint (stripLift upperFixedPoint F ((x : ℂ) + Real.pi * I))) :
    ∃ r, WeldingBranch (weldingUnit (stripLiftAngle upperFixedPoint F)) X r := by
  obtain ⟨r, hhol, hr, hlift, hreal⟩ := hc.exists_weldDisplacement_extension h
  refine ⟨r, hhol, hlift, hreal, ?_⟩
  let L := upperFixedPoint
  let δ := stripLiftAngle L F
  let u := weldingUnit δ
  have hX (w : ℂ) (hw : w ∈ weldClosed \ {u}) :
      X w = stripLift L F (weldingLogUpper δ w w) := by
    have hw0 : w ≠ u := hw.2
    rw [hc.xu w hw.1.1 hw.1.2, liftUpper, if_neg hw0]
  have hpre (q : ℂ) (hq : q ∈ openUpperBand) :
      ∃ v ∈ weldInterior, X v = stripLift L F q ∧ r v = stripLiftLog L F q := by
    obtain ⟨v, hv, he⟩ := hc.lift.upper_preimage_log hq
    have hvS : v ∈ weldClosed \ {u} :=
      ⟨⟨hv.1.le, hv.2.le⟩, fun he => hv.2.ne (he ▸ weldingUnit_norm δ)⟩
    exact ⟨v, hv, (hX v hvS).trans (congrArg (stripLift L F) he),
      (hr hvS).trans (congrArg (stripLiftLog L F) he)⟩
  intro w hw hwn
  have hwS : w ∈ weldClosed \ {u} := ⟨⟨hw.1.le, hw.2.1⟩, hw.2.2⟩
  obtain ⟨x, hx, hq | hq⟩ := weldingLogUpper_circle hc.lift.pos hc.lift.lt hw.1 hwn hw.2.2
  · obtain ⟨q, hq', hXq, hrq⟩ := hlo x hx
    obtain ⟨v, hv, hXv, hrv⟩ := hpre q hq'
    have hXw := (hX w hwS).trans (congrArg (stripLift L F) hq)
    have hrw := (hr hwS).trans (congrArg (stripLiftLog L F) hq)
    exact ⟨v, hv, Or.inl ⟨by rwa [hXv, hXw], by rwa [hrw, hrv, hXv]⟩⟩
  · obtain ⟨q, hq', hXq, hrq⟩ := hhi x hx
    obtain ⟨v, hv, hXv, hrv⟩ := hpre q hq'
    have hXw := (hX w hwS).trans (congrArg (stripLift L F) hq)
    have hrw := (hr hwS).trans (congrArg (stripLiftLog L F) hq)
    exact ⟨v, hv, Or.inr ⟨((congrArg exp hXv).trans (hXq.trans hXw.symm)).symm,
      by rwa [hrv, hrw, hXw]⟩⟩

/-- The displacement logarithm of the actual welding chart retains both
seam identities and its prescribed real-axis branch. -/
theorem WeldingBranch.exists {F X Y : ℂ → ℂ} (h : StripMap upperFixedPoint F)
    (hc : LiftedCharts (stripLiftAngle upperFixedPoint F) (stripLift upperFixedPoint F) X Y) :
    ∃ r, WeldingBranch (weldingUnit (stripLiftAngle upperFixedPoint F)) X r :=
  WeldingBranch.exists_of_strip_contacts h hc (h.exp_stripLift_lower_branch upperFixedPoint_spec)
    (h.stripLift_upper_branch upperFixedPoint_spec)

end FiniteJulia
