import FiniteJulia.Strip.StripAtlas
import FiniteJulia.Strip.PerronEdge

open Complex Filter Metric Set Topology

namespace FiniteJulia

/-- The Perron solution reaches zero on the ordinary vertical edge of the strip. -/
theorem stripAtlas_edge {L : ℂ} (h : UpperFixed L) {u : ℝ × ℂ → ℝ}
    (hu : (stripAtlas h).Minorant u) (hlo : ∀ s, -(1 / 4 : ℝ) ≤ u s)
    {p : ℂ} (hp_re : p.re = 0) (hp_im : 0 < p.im) (hp_width : p.im < stripWidth L) :
    Tendsto (fun z => (stripAtlas h).solution (stripCode L z))
      (𝓝[angleStrip L] p) (𝓝 0) := by
  let A := stripAtlas h
  let H : Set ℂ := {z | 0 < z.im ∧ z.im < stripWidth L}
  have hH : IsOpen H := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
  obtain ⟨r, hr, hsmall⟩ := nhds_basis_closedBall.mem_iff.mp (hH.mem_nhds ⟨hp_im, hp_width⟩)
  let K := stripCode L '' closedBall p r
  have hK : IsClosed K := ((isCompact_closedBall p r).image h.stripCode_continuous).isClosed
  have hnear : ∀ᶠ z in 𝓝[A.domain none] p, z ∈ closedBall p r :=
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds p hr)
  have hnearK : ∀ᶠ z in 𝓝[A.domain none] p, A.point none z ∈ K :=
    hnear.mono fun _ hz => mem_image_of_mem _ hz
  have hmem : ∀ j y, y ∈ A.domain j → A.point j y ∈ K →
      A.point j y ∈ A.point none '' A.domain none := by
    rintro j y hy ⟨z, hz, hcode⟩
    have hzy : (stripCode L z).1 < 0 := hcode ▸ stripAtlas_point_left h j y hy
    have hh : z ∈ H := hsmall hz
    have hz_re := (h.stripCode_left hh.1.le hh.2.le).mp hzy
    exact ⟨z, ⟨hz_re, hh.1, hh.2⟩, hcode⟩
  have hbelow (z : ℂ) (_hz : z ∈ A.domain none) : -(1 / 4 : ℝ) ≤ A.view none u z := by
    change -(1 / 4 : ℝ) ≤ u (stripCode L z) + 0
    rw [add_zero]
    exact hlo _
  have ht := hu.edge (i := none) (p := p) (b := -(1 / 4 : ℝ))
    (fun z hz => by rw [hp_re]; exact hz.1.le)
    continuousWithinAt_const hbelow hK hnearK hmem
  exact (show Tendsto (fun z => A.solution (stripCode L z) + 0) (𝓝[angleStrip L] p) (𝓝 0)
    from ht).congr' (Eventually.of_forall fun _ => add_zero _)

/-- The seam view of the Perron solution reaches zero at the seam endpoint. -/
theorem stripAtlas_seam_edge {L : ℂ} (h : UpperFixed L) {u : ℝ × ℂ → ℝ}
    (hu : (stripAtlas h).Minorant u) (hlo : ∀ s, -(1 / 4 : ℝ) ≤ u s)
    {r : ℝ} (hpatch : SeamPatch L 0 r) :
    let s : {s : ℝ × ℝ // SeamPatch L (s.1 : ℂ) s.2} := ⟨(0, r), hpatch⟩
    Tendsto ((stripAtlas h).view (some s) (stripAtlas h).solution)
      (𝓝[(stripAtlas h).domain (some s)] (0 : ℂ)) (𝓝 0) := by
  let A := stripAtlas h
  let s : {s : ℝ × ℝ // SeamPatch L (s.1 : ℂ) s.2} := ⟨(0, r), hpatch⟩
  change Tendsto (A.view (some s) A.solution) (𝓝[A.domain (some s)] (0 : ℂ)) (𝓝 0)
  let B := closedBall (0 : ℂ) (r / 2)
  have hB : B ⊆ ball (0 : ℂ) r := closedBall_subset_ball (half_lt_self hpatch.pos)
  let K := seamCode L '' B
  have hK : IsClosed K := ((isCompact_closedBall (0 : ℂ) (r / 2)).image_of_continuousOn
    ((hpatch.code_cont h).mono hB)).isClosed
  have hnear : ∀ᶠ z in 𝓝[A.domain (some s)] (0 : ℂ), z ∈ B :=
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (half_pos hpatch.pos))
  have hnearK : ∀ᶠ z in 𝓝[A.domain (some s)] (0 : ℂ), A.point (some s) z ∈ K :=
    hnear.mono fun _ hz => mem_image_of_mem _ hz
  have hmem : ∀ j y, y ∈ A.domain j → A.point j y ∈ K →
      A.point j y ∈ A.point (some s) '' A.domain (some s) := by
    rintro j y hy ⟨z, hz, hcode⟩
    have hh := hpatch.project h (hB hz)
    have hz_code : (seamCode L z).1 < 0 := by
      rw [hcode]
      exact stripAtlas_point_left h j y hy
    have hz_re := hh.2.2.mp ((h.stripCode_left hh.1 hh.2.1.le).mp hz_code)
    exact ⟨z, ⟨hB hz, hz_re⟩, hcode⟩
  have hoff : ∀ z : ℂ, -Real.pi ≤ A.offset (some s) z := by
    intro z
    change -Real.pi ≤ joinAcross L (fun _ => 0) z
    by_cases hneg : z.im ≤ 0
    · simpa only [joinAcross, if_pos hneg, neg_nonpos] using Real.pi_pos.le
    · simp only [joinAcross, if_neg hneg, zero_add, seamAngle]
      exact (Complex.neg_pi_lt_log_im _).le
  have hc : ContinuousWithinAt (A.offset (some s)) (A.domain (some s)) (0 : ℂ) := by
    simpa only [Complex.ofReal_zero] using (continuousAt_joinAcross_zero h 0).continuousWithinAt
  have ht := hu.edge (i := some s) (p := (0 : ℂ)) (b := -(1 / 4 : ℝ) - Real.pi)
    (fun _ hz => by simpa only [Complex.zero_re] using hz.2.le) hc
    (fun z _ => add_le_add (hlo (A.point (some s) z)) (hoff z)) hK hnearK hmem
  have hzero : A.offset (some s) 0 = 0 := by
    change joinAcross L (fun _ => 0) 0 = 0
    simp only [joinAcross, Complex.zero_im, le_refl, if_true]
  change Tendsto (A.view (some s) A.solution) (𝓝[A.domain (some s)] (0 : ℂ))
    (𝓝 (A.offset (some s) 0)) at ht
  rwa [hzero] at ht

end FiniteJulia
