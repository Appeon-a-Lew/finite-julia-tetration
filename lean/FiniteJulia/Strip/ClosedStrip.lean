import FiniteJulia.Strip.StripExtension

/-! The closed strip and its relation to the ordinary and edged strips. -/

open Complex Filter Set Topology

namespace FiniteJulia

/-- The ordinary angle strip with all three finite boundary edges included. -/
def closedStrip (L : ℂ) : Set ℂ := {z : ℂ | z.re ≤ 0 ∧ 0 ≤ z.im ∧ z.im ≤ stripWidth L}

theorem closedStrip_convex (L : ℂ) : Convex ℝ (closedStrip L) :=
  (convex_halfSpace_le ⟨Complex.add_re, Complex.smul_re⟩ 0).inter
    ((convex_halfSpace_ge ⟨Complex.add_im, Complex.smul_im⟩ 0).inter
      (convex_halfSpace_le ⟨Complex.add_im, Complex.smul_im⟩ (stripWidth L)))

theorem edgedStrip_subset_closedStrip (L : ℂ) : edgedStrip L ⊆ closedStrip L :=
  fun _ hz => ⟨hz.1.le, hz.2⟩

theorem angleStrip_subset_closedStrip (L : ℂ) : angleStrip L ⊆ closedStrip L :=
  (angleStrip_subset_edgedStrip L).trans (edgedStrip_subset_closedStrip L)

theorem closure_angleStrip {L : ℂ} (h : UpperFixed L) : closure (angleStrip L) = closedStrip L := by
  apply Subset.antisymm
  · exact closure_minimal (angleStrip_subset_closedStrip L)
      ((isClosed_le continuous_re continuous_const).inter
        ((isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const)))
  · intro z hz
    have hlimit : Tendsto (fun t : ℝ => z - (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      simpa only [ofReal_zero, sub_zero] using ((continuous_const.sub continuous_ofReal).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    apply isClosed_closure.mem_of_tendsto hlimit
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    apply edgedStrip_subset_closure h
    change 0 < t at ht
    change (z - (t : ℂ)).re < 0 ∧ 0 ≤ (z - (t : ℂ)).im ∧ (z - (t : ℂ)).im ≤ stripWidth L
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    exact ⟨sub_neg.mpr (hz.1.trans_lt ht), hz.2⟩

end FiniteJulia
