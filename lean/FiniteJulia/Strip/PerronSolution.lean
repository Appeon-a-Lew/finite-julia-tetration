import FiniteJulia.Strip.PerronAtlas
import FiniteJulia.Strip.PerronEnvelope
import FiniteJulia.Strip.DiskDirichlet

/-! Existence of a harmonic section between a minorant and a superharmonic
upper bound. The construction is simultaneous on every chart of the atlas. -/

namespace FiniteJulia.PerronAtlas
open Set Filter Metric Topology
noncomputable section

variable {ι S : Type*} [TopologicalSpace S] [T2Space S] (A : PerronAtlas ι S)

/-- The zero section is represented by the offset. -/
structure Ceiling : Prop where
  cont : ∀ i, ContinuousOn (A.offset i) (A.domain i)
  lower : ∀ i, ∀ z ∈ A.domain i, LowerAt (-(A.offset i)) z

def solution (s : S) : ℝ := sSup (range fun u : {f // A.Minorant f} => u.val s)

variable {A} {u v : S → ℝ}

omit [T2Space S] in
theorem Minorant.solution_bounds (hu : A.Minorant u) (s : S) :
    u s ≤ A.solution s ∧ A.solution s ≤ 0 := by
  let U := {f // A.Minorant f}
  haveI : Nonempty U := ⟨⟨u,hu⟩⟩
  have hub : 0 ∈ upperBounds (range fun v : U => v.val s) := by
    rintro _ ⟨v,rfl⟩
    exact v.property.nonpos s
  have hs := isLUB_csSup (range_nonempty (fun v : U => v.val s)) ⟨0,hub⟩
  exact ⟨hs.1 (mem_range_self (⟨u,hu⟩ : U)),hs.2 hub⟩

private theorem raise_disk (hA : A.Ceiling) (hu : A.Minorant u)
    {i : ι} {p : ℂ} {r : ℝ} (hr : 0 < r) (hsub : closedBall p r ⊆ A.domain i) :
    ∃ (v : S → ℝ) (F : ℂ → ℂ), A.Minorant v ∧ AnalyticOnNhd ℂ F (ball p r) ∧
      ∀ z ∈ ball p r, A.view i u z ≤ (F z).re ∧ (F z).re = A.view i v z := by
  have hball := ball_subset_closedBall.trans hsub
  obtain ⟨f,F,hc,he,hF,hf⟩ := disk_dirichlet hr
    ((hu.cont i).mono (sphere_subset_closedBall.trans hsub))
  have hra (z : ℂ) (hz : z ∈ ball p r) : RealPartAt f z :=
    ⟨F,hF z hz, (isOpen_ball.eventually_mem hz).mono fun _ hw => hf hw⟩
  have hlo := lower_comparison ((hu.cont i).mono hsub)
    (fun z hz => hu.lower i z (hball hz)) hc hra (fun _ hz => (he hz).symm.le)
  have hhi := lower_comparison ((hA.cont i).neg.mono hsub)
    (fun z hz => hA.lower i z (hball hz)) hc.neg (fun z hz => (hra z hz).neg)
    (fun z hz => by
      rw [he hz, neg_le_neg_iff, view]
      exact add_le_of_nonpos_left (hu.nonpos _))
  classical
  let g (z : ℂ) := if z ∈ ball p r then f z else A.view i u z
  have hgc : ContinuousOn g (A.domain i) := by
    apply ContinuousOn.if
    · intro z hz
      exact he (frontier_ball_subset_sphere hz.2)
    · exact hc.mono (inter_subset_right.trans closure_ball_subset_closedBall)
    · exact (hu.cont i).mono inter_subset_left
  have hglo (z : ℂ) (_ : z ∈ A.domain i) : A.view i u z ≤ g z := by
    dsimp only [g]
    split_ifs with hz
    · exact hlo z (ball_subset_closedBall hz)
    · exact le_rfl
  have hghi (z : ℂ) (_ : z ∈ A.domain i) : g z ≤ A.offset i z := by
    dsimp only [g]
    split_ifs with hz
    · exact neg_le_neg_iff.mp (hhi z (ball_subset_closedBall hz))
    · exact add_le_of_nonpos_left (hu.nonpos _)
  have hgalt (z : ℂ) (_ : z ∈ A.domain i) (hl : A.view i u z < g z) : RealPartAt g z := by
    have hz : z ∈ ball p r := by
      by_contra hn
      exact hl.ne (if_neg hn).symm
    exact (hra z hz).congr ((isOpen_ball.eventually_mem hz).mono fun _ hw => (if_pos hw).symm)
  have hK := ((isCompact_closedBall p r).image_of_continuousOn ((A.cont i).mono hsub)).isClosed
  obtain ⟨v,hv,hev⟩ := hu.replace hgc hglo hghi hgalt hK
    (fun z _ hn => if_neg fun hz => hn (mem_image_of_mem _ (ball_subset_closedBall hz)))
    (fun _ _ _ hy => image_mono hsub hy)
  refine ⟨v,F,hv,hF,fun z hz => ⟨?_,?_⟩⟩
  · exact (hlo z (ball_subset_closedBall hz)).trans_eq (hf hz).symm
  · rw [hev (hball hz)]
    exact (hf hz).trans (if_pos hz).symm

/-- A single section is harmonic in all coordinates, irrespective
of the number of charts or the topology of their union. -/
theorem Ceiling.harmonic (hA : A.Ceiling) (hu : A.Minorant u)
    (i : ι) (p : ℂ) (hp : p ∈ A.domain i) : RealPartAt (A.view i A.solution) p := by
  let U := {f // A.Minorant f}
  haveI : Nonempty U := ⟨⟨u,hu⟩⟩
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((A.op i).mem_nhds hp)
  obtain ⟨C,hC⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn
    ((hA.cont i).mono hsub)
  apply perron_envelope (ι := U) (f := fun k => A.view i k.val) hr _ (C := C)
  · intro z hz
    exact (add_le_of_nonpos_left (hu.solution_bounds _).2).trans
      ((le_abs_self _).trans (hC z (ball_subset_closedBall hz)))
  · intro a b
    obtain ⟨v,F,hv,hF,hf⟩ := raise_disk hA (a.property.maximum b.property) hr hsub
    refine ⟨⟨v,hv⟩,F,hF,fun z hz => ⟨?_,?_,(hf z hz).2⟩⟩
    · exact (add_le_add_right (le_max_left _ _) _).trans (hf z hz).1
    · exact (add_le_add_right (le_max_right _ _) _).trans (hf z hz).1
  · intro z _
    constructor
    · rintro _ ⟨k,rfl⟩
      exact add_le_add_right (k.property.solution_bounds _).1 _
    · intro b hb
      apply le_sub_iff_add_le.mp
      apply csSup_le (range_nonempty _)
      rintro _ ⟨k,rfl⟩
      exact le_sub_iff_add_le.mpr (hb (mem_range_self k))

end
end FiniteJulia.PerronAtlas
