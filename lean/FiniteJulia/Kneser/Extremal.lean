import FiniteJulia.Kneser.GlobalLift
import FiniteJulia.Kneser.DiskAutomorphism

/-! The extremal problem on the quotient of the upper cap.
Normalized disk embeddings form a normal family. Injectivity persists on
the seam because any two points of the half-open cap have a common open cut. -/
open Complex Filter Set Metric Topology Function
namespace FiniteJulia
noncomputable section

structure NormalizedEmbedding (L p : ℂ) (F : ℂ → ℂ) : Prop extends CapEmbedding L F where
  center : p ∈ upperCap L
  zero : F p = 0
  bound : ∀ z ∈ upperDisk L, ‖F z‖ < 1

structure Extremal (L p : ℂ) (F : ℂ → ℂ) : Prop extends NormalizedEmbedding L p F where
  optimal : ∀ G : ℂ → ℂ, NormalizedEmbedding L p G → ‖deriv G p‖ ≤ ‖deriv F p‖

variable {L p a z : ℂ} {F : ℂ → ℂ}

theorem CapEmbedding.shift (h : CapEmbedding L F)
    (hb : ∀ z ∈ upperDisk L, ‖F z‖ < 1) (ha : ‖a‖ < 1) :
    CapEmbedding L (fun z => diskShift a (F z)) := by
  refine ⟨⟨h.toUpperFixed,?_,?_⟩,?_⟩
  · exact fun z hz => (diskShift_analyticAt ha (hb z hz).le).comp' (h.hol z hz)
  · exact fun z hz => congrArg (diskShift a) (h.per z hz)
  · intro x hx y hy he
    exact h.single hx hy (diskShift_injOn ha (mem_ball_zero_iff.mpr (hb _ hx.1))
      (mem_ball_zero_iff.mpr (hb _ hy.1)) he)

theorem UpperFixed.normalized_embedding (h : UpperFixed L) :
    ∃ p F, NormalizedEmbedding L p F := by
  obtain ⟨G,hG,hb⟩ := h.exists_bounded_embedding
  have hi : I ∈ upperDisk L :=
    ⟨by change ‖I‖ < ‖L‖; rw [norm_I]; exact h.one_lt,by simp [upperPlane]⟩
  obtain ⟨p,hp,_⟩ := hG.toUpperMap.representative hi
  have ha := hb p hp.1
  exact ⟨p,_,hG.shift hb ha,hp,diskShift_self _, fun z hz => diskShift_norm_lt_one ha (hb z hz)⟩

theorem CapEmbedding.nonconstant (h : CapEmbedding L F) (hp : p ∈ upperCap L) :
    ¬ ∃ d, EqOn F (fun _ => d) (upperDisk L) := by
  rintro ⟨d,he⟩
  have hf : F =ᶠ[𝓝 p] fun _ => d :=
    ((upperDisk_open L).eventually_mem hp.1).mono fun _ hz => he hz
  exact h.deriv_cap hp (hf.deriv_eq.trans (deriv_const _ _))

private theorem limit_injective {f : ℕ → ℂ → ℂ} (h : ∀ n, CapEmbedding L (f n))
    (hc : TendstoLocallyUniformlyOn f F atTop (upperDisk L))
    (ha : AnalyticOnNhd ℂ F (upperDisk L))
    (hnc : ¬ ∃ d, EqOn F (fun _ => d) (upperDisk L)) :
    InjOn F (upperCap L) := by
  intro x hx y hy he
  by_contra hxy
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt (show ‖x‖ < ‖L‖ from hx.1.1)
    (show ‖y‖ < ‖L‖ from hy.1.1))
  have hL := (h 0).toUpperFixed
  have hx' := hL.mem_slice hx (lt_of_le_of_lt (le_max_left ..) ht) ht'
  have hy' := hL.mem_slice hy (lt_of_le_of_lt (le_max_right ..) ht) ht'
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ((chartSlice_open L t).mem_nhds hy') (isOpen_ne.mem_nhds (Ne.symm hxy)))
  have hb : ball y r ⊆ upperDisk L := fun _ hz => (hs hz).1.1
  have hd (n : ℕ) : DifferentiableOn ℂ (fun w => f n w - f n x) (ball y r) :=
    ((h n).hol.differentiableOn.mono hb).sub_const _
  have hn (n : ℕ) : ∀ w ∈ ball y r, f n w - f n x ≠ 0 := by
    intro w hw
    exact sub_ne_zero.mpr fun h' => (hs hw).2 ((h n).inj_slice _ (hs hw).1 hx' h')
  rcases hurwitz_zero_or_nonvanishing isOpen_ball (convex_ball y r).isPreconnected
    ((tendstoLocallyUniformlyOn_sub_value hc hx.1).mono hb)
    (Eventually.of_forall hd) (Eventually.of_forall hn) with heq|hne
  · have hh : F =ᶠ[𝓝 y] fun _ => F x :=
      (eventually_mem_set.mpr (ball_mem_nhds y hr)).mono
        fun _ hz => sub_eq_zero.mp (heq hz)
    exact hnc ⟨_,ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      (upperDisk_convex L).isPreconnected hy.1 hh⟩
  · exact hne y (mem_ball_self hr) (sub_eq_zero.mpr he.symm)

private theorem normalized_limit {f : ℕ → ℂ → ℂ}
    (h : ∀ n, NormalizedEmbedding L p (f n))
    (hc : TendstoLocallyUniformlyOn f F atTop (upperDisk L))
    (hd : DifferentiableOn ℂ F (upperDisk L))
    (hb : ∀ z ∈ upperDisk L, ‖F z‖ ≤ 1) (hp : deriv F p ≠ 0) :
    NormalizedEmbedding L p F := by
  have hc₀ := (h 0).center
  have ha := hd.analyticOnNhd (upperDisk_open L)
  have hnc : ¬ ∃ d, EqOn F (fun _ => d) (upperDisk L) := by
    rintro ⟨d,he⟩
    have hf : F =ᶠ[𝓝 p] fun _ => d :=
      ((upperDisk_open L).eventually_mem hc₀.1).mono fun _ hz => he hz
    exact hp (hf.deriv_eq.trans (deriv_const _ _))
  have hzero : F p = 0 := tendsto_nhds_unique (hc.tendsto_at hc₀.1)
    (tendsto_const_nhds.congr (fun n => (h n).zero.symm))
  refine ⟨⟨⟨(h 0).toUpperFixed,ha,?_⟩,
    limit_injective (fun n => (h n).toCapEmbedding) hc ha hnc⟩,hc₀,hzero,?_⟩
  · intro z hz
    apply tendsto_nhds_unique (hc.tendsto_at ((h 0).toUpperFixed.exp_upperDisk hz))
    exact (hc.tendsto_at (upperLeft_subset L hz)).congr (fun n => ((h n).per z hz).symm)
  · intro z hz
    apply lt_of_le_of_ne (hb z hz)
    intro he
    have hm : IsMaxOn (norm ∘ F) (upperDisk L) z := fun x hx => (hb x hx).trans_eq he.symm
    have ht : ‖F p‖ = ‖F z‖ :=
      norm_eqOn_of_isPreconnected_of_isMaxOn (upperDisk_convex L).isPreconnected
        (upperDisk_open L) hd hz hm hc₀.1
    simp [he,hzero] at ht

theorem UpperFixed.extremal (h : UpperFixed L) : ∃ p F, Extremal L p F := by
  obtain ⟨p,G,hG⟩ := h.normalized_embedding
  let S : Set ℝ := {r | ∃ f, NormalizedEmbedding L p f ∧ ‖deriv f p‖ = r}
  have hG' : ‖deriv G p‖ ∈ S := ⟨G,hG,rfl⟩
  have hp := hG.center.1
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp ((upperDisk_open L).mem_nhds hp)
  have hbound : BddAbove S := by
    refine ⟨1 / r,?_⟩
    rintro _ ⟨F,hF,rfl⟩
    apply norm_deriv_le_div_of_mapsTo_ball (hF.hol.differentiableOn.mono hrb) _ hr
    rw [hF.zero]
    exact fun z hz => mem_ball_zero_iff.mpr (hF.bound z (hrb hz))
  obtain ⟨v,_,hv,hvS⟩ := exists_seq_tendsto_sSup ⟨_,hG'⟩ hbound
  choose f hf he using hvS
  obtain ⟨u,F,hu,hconv,hd,hb⟩ := montel_subsequence (upperDisk_open L)
    (fun n => (hf n).hol.differentiableOn) (fun n z hz => (hf n).bound z hz |>.le)
  have hv' : Tendsto (fun n => ‖deriv (f (u n)) p‖) atTop (𝓝 (sSup S)) :=
    (hv.comp hu.tendsto_atTop).congr fun n => (he _).symm
  have hdv : ‖deriv F p‖ = sSup S := tendsto_nhds_unique
    ((hconv.deriv (Eventually.of_forall fun n => (hf (u n)).hol.differentiableOn)
      (upperDisk_open L)).tendsto_at hp).norm hv'
  have hpd : deriv F p ≠ 0 := norm_pos_iff.mp (by
    rw [hdv]
    exact lt_csSup_of_lt hbound hG' (norm_pos_iff.mpr (hG.toCapEmbedding.deriv_cap hG.center)))
  refine ⟨p,F,normalized_limit (fun n => hf (u n)) hconv hd hb hpd,?_⟩
  intro f hff
  rw [hdv]
  exact le_csSup hbound ⟨f,hff,rfl⟩

end
end FiniteJulia
