import FiniteJulia.Estimates.LensGeometry

/-! The estimates at both tips and compactness in the middle give a single
constant for every pole in a compact subset of the cut. -/
open Set Filter Topology Complex
open scoped Real ComplexConjugate
namespace FiniteJulia
noncomputable section

variable {L x z q : ℂ} {A : ℂ → ℂ} {ε t : ℝ} {K : Set ℂ}

theorem AbelChart.kernel_continuous (h : AbelChart L A) (hx : ‖x‖ < ‖L‖)
    (hz : ‖z‖ < ‖L‖) (h₁ : cylinder A z ≠ cylinder A x)
    (h₂ : cylinder A z ≠ cylinder A 1) :
    ContinuousAt (fun p : ℂ × ℂ => weightedKernel A p.1 p.2) (x,z) := by
  have hc : ContinuousAt (fun p : ℂ × ℂ => cylinder A p.2) (x,z) :=
    ((h.cylinder_holo hz).continuousAt.comp (x := (x,z)) (f := Prod.snd) continuous_snd.continuousAt)
  have hd : ContinuousAt (fun p : ℂ × ℂ => cylinder A p.1) (x,z) :=
    ((h.cylinder_holo hx).continuousAt.comp (x := (x,z)) (f := Prod.fst) continuous_fst.continuousAt)
  have hi : ContinuousAt (fun p : ℂ × ℂ => kernel (cylinder A) p.1 1 p.2) (x,z) := by
    unfold kernel
    exact ((hc.sub hd).inv₀ (sub_ne_zero.mpr h₁)).sub
      ((hc.sub continuousAt_const).inv₀ (sub_ne_zero.mpr h₂))
  have hA : ContinuousAt (fun p : ℂ × ℂ => deriv A p.2) (x,z) :=
    (h.holo z hz).deriv.continuousAt.comp (x := (x,z)) (f := Prod.snd) continuous_snd.continuousAt
  have hw : ContinuousAt (fun p : ℂ × ℂ => deriv (cylinder A) p.2) (x,z) :=
    (h.cylinder_holo hz).deriv.continuousAt.comp (x := (x,z)) (f := Prod.snd) continuous_snd.continuousAt
  exact (hA.mul hi).mul hw

theorem EndBounds.kernel_at_tip (he : EndBounds L A) (h : AbelChart L A)
    (hx : ‖x‖ < ‖L‖) (hq : q = L ∨ q = conj L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in (𝓝 x) ×ˢ (𝓝[disk L] q),
      ‖weightedKernel A u.1 u.2‖ ≤ C * ‖u.2 - q‖ ^ (beta L - 2) := by
  rcases hq with rfl | rfl
  · exact he.upper.kernel_bound h hx rfl (Or.inl rfl)
  · exact he.lower.kernel_bound h hx (norm_conj L) (Or.inr rfl)

private def normalizedKernel (L : ℂ) (ε : ℝ) (A : ℂ → ℂ) (p : ℂ × ℝ) : ℝ :=
  ‖weightedKernel A p.1 (seam L ε p.2)‖ / (L.im - |p.2|) ^ (beta L - 2)

private theorem local_kernel_tip (h : AbelChart L A) (he : EndBounds L A)
    (hc : GoodCut L ε) (hx : CutPole L ε x) (K : Set ℂ)
    (ht : t = -L.im ∨ t = L.im) :
    ∃ C, ∀ᶠ p in 𝓝[K ×ˢ Ioo (-L.im) L.im] (x,t), normalizedKernel L ε A p ≤ C := by
  let l := 𝓝[K ×ˢ Ioo (-L.im) L.im] (x,t)
  have hq : seam L ε t = L ∨ seam L ε t = conj L := by
    rcases ht with ht | ht
    · exact Or.inr (ht ▸ seam_tip_neg h.pos ε)
    · exact Or.inl (ht ▸ seam_tip_pos h.pos ε)
  obtain ⟨C,hC,hbound⟩ := he.kernel_at_tip h (hc.norm_lt hx.mem) hq
  have hp : Tendsto Prod.fst l (𝓝 x) := continuous_fst.continuousWithinAt
  have hu : Tendsto Prod.snd l (𝓝 t) := continuous_snd.continuousWithinAt
  have hv : Tendsto (fun p : ℂ × ℝ => seam L ε p.2) l (𝓝[disk L] (seam L ε t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((seam_diff L ε).continuous.tendsto t).comp hu, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with p hmem
    exact (hc.left _ (abs_lt.mpr hmem.2)).1
  have hsign : ∀ᶠ p in l, |p.2 - t| = L.im - |p.2| := by
    rcases ht with ht | ht
    · filter_upwards [hu.eventually (gt_mem_nhds (show t < 0 by linarith [h.pos])),
        eventually_mem_nhdsWithin] with p hp hmem
      have hp' := hmem.2.1
      rw [abs_of_nonneg (show 0 ≤ p.2 - t by linarith), abs_of_neg hp, ht]
      ring
    · filter_upwards [hu.eventually (lt_mem_nhds (show 0 < t by linarith [h.pos])),
        eventually_mem_nhdsWithin] with p hp hmem
      have hp' := hmem.2.2
      rw [abs_of_nonpos (show p.2 - t ≤ 0 by linarith), abs_of_pos hp, ht]
      ring
  obtain ⟨D,hD,hd⟩ := seam_dist L ε
  have ht' : t ∈ Icc (-L.im) L.im := by
    rcases ht with ht | ht <;> constructor <;> linarith [h.pos]
  refine ⟨C * D ^ (beta L - 2), ?_⟩
  filter_upwards [(hp.prodMk hv).eventually hbound, hsign, eventually_mem_nhdsWithin]
    with p hu' hs hm
  have hb := sub_pos.mpr (abs_lt.mpr hm.2)
  have hdist := hd _ (Ioo_subset_Icc_self hm.2) _ ht'
  rw [hs] at hdist
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hb _)).mpr
  rw [mul_assoc, ← Real.mul_rpow hD.le hb.le]
  exact hu'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist
    (by linarith [h.toUpperFixed.beta_gt_two])) hC.le)

theorem EndBounds.uniform_kernel (he : EndBounds L A) (h : AbelChart L A)
    (hc : GoodCut L ε) (h1 : CutPole L ε 1)
    (hK : IsCompact K) (hp : ∀ x ∈ K, CutPole L ε x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ t : ℝ, |t| < L.im →
      ‖weightedKernel A x (seam L ε t)‖ ≤ C * (L.im - |t|) ^ (beta L - 2) := by
  have hcl : closure (K ×ˢ Ioo (-L.im) L.im) = K ×ˢ Icc (-L.im) L.im := by
    rw [closure_prod_eq, hK.isClosed.closure_eq, closure_Ioo (by linarith [h.pos])]
  have hcompact : IsCompact (closure (K ×ˢ Ioo (-L.im) L.im)) :=
    hcl.symm ▸ hK.prod isCompact_Icc
  suffices hh : ∀ p ∈ closure (K ×ˢ Ioo (-L.im) L.im),
      ∃ C, ∀ᶠ u in 𝓝[K ×ˢ Ioo (-L.im) L.im] p, normalizedKernel L ε A u ≤ C by
    obtain ⟨C,hC,hb⟩ := bound_on_of_locally_bounded hcompact hh
    refine ⟨C,hC,fun x hx t ht => ?_⟩
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)).mp
      (hb (x,t) ⟨hx,abs_lt.mp ht⟩)
  rw [hcl]
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  by_cases ht' : |t| < L.im
  · have hs := seam_mem_sweptCap ε ht'
    have hz := hc.norm_lt hs
    have hco := h.kernel_continuous (hc.norm_lt (hp x hx).mem) hz
      (mt (h.pole_unique hc (hp x hx) hs) ((hp x hx).ne_seam ht'))
      (mt (h.pole_unique hc h1 hs) (h1.ne_seam ht'))
    have hn : ContinuousAt (normalizedKernel L ε A) (x,t) := by
      have hsm : Continuous (fun p : ℂ × ℝ => (p.1, seam L ε p.2)) :=
        continuous_fst.prodMk ((seam_diff L ε).continuous.comp continuous_snd)
      have hpos := sub_pos.mpr ht'
      exact (hco.comp (f := fun p : ℂ × ℝ => (p.1, seam L ε p.2)) (x := (x,t)) hsm.continuousAt).norm.div
        ((continuousAt_const.sub continuous_snd.continuousAt.abs).rpow_const (p := beta L - 2)
          (Or.inr (by linarith [h.toUpperFixed.beta_gt_two]))) (Real.rpow_pos_of_pos hpos _).ne'
    exact ⟨_, (hn.continuousWithinAt.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun _ hh => hh.le⟩
  · apply local_kernel_tip h he hc (hp x hx)
    rw [abs_lt] at ht'
    change t ∈ Icc _ _ at ht
    exact or_iff_not_imp_left.mpr (fun hn => by
      have := ht.1.lt_of_ne (Ne.symm hn)
      exact le_antisymm ht.2 (le_of_not_gt fun e => ht' ⟨this,e⟩))

end
end FiniteJulia
