import FiniteJulia.Estimates.EndBounds

open Set Complex Filter Topology MeasureTheory
open scoped Interval ComplexConjugate Real
namespace FiniteJulia
noncomputable section

variable {L x z : ℂ} {A : ℂ → ℂ} {ε t : ℝ}

theorem seam_smooth (L : ℂ) (ε : ℝ) : ContDiff ℝ 1 (seam L ε) := by
  unfold seam
  have hr : ContDiff ℝ 1 (fun y : ℝ => L.re - ε * (1 - y ^ 2 / L.im ^ 2)) := by fun_prop
  exact (ofRealCLM.contDiff.comp hr).add (ofRealCLM.contDiff.mul contDiff_const)

theorem seam_diff (L : ℂ) (ε : ℝ) : Differentiable ℝ (seam L ε) :=
  (seam_smooth L ε).differentiable le_rfl

theorem UpperFixed.left_arc (h : UpperFixed L) (ε : ℝ) :
    LensArc L.re L.im (seam L ε) := by
  refine ⟨seam_diff L ε, ?_, ?_, ?_⟩
  · rw [seam_tip_neg h.pos]
    apply Complex.ext <;> simp
  · rw [seam_tip_pos h.pos, re_add_im]
  · simp

theorem UpperFixed.right_arc (h : UpperFixed L) (he : GoodCut L ε) :
    LensArc L.re L.im (exp ∘ seam L ε) := by
  refine ⟨Complex.differentiable_exp.comp (seam_diff L ε), ?_, ?_, ?_⟩
  · rw [Function.comp_apply, seam_exp_tip_neg h.fixed h.pos]
    apply Complex.ext <;> simp
  · rw [Function.comp_apply, seam_exp_tip_pos h.fixed h.pos, re_add_im]
  · intro t ht
    have hmono := (seam_exp_im_strictMonoOn h.pos h.lt he.pos.le).monotoneOn
    have hb : -L.im ≤ L.im := by linarith [h.pos]
    have h₁ := hmono (left_mem_Icc.mpr hb) ht ht.1
    have h₂ := hmono ht (right_mem_Icc.mpr hb) ht.2
    simpa [seam_exp_tip_pos h.fixed h.pos, seam_exp_tip_neg h.fixed h.pos]
      using And.intro h₁ h₂

theorem CutPole.straddles (hx : CutPole L ε x) (h : UpperFixed L) (he : GoodCut L ε) :
    Straddles L.im (seam L ε) (exp ∘ seam L ε) x := by
  obtain ⟨hh,hl,hr⟩ := hx.between
  refine ⟨hh, ?_⟩
  intro t ht
  by_cases hi : |t| < L.im
  · constructor
    · rw [mem_slitPlane_iff, sub_re, sub_im]
      exact or_iff_not_imp_right.mpr (fun hn => sub_pos.mpr (hl t hi (sub_eq_zero.mp (not_not.mp hn))))
    · rw [mem_slitPlane_iff, sub_re, sub_im]
      exact or_iff_not_imp_right.mpr
        (fun hn => sub_pos.mpr (hr t hi (sub_eq_zero.mp (not_not.mp hn)).symm))
  · have htr : t = -L.im ∨ t = L.im := by
      rw [abs_lt] at hi
      simp only [mem_Icc] at ht
      grind
    have hl' := h.left_arc ε
    have hr' := h.right_arc he
    rw [abs_lt] at hh
    rcases htr with rfl | rfl <;> constructor <;> apply mem_slitPlane_iff.mpr <;>
      right <;> simp only [hr'.bottom, hr'.top, hl'.bottom, hl'.top] <;> simp <;> linarith

theorem CutPole.ne_seam (hx : CutPole L ε x) (ht : |t| < L.im) :
    seam L ε t ≠ x := by
  intro h
  exact (hx.between.2.1 t ht (congrArg im h.symm)).ne (congrArg re h)

theorem CutPole.ne_exp_seam (hx : CutPole L ε x) (ht : |t| < L.im) :
    exp (seam L ε t) ≠ x := by
  intro h
  exact (hx.between.2.2 t ht (congrArg im h.symm)).ne (congrArg re h.symm)

theorem axis_mem_sweptCap (ε : ℝ) (ht : |t| < L.im) :
    (L.re : ℂ) + t * I ∈ sweptCap L ε := by
  exact Or.inl ⟨t,ht,by simp, by simp⟩

theorem swept_segments {Q : ℂ → Prop} (hq : ∀ z ∈ sweptCap L ε, Q z) :
    OnSegments L.re L.im (seam L ε) Q ∧
    OnSegments L.re L.im (exp ∘ seam L ε) Q := by
  constructor
  · intro t ht x hx
    exact hq _ (Or.inl ⟨t, abs_lt.mpr ht, by simp, by simpa using hx⟩)
  · intro t ht x hx
    exact hq _ (Or.inr ⟨t, abs_lt.mpr ht, by simp, by simpa using hx⟩)

theorem seam_speed {L : ℂ} (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (-L.im) L.im, ‖deriv (seam L ε) t‖ ≤ C := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := -L.im) (b := L.im)).exists_bound_of_continuousOn
    ((seam_smooth L ε).continuous_deriv le_rfl).continuousOn
  exact ⟨max 1 D, by positivity, fun t ht => (hD t ht).trans (le_max_right ..)⟩

theorem seam_dist (L : ℂ) (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (-L.im) L.im, ∀ u ∈ Icc (-L.im) L.im,
      ‖seam L ε t - seam L ε u‖ ≤ C * |t - u| := by
  obtain ⟨C,hC,hD⟩ := seam_speed (L := L) ε
  exact ⟨C,hC,fun t ht u hu => (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => seam_diff L ε s) hD hu ht⟩

end
end FiniteJulia
