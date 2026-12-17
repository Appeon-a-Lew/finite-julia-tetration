import FiniteJulia.Kneser.AbelChart
import Mathlib.Analysis.Complex.Schwarz

/-! An interior Schwarz estimate stable under a small change of scale.
Only a fixed fraction of the distance to the boundary is used. -/
open Complex Set Filter Topology Metric
open scoped ComplexConjugate
namespace FiniteJulia
noncomputable section

private theorem norm_cross_lt {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖w - z‖ < ‖1 - conj z * w‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, ← sub_pos]
  have hu : 0 < (1 - normSq z) * (1 - normSq w) := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
    exact mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg w])
  convert hu using 1
  simp only [normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im, conj_re, conj_im]
  ring

private theorem norm_cross_le {z w : ℂ} (hw : ‖w‖ < 1) :
    ‖1 - conj z * w‖ ≤ 2 * (1 - ‖w‖) + ‖w - z‖ := by
  calc
    _ = ‖(1 - conj w * w) + conj (w - z) * w‖ := by rw [map_sub]; ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      rw [conj_mul', ← ofReal_pow, ← ofReal_one, ← ofReal_sub,
          Complex.norm_of_nonneg (by nlinarith [norm_nonneg w]), norm_mul, norm_conj]
      nlinarith [norm_nonneg (w - z)]

/-- A disk-valued function retains a fixed fraction of the gap from the
unit circle when its argument moves by at most a quarter of the radius. -/
theorem disk_gap_quarter {φ : ℂ → ℂ} {z w : ℂ} {r : ℝ}
    (hr : 0 < r) (hd : DifferentiableOn ℂ φ (ball z r))
    (hm : ∀ t ∈ ball z r, ‖φ t‖ < 1) (hw : dist w z ≤ r / 4) :
    (1 - ‖φ z‖) / 2 ≤ 1 - ‖φ w‖ := by
  have hz := hm z (mem_ball_self hr)
  have hw' : w ∈ ball z r := mem_ball.mpr (by linarith)
  let g := fun t => (φ t - φ z) / (1 - conj (φ z) * φ t)
  have hne (t : ℂ) (ht : t ∈ ball z r) : 0 < ‖1 - conj (φ z) * φ t‖ :=
    (norm_nonneg _).trans_lt (norm_cross_lt hz (hm t ht))
  have hdiff : DifferentiableOn ℂ g (ball z r) :=
    (hd.sub_const _).div ((hd.const_mul _).const_sub _)
      (fun t ht => norm_pos_iff.mp (hne t ht))
  have hzero : g z = 0 := by simp [g]
  have hmap : MapsTo g (ball z r) (ball (g z) 1) := by
    rw [hzero]
    intro t ht
    rw [mem_ball_zero_iff, show g t = _ from rfl, norm_div, div_lt_one (hne t ht)]
    exact norm_cross_lt hz (hm t ht)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmap hw'
  rw [hzero, dist_zero_right] at h
  have hq : ‖g w‖ ≤ 1 / 4 := by
    apply h.trans
    calc
      _ ≤ 1 / r * (r / 4) := by gcongr
      _ = _ := by field_simp
  change ‖(φ w - φ z) / (1 - conj (φ z) * φ w)‖ ≤ _ at hq
  rw [norm_div, div_le_iff₀ (hne w hw')] at hq
  linarith [norm_cross_le (z := φ z) (hm w hw'), norm_sub_norm_le (φ w) (φ z),
    norm_nonneg (φ w - φ z)]


def lensGap (L z : ℂ) : ℝ := min (‖L‖ - ‖z‖) (L.re - z.re)

lemma lensGap_pos {L z : ℂ} (hz : z ∈ leftDomain L) : 0 < lensGap L z :=
  lt_min (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)

lemma lensGap_le {L z : ℂ} : lensGap L z ≤ ‖L‖ :=
  (min_le_left _ _).trans (sub_le_self _ (norm_nonneg _))

lemma lensGap_ball {L z : ℂ} : ball z (lensGap L z) ⊆ leftDomain L := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hw
  refine ⟨by linarith [norm_sub_norm_le w z],?_⟩
  have hr := re_le_norm (w - z)
  rw [sub_re] at hr
  linarith

/-- Enlarge the argument just enough that shrinking the entire domain
back by the reciprocal dilation gives a uniform boundary margin. -/
theorem UpperFixed.interior_scale {L z : ℂ} (h : UpperFixed L)
    (hz : z ∈ leftDomain L) :
    ∃ (r : ℝ) (w : ℂ), 0 < r ∧ r < 1 ∧ w ∈ leftDomain L ∧ (r : ℂ) * w = z ∧
      lensGap L z / (8 * ‖L‖) ≤ 1 - r ∧
      (1 - ‖sectorMap L z‖) / 2 ≤ 1 - ‖sectorMap L w‖ := by
  let u := lensGap L z / (4 * ‖L‖)
  have hR := zero_lt_one.trans h.one_lt
  have hg := lensGap_pos hz
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := by
    rw [show u = _ from rfl, div_le_iff₀ (by positivity)]
    linarith [lensGap_le (L := L) (z := z)]
  let w := ((1 + u : ℝ) : ℂ) * z
  have hd : dist w z ≤ lensGap L z / 4 := by
    rw [dist_eq_norm, show w - z = (u : ℂ) * z by unfold w; push_cast; ring,
      norm_mul, Complex.norm_of_nonneg hu.le]
    apply (mul_le_mul_of_nonneg_left hz.1.le hu.le).trans
    unfold u
    apply le_of_eq
    field_simp
  have hw : w ∈ leftDomain L := lensGap_ball (mem_ball.mpr (by linarith))
  refine ⟨(1 + u)⁻¹,w,by positivity,inv_lt_one_of_one_lt₀ (by linarith),hw,?_,?_,?_⟩
  · rw [ofReal_inv, show w = _ from rfl, inv_mul_cancel_left₀
      (ofReal_ne_zero.mpr (show 1 + u ≠ 0 by positivity))]
  · rw [show lensGap L z / (8 * ‖L‖) = u / 2 by unfold u; ring,
      le_sub_comm, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  · exact disk_gap_quarter hg
      ((sectorMap_diffContOnCl h.fixed h.re_pos h.pos h.lt).differentiableOn.mono lensGap_ball)
      (fun _ hy => sectorMap_norm_lt_one h.fixed h.re_pos h.pos h.lt (lensGap_ball hy)) hd

end
end FiniteJulia
