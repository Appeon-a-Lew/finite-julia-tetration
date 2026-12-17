import FiniteJulia.Kneser.AngleOrbit
import FiniteJulia.Kneser.Hurwitz
import Mathlib.Analysis.Complex.OpenMapping

/-! The open upper half disk with its periodic identification. A point on
the straight edge has neighbors on both sides. Taking a slightly larger open
set for each pair of points avoids any use of a boundary inverse theorem. -/
open Complex Filter Function Set Metric Topology
open scoped Real
namespace FiniteJulia
noncomputable section

def upperCap (L : ℂ) : Set ℂ := {z | z ∈ upperDisk L ∧ L.re ≤ z.re}

def upperLeft (L : ℂ) : Set ℂ := leftDomain L ∩ upperPlane

/-- A local cut which contains all cap points of norm less than t.
Points moved across the seam have images of norm greater than t. -/
def chartSlice (L : ℂ) (t : ℝ) : Set ℂ :=
  {z | z ∈ upperDisk L ∧ ‖z‖ < t ∧ t < ‖exp z‖ ∧ L.re < (exp z).re}

structure UpperMap (L : ℂ) (F : ℂ → ℂ) : Prop extends UpperFixed L where
  hol : AnalyticOnNhd ℂ F (upperDisk L)
  per : ∀ z ∈ upperLeft L, F (exp z) = F z

structure CapEmbedding (L : ℂ) (F : ℂ → ℂ) : Prop extends UpperMap L F where
  single : InjOn F (upperCap L)

variable {L x y z : ℂ} {F G : ℂ → ℂ} {t : ℝ}

lemma disk_open (L : ℂ) : IsOpen (disk L) := isOpen_lt continuous_norm continuous_const

lemma disk_convex (L : ℂ) : Convex ℝ (disk L) := by
  rw [show disk L = ball 0 ‖L‖ by ext; exact mem_ball_zero_iff.symm]
  exact convex_ball _ _

lemma upperPlane_convex : Convex ℝ upperPlane :=
  convex_halfSpace_gt ⟨Complex.add_im, Complex.smul_im⟩ 0

lemma upperDisk_open (L : ℂ) : IsOpen (upperDisk L) :=
  (disk_open _).inter isOpen_upperPlane

lemma upperDisk_convex (L : ℂ) : Convex ℝ (upperDisk L) :=
  (disk_convex _).inter upperPlane_convex

lemma upperLeft_open (L : ℂ) : IsOpen (upperLeft L) :=
  ((disk_open _).inter (isOpen_lt continuous_re continuous_const)).inter isOpen_upperPlane

lemma upperLeft_convex (L : ℂ) : Convex ℝ (upperLeft L) :=
  ((disk_convex _).inter (convex_halfSpace_lt ⟨Complex.add_re, Complex.smul_re⟩ L.re)).inter
    upperPlane_convex

lemma upperLeft_subset (L : ℂ) : upperLeft L ⊆ upperDisk L := fun _ hz => ⟨hz.1.1,hz.2⟩

lemma chartSlice_open (L : ℂ) (t : ℝ) : IsOpen (chartSlice L t) :=
  (upperDisk_open _).inter ((isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const continuous_exp.norm).inter
      (isOpen_lt continuous_const (continuous_re.comp continuous_exp))))

lemma UpperFixed.radius_lt (h : UpperFixed L) : ‖L‖ < π / 2 :=
  (fixedPoint_bounds h.fixed h.pos h.lt).2.2

lemma UpperFixed.re_lt_one (h : UpperFixed L) : L.re < 1 :=
  (fixedPoint_bounds h.fixed h.pos h.lt).2.1.trans_le (Real.cos_le_one _)

lemma UpperFixed.exp_im_pos (h : UpperFixed L) (hz : z ∈ upperDisk L) :
    exp z ∈ upperPlane := by
  have hzi : z.im < π :=
    ((im_le_norm z).trans_lt (show ‖z‖ < ‖L‖ from hz.1)).trans
      (h.radius_lt.trans (half_lt_self Real.pi_pos))
  change 0 < (exp z).im
  rw [exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.2 hzi)

lemma UpperFixed.exp_upperDisk (h : UpperFixed L) (hz : z ∈ upperLeft L) :
    exp z ∈ upperDisk L := ⟨h.exp_norm_lt hz.1,h.exp_im_pos (upperLeft_subset L hz)⟩

lemma UpperFixed.log_exp_disk (h : UpperFixed L) (hz : z ∈ disk L) : log (exp z) = z := by
  have hh := (abs_im_le_norm z).trans_lt ((show ‖z‖ < ‖L‖ from hz).trans h.radius_lt)
  have hπ := Real.pi_pos
  exact log_exp (by linarith [(abs_lt.mp hh).1]) (by linarith [(abs_lt.mp hh).2])

lemma UpperFixed.exp_right (h : UpperFixed L) (hz : z ∈ disk L) (hr : L.re ≤ z.re) :
    ‖L‖ ≤ ‖exp z‖ ∧ L.re < (exp z).re := by
  have he : Real.exp L.re = ‖L‖ := (norm_exp _).symm.trans (congrArg norm h.fixed)
  have hi : |z.im| < L.im := by
    apply lt_of_pow_lt_pow_left₀ 2 h.pos.le
    rw [sq_abs]
    linarith [sq_norm_sub_sq_re z,sq_norm_sub_sq_re L,
      pow_lt_pow_left₀ (show ‖z‖ < ‖L‖ from hz) (norm_nonneg _) (by decide : 2 ≠ 0),
      pow_le_pow_left₀ h.re_pos.le hr 2]
  have hp : 0 < Real.cos L.im := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [h.pos,Real.pi_pos],h.lt⟩
  have hc : Real.cos L.im < Real.cos z.im := by
    rw [← Real.cos_abs z.im]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg _) h.lt.le hi
  constructor
  · rw [norm_exp,← he]
    exact Real.exp_le_exp.mpr hr
  · have ha := exp_re (x := L)
    rw [h.fixed] at ha
    rw [exp_re,ha]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (Real.exp_le_exp.mpr hr) hc hp.le (Real.exp_pos _)

lemma UpperFixed.mem_slice (h : UpperFixed L) (hz : z ∈ upperCap L)
    (ht : ‖z‖ < t) (ht' : t < ‖L‖) : z ∈ chartSlice L t := by
  have hu := h.exp_right hz.1.1 hz.2
  exact ⟨hz.1,ht,ht'.trans_le hu.1,hu.2⟩

theorem UpperMap.representative (h : UpperMap L F) (hz : z ∈ upperDisk L) :
    ∃ w ∈ upperCap L, F w = F z := by
  obtain ⟨n,hn,hr,hpath⟩ := finiteOrbit h.fixed h.toUpperFixed.re_pos
    (fixedPoint_bounds h.fixed h.pos h.lt).2.1 h.pos h.toUpperFixed.radius_lt hz.1
  have step (k : ℕ) (hk : k ≤ n) :
      exp^[k] z ∈ upperPlane ∧ F (exp^[k] z) = F z := by
    induction k with
    | zero => exact ⟨hz.2,rfl⟩
    | succ k ih =>
      obtain ⟨hu,hF⟩ := ih (by omega)
      have hw : exp^[k] z ∈ upperLeft L := ⟨hpath k hk,hu⟩
      rw [iterate_succ_apply']
      exact ⟨(h.toUpperFixed.exp_upperDisk hw).2,(h.per _ hw).trans hF⟩
  exact ⟨_,⟨⟨hn,(step n le_rfl).1⟩,hr⟩,(step n le_rfl).2⟩

/-- The same local cut works simultaneously for all normalized embeddings. -/
theorem CapEmbedding.inj_slice (h : CapEmbedding L F) (t : ℝ) : InjOn F (chartSlice L t) := by
  intro z hz w hw heq
  have hl {u : ℂ} (hu : u ∈ chartSlice L t) (hru : u.re < L.re) :
      exp u ∈ upperCap L ∧ F (exp u) = F u := by
    have hb : u ∈ upperLeft L := ⟨⟨hu.1.1,hru⟩,hu.1.2⟩
    exact ⟨⟨h.toUpperFixed.exp_upperDisk hb,hu.2.2.2.le⟩, h.per _ hb⟩
  by_cases hzr : z.re < L.re
  · obtain ⟨hez,hfz⟩ := hl hz hzr
    by_cases hwr : w.re < L.re
    · obtain ⟨hew,hfw⟩ := hl hw hwr
      have hh := congrArg log (h.single hez hew (hfz.trans (heq.trans hfw.symm)))
      rwa [h.toUpperFixed.log_exp_disk hz.1.1,h.toUpperFixed.log_exp_disk hw.1.1] at hh
    · have he := h.single hez ⟨hw.1,le_of_not_gt hwr⟩ (hfz.trans heq)
      exact ((ne_of_gt (hw.2.1.trans hz.2.2.1)) (congrArg norm he)).elim
  · by_cases hwr : w.re < L.re
    · obtain ⟨hew,hfw⟩ := hl hw hwr
      have he := h.single ⟨hz.1,le_of_not_gt hzr⟩ hew (heq.trans hfw.symm)
      exact ((ne_of_lt (hz.2.1.trans hw.2.2.1)) (congrArg norm he)).elim
    · exact h.single ⟨hz.1,le_of_not_gt hzr⟩ ⟨hw.1,le_of_not_gt hwr⟩ heq

theorem CapEmbedding.deriv_cap (h : CapEmbedding L F) (hz : z ∈ upperCap L) :
    deriv F z ≠ 0 := by
  obtain ⟨u,h₁,h₂⟩ := exists_between (show ‖z‖ < ‖L‖ from hz.1.1)
  exact deriv_ne_zero_of_analyticAt_injOn_nhds (h.hol z hz.1)
    ((chartSlice_open L u).mem_nhds (h.toUpperFixed.mem_slice hz h₁ h₂)) (h.inj_slice u)

end
end FiniteJulia
