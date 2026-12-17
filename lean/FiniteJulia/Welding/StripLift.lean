import FiniteJulia.Welding.StripLiftSeam
import FiniteJulia.Welding.WeldingLift

/-! Rotate the logarithmic variable so that the preimages of zero
and infinity lie symmetrically on the imaginary axis. -/

namespace FiniteJulia
open Complex Filter Set Topology
noncomputable section

def stripLiftAngle (L : ℂ) (F : ℂ → ℂ) : ℝ :=
  ((F (atHeight 0 (Real.pi + L.im))).im - (F (atHeight 0 (Real.pi - L.im))).im) / 2

def stripShift (L : ℂ) (F : ℂ → ℂ) : ℂ := (stripMid L F : ℂ) * I

def stripLift (L : ℂ) (F : ℂ → ℂ) (q : ℂ) : ℂ :=
  liftedValue L F (q + stripShift L F)

@[simp] theorem stripShift_re (L : ℂ) (F : ℂ → ℂ) : (stripShift L F).re = 0 := by
  simp [stripShift]

@[simp] theorem stripShift_im (L : ℂ) (F : ℂ → ℂ) :
    (stripShift L F).im = stripMid L F := by simp [stripShift]

theorem shift_into_band {q : ℂ} (hq : q ∈ leftBand) (L : ℂ) (F : ℂ → ℂ) :
    q + stripShift L F ∈ liftedBand L F := by
  rw [liftedBand,mem_setOf_eq,add_re,add_im,stripShift_im,stripShift_re,add_zero]
  exact ⟨hq.1,by linarith [hq.2.2]⟩

theorem analyticAt_iterate_exp (n : ℕ) (x : ℂ) : AnalyticAt ℂ (exp^[n]) x := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih => rw [Function.iterate_succ']; exact analyticAt_cexp.comp ih

theorem iterate_exp_real (n : ℕ) {x : ℂ} (hx : x.im = 0) : (exp^[n] x).im = 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply',exp_im,ih,Real.sin_zero,mul_zero]

variable {L : ℂ} {F : ℂ → ℂ}

theorem UpperFixed.pole_mem (hL : UpperFixed L) :
    atHeight 0 (Real.pi - L.im) ∈ halfStrip L := by
  simp only [halfStrip,mem_setOf_eq,atHeight_re,atHeight_im,stripWidth]
  exact ⟨le_rfl,by linarith [Real.pi_pos,hL.lt],by linarith [Real.pi_pos]⟩

theorem UpperFixed.zero_mem (hL : UpperFixed L) :
    atHeight 0 (Real.pi + L.im) ∈ halfStrip L := by
  simp only [halfStrip,mem_setOf_eq,atHeight_re,atHeight_im,stripWidth]
  exact ⟨le_rfl,by linarith [Real.pi_pos,hL.pos],by linarith [hL.lt]⟩

namespace StripMap
variable (h : StripMap L F) (hL : UpperFixed L)
include h hL

theorem angle_bounds : 0 < stripLiftAngle L F ∧ stripLiftAngle L F < Real.pi := by
  have hp := (halfStrip_subset _ hL.pole_mem).2
  have hz := (halfStrip_subset _ hL.zero_mem).2
  rw [atHeight_im] at hp hz
  have hzero : (0:ℝ) ∈ Icc 0 (stripWidth L) := ⟨le_rfl,hL.stripWidth_pos.le⟩
  have hend : stripWidth L ∈ Icc 0 (stripWidth L) := ⟨hL.stripWidth_pos.le,le_rfl⟩
  have h₁ := h.edge_height_strictMono hp hz (by linarith [hL.pos])
  have h₂ := h.edge_height_strictMono hzero hp (by linarith [hL.lt,Real.pi_pos])
  have h₃ := h.edge_height_strictMono hz hend (by unfold stripWidth; linarith [hL.lt])
  dsimp only at h₁ h₂ h₃
  unfold stripLiftAngle
  constructor <;> linarith [h.edge_height_diff hL]

theorem shift_pole :
    liftPole (stripLiftAngle L F) + stripShift L F = F (atHeight 0 (Real.pi - L.im)) := by
  apply Complex.ext
  · rw [add_re,stripShift_re,h.edge _ (halfStrip_subset _ hL.pole_mem) (atHeight_re _ _)]
    simp [liftPole]
  · rw [add_im,stripShift_im,liftPole,mul_I_im,neg_re,ofReal_re]
    unfold stripMid stripLiftAngle
    ring

theorem shift_zero :
    liftZero (stripLiftAngle L F) + stripShift L F = F (atHeight 0 (Real.pi + L.im)) := by
  apply Complex.ext
  · rw [add_re,stripShift_re,h.edge _ (halfStrip_subset _ hL.zero_mem) (atHeight_re _ _)]
    simp [liftZero]
  · rw [add_im,stripShift_im,liftZero,mul_I_im,ofReal_re]
    unfold stripMid stripLiftAngle
    ring

theorem lift_base {u : ℂ} (hu : u ∈ halfStrip L) :
    stripLift L F (F u - stripShift L F) = stripBase L u := by
  have hl := h.lift_turn hL 1 hu
  simpa [stripLift,turnPoint,turnValue] using hl

theorem lift_zero : stripLift L F (liftZero (stripLiftAngle L F)) = 0 := by
  have he := h.lift_base hL hL.zero_mem
  rwa [← h.shift_zero hL,add_sub_cancel_right,hL.stripBase_zero] at he

theorem low_turn_positive {u : ℂ} (hu : u ∈ halfStrip L)
    (hq : turnPoint F 0 u ∈ liftedBand L F) : 0 < (stripBase L u).re := by
  have hhi := hq.2
  rw [turnPoint_zero,add_im,fullTurn_im] at hhi
  have hy := h.height_le_mid_sub_pi_im_lt hL (halfStrip_subset _ hu)
    (by change (F u).im ≤ _; linarith)
  have hl : u.im < Real.pi - L.im := by linarith [hL.lt,Real.pi_gt_three]
  have hξ : stripBaseExp L u ≠ 1 := by
    rw [ne_eq,hL.stripBaseExp_eq_one_iff (halfStrip_subset _ hu)]
    exact fun he => hl.ne (by rw [he,atHeight_im])
  apply hL.re_pos.trans_le
  exact le_of_not_gt fun hlt =>
    hl.not_ge ((hL.stripBase_re_lt_iff hu.2.1 hu.2.2.le hξ).mp hlt).1.le

theorem lift_real {q : ℂ} (hq : q ∈ leftBand) (h0 : q.re = 0) :
    (stripLift L F q).im = 0 := by
  have hb := shift_into_band hq L F
  obtain ⟨n,u,hu,he⟩ := h.exists_turn hL hb
  have hFu : (F u).re = 0 := by simpa [h0] using congrArg Complex.re he
  have hu₀ : u.re = 0 := hu.1.eq_or_lt.resolve_right fun hn =>
    (h.negative ⟨hn,hu.2.1,hu.2.2.le⟩).ne hFu
  have hb₀ : (stripBase L u).im = 0 := by
    by_cases hξ : stripBaseExp L u = 1
    · simp [stripBase_formula,hξ]
    exact hL.stripBase_im_eq_zero hu₀ hξ
  rw [stripLift,← he,h.lift_turn hL _ hu]
  cases n with
  | zero =>
    rw [turnValue,log_im]
    exact arg_eq_zero_iff.mpr ⟨(h.low_turn_positive hL hu (he.symm ▸ hb)).le,hb₀⟩
  | succ n => exact iterate_exp_real n hb₀

theorem lift_seam (x : ℝ) (hx : x ≤ 0) :
    stripLift L F ((x:ℂ) - Real.pi * I) = exp (stripLift L F ((x:ℂ) + Real.pi * I)) := by
  have hq : (x:ℂ) + Real.pi * I ∈ leftBand := by
    simp [leftBand,hx,_root_.neg_le_self Real.pi_pos.le]
  have hb := shift_into_band hq L F
  obtain ⟨n,u,hu,he⟩ := h.exists_turn hL hb
  have he' : turnPoint F (n+1) u = (x:ℂ) - Real.pi * I + stripShift L F := by
    rw [turnPoint_succ,fullTurn]
    rw [turnPoint,fullTurn] at he
    linear_combination he
  rw [stripLift,stripLift,← he,← he',h.lift_turn hL _ hu,h.lift_turn hL _ hu]
  cases n with
  | zero =>
    have hp := h.low_turn_positive hL hu (he.symm ▸ hb)
    rw [turnValue,turnValue,Function.iterate_zero_apply,
      exp_log (slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inl hp)))]
  | succ n => exact Function.iterate_succ_apply' _ _ _

theorem lift_image {u : ℂ} (hu : u ∈ halfStrip L) (hx : u.re < 0) {n : ℕ}
    (ht : stripMid L F < (F u).im - (n:ℝ) * (2 * Real.pi))
    (ht' : (F u).im - (n:ℝ) * (2 * Real.pi) < stripMid L F + Real.pi) :
    exp^[n] (stripBase L u) ∈ stripLift L F '' openUpperBand := by
  refine ⟨turnPoint F (n+1) u - stripShift L F,?_,?_⟩
  · rw [openUpperBand,mem_setOf_eq,sub_re,sub_im,stripShift_re,stripShift_im,
      turnPoint_re,turnPoint_succ_im,sub_zero]
    exact ⟨h.negative ⟨hx,hu.2.1,hu.2.2.le⟩,sub_pos.mpr ht,by linarith⟩
  · rw [stripLift,sub_add_cancel,h.lift_turn hL _ hu,turnValue]

end StripMap
end
end FiniteJulia
