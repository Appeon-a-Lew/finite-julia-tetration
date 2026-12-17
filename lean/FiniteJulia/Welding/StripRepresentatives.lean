import FiniteJulia.Winding.StripHeight
import FiniteJulia.Winding.StripBaseGeometry

/-! Lifting the punctured disk coordinate. The index zero denotes a
single logarithm. Index n+1 denotes n applications of the exponential.
Uniqueness uses just one copy of the seam. -/

namespace FiniteJulia
open Complex Filter Set Topology
noncomputable section

def fullTurn : ℂ := 2 * (Real.pi : ℂ) * I

@[simp] theorem fullTurn_re : fullTurn.re = 0 := by simp [fullTurn]
@[simp] theorem fullTurn_im : fullTurn.im = 2 * Real.pi := by simp [fullTurn]

def turnPoint (F : ℂ → ℂ) (n : ℕ) (u : ℂ) : ℂ := F u + fullTurn - (n : ℂ) * fullTurn

@[simp] theorem turnPoint_zero (F : ℂ → ℂ) (u : ℂ) : turnPoint F 0 u = F u + fullTurn := by
  simp [turnPoint]

theorem turnPoint_succ (F : ℂ → ℂ) (n : ℕ) (u : ℂ) :
    turnPoint F (n+1) u = F u - (n : ℂ) * fullTurn := by
  rw [turnPoint,Nat.cast_add,Nat.cast_one]
  ring

@[simp] theorem turnPoint_re (F : ℂ → ℂ) (n : ℕ) (u : ℂ) :
    (turnPoint F n u).re = (F u).re := by simp [turnPoint,Complex.mul_re]

theorem turnPoint_im (F : ℂ → ℂ) (n : ℕ) (u : ℂ) :
    (turnPoint F n u).im = (F u).im + 2 * Real.pi - (n:ℝ) * (2 * Real.pi) := by
  simp [turnPoint,Complex.mul_im]

theorem turnPoint_succ_im (F : ℂ → ℂ) (n : ℕ) (u : ℂ) :
    (turnPoint F (n+1) u).im = (F u).im - (n:ℝ) * (2 * Real.pi) := by
  simp [turnPoint_succ,Complex.mul_im]

theorem exp_turnPoint (F : ℂ → ℂ) (n : ℕ) (u : ℂ) :
    exp (turnPoint F n u) = exp (F u) := by
  simp [turnPoint,fullTurn,exp_sub,exp_add,exp_nat_mul,exp_two_pi_mul_I]

def halfStrip (L : ℂ) : Set ℂ := {u | u.re ≤ 0 ∧ 0 ≤ u.im ∧ u.im < stripWidth L}

def liftedBand (L : ℂ) (F : ℂ → ℂ) : Set ℂ :=
  {q | q.re ≤ 0 ∧ q.im ≤ stripMid L F + Real.pi}

def turnValue (L : ℂ) : ℕ → ℂ → ℂ
  | 0, u => log (stripBase L u)
  | n+1, u => exp^[n] (stripBase L u)

def hasTurn (L : ℂ) (F : ℂ → ℂ) (q : ℂ) (p : ℕ × ℂ) : Prop :=
  p.2 ∈ halfStrip L ∧ turnPoint F p.1 p.2 = q

def liftedValue (L : ℂ) (F : ℂ → ℂ) (q : ℂ) : ℂ :=
  let p := Classical.epsilon (hasTurn L F q)
  turnValue L p.1 p.2

variable {L : ℂ} {F : ℂ → ℂ}

theorem halfStrip_subset (L : ℂ) : halfStrip L ⊆ closedStrip L :=
  fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.le⟩

namespace StripMap
variable (h : StripMap L F) (hL : UpperFixed L)
include h hL

theorem closed_bijOn :
    BijOn (fun z => exp (F z)) (halfStrip L) {w | w ≠ 0 ∧ ‖w‖ ≤ 1} := by
  let H (y : ℝ) := (F (atHeight 0 y)).im
  let d := stripWidth L
  have hd : 0 < d := hL.stripWidth_pos
  have hspan : H d = H 0 + 2 * Real.pi := by linarith [show H d - H 0 = _ from h.edge_height_diff hL]
  have hbound {z : ℂ} (hz : z ∈ halfStrip L) :
      (F z).re ≤ 0 ∧ ((F z).re = 0 ↔ z.re = 0) := by
    rcases hz.1.eq_or_lt with he|he
    · have ht := h.edge _ (halfStrip_subset _ hz) he
      simp [ht,he]
    · have ht := h.negative ⟨he,hz.2.1,hz.2.2.le⟩
      exact ⟨ht.le,iff_of_false ht.ne he.ne⟩
  have hEdge {z : ℂ} (hz : z ∈ halfStrip L) (hz₀ : z.re = 0) :
      (F z).im ∈ Ico (H 0) (H 0 + 2 * Real.pi) := by
    have hheight : H z.im = (F z).im := by dsimp [H]; rw [← hz₀,atHeight_re_im]
    rw [← hspan,← hheight]
    exact ⟨h.edge_height_strictMono.monotoneOn ⟨le_rfl,hd.le⟩ (halfStrip_subset _ hz).2 hz.2.1,
      h.edge_height_strictMono (halfStrip_subset _ hz).2 ⟨hd.le,le_rfl⟩ hz.2.2⟩
  refine ⟨fun z hz => ⟨exp_ne_zero _,by rw [norm_exp]; exact Real.exp_le_one_iff.mpr (hbound hz).1⟩,?_,?_⟩
  · intro z hz w hw he
    have hr : (F z).re = (F w).re := Real.exp_injective (by
      simpa only [norm_exp] using congrArg norm he)
    rcases hz.1.eq_or_lt with hz₀|hz₀
    · have hw₀ := (hbound hw).2.mp (hr.symm.trans ((hbound hz).2.mpr hz₀))
      have hef := exp_injOn_im_Ico (H 0) (hEdge hz hz₀) (hEdge hw hw₀) he
      have hhe : H z.im = H w.im := by
        have hz' := atHeight_re_im z
        have hw' := atHeight_re_im w
        rw [hz₀] at hz'
        rw [hw₀] at hw'
        dsimp only [H]
        rw [hz',hw',hef]
      exact Complex.ext (hz₀.trans hw₀.symm)
        (h.edge_height_strictMono.injOn (halfStrip_subset _ hz).2 (halfStrip_subset _ hw).2 hhe)
    · have hw₀ := hw.1.lt_of_ne fun h0 =>
        hz₀.ne ((hbound hz).2.mp (hr.trans ((hbound hw).2.mpr h0)))
      exact (h.bijOn hL).injOn ⟨hz₀,hz.2⟩ ⟨hw₀,hw.2⟩ he
  · intro w hw
    rcases hw.2.eq_or_lt with hwe|hwl
    · obtain ⟨q,hqr,hqi,hqe⟩ := exists_log_im_Ico (H 0) hw.1
      rw [hwe, Real.log_one] at hqr
      rw [← hspan] at hqi
      have hc : ContinuousOn H (Icc 0 d) := by
        intro y hy
        have hm : atHeight 0 y ∈ closedStrip L := by
          simpa [closedStrip] using And.intro (le_refl (0:ℝ)) hy
        have hh : Continuous (atHeight 0) := continuous_const.add (continuous_ofReal.mul continuous_const)
        exact (continuous_im.continuousAt.comp
          ((h.hol _ hm).continuousAt.comp hh.continuousAt)).continuousWithinAt
      obtain ⟨y,hy,he⟩ := intermediate_value_Icc hd.le hc (Ico_subset_Icc_self hqi)
      have hy' : y < d := hy.2.lt_of_ne fun heq => hqi.2.ne (by rw [← he,heq])
      have hz : atHeight 0 y ∈ halfStrip L :=
        ⟨by simp,by simpa using hy.1,by simpa using hy'⟩
      have heq : F (atHeight 0 y) = q :=
        Complex.ext ((h.edge _ (halfStrip_subset _ hz) (atHeight_re _ _)).trans hqr.symm) he
      exact ⟨_,hz,by change exp (F _) = w; rwa [heq]⟩
    · obtain ⟨z,hz,he⟩ := (h.bijOn hL).surjOn (show w ∈ {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1} from ⟨hw.1,hwl⟩)
      exact ⟨z,⟨hz.1.le,hz.2⟩,he⟩

theorem exists_turn {q : ℂ} (hq : q ∈ liftedBand L F) :
    ∃ n : ℕ, ∃ u ∈ halfStrip L, turnPoint F n u = q := by
  have ht : exp q ∈ {w : ℂ | w ≠ 0 ∧ ‖w‖ ≤ 1} :=
    ⟨exp_ne_zero _,by rw [norm_exp]; exact Real.exp_le_one_iff.mpr hq.1⟩
  obtain ⟨u,hu,he⟩ := (h.closed_bijOn hL).surjOn ht
  obtain ⟨j,hj⟩ := exp_eq_exp_iff_exists_int.mp he
  have hm := (h.stripMid_bounds hL).2
  rw [show atHeight 0 0 = 0 by simp [atHeight]] at hm
  have hheight : (F 0).im ≤ (F u).im := h.height_ge_origin hL (halfStrip_subset _ hu)
  change F u = q + (j : ℂ) * (2 * (Real.pi : ℂ) * I) at hj
  have hj' : -1 ≤ j := by
    by_contra! hn
    have hneg : (j:ℝ) ≤ -2 := by exact_mod_cast (show j ≤ -2 by omega)
    have him := congrArg Complex.im hj
    simp [Complex.mul_im] at him
    nlinarith [hq.2,Real.pi_pos,mul_le_mul_of_nonneg_right hneg Real.pi_pos.le]
  refine ⟨(j+1).toNat,u,hu,?_⟩
  have hc : ((j+1).toNat : ℂ) = (j:ℂ)+1 := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_add,Int.cast_one]
  rw [turnPoint,hc,hj,fullTurn]
  ring

theorem lift_turn (n : ℕ) {u : ℂ} (hu : u ∈ halfStrip L) :
    liftedValue L F (turnPoint F n u) = turnValue L n u := by
  let p := Classical.epsilon (hasTurn L F (turnPoint F n u))
  have hp : hasTurn L F (turnPoint F n u) p :=
    Classical.epsilon_spec (show ∃ p, hasTurn L F (turnPoint F n u) p from ⟨(n,u),hu,rfl⟩)
  have he : exp (F p.2) = exp (F u) := by
    simpa only [exp_turnPoint] using congrArg Complex.exp hp.2
  have hue := (h.closed_bijOn hL).injOn hp.1 hu he
  have him := congrArg Complex.im hp.2
  rw [turnPoint_im,turnPoint_im,hue] at him
  have hn : (p.1 : ℝ) = n := mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have hn' : p.1 = n := by exact_mod_cast hn
  change turnValue L p.1 p.2 = turnValue L n u
  rw [hn',hue]

end StripMap
end
end FiniteJulia
