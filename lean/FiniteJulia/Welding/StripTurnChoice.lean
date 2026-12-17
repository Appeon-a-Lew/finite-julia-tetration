import FiniteJulia.Welding.StripRealGrowth
import FiniteJulia.Winding.WindingCost

/-! Two adjacent turns can be aligned with a common interval of strip heights. -/

open Complex Filter Metric Set Topology

namespace FiniteJulia

private theorem gamma_window_bounds {L : ℂ} (hL : UpperFixed L) :
    0 < (stripGamma L).re ∧ (stripGamma L).re ≤ 1.29 ∧ |(stripGamma L).im| ≤ 0.09 := by
  let D := stripWidth L
  have ha := hL.re_pos
  have ha' : L.re < 0.319 := by linarith [hL.precise_bounds.2.1]
  have hd : 4.94 < D := by
    dsimp [D, stripWidth]
    linarith [Real.pi_gt_d20, hL.precise_bounds.2.2.2]
  have hd' : D < 4.95 := by
    dsimp [D, stripWidth]
    linarith [Real.pi_lt_d20, hL.precise_bounds.2.2.1]
  have hπ : Real.pi < 3.1416 := by linarith [Real.pi_lt_d20]
  have hnum : 2 * Real.pi * D ≤ 31.11 := by
    calc
      2 * Real.pi * D ≤ 2 * (3.1416 : ℝ) * 4.95 :=
        mul_le_mul (by linarith) hd'.le (by linarith) (by norm_num)
      _ ≤ _ := by norm_num
  have him : 2 * Real.pi * L.re ≤ 2.01 := by
    calc
      2 * Real.pi * L.re ≤ 2 * (3.1416 : ℝ) * 0.319 :=
        mul_le_mul (by linarith) ha'.le ha.le (by norm_num)
      _ ≤ _ := by norm_num
  have hden : 24.4 < L.re ^ 2 + D ^ 2 := by
    have hh := pow_lt_pow_left₀ hd (by norm_num : (0 : ℝ) ≤ 4.94) (by decide : 2 ≠ 0)
    nlinarith [sq_nonneg L.re]
  have hden' : 0 < L.re ^ 2 + D ^ 2 := by linarith
  have hR : (stripGamma L).re = 2 * Real.pi * D / (L.re ^ 2 + D ^ 2) := by
    rw [stripGamma, Complex.div_re]
    simp [stripPeriod, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, D, pow_two]
  have hI : (stripGamma L).im = -(2 * Real.pi * L.re) / (L.re ^ 2 + D ^ 2) := by
    rw [stripGamma, Complex.div_im]
    simp [stripPeriod, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, D, pow_two]
  refine ⟨zero_lt_one.trans hL.stripGamma_re_gt_one, ?_, ?_⟩
  · rw [hR, div_le_iff₀ hden']
    linarith
  · rw [hI, abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * L.re),
      abs_of_pos hden', div_le_iff₀ hden']
    linarith

private theorem exists_turn_phase {L : ℂ} (hL : UpperFixed L) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ φ : ℝ, 0.2 ≤ φ ∧ φ ≤ 1.55 ∧
      ∃ j : ℕ, φ = 2 * Real.pi * (j : ℝ) - (n : ℝ) * L.im := by
  have hb : 0 < L.im := by linarith [hL.precise_bounds.2.2.1]
  obtain ⟨j, hj⟩ := exists_nat_ge (((N : ℝ) * L.im + 0.2) / (2 * Real.pi))
  have hj' := (div_le_iff₀ Real.two_pi_pos).mp hj
  let q := (2 * Real.pi * (j : ℝ) - 0.2) / L.im
  have hN : (N : ℝ) ≤ q := by
    dsimp [q]
    exact (le_div_iff₀ hb).mpr (by linarith)
  have hq : 0 ≤ q := (Nat.cast_nonneg N).trans hN
  let n := ⌊q⌋₊
  have hn : N ≤ n := Nat.le_floor hN
  have hlo := (le_div_iff₀ hb).mp (Nat.floor_le hq)
  have hhi := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one q)
  change (n : ℝ) * L.im ≤ 2 * Real.pi * (j : ℝ) - 0.2 at hlo
  change 2 * Real.pi * (j : ℝ) - 0.2 < ((n : ℝ) + 1) * L.im at hhi
  refine ⟨n, hn, 2 * Real.pi * (j : ℝ) - (n : ℝ) * L.im, ?_, ?_, j, rfl⟩
  · linarith
  · nlinarith [hL.precise_bounds.2.2.2]

private theorem strip_height_tube {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {d : ℝ}
    (hd : ∀ z : ℂ, z.re < d → 0 ≤ z.im → z.im ≤ stripWidth L →
      ‖deriv F z - stripGamma L‖ < 0.01)
    {X φ : ℝ} (hX : X + 0.36 < min 0 d) (hφ : 0.2 ≤ φ) (hφ' : φ ≤ 1.55)
    {u : ℂ} (hu : |u.re - X| < 0.36)
    (hlo : -0.02 < u.im - φ) (hhi : u.im - φ < 1.83) :
    u ∈ closedStrip L ∧ u.re < 0 ∧
      -(0.25 : ℝ) < stripHeight F u - stripHeight F (atHeight X φ) ∧
      stripHeight F u - stripHeight F (atHeight X φ) < Real.pi - 0.25 := by
  have hW : 4.9 < stripWidth L := by
    dsimp [stripWidth]
    linarith [Real.pi_gt_d20, hL.precise_bounds.2.2.2]
  have hX₀ := hX.trans_le (min_le_left 0 d)
  have hXd := hX.trans_le (min_le_right 0 d)
  have hu₀ : u.re < 0 := by linarith [(abs_lt.mp hu).2]
  have hud : u.re < d := by linarith [(abs_lt.mp hu).2]
  have huS : u ∈ closedStrip L := ⟨hu₀.le, by linarith, by linarith⟩
  let w := atHeight X φ
  let γ := stripGamma L
  let S := closedStrip L ∩ {z : ℂ | z.re < d}
  let G (z : ℂ) := F z - γ * z
  have hwS : w ∈ S := by
    refine ⟨?_, ?_⟩
    · simp only [w, closedStrip, mem_setOf_eq, atHeight_re, atHeight_im]
      exact ⟨by linarith, by linarith, by linarith⟩
    · simp only [w, mem_setOf_eq, atHeight_re]
      linarith
  have hS : Convex ℝ S := (closedStrip_convex L).inter (convex_halfSpace_re_lt d)
  have hGd (z : ℂ) (hz : z ∈ S) : HasDerivWithinAt G (deriv F z - γ) S z := by
    have hh := ((h.hol z hz.1).differentiableAt.hasDerivAt).sub ((hasDerivAt_id z).const_mul γ)
    simpa only [G, mul_one, id_eq] using hh.hasDerivWithinAt
  have hG := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hGd
    (fun z hz => (hd z hz.2 hz.1.2.1 hz.1.2.2).le) hwS (show u ∈ S from ⟨huS, hud⟩)
  have hy : |u.im - φ| ≤ 1.83 := abs_le.mpr ⟨by linarith, hhi.le⟩
  have hdist : ‖u - w‖ ≤ 3 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [w, Complex.sub_re, Complex.sub_im, atHeight_re, atHeight_im]
    linarith [hu.le]
  have himag := (Complex.abs_im_le_norm (G u - G w)).trans
    (hG.trans (mul_le_mul_of_nonneg_left hdist (by norm_num)))
  have heq : G u - G w = F u - F w - γ * (u - w) := by dsimp [G]; ring
  rw [heq] at himag
  simp only [Complex.sub_im, Complex.mul_im, Complex.sub_re, w, atHeight_re, atHeight_im] at himag
  obtain ⟨hγ₀, hγR, hγI⟩ := gamma_window_bounds hL
  have hhorizontal : |γ.im * (u.re - X)| ≤ 0.09 * 0.36 := by
    rw [abs_mul]
    exact mul_le_mul hγI hu.le (abs_nonneg _) (by norm_num)
  have hvlo : -0.026 ≤ γ.re * (u.im - φ) := by
    have hk := mul_le_mul_of_nonneg_left hlo.le hγ₀.le
    have hk' := mul_le_mul_of_nonpos_right hγR (by norm_num : (-0.02 : ℝ) ≤ 0)
    linarith
  have hvhi : γ.re * (u.im - φ) ≤ 2.361 := by
    have hk := mul_le_mul_of_nonneg_left hhi.le hγ₀.le
    have hk' := mul_le_mul_of_nonneg_right hγR (by norm_num : (0 : ℝ) ≤ 1.83)
    linarith
  have hh := abs_le.mp hhorizontal
  have hi := abs_le.mp himag
  refine ⟨huS, hu₀, ?_, ?_⟩ <;> unfold stripHeight
  · linarith only [hvlo, hh.1, hi.1]
  · linarith only [hvhi, hh.2, hi.2, Real.pi_gt_three]

namespace StripMap

/-- At a common strip height, two adjacent turns cover complementary angular half intervals. -/
theorem turn_choice {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F) (hL : UpperFixed L) :
    ∃ (n : ℕ) (x φ : ℝ), x < -10 ∧ 0.2 ≤ φ ∧ φ ≤ 1.55 ∧
      (∃ j : ℕ, φ = 2 * Real.pi * (j : ℝ) - (n : ℝ) * L.im) ∧
      (∀ u : ℂ, |u.re - (x - (n : ℝ) * L.re)| < 0.04 →
        φ - 0.02 < u.im → u.im < φ + Real.pi / 2 + 0.02 →
        u ∈ closedStrip L ∧ u.re < 0 ∧
        stripMid L F + 2 * Real.pi * (n : ℝ) < stripHeight F u ∧
        stripHeight F u < stripMid L F + Real.pi + 2 * Real.pi * (n : ℝ)) ∧
      (∀ u : ℂ, |u.re - (x - ((n + 1 : ℕ) : ℝ) * L.re)| < 0.04 →
        φ + Real.pi / 2 - L.im - 0.02 < u.im →
        u.im < φ + Real.pi - L.im + 0.02 →
        u ∈ closedStrip L ∧ u.re < 0 ∧
        stripMid L F + 2 * Real.pi * (n : ℝ) < stripHeight F u ∧
        stripHeight F u < stripMid L F + Real.pi + 2 * Real.pi * (n : ℝ)) := by
  have hnear : ∀ᶠ z in stripEnd L, ‖deriv F z - stripGamma L‖ < 0.01 := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (h.slope hL) 0.01 (by norm_num)
  obtain ⟨d, hd⟩ := eventually_stripEnd.mp hnear
  let c : ℝ := min (-11) (d - 1)
  have hc₀ : c ≤ -11 := min_le_left _ _
  have hcd : c ≤ d - 1 := min_le_right _ _
  let B := stripHeight F (atHeight 0 (stripWidth L)) + 0.26 * 1.28 * (-c + 0.64) -
    stripMid L F - 0.25
  obtain ⟨N, hN⟩ := exists_nat_gt B
  obtain ⟨n, hn, φ, hφ, hφ', hj⟩ := exists_turn_phase hL N
  have ha := hL.re_pos
  have ha' : L.re < 0.319 := by linarith [hL.precise_bounds.2.1]
  have hb := hL.precise_bounds.2.2.1
  have hb' := hL.precise_bounds.2.2.2
  have hW : 4.9 < stripWidth L := by
    dsimp [stripWidth]
    linarith [Real.pi_gt_d20]
  have hφJ : φ ∈ Icc 0 (stripWidth L) := ⟨by linarith, by linarith⟩
  have hWJ : stripWidth L ∈ Icc 0 (stripWidth L) := ⟨hL.stripWidth_pos.le, le_rfl⟩
  let U := c - (n : ℝ) * L.re
  have hU : U ≤ 0 := by
    dsimp [U]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha.le]
  let T := stripMid L F + 2 * Real.pi * (n : ℝ) + 0.25
  have hUT : stripHeight F (atHeight U φ) < T := by
    have hincr := h.height_increment_ge (x := U) (x' := 0) hU le_rfl hφJ
    have hre := h.real_increment hL (x := U) (x' := 0) hU le_rfl hφJ hφJ
    have him := h.height_mono_y (x := 0) le_rfl hφJ hWJ hφJ.2
    have hbound : 0.26 * 1.28 * L.re ≤ 1 := by linarith
    have hbound' := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (α := ℝ) n)
    have hπn := mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three]) (Nat.cast_nonneg n)
    have hBn := hN.trans_le (show (N : ℝ) ≤ n by exact_mod_cast hn)
    dsimp only [B] at hBn
    dsimp only [T, U] at *
    nlinarith only [hincr, hre, him, hbound', hπn, hBn, Nat.cast_nonneg (α := ℝ) n]
  have htend : Tendsto (fun t : ℝ => stripHeight F (atHeight t φ)) atBot atTop :=
    (h.height_tendsto hL).comp (stripEnd_horizontal hφJ.1 hφJ.2)
  obtain ⟨V, hVU, hVT⟩ := ((eventually_lt_atBot U).and (htend.eventually_gt_atTop T)).exists
  have hcont : ContinuousOn (fun t : ℝ => stripHeight F (atHeight t φ)) (Icc V U) := by
    intro t ht
    have hm : atHeight t φ ∈ closedStrip L := by
      simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im] using
        And.intro (ht.2.trans hU) hφJ
    have harg : Continuous (fun w : ℝ => atHeight w φ) := by
      unfold atHeight
      fun_prop
    exact (continuous_im.continuousAt.comp
      ((h.hol _ hm).continuousAt.comp (f := fun w : ℝ => atHeight w φ)
        harg.continuousAt)).continuousWithinAt
  obtain ⟨X, hX, hXT⟩ :=
    intermediate_value_Icc' hVU.le hcont (show T ∈ Icc _ _ from ⟨hUT.le, hVT.le⟩)
  change stripHeight F (atHeight X φ) = T at hXT
  have hXU : X < U := by
    refine lt_of_le_of_ne hX.2 ?_
    intro he
    rw [he] at hXT
    exact hUT.ne hXT
  let x := X + (n : ℝ) * L.re
  have hx : x < -10 := by dsimp [x, U] at *; linarith
  have hx0 : x - (n : ℝ) * L.re = X := by dsimp [x]; ring
  have hx1 : x - ((n + 1 : ℕ) : ℝ) * L.re = X - L.re := by
    push_cast
    dsimp [x]
    ring
  have hXtail : X + 0.36 < min 0 d := by
    have hXc : X < c := hXU.trans_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) ha.le))
    exact lt_min (by linarith) (by linarith)
  have tube (u : ℂ) (hr : |u.re - X| < 0.36) (hy : -0.02 < u.im - φ)
      (hy' : u.im - φ < 1.83) :
      u ∈ closedStrip L ∧ u.re < 0 ∧
        stripMid L F + 2 * Real.pi * (n : ℝ) < stripHeight F u ∧
        stripHeight F u < stripMid L F + Real.pi + 2 * Real.pi * (n : ℝ) := by
    obtain ⟨hus, hu₀, hl, hh⟩ := strip_height_tube h hL hd hXtail hφ hφ' hr hy hy'
    rw [hXT] at hl hh
    dsimp [T] at hl hh
    exact ⟨hus, hu₀, by linarith, by linarith⟩
  refine ⟨n, x, φ, hx, hφ, hφ', hj, ?_, ?_⟩
  · intro u hr hy hy'
    rw [hx0] at hr
    exact tube u (hr.trans (by norm_num)) (by linarith) (by linarith [Real.pi_lt_d20])
  · intro u hr hy hy'
    rw [hx1] at hr
    obtain ⟨hl, hh⟩ := abs_lt.mp hr
    exact tube u (abs_lt.mpr ⟨by linarith, by linarith⟩)
      (by linarith [Real.pi_gt_d20]) (by linarith [Real.pi_lt_d20])

end StripMap
end FiniteJulia
