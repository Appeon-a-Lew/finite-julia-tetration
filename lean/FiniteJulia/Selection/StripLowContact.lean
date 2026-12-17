import FiniteJulia.Selection.StripCentralContact
import FiniteJulia.Welding.StripSphere

/-! The low upper-edge return crosses two logarithm steps. Comparing with
the strip seam bounds its straightened height by one full turn. -/

namespace FiniteJulia

open Complex Filter Set

private theorem height_point_mem {L : ℂ} {x y : ℝ} (hx : x ≤ 0)
    (hy : y ∈ Icc 0 (stripWidth L)) : atHeight x y ∈ closedStrip L := by
  simpa only [closedStrip, mem_setOf_eq, atHeight_re, atHeight_im] using And.intro hx hy

private theorem StripMap.seam_height_at {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {x : ℝ} (hx : x ≤ 0) :
    stripHeight F (atHeight x (stripWidth L)) =
      stripHeight F (atHeight (seamT L.im x) 0) + 2 * Real.pi := by
  simpa [atHeight, hL.seamC_ofReal, stripHeight, add_im, mul_im, mul_re] using
    congrArg Complex.im (h.seam x hx).self_of_nhds

private theorem StripMap.height_double_return_lt {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {u v : ℂ} (hu : u ∈ halfStrip L) (hv : v ∈ halfStrip L)
    (hux : u.re < 0) (hvx : v.re < 0)
    (hx : u.re - v.re ≤ 1.278) (hy : v.im - u.im ≤ 4.25) :
    stripHeight F v - stripHeight F u < 2 * Real.pi := by
  let d := stripWidth L
  have huc := halfStrip_subset L hu
  have hvc := halfStrip_subset L hv
  have hd : 0 < d := hL.stripWidth_pos
  have hdN : (4.94 : ℝ) < d := by
    unfold d stripWidth
    linarith only [hL.precise_bounds.2.2.2, Real.pi_gt_d6]
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have h1 : d ∈ Icc 0 d := ⟨hd.le, le_rfl⟩
  have hbot := h.height_mono_y hu.1 h0 huc.2 hu.2.1
  rw [atHeight_re_im] at hbot
  have htop : stripHeight F v < stripHeight F (atHeight v.re d) :=
    h.height_lt_of_tilt hvc (height_point_mem hv.1 h1)
      (by rw [atHeight_re]) (by rw [atHeight_re, atHeight_im]; linarith only [hv.2.2])
  by_cases hyu : (0.34 : ℝ) ≤ u.im
  · let s := seamT L.im v.re
    have hsv : v.re ≤ s := (seamT_position_bounds hL hvx).1
    have hs : s ≤ 0 := by
      have hsm := (seamT_strictMono hL.pos (by linarith only [hL.lt, Real.pi_pos])).monotone hv.1
      rwa [seamT_zero] at hsm
    have hlow : stripHeight F (atHeight s 0) ≤ stripHeight F u := by
      rcases le_total s u.re with hr | hr
      · apply (h.height_lt_of_tilt (height_point_mem hs h0) huc
          (by rwa [atHeight_re]) ?_).le
        rw [atHeight_re, atHeight_im]
        linarith only [hx, hyu, hsv]
      · exact (h.height_anti_x hr hs h0).trans hbot
    rw [h.seam_height_at hL hv.1] at htop
    linarith only [htop, hlow]
  · obtain ⟨t, ht, he⟩ := seamT_onto_negative hL hux
    have htu : t ≤ u.re := by rw [← he]; exact (seamT_position_bounds hL ht).1
    have hvt : stripHeight F v < stripHeight F (atHeight t d) := by
      rcases le_total v.re t with hr | hr
      · apply h.height_lt_of_tilt hvc (height_point_mem ht.le h1) (by rwa [atHeight_re])
        rw [atHeight_re, atHeight_im]
        linarith only [htu, hyu, hx, hy, hdN]
      · exact htop.trans_le (h.height_anti_x hr hv.1 h1)
    rw [h.seam_height_at hL ht.le, he] at hvt
    linarith only [hvt, hbot]

private theorem stripBase_inj_of_principal_branch {L u s : ℂ} (hL : UpperFixed L)
    (hu : u.re < 0) (hs : s.re < 0)
    (hy₁ : -Real.pi < u.im + L.im - Real.pi) (hy₂ : u.im + L.im - Real.pi ≤ Real.pi)
    (hs₁ : -Real.pi < s.im + L.im - Real.pi) (hs₂ : s.im + L.im - Real.pi ≤ Real.pi)
    (he : stripBase L s = stripBase L u) : s = u := by
  have ht := congrArg (stripCayley L) he
  rw [hL.stripCayley_stripBase (stripBaseExp_ne_one_of_re_neg hs),
    hL.stripCayley_stripBase (stripBaseExp_ne_one_of_re_neg hu)] at ht
  unfold stripBaseExp at ht
  have hi (z : ℂ) : (z + ((L.im : ℂ) - Real.pi) * I).im = z.im + L.im - Real.pi := by
    simp only [add_im, mul_I_im, sub_re, ofReal_re]
    ring
  apply add_right_cancel (b := ((L.im : ℂ) - Real.pi) * I)
  exact exp_inj_of_neg_pi_lt_of_le_pi (by rwa [hi]) (by rwa [hi]) (by rwa [hi]) (by rwa [hi]) ht

theorem StripMap.central_log_returns_low_with_angle {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {u : ℂ} (hu : u ∈ halfStrip L) (hux : u.re < 0)
    (hm : stripHeight F u = stripMid L F - Real.pi) (huy : u.im < 0.71) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧ stripMid L F < stripHeight F v ∧
      stripHeight F v < stripMid L F + Real.pi ∧ exp (stripBase L v) = log (stripBase L u) ∧
      Real.pi < v.im := by
  obtain ⟨v, hv, hvx, hvπ, he⟩ := hL.central_two_log_in_left_disk hu hux huy.le
  refine ⟨v, hv, hvx, h.height_above_mid_of_im_gt_pi hL hv hvπ, ?_, he, hvπ⟩
  by_cases hfar : v.re ≤ -(2.2 : ℝ)
  · obtain ⟨s, hsE, hs⟩ := hL.strip_exp_step_moderate hfar
    let q := s - fullTurn
    have hqRe : q.re = s.re := by simp [q]
    have hqIm : q.im = s.im - 2 * Real.pi := by simp [q]
    have hqB : stripBase L q = stripBase L s := by
      symm
      convert stripBase_add_full_turns L q 1 using 1
      simp [q, fullTurn]
    have hq : stripBase L q = log (stripBase L u) := hqB.trans (hsE.trans he)
    have hsr₁ := abs_lt.mp ((abs_re_le_norm _).trans_lt hs)
    have hsi := abs_lt.mp ((abs_im_le_norm _).trans_lt hs)
    simp only [sub_re, sub_im, add_re, add_im] at hsr₁ hsi
    have hqx : q.re ≤ -(1.63 : ℝ) := by
      linarith only [hfar, hqRe, hsr₁.2, hL.precise_bounds.2.1]
    have hqNeg : q.im < 0 := by
      by_contra! hy
      have hV : v.im < 2 * Real.pi - L.im := hv.2.2
      have hqsmall : q.im < 0.25 := by linarith only [hqIm, hsi.2, hV]
      have hqcap : q.im ≤ stripWidth L := by
        unfold stripWidth
        linarith only [hqsmall, Real.pi_gt_d6, hL.precise_bounds.2.2.2]
      have hn : ‖stripBase L q‖ < ‖L‖ := hq.symm ▸ hL.stripBase_log_norm_lt hu.1 hu.2.1 huy.le
      have hg := (hL.stripBase_norm_lt_iff hy hqcap
        (stripBaseExp_ne_one_of_re_neg (by linarith only [hqx]))).mp hn
      linarith only [hg, hqsmall, Real.pi_gt_d6]
    have hcos : Real.cos (q.im + L.im - Real.pi) ≤ 0 := by
      have hp : Real.pi / 2 ≤ -(q.im + L.im - Real.pi) := by
        linarith only [hqNeg, hL.lt]
      have hP : -(q.im + L.im - Real.pi) ≤ Real.pi + Real.pi / 2 := by
        linarith only [hqIm, hsi.1, hvπ, hL.precise_bounds.2.2.1, Real.pi_lt_d6]
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hp hP
    obtain ⟨r, hrE, hr⟩ := hL.strip_exp_step_middle hqx hcos
    have hrr := abs_lt.mp ((abs_re_le_norm _).trans_lt hr)
    have hri := abs_lt.mp ((abs_im_le_norm _).trans_lt hr)
    simp only [sub_re, sub_im, add_re, add_im] at hrr hri
    have hzr : r.re < 0 := by linarith only [hqx, hrr.2, hL.precise_bounds.2.1]
    have hb : stripBase L u ≠ 0 := by
      intro hE
      have hI := stripBase_is_upper hL hux
      rw [hE, zero_im] at hI
      exact (lt_irrefl _ hI)
    have hrB : stripBase L r = stripBase L u := by rw [hrE, hq, exp_log hb]
    have hru : r = u := by
      apply stripBase_inj_of_principal_branch hL hux hzr
      · linarith only [hu.2.1, hL.pos]
      · linarith only [huy, hL.lt, Real.pi_gt_three]
      · linarith only [hqIm, hsi.1, hri.1, hvπ, hL.precise_bounds.2.2.1, Real.pi_lt_d6]
      · linarith only [hqNeg, hri.2, hL.precise_bounds.2.2.2, Real.pi_gt_d6]
      · exact hrB
    rw [hru] at hrr hri
    have hx : u.re - v.re ≤ 1.278 :=
      by linarith only [hqRe, hsr₁.2, hrr.2, hL.precise_bounds.2.1]
    have hy : v.im - u.im ≤ 4.25 :=
      by linarith only [hqIm, hsi.1, hri.1, hL.precise_bounds.2.2.1, Real.pi_lt_d6]
    linarith only [h.height_double_return_lt hL hu hv hux hvx hx hy, hm]
  · linarith only [h.height_top_bound_sharp hL hv, h.mid_top_gap hL, hfar]

theorem StripMap.central_log_returns_low {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {u : ℂ} (hu : u ∈ halfStrip L) (hux : u.re < 0)
    (hm : stripHeight F u = stripMid L F - Real.pi) (huy : u.im < 0.71) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧ stripMid L F < stripHeight F v ∧
      stripHeight F v < stripMid L F + Real.pi ∧ exp (stripBase L v) = log (stripBase L u) := by
  obtain ⟨v, hv, hvx, h₀, h₁, he, _⟩ := h.central_log_returns_low_with_angle hL hu hux hm huy
  exact ⟨v, hv, hvx, h₀, h₁, he⟩

end FiniteJulia
