import FiniteJulia.Selection.StripCapLog
import FiniteJulia.Welding.StripAuxiliary
import FiniteJulia.Welding.StripLogStep

/-! The upper half of the left fixed-point disk in base coordinates,
including the disk part of central seam returns. -/

namespace FiniteJulia

open Complex Set
open scoped ComplexConjugate

theorem UpperFixed.exists_left_upper_representative {L z : ℂ} (hL : UpperFixed L)
    (hre : z.re < L.re) (him : 0 < z.im) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧ Real.pi - L.im < v.im ∧ stripBase L v = z := by
  let t := stripCayley L z
  let p := ((Real.pi - L.im : ℝ) : ℂ) * I
  let v := log t + p
  have hzc : z - conj L ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp only [sub_im, conj_im, zero_im, sub_neg_eq_add] at hi
    linarith only [hi, him, hL.pos]
  have hzl : z - L ≠ 0 := sub_ne_zero.mpr fun he => hre.ne (congrArg Complex.re he)
  have ht : t ≠ 0 := div_ne_zero hzl hzc
  have htN : ‖t‖ < 1 := by
    change ‖(z - L) / (z - conj L)‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hzc)]
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg (z - conj L))
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, conj_re, conj_im]
    nlinarith only [mul_pos him hL.pos]
  have htI : 0 < t.im := by
    change 0 < ((z - L) / (z - conj L)).im
    rw [Complex.div_im, ← sub_div, div_pos_iff_of_pos_right (normSq_pos.mpr hzc)]
    simp only [sub_re, sub_im, Complex.conj_re, Complex.conj_im, sub_neg_eq_add]
    nlinarith only [mul_pos (sub_pos.mpr hre) hL.pos]
  have harg₀ : 0 < t.arg := (arg_nonneg_iff.mpr htI.le).lt_of_ne fun he => by
    have hs := sin_arg t
    rw [← he, Real.sin_zero] at hs
    exact (div_pos htI (norm_pos_iff.mpr ht)).ne' hs.symm
  have harg₁ : t.arg < Real.pi := by
    have ha := sin_arg t
    refine (arg_le_pi _).lt_of_ne fun he => ?_
    rw [he, Real.sin_pi] at ha
    exact (div_pos htI (norm_pos_iff.mpr ht)).ne' ha.symm
  have hvx : v.re < 0 := by
    simp only [v, p, add_re, mul_I_re, ofReal_im, neg_zero, add_zero, log_re]
    exact Real.log_neg (norm_pos_iff.mpr ht) htN
  have hvy : v.im = t.arg + (Real.pi - L.im) := by
    simp [v, p, log_im]
  have hv : v ∈ halfStrip L := by
    refine ⟨hvx.le, ?_, ?_⟩
    · linarith only [hvy, harg₀, hL.lt, Real.pi_pos]
    · unfold stripWidth
      linarith only [hvy, harg₁]
  have he : stripBaseExp L v = t := by
    rw [stripBaseExp, show v + ((L.im : ℂ) - Real.pi) * I = log t by
      simp only [v,p, ofReal_sub]; ring, exp_log ht]
  have hvz := hL.stripBase_eq_of_stripBaseExp_eq_stripCayley (sub_ne_zero.mp hzc) he
  exact ⟨v, hv, hvx, by linarith only [hvy, harg₀], hvz⟩

theorem UpperFixed.exists_left_disk_representative {L z : ℂ} (hL : UpperFixed L)
    (hn : ‖z‖ < ‖L‖) (hre : z.re < L.re) (him : 0 < z.im) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧ Real.pi < v.im ∧ stripBase L v = z := by
  obtain ⟨v, hv, hvx, _, hvz⟩ := hL.exists_left_upper_representative hre him
  refine ⟨v, hv, hvx, ?_, hvz⟩
  apply (hL.stripBase_norm_lt_iff hv.2.1 hv.2.2.le (stripBaseExp_ne_one_of_re_neg hvx)).mp
  rwa [hvz]

theorem stripBase_is_upper {L u : ℂ} (hL : UpperFixed L) (hu : u.re < 0) :
    0 < (stripBase L u).im :=
  hL.stripBase_mem_upperPlane hu

theorem UpperFixed.central_two_log_in_left_disk {L u : ℂ} (hL : UpperFixed L)
    (hu : u ∈ halfStrip L) (hx : u.re < 0) (hy : u.im ≤ 0.71) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧ Real.pi < v.im ∧
      exp (stripBase L v) = log (stripBase L u) := by
  let z := stripBase L u
  let w := log z
  have hzI : 0 < z.im := stripBase_is_upper hL hx
  have hwI : 0 < w.im := log_mapsTo_upperPlane hzI
  have hwN : ‖w‖ < ‖L‖ := hL.stripBase_log_norm_lt hu.1 hu.2.1 hy
  have hzN : ‖L‖ ≤ ‖z‖ := by
    refine le_of_not_gt fun hlt => ?_
    have h := (hL.stripBase_norm_lt_iff hu.2.1 hu.2.2.le
      (stripBaseExp_ne_one_of_re_neg hx)).mp hlt
    linarith only [h, hy, Real.pi_gt_three]
  have hwR : L.re ≤ w.re := by
    have h := Real.log_le_log (zero_lt_one.trans hL.one_lt) hzN
    rw [← congrArg norm hL.fixed, norm_exp, Real.log_exp] at h
    simpa only [w, log_re] using h
  have hwne : w ≠ L := fun e => hwN.ne (congrArg norm e)
  have hw₀ : 0 < ‖w‖ := norm_pos_iff.mpr (fun he => by simp [he] at hwI)
  have hhR : (log w).re < L.re := by
    have h := Real.log_lt_log hw₀ hwN
    rw [← congrArg norm hL.fixed, norm_exp, Real.log_exp] at h
    simpa only [log_re] using h
  obtain ⟨v, hv, hvx, hvy, he⟩ := hL.exists_left_disk_representative
    (hL.log_norm_lt_of_right_cap hwN.le hwR hwI.le hwne) hhR
    (log_mapsTo_upperPlane hwI)
  exact ⟨v, hv, hvx, hvy, by rw [he, exp_log (norm_pos_iff.mp hw₀)]⟩

theorem StripMap.height_above_mid_of_im_gt_pi {L : ℂ} {F : ℂ → ℂ}
    (h : StripMap L F) (hL : UpperFixed L) {v : ℂ} (hv : v ∈ halfStrip L)
    (hvπ : Real.pi < v.im) : stripMid L F < stripHeight F v := by
  obtain ⟨y, ⟨hy, hm⟩, _⟩ := h.stripMid_right hL
  have hyj : y ∈ Icc 0 (stripWidth L) := by
    unfold stripWidth
    exact ⟨by linarith only [hy.1, hL.lt, Real.pi_pos], by linarith only [hy.2, hL.lt, Real.pi_pos]⟩
  exact hm ▸ (h.edge_height_strictMono hyj (halfStrip_subset L hv).2 (hy.2.trans_lt hvπ)).trans_le
    (h.edge_height_le (halfStrip_subset L hv))

private theorem base_im_eq {L u : ℂ} :
    (stripBase L u).im =
      L.im * (1 - ‖stripBaseExp L u‖^2) / normSq (1 - stripBaseExp L u) := by
  rw [stripBase_formula, Complex.div_im, ← sub_div, Complex.sq_norm]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

private theorem exp_neg_12_le : Real.exp (-(1.2 : ℝ)) ≤ 0.34 := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (1.2 : ℝ)) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
  linarith only [hsum]

theorem StripMap.base_im_lt_pi_of_height {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {u : ℂ} (hu : u ∈ halfStrip L) (hx : u.re < 0)
    (hm : stripMid L F ≤ stripHeight F u) :
    (stripBase L u).im < Real.pi := by
  let r := Real.exp u.re
  let t := stripBaseExp L u
  let θ := u.im + L.im - Real.pi
  let D := normSq (1 - t)
  have hr₀ : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr hx
  have ht : ‖t‖ = r := stripBaseExp_norm L u
  have hD : 0 < D := normSq_pos.mpr (sub_ne_zero.mpr (stripBaseExp_ne_one_of_re_neg hx).symm)
  have hnum : 0 ≤ L.im * (1 - r^2) :=
    mul_nonneg hL.pos.le (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hr₀.le hr₁.le 2))
  rw [base_im_eq, show stripBaseExp L u = t from rfl, ht]
  change L.im * (1 - r^2) / D < Real.pi
  by_cases hfar : u.re ≤ -(1.2 : ℝ)
  · have hr : r ≤ 0.34 := (Real.exp_le_exp.mpr hfar).trans exp_neg_12_le
    have hden := norm_le_norm_sub_add (1 : ℂ) t
    rw [norm_one, ht] at hden
    have hlo : (1 - r)^2 ≤ D := by
      rw [show D = normSq (1 - t) from rfl, ← Complex.sq_norm]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hr₁.le) (by linarith only [hden]) 2
    calc
      _ ≤ L.im * (1 - r^2) / (1 - r)^2 :=
        div_le_div_of_nonneg_left hnum (sq_pos_of_pos (sub_pos.mpr hr₁)) hlo
      _ = L.im * (1 + r) / (1 - r) := by field_simp [(sub_pos.mpr hr₁).ne']; ring
      _ < _ := by
        rw [div_lt_iff₀ (sub_pos.mpr hr₁)]
        have hp := mul_le_mul hL.im_bounds.2.le (by linarith only [hr] : 1 + r ≤ 1.34)
          (by positivity) (by norm_num)
        have hπ := mul_lt_mul_of_pos_right Real.pi_gt_three (sub_pos.mpr hr₁)
        linarith only [hp, hπ, hr]
  · have htRe : t.re = r * Real.cos θ := by
      have hshift : (u + ((L.im : ℂ) - Real.pi) * I).im = θ := by
        simp only [θ, add_im, mul_I_im, sub_re, ofReal_re]
        ring
      rw [show t = stripBaseExp L u from rfl, stripBaseExp, exp_re, hshift]
      simp [r]
    have hD' : D = 1 - 2 * r * Real.cos θ + r^2 := by
      rw [show D = normSq (1 - t) from rfl, normSq_apply, sub_re, sub_im, one_re, one_im]
      have hnorm := Complex.sq_norm t
      rw [ht, normSq_apply] at hnorm
      nlinarith only [hnorm, htRe]
    by_cases hθ₁ : θ ≤ Real.pi / 2
    swap
    · have hθtop : θ ≤ Real.pi + Real.pi / 2 := by
        have ht := hu.2.2
        unfold stripWidth at ht
        dsimp [θ]
        linarith only [ht, Real.pi_pos]
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge hθ₁) hθtop
      have hd₁ : 1 ≤ D := by rw [hD']; nlinarith only [mul_nonpos_of_nonneg_of_nonpos hr₀.le hc, sq_nonneg r]
      rw [div_lt_iff₀ hD]
      have hb := mul_nonneg hL.pos.le (sq_nonneg r)
      have hp := mul_le_mul_of_nonneg_left hd₁ Real.pi_pos.le
      linarith only [hb, hp, hL.im_bounds.2, Real.pi_gt_three]
    have hθ₀ : (0.8 : ℝ) ≤ θ := by
      by_contra! ht
      have huπ : u.im ≤ Real.pi := by dsimp [θ] at ht; linarith only [ht, hL.im_bounds.1]
      have hcap : u.im - 0.26 * u.re ∈ Icc 0 (stripWidth L) := by
        refine ⟨by linarith only [hu.2.1, hx], ?_⟩
        unfold stripWidth
        linarith only [huπ, hfar, hL.im_bounds.2, Real.pi_gt_three]
      obtain ⟨y, ⟨hy, hyM⟩, _⟩ := h.stripMid_right_sharp hL
      have hyj : y ∈ Icc 0 (stripWidth L) := by
        unfold stripWidth
        exact ⟨by linarith only [hy.1, hL.lt, Real.pi_pos],
          by linarith only [hy.2, hL.lt, Real.pi_pos]⟩
      have hyu : y ≤ u.im - 0.26 * u.re := by
        by_contra! hh
        have hn := (h.height_le_tilt_edge (halfStrip_subset L hu) hcap.2).trans_lt
          (h.edge_height_strictMono hcap hyj hh)
        exact (hyM.trans_le hm).not_gt hn
      dsimp [θ] at ht
      linarith only [hyu, hy.1, hfar, ht]
    have hs : (0.67 : ℝ) < Real.sin θ := by
      have hsin := Real.sin_gt_sub_cube (by norm_num : 0 < (0.8 : ℝ)) (by norm_num)
      exact (by linarith only [hsin] : (0.67 : ℝ) < Real.sin 0.8).trans_le
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos]) hθ₁ hθ₀)
    have hpos : 0 < 1 - r^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hr₁) (by positivity : 0 < 1 + r)]
    have hspos : 0 < Real.sin θ := by linarith only [hs]
    have hcomp : (1 - r^2) * Real.sin θ ≤ D := by
      have hk : D^2 - ((1 - r^2) * Real.sin θ)^2 =
          ((1 + r^2) * Real.cos θ - 2 * r)^2 := by
        rw [hD']
        have hsin := Real.sin_sq_add_cos_sq θ
        linear_combination -(1 - r^2)^2 * hsin
      apply (sq_le_sq₀ (mul_nonneg hpos.le hspos.le) hD.le).mp
      linarith only [hk, sq_nonneg ((1 + r^2) * Real.cos θ - 2 * r)]
    have hd0 : 0 < (1 - r^2) * Real.sin θ := mul_pos hpos hspos
    calc
      _ ≤ L.im * (1 - r^2) / ((1 - r^2) * Real.sin θ) :=
        div_le_div_of_nonneg_left hnum hd0 hcomp
      _ = L.im / Real.sin θ := by
        have hne : 1 - r^2 ≠ 0 := fun h => hd0.ne' (by rw [h, zero_mul])
        field_simp [hne]
      _ < _ := by
        rw [div_lt_iff₀ (by linarith only [hs] : 0 < Real.sin θ)]
        have hp := mul_lt_mul_of_pos_right Real.pi_gt_three (by linarith only [hs] : 0 < Real.sin θ)
        linarith only [hp, hs, hL.im_bounds.2]

theorem StripMap.central_exp_in_left_disk_with_angle {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {u : ℂ} (hu : u ∈ halfStrip L) (hx : u.re < 0)
    (hm : stripHeight F u = stripMid L F) (hy : Real.pi - L.im < u.im) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧ stripMid L F < stripHeight F v ∧ Real.pi < v.im ∧
      stripBase L v = exp (stripBase L u) := by
  let z := stripBase L u
  let w := exp z
  have hzI : 0 < z.im := stripBase_is_upper hL hx
  have hzπ : z.im < Real.pi := h.base_im_lt_pi_of_height hL hu hx hm.ge
  have hwI : 0 < w.im := by
    rw [show w = exp z from rfl, exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hzI hzπ)
  have hzR : z.re < L.re := (hL.stripBase_re_lt_iff hu.2.1 hu.2.2.le
    (stripBaseExp_ne_one_of_re_neg hx)).mpr ⟨hy, hu.2.2⟩
  have hwN : ‖w‖ < ‖L‖ := by
    have hE := Real.exp_lt_exp.mpr hzR
    rw [← norm_exp, ← norm_exp, hL.fixed] at hE
    exact hE
  have hzN : ‖L‖ ≤ ‖z‖ := by
    refine le_of_not_gt fun hlt =>
      (h.height_mid_geometry hL (halfStrip_subset L hu) hm).1.not_gt ?_
    exact (hL.stripBase_norm_lt_iff hu.2.1 hu.2.2.le (stripBaseExp_ne_one_of_re_neg hx)).mp hlt
  have hwR : w.re < L.re := by
    by_contra! hw
    have hcap := hL.log_norm_lt_of_right_cap hwN.le hw hwI.le (fun he => hwN.ne (congrArg norm he))
    rw [show w = exp z from rfl, log_exp (by linarith only [hzI, Real.pi_pos]) hzπ.le] at hcap
    exact hzN.not_gt hcap
  obtain ⟨v, hv, hvx, hvπ, he⟩ := hL.exists_left_disk_representative hwN hwR hwI
  exact ⟨v, hv, hvx, h.height_above_mid_of_im_gt_pi hL hv hvπ, hvπ, he⟩

theorem StripMap.central_exp_in_left_disk {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {u : ℂ} (hu : u ∈ halfStrip L) (hx : u.re < 0)
    (hm : stripHeight F u = stripMid L F) (hy : Real.pi - L.im < u.im) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧ stripMid L F < stripHeight F v ∧
      stripBase L v = exp (stripBase L u) := by
  obtain ⟨v, hv, hvx, hvH, _, he⟩ := h.central_exp_in_left_disk_with_angle hL hu hx hm hy
  exact ⟨v, hv, hvx, hvH, he⟩

theorem StripMap.mid_top_gap {L : ℂ} {F : ℂ → ℂ}
    (h : StripMap L F) (hL : UpperFixed L) :
    stripHeight F (atHeight 0 (stripWidth L)) + 0.84 < stripMid L F + Real.pi := by
  let d := stripWidth L
  have hd : 0 < d := hL.stripWidth_pos
  have htop := h.edge_height_diff hL
  have H (y : ℝ) (hy : y ∈ Icc 0 d) :
      (F (atHeight 0 0)).im + (y / d) * (2 * Real.pi) ≤ (F (atHeight 0 y)).im := by
    let c := y / d
    have hc₀ : 0 ≤ c := div_nonneg hy.1 hd.le
    have hc₁ : c ≤ 1 := (div_le_one hd).mpr hy.2
    have hcd : c * d = y := div_mul_cancel₀ _ hd.ne'
    have hp := (h.edge_concave hL).2 (show (0 : ℝ) ∈ Icc 0 d from ⟨le_rfl, hd.le⟩)
      (show d ∈ Icc 0 d from ⟨hd.le, le_rfl⟩) (sub_nonneg.mpr hc₁) hc₀ (sub_add_cancel 1 c)
    simp only [smul_eq_mul, mul_zero, zero_add, hcd] at hp
    have hEq : c * ((F (atHeight 0 d)).im - (F (atHeight 0 0)).im) = c * (2 * Real.pi) :=
      congrArg (c * ·) htop
    change (F (atHeight 0 0)).im + c * (2 * Real.pi) ≤ _
    linarith only [hp, hEq]
  have hlo := H (Real.pi - L.im) ⟨by linarith only [hL.lt, Real.pi_pos], by
    unfold d stripWidth; linarith only [Real.pi_pos]⟩
  have hhi := H (Real.pi + L.im) ⟨by linarith only [hL.pos, Real.pi_pos], by
    unfold d stripWidth; linarith only [hL.lt]⟩
  have hterm : (Real.pi - L.im) / d * (2 * Real.pi) +
      (Real.pi + L.im) / d * (2 * Real.pi) = (2 * Real.pi / d) * (2 * Real.pi) := by ring
  have hrate : 1.27 ≤ 2 * Real.pi / d := by
    rw [le_div_iff₀ hd]
    unfold d stripWidth
    linarith only [Real.pi_lt_d6, hL.precise_bounds.2.2.1]
  have hp := mul_le_mul_of_nonneg_right hrate (Real.pi_pos.le : 0 ≤ Real.pi)
  unfold stripMid stripHeight
  linarith only [hlo, hhi, hterm, hp, htop, Real.pi_gt_d6]

theorem StripMap.height_top_bound_sharp {L : ℂ} {F : ℂ → ℂ}
    (h : StripMap L F) (hL : UpperFixed L) {v : ℂ} (hv : v ∈ halfStrip L) :
    stripHeight F v ≤ stripHeight F (atHeight 0 (stripWidth L)) + 0.26 * 1.28 * (0.32 - v.re) := by
  have hvc := halfStrip_subset L hv
  have hH := h.height_increment_ge hv.1 le_rfl hvc.2
  have hR := h.real_increment_bounded hL hv.1 le_rfl hvc.2 hvc.2
  have ht := h.height_mono_y le_rfl hvc.2 ⟨hL.stripWidth_pos.le, le_rfl⟩ hvc.2.2
  rw [atHeight_re_im] at hH hR
  norm_num at hR
  linarith only [hH, hR, ht]

theorem StripMap.central_exp_returns_near_with_angle {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {u : ℂ} (hu : u ∈ halfStrip L)
    (hx₀ : -(2.2 : ℝ) ≤ u.re) (hx₁ : u.re < 0) (hm : stripHeight F u = stripMid L F)
    (hy : Real.pi - L.im < u.im) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧
      stripMid L F < stripHeight F v ∧ stripHeight F v < stripMid L F + Real.pi ∧
      stripBase L v = exp (stripBase L u) ∧ Real.pi < v.im := by
  obtain ⟨v, hv, hvx, hvlo, hvπ, he⟩ := h.central_exp_in_left_disk_with_angle hL hu hx₁ hm hy
  have hzI : 0 < (stripBase L u).im := stripBase_is_upper hL hx₁
  have hzπ := h.base_im_lt_pi_of_height hL hu hx₁ hm.ge
  have hwI : 0 < (stripBase L v).im := stripBase_is_upper hL hvx
  have hlog := hL.cayley_log_norm_le hwI
  rw [he, log_exp (by linarith only [hzI, Real.pi_pos]) hzπ.le, ← he] at hlog
  change ‖stripCayley L (stripBase L u)‖ ≤ ‖stripCayley L (stripBase L v)‖ at hlog
  rw [hL.stripCayley_stripBase (stripBaseExp_ne_one_of_re_neg hx₁),
    hL.stripCayley_stripBase (stripBaseExp_ne_one_of_re_neg hvx),
    stripBaseExp_norm, stripBaseExp_norm] at hlog
  have hre := Real.exp_le_exp.mp hlog
  refine ⟨v, hv, hvx, hvlo, ?_, he, hvπ⟩
  linarith only [h.height_top_bound_sharp hL hv, h.mid_top_gap hL, hre, hx₀]


theorem StripMap.central_exp_returns_near {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F)
    (hL : UpperFixed L) {u : ℂ} (hu : u ∈ halfStrip L)
    (hx₀ : -(2.2 : ℝ) ≤ u.re) (hx₁ : u.re < 0) (hm : stripHeight F u = stripMid L F)
    (hy : Real.pi - L.im < u.im) :
    ∃ v ∈ halfStrip L, v.re < 0 ∧
      stripMid L F < stripHeight F v ∧ stripHeight F v < stripMid L F + Real.pi ∧
      stripBase L v = exp (stripBase L u) := by
  obtain ⟨v, hv, hvx, h₀, h₁, he, _⟩ := h.central_exp_returns_near_with_angle hL hu hx₀ hx₁ hm hy
  exact ⟨v, hv, hvx, h₀, h₁, he⟩

end FiniteJulia
