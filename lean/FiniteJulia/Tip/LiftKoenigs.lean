import FiniteJulia.Welding.StripLiftEnd
import FiniteJulia.Strip.StripSlope

/-! Control of the Koenigs coordinate along the iterates in a strip lift. -/

namespace FiniteJulia
open Complex Filter Set Metric Topology
open scoped ComplexConjugate
noncomputable section

/-- Inverting the normalized Koenigs coordinate conjugates multiplication
by the fixed point to the exponential. -/
theorem UpperFixed.koenigs_inverse {L : ℂ} (hL : UpperFixed L) {χ : ℂ → ℂ}
    (hχ : AnalyticAt ℂ χ L) (hχ₀ : χ L = 0) (hχ₁ : deriv χ L = 1)
    (hS : ∀ᶠ w in 𝓝 L, χ (exp w) = L * χ w) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = L ∧ deriv ψ 0 ≠ 0 ∧
      (∀ᶠ w in 𝓝 L, ψ (χ w) = w) ∧ (∀ᶠ z in 𝓝 (0 : ℂ), χ (ψ z) = z) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), exp (ψ z) = ψ (L * z)) := by
  obtain ⟨ψ, hψ, hψ₀, hψL, hψR⟩ :=
    analytic_local_inverse_of_deriv_ne hχ (by simp [hχ₁])
  rw [hχ₀] at hψ hψ₀ hψR
  have hψt : Tendsto ψ (𝓝 0) (𝓝 L) := hψ₀ ▸ hψ.continuousAt.tendsto
  have hχd : HasDerivAt χ 1 (ψ 0) := by
    rw [hψ₀, ← hχ₁]
    exact hχ.differentiableAt.hasDerivAt
  have hid : HasDerivAt id (1 * deriv ψ 0) (0 : ℂ) :=
    (hχd.comp 0 hψ.differentiableAt.hasDerivAt).congr_of_eventuallyEq (hψR.mono fun _ he => he.symm)
  have hd : deriv ψ 0 = 1 := by simpa using hid.unique (hasDerivAt_id (0 : ℂ))
  have htL : Tendsto (fun z => exp (ψ z)) (𝓝 0) (𝓝 L) := hL.fixed ▸ continuous_exp.continuousAt.tendsto.comp hψt
  refine ⟨ψ, hψ, hψ₀, by simp [hd], hψL, hψR, ?_⟩
  filter_upwards [hψt.eventually hS, htL.eventually hψL, hψR] with z hz hzin hzr
  rw [← hzin, hz, hzr]

private theorem stripBase_tail {L : ℂ} {Q : ℂ → Prop} (h : ∀ᶠ z in 𝓝 L, Q z) :
    ∃ c : ℝ, ∀ u : ℂ, u.re < c → Q (stripBase L u) := by
  have hE : Tendsto (stripBaseExp L) (comap Complex.re atBot) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [stripBaseExp_norm, Function.comp_def] using
      Real.tendsto_exp_atBot.comp (tendsto_comap : Tendsto Complex.re (comap Complex.re atBot) atBot)
  have hB : Tendsto (stripBase L) (comap Complex.re atBot) (𝓝 L) := by
    simpa only [stripBase_formula, mul_zero, sub_zero, div_one] using
      ((tendsto_const_nhds.sub (hE.const_mul (conj L))).div
        (tendsto_const_nhds.sub hE) (by simp : (1 : ℂ) - 0 ≠ 0))
  obtain ⟨c, hc⟩ := eventually_atBot.mp (eventually_comap.mp (hB.eventually h))
  exact ⟨c, fun u hu => hc _ hu.le u rfl⟩

private theorem iterate_exp_koenigs {L : ℂ} {χ ψ : ℂ → ℂ} {δ : ℝ} {z : ℂ} {n : ℕ}
    (hE : ∀ t : ℂ, ‖t‖ < δ → exp (ψ t) = ψ (L * t))
    (hR : ∀ t : ℂ, ‖t‖ < δ → χ (ψ t) = t)
    (hz : ψ (χ z) = z) (hL : 1 ≤ ‖L‖) (hn : ‖L ^ n * χ z‖ < δ) :
    χ (exp^[n] z) = L ^ n * χ z := by
  have he (m : ℕ) (hm : m ≤ n) : ‖L ^ m * χ z‖ < δ := by
    apply lt_of_le_of_lt _ hn
    simp only [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hm) (norm_nonneg _)
  have hi (m : ℕ) (hm : m ≤ n) : exp^[m] z = ψ (L ^ m * χ z) := by
    induction m with
    | zero => simpa using hz.symm
    | succ m ihm =>
      rw [Function.iterate_succ_apply', ihm (by omega), hE _ (he m (by omega)), pow_succ', mul_assoc]
  rw [hi n le_rfl, hR _ hn]

namespace StripMap
variable {L : ℂ} {F : ℂ → ℂ} (h : StripMap L F) (hL : UpperFixed L)
include h hL

private theorem real_tail_le :
    ∃ c C : ℝ, ∀ u ∈ closedStrip L, u.re < c → (F u).re ≤ u.re + C := by
  obtain ⟨a, ha⟩ := eventually_stripEnd.mp
    (((continuous_re.continuousAt.tendsto).comp (h.slope hL)).eventually
      (lt_mem_nhds hL.stripGamma_re_gt_one))
  let d := stripWidth L
  let c := min (a - 1) (-1)
  have hc : c ≤ 0 := (min_le_right _ _).trans (by norm_num)
  have hca : c < a := (min_le_left _ _).trans_lt (by linarith)
  have hd : d ∈ Icc 0 (stripWidth L) := ⟨hL.stripWidth_pos.le, le_rfl⟩
  let C := (F (atHeight c d)).re - c
  refine ⟨c, C, fun u hu huc => ?_⟩
  have hder (t : ℝ) (ht : t ≤ c) :
      HasDerivAt (fun s : ℝ => (F (atHeight s d)).re) (deriv F (atHeight t d)).re t := by
    have han := h.hol (atHeight t d) (by simpa [closedStrip] using ⟨ht.trans hc, hd⟩)
    have hsh := (hasDerivAt_id (t : ℂ)).add_const ((d : ℂ) * I)
    simpa only [atHeight, Function.comp_apply, id_eq, mul_one] using
      (han.differentiableAt.hasDerivAt.comp (t : ℂ) hsh).real_of_complex
  obtain ⟨t, ht, hte⟩ := exists_hasDerivAt_eq_slope _ _ huc
    (fun t ht => (hder t ht.2).continuousAt.continuousWithinAt)
    (fun t ht => hder t ht.2.le)
  have hlarge : 1 < (deriv F (atHeight t d)).re :=
    ha _ (by simpa only [atHeight_re] using ht.2.trans hca) (by simpa using hd.1) (by simpa using hd.2)
  rw [hte, lt_div_iff₀ (sub_pos.mpr huc), one_mul] at hlarge
  have hm := h.real_mono_y hu.1 hu.2 hd hu.2.2
  rw [atHeight_re_im] at hm
  dsimp only [C]
  linarith

/-- The Koenigs coordinate of a sufficiently far-left lift cannot vanish
faster than the first power of the punctured-disk coordinate. -/
theorem koenigs_lift_lower {χ ψ : ℂ → ℂ}
    (hχ : AnalyticAt ℂ χ L) (hχ₀ : χ L = 0) (hχ₁ : deriv χ L = 1)
    (hψL : ∀ᶠ w in 𝓝 L, ψ (χ w) = w)
    (hψR : ∀ᶠ z in 𝓝 (0 : ℂ), χ (ψ z) = z)
    (hψE : ∀ᶠ z in 𝓝 (0 : ℂ), exp (ψ z) = ψ (L * z)) :
    ∃ c A : ℝ, 0 < c ∧
      ∀ q ∈ leftBand, q.re < A → c * Real.exp q.re ≤ ‖χ (stripLift L F q)‖ := by
  obtain ⟨g,b,c₀,hg,hg₀,hb,hform⟩ := stripBase_normal_form hL.pos hχ hχ₀ hχ₁
  obtain ⟨c₁,hgsmall⟩ := straightLog_tail hg hg₀ (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨c₂,hbase⟩ := stripBase_tail hψL
  obtain ⟨c₃,C,hF⟩ := h.real_tail_le hL
  obtain ⟨c₄,hheight⟩ := eventually_stripEnd.mp
    ((tendsto_atTop.mp (h.height_tendsto hL)) (stripMid L F + Real.pi))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hψE.and hψR)
  let K := ‖b‖ * Real.exp 1
  have hK : 0 < K := mul_pos (norm_pos_iff.mpr hb) (Real.exp_pos _)
  let c := min c₀ (min c₁ (min c₂ (min c₃ c₄)))
  let A := min (2 * (c - 3)) (2 * (Real.log (δ / K) - 3))
  refine ⟨‖b‖ * Real.exp (-C - 1), A, mul_pos (norm_pos_iff.mpr hb) (Real.exp_pos _), ?_⟩
  intro q hq hqA
  obtain ⟨n,u,hu,he⟩ := h.exists_turn hL (shift_into_band hq L F)
  have hbudget := h.turn_budget hL hu hq he
  have hu' : u ∈ closedStrip L := halfStrip_subset _ hu
  have huc : u.re < c := by
    have hqa := hqA.trans_le (min_le_left _ _)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcc₃ : c ≤ c₃ := min_le_of_right_le
    (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
  have hFc := hF u hu' (huc.trans_le hcc₃)
  have hFq : (F u).re = q.re := by simpa using congrArg Complex.re he
  have hn : n ≠ 0 := by
    rintro rfl
    have hcc₄ : c ≤ c₄ := min_le_of_right_le
      (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
    have hh := hheight u (huc.trans_le hcc₄) hu.2.1 hu.2.2.le
    have hi := congrArg Complex.im he
    rw [turnPoint_zero, add_im, fullTurn_im, add_im, stripShift_im] at hi
    linarith [hq.2.2, Real.pi_pos]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hnormal := hform u (huc.trans_le (min_le_left _ _))
  have hsmall := (hgsmall u (huc.trans_le (min_le_of_right_le (min_le_left _ _)))).2.1
  have hgRe : |(g (exp u)).re| < 1 := by
    apply (abs_re_le_norm _).trans_lt
    simpa [straightLog, add_sub_cancel_left] using hsmall
  have hBub : ‖χ (stripBase L u)‖ ≤ K * Real.exp u.re := by
    rw [hnormal, norm_mul, norm_exp, add_re, Real.exp_add]
    dsimp only [K]
    rw [← mul_assoc, mul_right_comm (‖b‖)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (abs_lt.mp hgRe).2.le) (norm_nonneg _)) (Real.exp_pos _).le
  have hLm : ‖L‖ ^ m ≤ Real.exp (m : ℝ) := by
    have hR : ‖L‖ = Real.exp L.re := by rw [← norm_exp, hL.fixed]
    rw [hR, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [hL.precise_bounds.2.1, Nat.cast_nonneg (α := ℝ) m]
  have hlast : ‖L ^ m * χ (stripBase L u)‖ < δ := by
    rw [norm_mul, norm_pow]
    calc
      _ ≤ Real.exp (m : ℝ) * (K * Real.exp u.re) :=
        mul_le_mul hLm hBub (norm_nonneg _) (Real.exp_pos _).le
      _ = K * Real.exp (u.re + m) := by rw [Real.exp_add]; ring
      _ < K * (δ / K) := by
        apply mul_lt_mul_of_pos_left _ hK
        apply (Real.lt_log_iff_exp_lt (div_pos hδ hK)).mp
        have hh := hqA.trans_le (min_le_right _ _)
        push_cast at hbudget
        linarith
      _ = δ := by field_simp
  have hCo := iterate_exp_koenigs
    (fun t ht => (hball (mem_ball_zero_iff.mpr ht)).1)
    (fun t ht => (hball (mem_ball_zero_iff.mpr ht)).2)
    (hbase u (huc.trans_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))))
    hL.one_lt.le hlast
  have hturn : stripLift L F q = exp^[m] (stripBase L u) := by
    rw [stripLift, ← he, h.lift_turn hL _ hu, turnValue]
  rw [hturn, hCo, norm_mul, norm_pow, hnormal, norm_mul, norm_exp, add_re]
  have hExp : Real.exp (-C - 1) * Real.exp q.re ≤ Real.exp (u.re + (g (exp u)).re) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hFc, hFq, (abs_lt.mp hgRe).1]
  calc
    _ ≤ ‖b‖ * Real.exp (u.re + (g (exp u)).re) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hExp (norm_nonneg _)
    _ ≤ ‖L‖ ^ m * (‖b‖ * Real.exp (u.re + (g (exp u)).re)) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL.one_lt.le)

end StripMap
end
end FiniteJulia
