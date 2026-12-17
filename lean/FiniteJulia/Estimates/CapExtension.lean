import FiniteJulia.Kneser.AbelChart
import FiniteJulia.Estimates.EndBounds

open Filter Set
open scoped Topology

namespace FiniteJulia

noncomputable section

/-- The right cap, including its curved boundary and excluding the two tips. -/
def initialCap (L : ℂ) : Set ℂ :=
  {z | ‖z‖ ≤ ‖L‖ ∧ L.re ≤ z.re ∧ |z.im| < L.im}

/-- The open vertical segment joining the two fixed points. -/
def straightEdge (L : ℂ) : Set ℂ :=
  {z | z.re = L.re ∧ |z.im| < L.im}

/-- The initial Abel coordinate before propagation across the disk. -/
structure InitialAbel (L : ℂ) (A : ℂ → ℂ) : Prop extends UpperFixed L where
  normal : A 1 = 0
  holo : ∀ z ∈ initialCap L, AnalyticAt ℂ A z
  conformal : ∀ z ∈ initialCap L, deriv A z ≠ 0
  conj_eq : ∀ z ∈ initialCap L, A (starRingEnd ℂ z) = starRingEnd ℂ (A z)
  single : InjOn (cylinder A) {z | ‖z‖ < ‖L‖ ∧ L.re ≤ z.re}
  translate : ∀ z ∈ straightEdge L, A (Complex.exp z) = A z + 1

private theorem initialCap_of_right {L z : ℂ} (h : UpperFixed L)
    (hz : ‖z‖ < ‖L‖) (hre : L.re ≤ z.re) : z ∈ initialCap L := by
  refine ⟨hz.le, hre, ?_⟩
  have hsq : z.im ^ 2 < L.im ^ 2 := by
    linarith [Complex.sq_norm_sub_sq_re z, Complex.sq_norm_sub_sq_re L,
      pow_lt_pow_left₀ hz (norm_nonneg z) (by decide : 2 ≠ 0),
      pow_le_pow_left₀ h.re_pos.le hre 2]
  rw [← sq_abs z.im] at hsq
  exact lt_of_pow_lt_pow_left₀ 2 h.pos.le hsq

private theorem norm_lt_of_edge {L z : ℂ} (hz : z ∈ straightEdge L) : ‖z‖ < ‖L‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg L)
  have him := pow_lt_pow_left₀ hz.2 (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at him
  have h := Complex.sq_norm_sub_sq_re z
  rw [hz.1] at h
  linarith [Complex.sq_norm_sub_sq_re L]

private theorem exp_initialCap_of_edge {L z : ℂ} (h : UpperFixed L) (hz : z ∈ straightEdge L) :
    Complex.exp z ∈ initialCap L ∧ L.re < (Complex.exp z).re := by
  have hnorm : ‖Complex.exp z‖ = ‖L‖ := by rw [Complex.norm_exp, hz.1, ← Complex.norm_exp L, h.fixed]
  have hcos : Real.cos L.im < Real.cos z.im := by
    rw [← Real.cos_abs z.im]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg _) h.lt.le hz.2
  have hfix := Complex.exp_re (x := L)
  rw [h.fixed] at hfix
  have hre : L.re < (Complex.exp z).re := by
    calc
      L.re = Real.exp L.re * Real.cos L.im := hfix
      _ < Real.exp L.re * Real.cos z.im := mul_lt_mul_of_pos_left hcos (Real.exp_pos _)
      _ = (Complex.exp z).re := by rw [Complex.exp_re, hz.1]
  refine ⟨⟨hnorm.le, hre.le, ?_⟩, hre⟩
  have him : (Complex.exp z).im ^ 2 < L.im ^ 2 := by
    have hh := Complex.sq_norm_sub_sq_re (Complex.exp z)
    rw [hnorm] at hh
    linarith [hh, Complex.sq_norm_sub_sq_re L,
      pow_lt_pow_left₀ hre h.re_pos.le (by decide : 2 ≠ 0)]
  rw [← sq_abs] at him
  exact lt_of_pow_lt_pow_left₀ 2 h.pos.le him

private theorem straightEdge_accumulation {L z : ℂ} (hz : z ∈ straightEdge L) :
    ∃ᶠ w in 𝓝[≠] z, w ∈ straightEdge L := by
  apply mem_closure_ne_iff_frequently_within.mp
  apply Metric.mem_closure_iff.mpr
  intro r hr
  let t := min (r / 2) ((L.im - |z.im|) / 2)
  have ht : 0 < t := lt_min (half_pos hr) (half_pos (sub_pos.mpr hz.2))
  have htr : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have htim : |z.im| + t < L.im := by
    have ht' := min_le_right (r / 2) ((L.im - |z.im|) / 2)
    change t ≤ _ at ht'
    linarith [hz.2]
  let w := z + (t : ℂ) * Complex.I
  have hwre : w.re = z.re := by simp [w, Complex.add_re, Complex.mul_re]
  have hwim : w.im = z.im + t := by simp [w, Complex.add_im, Complex.mul_im]
  have hdist : dist z w = t := by
    rw [dist_comm, dist_eq_norm]
    have he : w - z = (t : ℂ) * Complex.I := by dsimp [w]; ring
    rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hne : w ≠ z := by
    intro he
    simp only [he, dist_self] at hdist
    exact ht.ne' hdist.symm
  refine ⟨w, ⟨⟨hwre.trans hz.1, ?_⟩, hne⟩, hdist.trans_lt htr⟩
  rw [hwim]
  exact (abs_add_le _ _).trans_lt (by rwa [abs_of_pos ht])

private theorem InitialAbel.translate_germ {L z : ℂ} {A : ℂ → ℂ}
    (h : InitialAbel L A) (hz : z ∈ straightEdge L) :
    (fun w => A (Complex.exp w)) =ᶠ[𝓝 z] (fun w => A w + 1) := by
  have ha := h.holo z (initialCap_of_right h.toUpperFixed (norm_lt_of_edge hz) hz.1.ge)
  have hb := h.holo _ (exp_initialCap_of_edge h.toUpperFixed hz).1
  have hdiff : AnalyticAt ℂ (fun w => A (Complex.exp w) - (A w + 1)) z :=
    (hb.comp' analyticAt_cexp).sub (ha.add analyticAt_const)
  -- The relation along the straight edge determines the holomorphic germ.
  have hf : ∃ᶠ w in 𝓝[≠] z, A (Complex.exp w) - (A w + 1) = 0 :=
    (straightEdge_accumulation hz).mono fun w hw => sub_eq_zero.mpr (h.translate w hw)
  exact (hdiff.frequently_zero_iff_eventually_zero.mp hf).mono fun _ hw => sub_eq_zero.mp hw

private def capExit (L z : ℂ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, L.re ≤ (Complex.exp^[n] z).re then Nat.find h else 0

private theorem capExit_spec {L z : ℂ}
    (hz : ∃ n : ℕ, L.re ≤ (Complex.exp^[n] z).re) :
    L.re ≤ (Complex.exp^[capExit L z] z).re := by
  simpa only [capExit, dif_pos hz] using Nat.find_spec hz

private theorem capExit_le {L z : ℂ} {n : ℕ} (hn : L.re ≤ (Complex.exp^[n] z).re) :
    capExit L z ≤ n := by
  have hh : ∃ k : ℕ, L.re ≤ (Complex.exp^[k] z).re := ⟨n, hn⟩
  simpa only [capExit, dif_pos hh] using Nat.find_min' hh hn

private theorem capExit_zero {L z : ℂ} (hz : L.re ≤ z.re) : capExit L z = 0 :=
  Nat.eq_zero_of_le_zero (capExit_le (n := 0) (by simpa using hz))

private theorem capExit_exists {L z : ℂ} (h : UpperFixed L) (hz : ‖z‖ < ‖L‖) :
    ∃ n : ℕ, L.re ≤ (Complex.exp^[n] z).re := by
  obtain ⟨ha, hcos, hnorm⟩ := fixedPoint_bounds h.fixed h.pos h.lt
  obtain ⟨n, _, hn, _⟩ := finiteOrbit h.fixed ha hcos h.pos hnorm hz
  exact ⟨n, hn⟩

private theorem capExit_right {L z : ℂ} (h : UpperFixed L) (hz : ‖z‖ < ‖L‖) :
    ‖Complex.exp^[capExit L z] z‖ < ‖L‖ ∧ L.re ≤ (Complex.exp^[capExit L z] z).re := by
  obtain ⟨ha, hcos, hnorm⟩ := fixedPoint_bounds h.fixed h.pos h.lt
  obtain ⟨n, hn, hre, hprev⟩ := finiteOrbit h.fixed ha hcos h.pos hnorm hz
  have hle := capExit_le hre
  have hge : n ≤ capExit L z := by
    by_contra! hm
    exact (not_lt_of_ge (capExit_spec ⟨n, hre⟩)) (hprev _ hm).2
  rw [le_antisymm hle hge]
  exact ⟨hn, hre⟩

private theorem capExit_step {L z : ℂ} (h : UpperFixed L) (hz : z ∈ leftDomain L) :
    capExit L z = capExit L (Complex.exp z) + 1 := by
  have hright := capExit_spec (capExit_exists h (h.exp_norm_lt hz))
  have hle : capExit L z ≤ capExit L (Complex.exp z) + 1 :=
    capExit_le (by rwa [Function.iterate_succ_apply])
  have hn := capExit_spec (capExit_exists h hz.1)
  cases he : capExit L z with
  | zero =>
    rw [he, Function.iterate_zero_apply] at hn
    exact ((not_lt_of_ge hn) hz.2).elim
  | succ n =>
    have hge : capExit L (Complex.exp z) ≤ n :=
      capExit_le (by rwa [he, Function.iterate_succ_apply] at hn)
    omega

private def capExtended (L : ℂ) (A : ℂ → ℂ) (z : ℂ) : ℂ :=
  A (Complex.exp^[capExit L z] z) - (capExit L z : ℂ)

private theorem capExtended_eq_right {L z : ℂ} {A : ℂ → ℂ} (hz : L.re ≤ z.re) :
    capExtended L A z = A z := by simp [capExtended, capExit_zero hz]

private theorem capExtended_translate {L z : ℂ} {A : ℂ → ℂ} (h : UpperFixed L)
    (hz : z ∈ leftDomain L) :
    capExtended L A (Complex.exp z) = capExtended L A z + 1 := by
  simp only [capExtended, capExit_step h hz, Function.iterate_succ_apply, Nat.cast_add, Nat.cast_one]
  ring

private theorem disk_isOpen (L : ℂ) : IsOpen (disk L) := isOpen_lt continuous_norm continuous_const

private theorem leftDomain_isOpen (L : ℂ) : IsOpen (leftDomain L) :=
  (disk_isOpen L).inter (isOpen_lt Complex.continuous_re continuous_const)

private theorem capExtended_eventually_eq_right {L z : ℂ} {A : ℂ → ℂ}
    (h : InitialAbel L A) (hz : ‖z‖ < ‖L‖) (hre : L.re ≤ z.re) :
    capExtended L A =ᶠ[𝓝 z] A := by
  by_cases hgt : L.re < z.re
  · have hr := continuousAt_const.eventually_lt Complex.continuous_re.continuousAt hgt
    exact hr.mono fun _ hw => capExtended_eq_right hw.le
  -- Near the edge, the first exponential image is already on the right.
  have hedge : z ∈ straightEdge L :=
    ⟨le_antisymm (le_of_not_gt hgt) hre, (initialCap_of_right h.toUpperFixed hz hre).2.2⟩
  have hRight : ∀ᶠ w in 𝓝 z, L.re < (Complex.exp w).re :=
    continuousAt_const.eventually_lt
      (Complex.continuous_re.comp Complex.continuous_exp).continuousAt
      (exp_initialCap_of_edge h.toUpperFixed hedge).2
  filter_upwards [(disk_isOpen L).mem_nhds hz, hRight, h.translate_germ hedge] with w hw hwr hwe
  by_cases hright : L.re ≤ w.re
  · exact capExtended_eq_right hright
  have hleft : w ∈ leftDomain L := ⟨hw, lt_of_not_ge hright⟩
  have hstep : capExtended L A (Complex.exp w) = capExtended L A w + 1 :=
    capExtended_translate h.toUpperFixed hleft
  rw [capExtended_eq_right hwr.le, hwe] at hstep
  exact (add_right_cancel hstep).symm

private theorem capExtended_analytic_regular {L z : ℂ} {A : ℂ → ℂ} (h : InitialAbel L A)
    (hz : ‖z‖ < ‖L‖) :
    AnalyticAt ℂ (capExtended L A) z ∧ deriv (capExtended L A) z ≠ 0 := by
  have hmain (n : ℕ) (w : ℂ) (hw : ‖w‖ < ‖L‖) (hn : capExit L w = n) :
      AnalyticAt ℂ (capExtended L A) w ∧ deriv (capExtended L A) w ≠ 0 := by
    induction n generalizing w with
    | zero =>
      have he := (capExit_right h.toUpperFixed hw).2
      rw [hn, Function.iterate_zero_apply] at he
      have hCap := initialCap_of_right h.toUpperFixed hw he
      have hEq := capExtended_eventually_eq_right h hw he
      exact ⟨(h.holo w hCap).congr hEq.symm, hEq.deriv_eq.symm ▸ h.conformal w hCap⟩
    | succ n ih =>
      have hleft : w ∈ leftDomain L := by
        refine ⟨hw, lt_of_not_ge ?_⟩
        intro hre
        have he := capExit_zero hre
        omega
      have hs := capExit_step h.toUpperFixed hleft
      have hExit : capExit L (Complex.exp w) = n := by omega
      obtain ⟨ha, hd⟩ := ih (Complex.exp w) (h.toUpperFixed.exp_norm_lt hleft) hExit
      have heq : (fun v => capExtended L A (Complex.exp v) - 1) =ᶠ[𝓝 w] capExtended L A := by
        filter_upwards [(leftDomain_isOpen L).mem_nhds hleft] with v hv
        rw [capExtended_translate h.toUpperFixed hv, add_sub_cancel_right]
      refine ⟨((ha.comp' analyticAt_cexp).sub analyticAt_const).congr heq, ?_⟩
      have hder := (ha.differentiableAt.hasDerivAt.comp w (Complex.hasDerivAt_exp w)).sub_const 1
      rw [(hder.congr_of_eventuallyEq heq.symm).deriv]
      exact mul_ne_zero hd (Complex.exp_ne_zero _)
  exact hmain _ z hz rfl

private theorem exp_iterate_conj (n : ℕ) (z : ℂ) :
    Complex.exp^[n] (starRingEnd ℂ z) = starRingEnd ℂ (Complex.exp^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Complex.exp_conj]

private theorem capExtended_conj {L z : ℂ} {A : ℂ → ℂ} (h : InitialAbel L A)
    (hz : ‖z‖ < ‖L‖) : capExtended L A (starRingEnd ℂ z) = starRingEnd ℂ (capExtended L A z) := by
  have hz' : ‖starRingEnd ℂ z‖ < ‖L‖ := by simpa only [Complex.norm_conj] using hz
  have hspec := capExit_right h.toUpperFixed hz
  have hspec' := (capExit_right h.toUpperFixed hz').2
  have he : capExit L (starRingEnd ℂ z) = capExit L z := by
    apply le_antisymm
    · apply capExit_le
      simpa only [exp_iterate_conj, Complex.conj_re] using hspec.2
    · apply capExit_le
      simpa only [exp_iterate_conj, Complex.conj_re] using hspec'
  have hc := h.conj_eq _ (initialCap_of_right h.toUpperFixed hspec.1 hspec.2)
  simp only [capExtended, he, exp_iterate_conj, hc, map_sub, map_natCast]

/-- The initial cap coordinate extends holomorphically to the open norm disk. -/
theorem InitialAbel.extend {L : ℂ} {A : ℂ → ℂ} (h : InitialAbel L A) :
    ∃ B : ℂ → ℂ, AbelChart L B ∧
      (∀ z ∈ disk L, B (starRingEnd ℂ z) = starRingEnd ℂ (B z)) ∧
      EqOn B A {z | ‖z‖ < ‖L‖ ∧ L.re ≤ z.re} := by
  have h₁ : L.re ≤ (1 : ℂ).re := by
    simpa only [Complex.one_re] using
      ((fixedPoint_bounds h.fixed h.pos h.lt).2.1.le.trans (Real.cos_le_one 1))
  refine ⟨capExtended L A, ⟨h.toUpperFixed, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [capExtended_eq_right h₁]
    exact h.normal
  · exact fun z hz => (capExtended_analytic_regular (z := z) h hz).1
  · exact fun z hz => (capExtended_analytic_regular (z := z) h hz).2
  · exact fun _ hz => capExtended_translate h.toUpperFixed hz
  · intro x hx y hy hxy
    unfold cylinder at hxy
    rw [capExtended_eq_right hx.2, capExtended_eq_right hy.2] at hxy
    exact h.single hx hy hxy
  · exact fun _ hz => capExtended_conj h hz
  · exact fun _ hz => capExtended_eq_right hz.2

end

end FiniteJulia
