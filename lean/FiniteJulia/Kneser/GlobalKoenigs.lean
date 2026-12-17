import FiniteJulia.Kneser.Koenigs
import FiniteJulia.Kneser.LogDynamics
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Filter Function Set
open scoped Topology

namespace FiniteJulia

private theorem upper_slit {z : ℂ} (hz : z ∈ upperPlane) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt (show 0 < z.im from hz)))

private theorem log_iterate_analytic_regular (n : ℕ) {z : ℂ} (hz : z ∈ upperPlane) :
    AnalyticAt ℂ (Complex.log^[n]) z ∧ deriv (Complex.log^[n]) z ≠ 0 := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero]
    exact ⟨analyticAt_id, by simp⟩
  | succ n ih =>
    have hs := upper_slit (log_mapsTo_upperPlane.iterate n hz)
    have han : AnalyticAt ℂ (Complex.log^[n.succ]) z := by
      rw [Function.iterate_succ']
      exact (analyticAt_clog hs).comp ih.1
    have hder := (Complex.hasDerivAt_log hs).comp z ih.1.differentiableAt.hasDerivAt
    have hder' : deriv (Complex.log^[n.succ]) z =
        (Complex.log^[n] z)⁻¹ * deriv (Complex.log^[n]) z := by
      rw [Function.iterate_succ']
      exact hder.deriv
    exact ⟨han, hder' ▸ mul_ne_zero (inv_ne_zero (Complex.slitPlane_ne_zero hs)) ih.2⟩

private theorem log_iterate_inj (n : ℕ) : InjOn (Complex.log^[n]) upperPlane := by
  have hi : InjOn Complex.log upperPlane := by
    intro z hz w hw he
    have hh := congrArg Complex.exp he
    simpa only [Complex.exp_log (Complex.slitPlane_ne_zero (upper_slit hz)),
      Complex.exp_log (Complex.slitPlane_ne_zero (upper_slit hw))] using hh
  induction n with
  | zero => exact fun _ _ _ _ he => he
  | succ n ih =>
    rw [Function.iterate_succ']
    exact hi.comp ih (log_mapsTo_upperPlane.iterate n)

/-- The normalized Koenigs linearizer extends injectively to the open upper half-plane. -/
theorem UpperFixed.exists_global_koenigs {L : ℂ} (h : UpperFixed L) :
    ∃ χ : ℂ → ℂ, AnalyticOnNhd ℂ χ upperPlane ∧
      (∀ z ∈ upperPlane, deriv χ z ≠ 0) ∧ InjOn χ upperPlane ∧
      χ L = 0 ∧ deriv χ L = 1 ∧ ∀ z ∈ upperPlane, χ z = L * χ (Complex.log z) := by
  obtain ⟨χ, hχ, hχ₀, hχ', hχexp⟩ := exists_koenigs h.fixed h.one_lt h.pos h.lt
  have hL : L ∈ upperPlane := h.pos
  have hLne : L ≠ 0 := Complex.slitPlane_ne_zero (upper_slit hL)
  have hχlog : ∀ᶠ z in 𝓝 L, χ z = L * χ (Complex.log z) := by
    have hmap : Tendsto Complex.log (𝓝 L) (𝓝 L) := by
      simpa only [h.log_fixed] using (continuousAt_clog (upper_slit hL)).tendsto
    filter_upwards [hmap.eventually hχexp, isOpen_upperPlane.mem_nhds hL] with z hz hzU
    rwa [Complex.exp_log (Complex.slitPlane_ne_zero (upper_slit hzU))] at hz
  let i := ContinuousLinearEquiv.refl ℂ ℂ
  have hi : fderiv ℂ χ L = (i : ℂ →L[ℂ] ℂ) := by
    ext
    simp [i, hχ', smul_eq_mul]
  have hStrict : HasStrictFDerivAt χ (i : ℂ →L[ℂ] ℂ) L := hi ▸ hχ.hasStrictFDerivAt
  let e := hStrict.toOpenPartialHomeomorph χ
  have heL : L ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hχReg : ∀ᶠ z in 𝓝 L, deriv χ z ≠ 0 :=
    hχ.deriv.continuousAt.eventually_mem (isOpen_ne.mem_nhds (by rw [hχ']; exact one_ne_zero))
  let V := e.source ∩ {z | AnalyticAt ℂ χ z ∧ deriv χ z ≠ 0 ∧ χ z = L * χ (Complex.log z)}
  have hV : V ∈ 𝓝 L := inter_mem (e.open_source.mem_nhds heL)
    (hχ.eventually_analyticAt.and (hχReg.and hχlog))
  obtain ⟨U, hU, hLU, hUV, hUmap⟩ := h.exists_log_invariant_open hV
  have hprop {z : ℂ} (hz : z ∈ U) :
      AnalyticAt ℂ χ z ∧ deriv χ z ≠ 0 ∧ χ z = L * χ (Complex.log z) := (hUV hz).1.2
  have hInj : InjOn χ U := by
    intro z hz w hw eq
    exact e.injOn (hUV hz).1.1 (hUV hw).1.1 eq
  let hit (z : ℂ) (n : ℕ) : Prop := Complex.log^[n] z ∈ U
  have hEventually {z : ℂ} (hz : z ∈ upperPlane) : ∀ᶠ n in atTop, hit z n :=
    (h.tendsto_log_iterate hz).eventually (hU.mem_nhds hLU)
  classical
  let N (z : ℂ) := if h : ∃ n, hit z n then Nat.find h else 0
  let G (z : ℂ) := L ^ N z * χ (Complex.log^[N z] z)
  -- Every sufficiently late iterate gives the same normalized value.
  have hAgree {z : ℂ} {n : ℕ} (hn : hit z n) : G z = L ^ n * χ (Complex.log^[n] z) := by
    have hex : ∃ n, hit z n := ⟨n, hn⟩
    have hNle : N z ≤ n := by simpa only [N, dif_pos hex] using Nat.find_min' hex hn
    have hNz : hit z (N z) := by simpa only [N, dif_pos hex] using Nat.find_spec hex
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNle
    clear hn hNle
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih]
      have hk : Complex.log^[N z + k] z ∈ U := by
        rw [Nat.add_comm (N z) k, Function.iterate_add_apply]
        exact hUmap.iterate k hNz
      have hstep := (hprop hk).2.2
      rw [Nat.add_succ, Function.iterate_succ_apply', pow_succ, mul_assoc, ← hstep]
  have hGregular (z : ℂ) (hz : z ∈ upperPlane) : AnalyticAt ℂ G z ∧ deriv G z ≠ 0 := by
    obtain ⟨n, hn⟩ := (hEventually hz).exists
    have hlog := log_iterate_analytic_regular n hz
    have heng : G =ᶠ[𝓝 z] (fun w => L ^ n * χ (Complex.log^[n] w)) := by
      filter_upwards [hlog.1.continuousAt.eventually_mem (hU.mem_nhds hn)] with w hw
      exact hAgree hw
    have hCh := (hprop hn).1
    refine ⟨(analyticAt_const.fun_mul (hCh.comp' hlog.1)).congr heng.symm, ?_⟩
    have hder := hCh.differentiableAt.hasDerivAt.comp z hlog.1.differentiableAt.hasDerivAt
    have hder' := ((hder.const_mul (L ^ n)).congr_of_eventuallyEq heng).deriv
    rw [hder']
    exact mul_ne_zero (pow_ne_zero n hLne) (mul_ne_zero (hprop hn).2.1 hlog.2)
  have hGinj : InjOn G upperPlane := by
    intro z hz w hw he
    obtain ⟨n, hn⟩ := ((hEventually hz).and (hEventually hw)).exists
    have he' : χ (Complex.log^[n] z) = χ (Complex.log^[n] w) := by
      rw [hAgree hn.1, hAgree hn.2] at he
      exact mul_left_cancel₀ (pow_ne_zero n hLne) he
    exact log_iterate_inj n hz hw (hInj hn.1 hn.2 he')
  have hlocal : G =ᶠ[𝓝 L] χ := by
    filter_upwards [hU.mem_nhds hLU] with z hz
    simpa using hAgree (n := 0) hz
  refine ⟨G, fun z hz => (hGregular z hz).1, fun z hz => (hGregular z hz).2, hGinj,
    hlocal.self_of_nhds.trans hχ₀, hlocal.deriv_eq.trans hχ', ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := (hEventually (log_mapsTo_upperPlane hz)).exists
  have hn' : hit z (n + 1) := by simpa only [hit, Function.iterate_succ_apply] using hn
  rw [hAgree hn', hAgree hn, Function.iterate_succ_apply, pow_succ', mul_assoc]

end FiniteJulia
