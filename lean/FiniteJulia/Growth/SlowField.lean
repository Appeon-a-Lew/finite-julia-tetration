import FiniteJulia.Growth.GeometricPropagation
import FiniteJulia.Growth.KoenigsStability
import FiniteJulia.Estimates.DiskEstimate
import FiniteJulia.Kneser.UpperMaps
import FiniteJulia.Estimates.Descent
import Mathlib.Analysis.Complex.Liouville

open Filter Metric Set Topology

namespace FiniteJulia

/-- A locally small residual at the fixed point propagates the approximation
by the derivative-normalized field throughout the open upper disk. -/
theorem slow_field_limit {v : ℕ → ℕ} (hv : StrictMono v) {r : ℝ} (hr : 0 < r)
    (hs : SlowOn v (juliaEval ∘ v) (closedBall 0 R))
    (ht : SlowOn v (juliaEval ∘ v) (closedBall upperFixedPoint r))
    (hf : FastAt v (fun n => residual (juliaEval (v n))) upperFixedPoint)
    {G : ℂ → ℂ} (hg : AnalyticOnNhd ℂ G upperPlane) (hg0 : G upperFixedPoint = 0)
    (hg1 : deriv G upperFixedPoint = 1)
    (hlog : ∀ z ∈ upperPlane, G z = z * G (Complex.log z)) :
    ∀ z ∈ upperDisk upperFixedPoint,
      Tendsto (fun n => juliaEval (v n) z - deriv (juliaEval (v n)) upperFixedPoint * G z)
        atTop (𝓝 0) := by
  let P := juliaEval ∘ v
  let E (n : ℕ) (z : ℂ) := P n z - deriv (P n) upperFixedPoint * G z
  let U := upperDisk upperFixedPoint
  have hP (n : ℕ) : Differentiable ℂ (P n) := (juliaPoly (v n)).differentiable
  have hEe (n : ℕ) : AnalyticOnNhd ℂ (E n) U :=
    fun z hz => ((hP n).analyticAt z).sub (analyticAt_const.fun_mul (hg z hz.2))
  have hSlow : ∀ K : Set ℂ, IsCompact K → K ⊆ U → SlowOn v E K := by
    intro K hK hKU s hs₁
    obtain ⟨B, hB, hb⟩ := hs s hs₁
    obtain ⟨D, hD, hd⟩ := ht s hs₁
    obtain ⟨M, hm⟩ := hK.exists_bound_of_continuousOn
      (hg.continuousOn.mono (fun z hz => (hKU hz).2))
    have hder (n : ℕ) : ‖deriv (P n) upperFixedPoint‖ ≤ (D / r) * s ^ v n := by
      have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hP n).diffContOnCl
        (fun z hz => hd n z (sphere_subset_closedBall hz))
      simpa only [mul_div_right_comm] using h
    refine ⟨B + (D / r) * max M 0, by positivity, fun n z hz => ?_⟩
    have hzR : z ∈ closedBall (0 : ℂ) R :=
      mem_closedBall_zero_iff.mpr (show ‖z‖ < R from (hKU hz).1).le
    have hnorm : ‖G z‖ ≤ max M 0 := (hm z hz).trans (le_max_left _ _)
    calc
      ‖E n z‖ ≤ ‖P n z‖ + ‖deriv (P n) upperFixedPoint‖ * ‖G z‖ := by
        simpa only [E, norm_mul] using norm_sub_le (P n z) (deriv (P n) upperFixedPoint * G z)
      _ ≤ B * s ^ v n + ((D / r) * s ^ v n) * max M 0 :=
        add_le_add (hb n z hzR) (mul_le_mul (hder n) hnorm (norm_nonneg _) (by positivity))
      _ = (B + (D / r) * max M 0) * s ^ v n := by ring
  obtain ⟨δ, C, q, hδ, hC, hq, hq₁, hres⟩ := hf
  obtain ⟨d, A, hd, hdδ, hA, _, hstab⟩ :=
    upperFixedPoint_spec.field_stability hg hg0 hg1 hlog hδ
  have hBound (n : ℕ) (z : ℂ) (hz : z ∈ closedBall upperFixedPoint d) :
      ‖E n z‖ ≤ (A * C) * q ^ v n := by
    have hh := hstab (f := P n) (fun w _ => (hP n).analyticAt w)
      (mul_nonneg hC (pow_nonneg hq _))
      (fun w hw => hres n w (closedBall_subset_closedBall hdδ hw)) z hz
    simpa only [E, mul_assoc] using hh
  haveI : NeBot (𝓝[U] upperFixedPoint) := upperFixedPoint_spec.nhdsWithin_upperDisk_neBot
  have hnear : ∀ᶠ z in 𝓝[U] upperFixedPoint, z ∈ ball upperFixedPoint d :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hd)
  obtain ⟨p, hp, hpU⟩ := (hnear.and eventually_mem_nhdsWithin).exists
  let e := (d - dist p upperFixedPoint) / 2
  have he : 0 < e := half_pos (sub_pos.mpr (mem_ball.mp hp))
  have hsub : closedBall p e ⊆ closedBall upperFixedPoint d :=
    closedBall_subset_closedBall' (by dsimp [e]; linarith [mem_ball.mp hp])
  have hseed : FastAt v E p :=
    ⟨e, A * C, q, he, mul_nonneg hA.le hC, hq, hq₁, fun n z hz => hBound n z (hsub hz)⟩
  intro z hz
  exact (geometric_propagation (upperDisk_open _) (upperDisk_convex _).isPreconnected
    hEe hSlow hpU hseed z hz).tendsto hv

end FiniteJulia
