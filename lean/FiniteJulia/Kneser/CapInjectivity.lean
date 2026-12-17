import FiniteJulia.Kneser.UpperMaps

/-! The cylinder's injectivity on the upper cap extends across the real
diameter when the Abel coordinate is conjugation-symmetric. -/
open Complex Filter Metric Set
open scoped ComplexConjugate Real Topology

namespace FiniteJulia

noncomputable section

variable {L x y z : ℂ} {A : ℂ → ℂ}

private theorem cap_conj_mem_disk (hz : z ∈ disk L) : conj z ∈ disk L := by
  simpa [disk] using hz

private theorem cylinder_norm_eq_exp (A : ℂ → ℂ) (z : ℂ) :
    ‖cylinder A z‖ = Real.exp (-(2 * π * (A z).im)) := by
  rw [cylinder, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private theorem cylinder_norm_cases
    (sym : ∀ z ∈ disk L, A (conj z) = conj (A z))
    (pos : ∀ z ∈ upperDisk L, 0 < (A z).im) (hz : z ∈ disk L) :
    (z.im < 0 → 1 < ‖cylinder A z‖) ∧ (z.im = 0 → ‖cylinder A z‖ = 1) ∧
      (0 < z.im → ‖cylinder A z‖ < 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hzi
    have hi := pos (conj z) ⟨cap_conj_mem_disk hz, by
      change 0 < (conj z).im
      rwa [Complex.conj_im, neg_pos]⟩
    rw [sym z hz, Complex.conj_im] at hi
    rw [cylinder_norm_eq_exp, Real.one_lt_exp_iff, neg_pos]
    exact mul_neg_of_pos_of_neg (by positivity) (neg_pos.mp hi)
  · intro hzi
    have he : conj z = z := by apply Complex.ext <;> simp [hzi]
    have hi := congrArg Complex.im (sym z hz)
    rw [he, Complex.conj_im] at hi
    have hAi : (A z).im = 0 := by linarith
    rw [cylinder_norm_eq_exp, hAi, mul_zero, neg_zero, Real.exp_zero]
  · intro hzi
    rw [cylinder_norm_eq_exp, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (mul_pos (by positivity) (pos z ⟨hz, hzi⟩))

private theorem cylinder_conj_eq_inv
    (sym : ∀ z ∈ disk L, A (conj z) = conj (A z)) (hz : z ∈ disk L) :
    cylinder A (conj z) = (conj (cylinder A z))⁻¹ := by
  rw [cylinder, cylinder, sym z hz, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  have htwo : conj (2 : ℂ) = 2 := map_natCast (starRingEnd ℂ) 2
  simp [map_mul, Complex.conj_I, htwo]

private theorem UpperFixed.cylinder_single_real (h : UpperFixed L)
    (hol : AnalyticOnNhd ℂ A (disk L))
    (sym : ∀ z ∈ disk L, A (conj z) = conj (A z))
    (pos : ∀ z ∈ upperDisk L, 0 < (A z).im) (he : CapEmbedding L (cylinder A))
    (hx : x ∈ disk L) (hy : y ∈ disk L) (hxr : L.re ≤ x.re) (hyr : L.re ≤ y.re)
    (hxi : x.im = 0) (hyi : y.im = 0) (hxy : cylinder A x = cylinder A y) : x = y := by
  by_contra hne
  have hhol : AnalyticOnNhd ℂ (cylinder A) (disk L) :=
    fun z hz => (analyticAt_const.fun_mul (hol z hz)).cexp
  let q : ℂ := ((‖L‖ / 2 : ℝ) : ℂ) * I
  have hR : 0 < ‖L‖ := zero_lt_one.trans h.one_lt
  have hq : q ∈ upperDisk L := by
    have hqRe : ‖q‖ = ‖L‖ / 2 := by
      simp [q, Complex.norm_real]
    have hqIm : q.im = ‖L‖ / 2 := by simp [q, Complex.mul_im]
    exact ⟨by change ‖q‖ < ‖L‖; rw [hqRe]; exact half_lt_self hR,
      by change 0 < q.im; rw [hqIm]; exact half_pos hR⟩
  have hqv : ‖cylinder A q‖ < 1 := (cylinder_norm_cases sym pos hq.1).2.2 hq.2
  have hOpen (v : ℂ) (hv : v ∈ disk L) (hvi : v.im = 0) :
      𝓝 (cylinder A v) ≤ map (cylinder A) (𝓝 v) := by
    apply (hhol v hv).eventually_constant_or_nhds_le_map_nhds.resolve_left
    intro hc
    have hc' := hhol.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (disk_convex L).isPreconnected hv hc hq.1
    have hvn := (cylinder_norm_cases sym pos hv).2.1 hvi
    rw [hc', hvn] at hqv
    exact (lt_irrefl _ hqv)
  obtain ⟨t, ht, htR⟩ := exists_between (max_lt (show ‖x‖ < ‖L‖ from hx) (show ‖y‖ < ‖L‖ from hy))
  let S := {z : ℂ | z ∈ disk L ∧ ‖z‖ < t ∧ t < ‖exp z‖ ∧ L.re < (exp z).re}
  have hS : IsOpen S := (disk_open L).inter ((isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const continuous_exp.norm).inter
      (isOpen_lt continuous_const (continuous_re.comp continuous_exp))))
  have hSx : x ∈ S := ⟨hx, (le_max_left _ _).trans_lt ht,
    htR.trans_le (h.exp_right hx hxr).1, (h.exp_right hx hxr).2⟩
  have hSy : y ∈ S := ⟨hy, (le_max_right _ _).trans_lt ht,
    htR.trans_le (h.exp_right hy hyr).1, (h.exp_right hy hyr).2⟩
  let d := dist x y / 2
  have hd : 0 < d := half_pos (dist_pos.mpr hne)
  let U := S ∩ ball x d
  let V := S ∩ ball y d
  have hU : U ∈ 𝓝 x := (hS.inter isOpen_ball).mem_nhds ⟨hSx, mem_ball_self hd⟩
  have hV : V ∈ 𝓝 y := (hS.inter isOpen_ball).mem_nhds ⟨hSy, mem_ball_self hd⟩
  have hdis : Disjoint (ball x d) (ball y d) := ball_disjoint_ball (by dsimp [d]; linarith)
  have himg₁ : cylinder A '' U ∈ 𝓝 (cylinder A x) := hOpen x hx hxi (image_mem_map hU)
  have himg₂ : cylinder A '' V ∈ 𝓝 (cylinder A x) := by
    rw [hxy]
    exact hOpen y hy hyi (image_mem_map hV)
  have hcl : cylinder A x ∈ closure (ball 0 1) := by
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr ((cylinder_norm_cases sym pos hx).2.1 hxi).le
  obtain ⟨w, hwimg, hwball⟩ := mem_closure_iff_nhds.mp hcl _ (inter_mem himg₁ himg₂)
  obtain ⟨a, ha, haF⟩ := hwimg.1
  obtain ⟨b, hb, hbF⟩ := hwimg.2
  have imPos (v : ℂ) (hv : v ∈ disk L) (hvF : cylinder A v = w) : 0 < v.im := by
    have hw := mem_ball_zero_iff.mp hwball
    rw [← hvF] at hw
    obtain ⟨hn, hz, _⟩ := cylinder_norm_cases sym pos hv
    rcases lt_trichotomy v.im 0 with hi | hi | hi
    · exact False.elim ((not_lt_of_ge (hn hi).le) hw)
    · exact False.elim ((not_lt_of_ge (hz hi).ge) hw)
    · exact hi
  have haS : a ∈ chartSlice L t := ⟨⟨ha.1.1, imPos a ha.1.1 haF⟩, ha.1.2⟩
  have hbS : b ∈ chartSlice L t := ⟨⟨hb.1.1, imPos b hb.1.1 hbF⟩, hb.1.2⟩
  have hab := he.inj_slice t haS hbS (haF.trans hbF.symm)
  exact Set.disjoint_left.mp hdis (hab ▸ ha.2) hb.2

/-- A conjugation-symmetric Abel coordinate with positive imaginary part on
the upper disk has an injective cylinder on the entire right cap. -/
theorem UpperFixed.cylinder_single (h : UpperFixed L)
    (hol : AnalyticOnNhd ℂ A (disk L))
    (sym : ∀ z ∈ disk L, A (conj z) = conj (A z))
    (pos : ∀ z ∈ upperDisk L, 0 < (A z).im) (he : CapEmbedding L (cylinder A)) :
    InjOn (cylinder A) {z | ‖z‖ < ‖L‖ ∧ L.re ≤ z.re} := by
  intro x hx y hy hxy
  have hxd : x ∈ disk L := hx.1
  have hyd : y ∈ disk L := hy.1
  obtain ⟨hxn, hxz, hxp⟩ := cylinder_norm_cases sym pos hxd
  obtain ⟨hyn, hyz, hyp⟩ := cylinder_norm_cases sym pos hyd
  rcases lt_trichotomy x.im 0 with hxi | hxi | hxi
  · have hnorm : 1 < ‖cylinder A y‖ := hxy ▸ hxn hxi
    have hyi : y.im < 0 := by
      rcases lt_trichotomy y.im 0 with hi | hi | hi
      · exact hi
      · rw [hyz hi] at hnorm
        exact False.elim (lt_irrefl _ hnorm)
      · exact False.elim ((not_lt_of_ge (hyp hi).le) hnorm)
    have hxc : conj x ∈ upperCap L := ⟨⟨cap_conj_mem_disk hxd, by
      change 0 < (conj x).im
      rwa [Complex.conj_im, neg_pos]⟩, by simpa using hx.2⟩
    have hyc : conj y ∈ upperCap L := ⟨⟨cap_conj_mem_disk hyd, by
      change 0 < (conj y).im
      rwa [Complex.conj_im, neg_pos]⟩, by simpa using hy.2⟩
    have hcc : cylinder A (conj x) = cylinder A (conj y) := by
      rw [cylinder_conj_eq_inv sym hxd, cylinder_conj_eq_inv sym hyd, hxy]
    simpa using congrArg conj (he.single hxc hyc hcc)
  · have hnorm : ‖cylinder A y‖ = 1 := hxy ▸ hxz hxi
    have hyi : y.im = 0 := by
      rcases lt_trichotomy y.im 0 with hi | hi | hi
      · exact False.elim ((hyn hi).ne hnorm.symm)
      · exact hi
      · exact False.elim ((hyp hi).ne hnorm)
    exact h.cylinder_single_real hol sym pos he hxd hyd hx.2 hy.2 hxi hyi hxy
  · have hnorm : ‖cylinder A y‖ < 1 := hxy ▸ hxp hxi
    have hyi : 0 < y.im := by
      rcases lt_trichotomy y.im 0 with hi | hi | hi
      · exact False.elim ((not_lt_of_ge (hyn hi).le) hnorm)
      · exact False.elim (hnorm.ne (hyz hi))
      · exact hi
    exact he.single ⟨⟨hxd, hxi⟩, hx.2⟩ ⟨⟨hyd, hyi⟩, hy.2⟩ hxy

end

end FiniteJulia
