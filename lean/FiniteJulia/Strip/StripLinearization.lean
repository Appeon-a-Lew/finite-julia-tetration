import FiniteJulia.Strip.SeamNeighborhood
import FiniteJulia.Strip.StripSeamLimit
import FiniteJulia.Kneser.Koenigs

/-! Koenigs coordinates straighten the exponential seam near the strip end. -/

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

noncomputable section

/-- The strip coordinate with the lower seam at height zero. -/
def stripBase (L u : ℂ) : ℂ := stripPoint L (u + ((L.im : ℂ) - Real.pi) * I)

/-- Translation across the straightened seam. -/
def stripPeriod (L : ℂ) : ℂ := (stripWidth L : ℂ) * I - (L.re : ℂ)

theorem stripPeriod_eq (L : ℂ) : stripPeriod L = 2 * (Real.pi : ℂ) * I - L := by
  apply Complex.ext <;> simp [stripPeriod, stripWidth, Complex.mul_re, Complex.mul_im]

private def stripPhase (L : ℂ) : ℂ := exp (((L.im : ℂ) - Real.pi) * I)

private def stripMobius (L t : ℂ) : ℂ :=
  (L - conj L * t * stripPhase L) / (1 - t * stripPhase L)

private theorem stripBase_eq_mobius (L u : ℂ) : stripBase L u = stripMobius L (exp u) := by
  simp [stripBase, stripPoint, stripMobius, stripPhase, exp_add, mul_assoc]

private theorem stripMobius_zero (L : ℂ) : stripMobius L 0 = L := by simp [stripMobius]

private theorem stripMobius_analytic (L : ℂ) : AnalyticAt ℂ (stripMobius L) 0 := by
  unfold stripMobius
  fun_prop (disch := simp)

private theorem exists_exp_re_cutoff {Q : ℂ → Prop} (hQ : ∀ᶠ t in 𝓝 (0 : ℂ), Q t) :
    ∃ c : ℝ, ∀ u : ℂ, u.re < c → Q (exp u) := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hQ
  refine ⟨Real.log r, fun u hu => hb ?_⟩
  rw [mem_ball_zero_iff, norm_exp]
  exact (Real.lt_log_iff_exp_lt hr).mp hu

private theorem exists_stripBase_re_cutoff {L : ℂ} {Q : ℂ → Prop} (hQ : ∀ᶠ w in 𝓝 L, Q w) :
    ∃ c : ℝ, ∀ u : ℂ, u.re < c → Q (stripBase L u) := by
  have hcont : Tendsto (stripMobius L) (𝓝 0) (𝓝 L) := by
    simpa only [stripMobius_zero] using (stripMobius_analytic L).continuousAt.tendsto
  obtain ⟨c, hc⟩ := exists_exp_re_cutoff (hcont.eventually hQ)
  exact ⟨c, fun u hu => by simpa only [stripBase_eq_mobius] using hc u hu⟩

/-- The linearizing coordinate on the strip is an exponential times a
nonvanishing analytic correction at the tip. -/
theorem stripBase_normal_form {L : ℂ} (him : 0 < L.im) {χ : ℂ → ℂ}
    (hχ : AnalyticAt ℂ χ L) (hχ₀ : χ L = 0) (hχ₁ : deriv χ L = 1) :
    ∃ (g : ℂ → ℂ) (c₀ : ℂ) (c : ℝ), AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ c₀ ≠ 0 ∧
      ∀ u : ℂ, u.re < c → χ (stripBase L u) = c₀ * exp (u + g (exp u)) := by
  let c₀ := (L - conj L) * stripPhase L
  have hc₀ : c₀ ≠ 0 := by
    apply mul_ne_zero _ (exp_ne_zero _)
    apply sub_ne_zero.mpr
    intro he
    have hi := congrArg Complex.im he
    rw [conj_im] at hi
    linarith
  let f (t : ℂ) := dslope χ L (stripMobius L t) / (1 - t * stripPhase L)
  have hf : AnalyticAt ℂ f 0 := by
    have ha := (analyticAt_dslope hχ L).comp_of_eq (stripMobius_analytic L) (stripMobius_zero L)
    exact ha.div (by fun_prop) (by simp)
  have hf₀ : f 0 = 1 := by simp [f, stripMobius_zero, dslope_same, hχ₁]
  let g (t : ℂ) := log (f t)
  have hg : AnalyticAt ℂ g 0 := hf.clog (by rw [hf₀]; exact one_mem_slitPlane)
  have hg₀ : g 0 = 0 := by simp [g, hf₀]
  have hslit : ∀ᶠ t in 𝓝 (0 : ℂ), f t ∈ slitPlane :=
    hf.continuousAt.tendsto.eventually (isOpen_slitPlane.mem_nhds (by rw [hf₀]; exact one_mem_slitPlane))
  have hfactor : ∀ᶠ t in 𝓝 (0 : ℂ), χ (stripMobius L t) = c₀ * t * exp (g t) := by
    filter_upwards [hslit] with t ht
    have hfne := slitPlane_ne_zero ht
    have hden : 1 - t * stripPhase L ≠ 0 := fun he => hfne (by simp [f, he])
    have hGap : stripMobius L t - L = c₀ * t / (1 - t * stripPhase L) := by
      dsimp only [stripMobius, c₀]
      field_simp
      ring
    have hχEq : χ (stripMobius L t) = (stripMobius L t - L) * dslope χ L (stripMobius L t) := by
      simpa only [smul_eq_mul, hχ₀, sub_zero] using (sub_smul_dslope χ L (stripMobius L t)).symm
    rw [hχEq, hGap, show g t = log (f t) from rfl, exp_log hfne]
    unfold f
    ring
  obtain ⟨c, hc⟩ := exists_exp_re_cutoff hfactor
  refine ⟨g, c₀, c, hg, hg₀, hc₀, fun u hu => ?_⟩
  rw [stripBase_eq_mobius, hc u hu, exp_add, mul_assoc]

private theorem stripBase_add_width (L z : ℂ) :
    stripBase L (z + (stripWidth L : ℂ) * I) = stripPoint L (z + (Real.pi : ℂ) * I) := by
  unfold stripBase stripWidth
  push_cast
  congr 1
  ring

private theorem UpperFixed.exp_stripPeriod {L : ℂ} (h : UpperFixed L) :
    exp (stripPeriod L) = L⁻¹ := by
  rw [stripPeriod_eq, exp_sub, exp_two_pi_mul_I, h.fixed, one_div]

/-- Near the far left of the strip, an analytic correction of its coordinate
conjugates the seam identification to translation by `stripPeriod L`. -/
theorem UpperFixed.strip_linearization {L : ℂ} (h : UpperFixed L) :
    ∃ (g : ℂ → ℂ) (c : ℝ), AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      ∀ x : ℝ, x < c → let Z := fun u : ℂ => u + g (exp u);
        ∀ᶠ z in 𝓝 (x : ℂ),
          Z (z + (stripWidth L : ℂ) * I) = Z (seamC L.im z) + stripPeriod L := by
  obtain ⟨χ, hχ, hχ₀, hχ₁, hSch⟩ := exists_koenigs h.fixed h.one_lt h.pos h.lt
  obtain ⟨g, c₀, c₁, hg, hg₀, hc₀, hnormal⟩ := stripBase_normal_form h.pos hχ hχ₀ hχ₁
  obtain ⟨c₂, hSch'⟩ := exists_stripBase_re_cutoff hSch
  have hgSmall : ∀ᶠ t in 𝓝 (0 : ℂ), ‖g t‖ < Real.pi / 4 :=
    hg.continuousAt.norm.tendsto.eventually (gt_mem_nhds (by simp [hg₀, Real.pi_pos]))
  obtain ⟨c₃, hc₃⟩ := exists_exp_re_cutoff hgSmall
  let a := min c₁ (min c₂ c₃)
  have ha₁ : a ≤ c₁ := min_le_left _ _
  have ha₂ : a ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have ha₃ : a ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨d, hd⟩ := eventually_atBot.mp
    (h.seamT_sub_tendsto.eventually (gt_mem_nhds (lt_add_one L.re)))
  let c := min (min d a) (a - (L.re + 1))
  refine ⟨g, c, hg, hg₀, fun x hx => ?_⟩
  let Z (u : ℂ) := u + g (exp u)
  let J (z : ℂ) := z + (stripWidth L : ℂ) * I
  let E := seamC L.im
  have hxa : x < a := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hxd : x ≤ d := hx.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hExa : (E (x : ℂ)).re < a := by
    simp only [E, h.seamC_ofReal, ofReal_re]
    have hT := hd x hxd
    have hc : x < a - (L.re + 1) := hx.trans_le (min_le_right _ _)
    change seamT L.im x - x < L.re + 1 at hT
    linarith
  have hJa : ∀ᶠ z in 𝓝 (x : ℂ), (J z).re < a := by
    have hcont : Continuous (fun z => (J z).re) := continuous_re.comp (continuous_id.add continuous_const)
    apply hcont.continuousAt.eventually (gt_mem_nhds ?_)
    simpa [J, Complex.mul_re] using hxa
  have hEa : ∀ᶠ z in 𝓝 (x : ℂ), (E z).re < a :=
    (continuous_re.continuousAt.comp (h.seamC_analyticAt x).continuousAt).eventually (gt_mem_nhds hExa)
  have hzIm : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), |z.im| < Real.pi / 4 :=
    continuous_im.continuousAt.abs.eventually (gt_mem_nhds (by simp [Real.pi_pos]))
  have hEIm : ∀ᶠ z in 𝓝 (x : ℂ), |(E z).im| < Real.pi / 4 :=
    (continuous_im.continuousAt.comp (h.seamC_analyticAt x).continuousAt).abs.eventually
      (gt_mem_nhds (by simp [h.seamC_ofReal, Real.pi_pos]))
  have hLne : L ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h.one_lt)
  change ∀ᶠ z in 𝓝 (x : ℂ), Z (J z) = Z (E z) + stripPeriod L
  filter_upwards [h.stripPoint_exp_seam x, hJa, hEa, hzIm, hEIm] with z hsep hzJ hzE hzI hEI
  have hsep' : exp (stripBase L (J z)) = stripBase L (E z) := by
    change exp (stripBase L (z + (stripWidth L : ℂ) * I)) = _
    rw [stripBase_add_width]
    exact hsep
  have hrel := hSch' (J z) (hzJ.trans_le ha₂)
  rw [hsep', hnormal _ (hzE.trans_le ha₁), hnormal _ (hzJ.trans_le ha₁)] at hrel
  change c₀ * exp (Z (E z)) = L * (c₀ * exp (Z (J z))) at hrel
  have heq : exp (Z (E z) + stripPeriod L) = exp (Z (J z)) := by
    rw [exp_add, h.exp_stripPeriod]
    apply mul_left_cancel₀ hc₀
    calc
      _ = L⁻¹ * (c₀ * exp (Z (E z))) := by ring
      _ = _ := by rw [hrel, ← mul_assoc, inv_mul_cancel₀ hLne, one_mul]
  let Δ := Z (J z) - (Z (E z) + stripPeriod L)
  have hΔ : exp Δ = 1 := by
    rw [show Δ = Z (J z) - (Z (E z) + stripPeriod L) from rfl, exp_sub, heq, div_self (exp_ne_zero _)]
  have hGI₁ := (abs_im_le_norm _).trans_lt (hc₃ (J z) (hzJ.trans_le ha₃))
  have hGI₂ := (abs_im_le_norm _).trans_lt (hc₃ (E z) (hzE.trans_le ha₃))
  have hIm : Δ.im = z.im - (E z).im + (g (exp (J z))).im - (g (exp (E z))).im := by
    simp [Δ, Z, J, stripPeriod, Complex.mul_im]
    ring
  have hlo : -Real.pi < Δ.im := by
    rw [hIm]
    linarith [abs_lt.mp hzI, abs_lt.mp hEI, abs_lt.mp hGI₁, abs_lt.mp hGI₂]
  have hhi : Δ.im ≤ Real.pi := by
    rw [hIm]
    linarith [abs_lt.mp hzI, abs_lt.mp hEI, abs_lt.mp hGI₁, abs_lt.mp hGI₂]
  have hlog := log_exp hlo hhi
  rw [hΔ, log_one] at hlog
  exact sub_eq_zero.mp hlog.symm

end

end FiniteJulia
