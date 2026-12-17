import FiniteJulia.Estimates.InteriorGap
import FiniteJulia.Estimates.DiskEstimate

/-!
A scale-sensitive residual estimate. If the polynomial is bounded by
M times the inverse d-th power of the distance to the circle, shrinking
the domain by a point-dependent factor preserves the Schwarz decay and
costs exactly d powers of the distance to the nearer boundary.
-/
open Complex Filter Set Metric Topology Bornology
namespace FiniteJulia
noncomputable section

/-- An interior bound, allowing growth both with the degree and near the circle. -/
structure RadialBound (L : ℂ) (d : ℝ) (M : ℕ → ℝ) : Prop where
  order : 0 ≤ d
  nonneg : ∀ n, 0 ≤ M n
  eval : ∀ n : ℕ, 0 < n → ∀ z ∈ disk L,
    ‖juliaEval n z‖ ≤ M n / (‖L‖ - ‖z‖) ^ d

variable {L z : ℂ} {d : ℝ} {M : ℕ → ℝ}

private lemma exp_diff_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b - a ≤ Real.exp b - Real.exp a := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
  rw [← Real.exp_add, sub_add_cancel] at h
  nlinarith [Real.add_one_le_exp a]

private lemma scaled_gap (h : UpperFixed L) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hz : z ∈ closure (leftDomain L)) :
    (1 - r) * L.re ≤ ‖L‖ - ‖(r : ℂ) * z‖ ∧
      (1 - r) * L.re ≤ ‖L‖ - ‖exp ((r : ℂ) * z)‖ := by
  have hcl : closure (leftDomain L) ⊆ {z | ‖z‖ ≤ ‖L‖ ∧ z.re ≤ L.re} :=
    closure_minimal (fun _ h => ⟨h.1.le,h.2.le⟩)
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_re continuous_const))
  obtain ⟨hn,ha⟩ := hcl hz
  constructor
  · rw [norm_mul, Complex.norm_of_nonneg hr.le]
    nlinarith [mul_le_mul_of_nonneg_left (re_le_norm L) (sub_nonneg.mpr hr'.le)]
  · have he : Real.exp L.re = ‖L‖ := (norm_exp L).symm.trans (congrArg norm h.fixed)
    rw [← he,norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    calc
      _ = L.re - r * L.re := by ring
      _ ≤ Real.exp L.re - Real.exp (r * L.re) :=
        exp_diff_lower (mul_nonneg hr.le h.re_pos.le) (by nlinarith [h.re_pos])
      _ ≤ _ := sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha hr.le)) _

private lemma scaled_residual (h : UpperFixed L) (b : RadialBound L d M)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {n : ℕ} (hn : 0 < n) (hz : z ∈ closure (leftDomain L)) :
    ‖residual (juliaEval n) ((r : ℂ) * z)‖ ≤
      (1 + Real.exp ‖L‖) * (M n / ((1 - r) * L.re) ^ d) := by
  have hpos := mul_pos (sub_pos.mpr hr') h.re_pos
  obtain ⟨h₁,h₂⟩ := scaled_gap h hr hr' hz
  have point (w : ℂ) (hw : (1 - r) * L.re ≤ ‖L‖ - ‖w‖) :
      ‖juliaEval n w‖ ≤ M n / ((1 - r) * L.re) ^ d :=
    (b.eval n hn w (sub_pos.mp (hpos.trans_le hw))).trans
      (div_le_div_of_nonneg_left (b.nonneg n) (Real.rpow_pos_of_pos hpos _)
        (Real.rpow_le_rpow hpos.le hw b.order))
  have he : ‖exp (-((r : ℂ) * z))‖ ≤ Real.exp ‖L‖ := by
    rw [norm_exp, Real.exp_le_exp]
    apply (re_le_norm _).trans
    rw [norm_neg]
    linarith
  unfold residual
  apply (norm_sub_le _ _).trans
  rw [norm_mul, add_mul, one_mul, add_comm (M n / _)]
  exact add_le_add (mul_le_mul he (point _ h₂) (norm_nonneg _) (Real.exp_pos _).le) (point _ h₁)

private lemma scaled_schwarz (h : UpperFixed L) (b : RadialBound L d M)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {n : ℕ} (hn : 0 < n) (hz : z ∈ leftDomain L) :
    ‖residual (juliaEval n) ((r : ℂ) * z)‖ ≤
      (1 + Real.exp ‖L‖) * (M n / ((1 - r) * L.re) ^ d) * ‖sectorMap L z‖ ^ n := by
  obtain ⟨_,_,g,hg,hfactor⟩ := juliaPoly_system n
  have op : IsOpen (leftDomain L) :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_re continuous_const)
  have bd : IsBounded (leftDomain L) := isBounded_ball.subset fun _ hw =>
    mem_ball_zero_iff.mpr hw.1
  have hz₀ : (0 : ℂ) ∈ leftDomain L := by
    exact ⟨by simpa using zero_lt_one.trans h.one_lt,by simpa using h.re_pos⟩
  let f := fun t => residual (juliaEval n) ((r : ℂ) * t)
  have hf : Differentiable ℂ f := by unfold f residual juliaEval; fun_prop
  have hscale : DifferentiableAt ℂ (fun t : ℂ => (r : ℂ) * t) 0 := by fun_prop
  have haux : DifferentiableAt ℂ (fun t => (r : ℂ) ^ n * g ((r : ℂ) * t)) 0 :=
    ((show DifferentiableAt ℂ g ((r : ℂ) * (0 : ℂ)) by
      simpa only [mul_zero] using hg.differentiableAt).comp 0 hscale).const_mul _
  refine norm_le_mul_norm_pow_of_boundary (f := f) op bd hz₀ hf.diffContOnCl
    (sectorMap_diffContOnCl h.fixed h.re_pos h.pos h.lt) (sectorMap_zero h.re_pos)
    (sectorMap_deriv_ne_zero h.fixed h.re_pos h.pos h.lt)
    (fun _ => sectorMap_ne_zero h.fixed h.re_pos h.pos h.lt)
    (fun _ => sectorMap_norm_eq_one h.fixed h.re_pos h.pos h.lt) haux ?_
    (fun _ ht => scaled_residual h b hr hr' hn ht.1) hz
  have ht : Tendsto (fun t : ℂ => (r : ℂ) * t) (𝓝 0) (𝓝 0) := by
    simpa using hscale.continuousAt.tendsto
  filter_upwards [ht.eventually hfactor] with t htg
  change residual (juliaPoly n).eval ((r : ℂ) * t) = _
  rw [htg,mul_pow]
  ring


/-- The same dilation and exponential constant work at every degree. -/
theorem RadialBound.residual_decay (b : RadialBound L d M) (h : UpperFixed L) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 0 < n → ∀ z ∈ leftDomain L,
      ‖residual (juliaEval n) z‖ ≤
        B * M n / lensGap L z ^ d *
          Real.exp (-((1 - ‖sectorMap L z‖) / 2) * n) := by
  let q := L.re / (8 * ‖L‖)
  have hq : 0 < q := div_pos h.re_pos (mul_pos (by norm_num) (zero_lt_one.trans h.one_lt))
  refine ⟨(1 + Real.exp ‖L‖) / q ^ d, by positivity, ?_⟩
  intro n hn z hz
  obtain ⟨r,w,hr,hr',hw,he,hgap,hφ⟩ := h.interior_scale hz
  have hl := lensGap_pos hz
  have h₁ : q * lensGap L z ≤ (1 - r) * L.re := by
    have hm := mul_le_mul_of_nonneg_right hgap h.re_pos.le
    convert hm using 1
    unfold q
    ring
  have h₂ := scaled_schwarz h b hr hr' hn hw
  rw [he] at h₂
  have hp : ‖sectorMap L w‖ ^ n ≤ Real.exp (-((1 - ‖sectorMap L z‖) / 2) * n) := by
    have hh : ‖sectorMap L w‖ ≤ Real.exp (-((1 - ‖sectorMap L z‖) / 2)) :=
      (show ‖sectorMap L w‖ ≤ 1 - (1 - ‖sectorMap L z‖) / 2 by linarith).trans
        (Real.one_sub_le_exp_neg _)
    rw [mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hh _
  have hM := b.nonneg n
  apply h₂.trans
  apply mul_le_mul _ hp (by positivity) (by positivity)
  calc
    _ ≤ (1 + Real.exp ‖L‖) * (M n / (q * lensGap L z) ^ d) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hM (by positivity)
          (Real.rpow_le_rpow (by positivity) h₁ b.order)) (by positivity)
    _ = _ := by rw [Real.mul_rpow hq.le hl.le]; ring

/-- Exponential residual decay on neighborhoods strictly inside the left domain. -/
theorem RadialBound.local_decay (b : RadialBound L d M) (h : UpperFixed L) :
    ∀ x ∈ leftDomain L, ∃ S ∈ 𝓝 x, ∃ D c : ℝ, 0 ≤ D ∧ 0 < c ∧
      ∀ n : ℕ, 0 < n → ∀ z ∈ S, ‖residual (juliaEval n) z‖ ≤
        D * Real.exp (-c * n) * M n := by
  obtain ⟨B,hB,hdec⟩ := b.residual_decay h
  intro x hx
  have ho : IsOpen (leftDomain L) :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_re continuous_const)
  have hφ := ((sectorMap_diffContOnCl h.fixed h.re_pos h.pos h.lt).differentiableAt
    ho hx).continuousAt
  have hc : Continuous (lensGap L) := by unfold lensGap; fun_prop
  have hxg := lensGap_pos hx
  let c := (1 - ‖sectorMap L x‖) / 4
  have hcp : 0 < c := by
    unfold c
    linarith [sectorMap_norm_lt_one h.fixed h.re_pos h.pos h.lt hx]
  have ht : ∀ᶠ z in 𝓝 x, z ∈ leftDomain L ∧
      lensGap L x / 2 < lensGap L z ∧ c < (1 - ‖sectorMap L z‖) / 2 := by
    have hd : ContinuousAt (fun z => (1 - ‖sectorMap L z‖) / 2) x :=
      (continuousAt_const.sub hφ.norm).div_const _
    exact (ho.eventually_mem hx).and ((hc.continuousAt.eventually
      (lt_mem_nhds (half_lt_self hxg))).and (hd.eventually (lt_mem_nhds
        (show c < (1 - ‖sectorMap L x‖) / 2 by unfold c at *; linarith))))
  refine ⟨_,ht,B / (lensGap L x / 2) ^ d,c,by positivity,hcp,?_⟩
  intro n hn z hz
  obtain ⟨hz,hg,hc⟩ := hz
  have hM := b.nonneg n
  apply (hdec n hn z hz).trans
  rw [mul_right_comm (B / _),div_mul_eq_mul_div B _ (M n)]
  exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow (by positivity) hg.le b.order))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc.le) (by positivity)))
    (by positivity) (by positivity)

end
end FiniteJulia
