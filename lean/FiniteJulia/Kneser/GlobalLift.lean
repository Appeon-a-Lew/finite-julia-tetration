import FiniteJulia.Kneser.UpperMaps
import FiniteJulia.Kneser.GlobalKoenigs

/-! An analytic logarithm of the normalized global Koenigs function
and the branch of log(z − L) continuous on the open norm disk. -/
open Complex Set Filter Metric Topology
open scoped Real
namespace FiniteJulia
noncomputable section
variable {L x z : ℂ} {f g χ : ℂ → ℂ}

lemma eqOn_of_exp_eq {D : Set ℂ} (ho : IsOpen D) (hc : IsPreconnected D)
    (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D)
    (hx : x ∈ D) (he : f x = g x) (h : ∀ z ∈ D, exp (f z) = exp (g z)) :
    EqOn f g D := by
  have hh : ContinuousAt (fun t => (f t - g t).im) x :=
    continuous_im.continuousAt.comp ((hf x hx).continuousAt.sub (hg x hx).continuousAt)
  have he₀ : (f x - g x).im ∈ Ioo (-π) π := by
    simpa [he] using (show (0 : ℝ) ∈ Ioo (-π) π from ⟨by linarith [Real.pi_pos],Real.pi_pos⟩)
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg hc hx
  filter_upwards [ho.eventually_mem hx,hh.eventually (isOpen_Ioo.eventually_mem he₀)] with y hy h₁
  apply sub_eq_zero.mp
  have hh' := log_exp h₁.1 h₁.2.le
  rw [exp_eq_exp_iff_exp_sub_eq_one.mp (h y hy),log_one] at hh'
  exact hh'.symm

lemma UpperFixed.ne_zero' (h : UpperFixed L) : L ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans h.one_lt))

private lemma slit_of_upper (hz : z ∈ upperPlane) : z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (ne_of_gt (show 0 < z.im from hz)))

theorem UpperFixed.exists_angularLift (h : UpperFixed L) :
    ∃ χ g : ℂ → ℂ, AngularLift L χ g ∧ AnalyticOnNhd ℂ g upperPlane := by
  obtain ⟨χ,hχ,_,hi,h₀,h₁,hstep⟩ := h.exists_global_koenigs
  have hL : L ∈ upperPlane := h.pos
  have hne (z : ℂ) (hz : z ∈ upperPlane) : dslope χ L z ≠ 0 := by
    by_cases he : z = L
    · simp [he,h₁]
    · intro hzero
      have hs := sub_smul_dslope χ L z
      rw [hzero,smul_zero] at hs
      exact he (hi hz hL (sub_eq_zero.mp hs.symm))
  obtain ⟨g,hg,heg⟩ := exists_analytic_log_upperPlane
    (fun z hz => analyticAt_dslope (hχ z hz) L) hne
  have factor (z : ℂ) (hz : z ∈ upperPlane) : exp (g z) * (z - L) = χ z := by
    rw [heg z hz,mul_comm]
    simpa only [h₀,sub_zero,smul_eq_mul] using sub_smul_dslope χ L z
  refine ⟨χ,g,⟨h,hi,?_,factor⟩,hg⟩
  have hs (z : ℂ) (hz : z ∈ upperPlane) : dslope log L z ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inr (h.log_slope_im_neg hz).ne)
  have hleft : AnalyticOnNhd ℂ (fun z => g (log z)) upperPlane :=
    fun _ hz => (hg _ (log_mapsTo_upperPlane hz)).comp' (analyticAt_clog (slit_of_upper hz))
  have hright : AnalyticOnNhd ℂ (fun z => g z - L - log (dslope log L z)) upperPlane :=
    fun z hz => ((hg z hz).sub analyticAt_const).sub
      ((analyticAt_dslope (analyticAt_clog (slit_of_upper hz)) L).clog (hs z hz))
  have he₀ : g (log L) = g L - L - log (dslope log L L) := by
    rw [h.log_fixed,dslope_same,(Complex.hasDerivAt_log (slit_of_upper hL)).deriv]
    have he : log L⁻¹ = -L := by
      have hE : exp (-L) = L⁻¹ := by rw [exp_neg,h.fixed]
      rw [← hE,log_exp] <;> simp only [neg_im] <;> linarith [h.pos,h.lt,Real.pi_pos]
    rw [he]
    ring
  refine fun z hz => eqOn_of_exp_eq isOpen_upperPlane upperPlane_convex.isPreconnected
    hleft hright hL he₀ ?_ hz
  intro w hw
  by_cases hwL : w = L
  · exact hwL.symm ▸ congrArg exp he₀
  have hu := slitPlane_ne_zero (hs w hw)
  have hr : (w - L) * dslope log L w = log w - L := by
    simpa only [smul_eq_mul,h.log_fixed] using sub_smul_dslope log L w
  rw [exp_sub,exp_sub,h.fixed,exp_log hu,eq_div_iff hu,eq_div_iff h.ne_zero']
  apply mul_right_cancel₀ (sub_ne_zero.mpr hwL)
  calc
    _ = L * (exp (g (log w)) * (log w - L)) := by rw [← hr]; ring
    _ = _ := by rw [factor _ (log_mapsTo_upperPlane hw),factor w hw,← hstep w hw]

def displacementLog (L z : ℂ) : ℂ := log ((z - L) / (-L)) + log (-L)

private lemma ratio_re_pos (h : UpperFixed L) (hz : z ∈ disk L) :
    0 < ((z - L) / (-L)).re := by
  have he : (z - L) / (-L) = 1 - z / L := by field_simp [h.ne_zero']; ring
  have hrat : ‖z / L‖ < 1 := by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr h.ne_zero')]
    exact hz
  rw [he,sub_re,one_re]
  exact sub_pos.mpr ((re_le_norm _).trans_lt hrat)

lemma UpperFixed.displacement_exp (h : UpperFixed L) (hz : z ∈ disk L) :
    exp (displacementLog L z) = z - L := by
  have hr := slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inl (ratio_re_pos h hz)))
  have hn := neg_ne_zero.mpr h.ne_zero'
  rw [displacementLog,exp_add,exp_log hr,exp_log hn,div_mul_cancel₀ _ hn]

lemma UpperFixed.displacement_hol (h : UpperFixed L) (hz : z ∈ disk L) :
    AnalyticAt ℂ (displacementLog L) z := by
  have hd : AnalyticAt ℂ (fun t => (t - L) / (-L)) z :=
    (analyticAt_id.fun_sub analyticAt_const).fun_div analyticAt_const (neg_ne_zero.mpr h.ne_zero')
  exact (hd.clog (mem_slitPlane_iff.mpr (Or.inl (ratio_re_pos h hz)))).add analyticAt_const

lemma UpperFixed.displacement_im (h : UpperFixed L) (hz : z ∈ disk L) :
    |(displacementLog L z).im - (L.im - π)| < π / 2 := by
  have harg : L.arg = L.im := (log_im L).symm.trans (congrArg im h.log_fixed)
  rw [displacementLog,add_im,log_im (-L),arg_neg_eq_arg_sub_pi_of_im_pos h.pos,harg,
    add_sub_cancel_right,log_im]
  exact abs_arg_lt_pi_div_two_iff.mpr (Or.inl (ratio_re_pos h hz))

lemma UpperFixed.displacement_eq (h : UpperFixed L) (hz : z ∈ upperCap L) :
    displacementLog L z = log (z - L) := by
  have hr : 0 ≤ (z - L).re := sub_nonneg.mpr hz.2
  have b₁ := abs_lt.mp (h.displacement_im hz.1.1)
  have b₂ := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hr)
  have hn : z - L ≠ 0 := by rw [← h.displacement_exp hz.1.1]; exact exp_ne_zero _
  let v : ℂ := (π : ℂ) / 2 * I
  have hv : v.im = π / 2 := by simp [v,div_ofNat_im]
  apply add_right_cancel (b := v)
  apply exp_inj_of_neg_pi_lt_of_le_pi
  · rw [add_im,hv]; linarith [h.pos]
  · rw [add_im,hv]; linarith [h.lt,Real.pi_pos]
  · rw [add_im,hv,log_im]; linarith [Real.pi_pos]
  · rw [add_im,hv,log_im]; linarith
  · rw [exp_add,exp_add,h.displacement_exp hz.1.1,exp_log hn]


/-- No turn is lost in the logarithm of the divided difference.
The branch on the disk has total angular width π. -/
lemma UpperFixed.displacement_step (h : UpperFixed L) (hz : z ∈ upperLeft L) :
    displacementLog L z - displacementLog L (exp z) = log (dslope log L (exp z)) := by
  have hw := h.exp_upperDisk hz
  have he := h.displacement_exp hw.1
  have hne : exp z - L ≠ 0 := he ▸ exp_ne_zero _
  have heq : exp (displacementLog L z - displacementLog L (exp z)) = dslope log L (exp z) := by
    rw [exp_sub,h.displacement_exp hz.1.1,he,div_eq_iff hne,mul_comm]
    simpa only [smul_eq_mul,h.log_exp_disk hz.1.1,h.log_fixed] using
      (sub_smul_dslope log L (exp z)).symm
  have h₁ := abs_lt.mp (h.displacement_im hz.1.1)
  have h₂ := abs_lt.mp (h.displacement_im hw.1)
  rw [← heq,log_exp] <;> rw [sub_im] <;> linarith

def firstCylinder (L : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  liftedCylinder L g z (displacementLog L z)

theorem AngularLift.embedding (h : AngularLift L χ g) (hg : AnalyticOnNhd ℂ g upperPlane) :
    CapEmbedding L (firstCylinder L g) := by
  have hL := h.toUpperFixed
  refine ⟨⟨hL,?_,?_⟩,?_⟩
  · intro z hz
    exact (analyticAt_const.fun_mul ((hg z hz.2).fun_add (hL.displacement_hol hz.1))).cexp
  · intro z hz
    have hw := hL.exp_upperDisk hz
    have hh := h.step _ hw.2
    rw [hL.log_exp_disk hz.1.1,← hL.displacement_step hz] at hh
    have hval : g (exp z) + displacementLog L (exp z) = g z + displacementLog L z + L := by
      rw [hh]; ring
    unfold firstCylinder liftedCylinder stripExp
    rw [hval,mul_add,stripFrequency,div_mul_cancel₀ _ hL.ne_zero',exp_periodic]
  · intro z hz w hw he
    unfold firstCylinder at he
    rw [hL.displacement_eq hz,hL.displacement_eq hw] at he
    exact h.liftedCylinder_injOn_cap hz hw he

lemma map_nhds_of_analytic_regular (hf : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) :
    𝓝 (f z) ≤ map f (𝓝 z) := by
  rcases hf.eventually_constant_or_nhds_le_map_nhds with he|ho
  · have hx : f =ᶠ[𝓝 z] fun _ => f z := he
    exact (hd (hx.deriv_eq.trans (deriv_const _ _))).elim
  exact ho

private def highCylinder (L : ℂ) (g : ℂ → ℂ) (z : ℂ) :=
  liftedCylinder L g z (log (z - L) - 2 * (π : ℂ) * I)

private theorem high_injective (h : AngularLift L χ g) :
    InjOn (highCylinder L g) {z | π < z.im} := by
  have hu {x : ℂ} (hx : π < x.im) : x ∈ upperPlane := Real.pi_pos.trans hx
  have he {x : ℂ} (hx : π < x.im) :
      exp (log (x - L) - 2 * (π : ℂ) * I) = x - L := by
    have hn : x - L ≠ 0 := sub_ne_zero.mpr (by rintro rfl; linarith [h.lt,Real.pi_pos])
    rw [exp_sub,exp_log hn,exp_two_pi_mul_I,div_one]
  have eq {a b t s : ℂ} (ha : π < a.im) (hb : π < b.im)
      (hh : ∃ n : ℕ, (logLiftStep L)^[n] (a,t) = (b,s)) : a = b := by
    obtain ⟨n,hn⟩ := hh
    have hh' := congrArg Prod.fst hn
    rw [logLiftStep_iterate_fst] at hh'
    change log^[n] a = b at hh'
    cases n with
    | zero => exact hh'
    | succ n =>
      have hi := log_im_lt_pi_of_mem_upperPlane (log_mapsTo_upperPlane.iterate n (hu ha))
      rw [Function.iterate_succ_apply'] at hh'
      exact (not_lt_of_ge hb.le (hh' ▸ hi)).elim
  intro a ha b hb hab
  exact (h.liftedCylinder_eq_orbits (hu ha) (hu hb) (he ha) (he hb) hab).elim
    (eq ha hb) (fun h' => (eq hb ha h').symm)

/-- An entire open set of omitted values is obtained by taking a different
lift at points whose imaginary parts are above the range of the principal log. -/
theorem AngularLift.omitted_ball (h : AngularLift L χ g) (hg : AnalyticOnNhd ℂ g upperPlane) :
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ ∀ z ∈ upperDisk L, r ≤ ‖firstCylinder L g z - c‖ := by
  let p := ((π + 1 : ℝ) : ℂ) * I
  have hp : π < p.im := by simp [p]
  have ho : IsOpen {z : ℂ | π < z.im} := isOpen_lt continuous_const continuous_im
  have hne : p - L ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr
    (by rw [sub_im]; linarith [h.lt,Real.pi_pos]))
  have ha : AnalyticAt ℂ (highCylinder L g) p := by
    have ht : AnalyticAt ℂ (fun z => log (z - L)) p :=
      (analyticAt_id.fun_sub analyticAt_const).clog hne
    exact (analyticAt_const.fun_mul ((hg _ (Real.pi_pos.trans hp)).fun_add
      (ht.fun_sub analyticAt_const))).cexp
  have hd := deriv_ne_zero_of_analyticAt_injOn_nhds ha (ho.mem_nhds hp) (high_injective h)
  have hv := map_nhds_of_analytic_regular ha hd (Filter.image_mem_map (ho.mem_nhds hp))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨highCylinder L g p,r,hr,?_⟩
  intro z hz
  obtain ⟨w,hw,he⟩ := (h.embedding hg).toUpperMap.representative hz
  by_contra! hlt
  rw [← dist_eq_norm,← mem_ball] at hlt
  obtain ⟨v,hv,hev⟩ := hball hlt
  rw [← he,firstCylinder,h.toUpperFixed.displacement_eq hw] at hev
  exact h.shiftedLogCylinder_ne_cap hv hw.1 hw.2 hev

theorem UpperFixed.exists_bounded_embedding (h : UpperFixed L) :
    ∃ F : ℂ → ℂ, CapEmbedding L F ∧ ∀ z ∈ upperDisk L, ‖F z‖ < 1 := by
  obtain ⟨χ,g,hg,ha⟩ := h.exists_angularLift
  have hF := hg.embedding ha
  obtain ⟨c,r,hr,hb⟩ := hg.omitted_ball ha
  let F := firstCylinder L g
  let b := ((r / 2 : ℝ) : ℂ)
  have hb₀ : b ≠ 0 := ofReal_ne_zero.mpr (half_pos hr).ne'
  have hn (z : ℂ) (hz : z ∈ upperDisk L) : F z - c ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le (hb z hz))
  refine ⟨fun z => b / (F z - c), ⟨⟨h,?_,?_⟩,?_⟩,?_⟩
  · exact fun z hz => analyticAt_const.fun_div ((hF.hol _ hz).fun_sub analyticAt_const) (hn z hz)
  · intro z hz
    simp only [F,hF.per z hz]
  · intro z hz w hw heq
    change b / (F z - c) = b / (F w - c) at heq
    rw [div_eq_mul_inv,div_eq_mul_inv] at heq
    exact hF.single hz hw (sub_left_inj.mp (inv_injective (mul_left_cancel₀ hb₀ heq)))
  · intro z hz
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (hn z hz)),Complex.norm_of_nonneg (half_pos hr).le]
    exact (half_lt_self hr).trans_le (hb z hz)

end
end FiniteJulia
