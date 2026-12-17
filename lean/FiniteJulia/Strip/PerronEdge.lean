import FiniteJulia.Strip.PerronSolution

/-! Boundary regularity for the Perron construction at a straight edge.
A rational peak function gives local barriers without compactness of
the entire strip. -/

namespace FiniteJulia
open Metric Set Filter Topology
noncomputable section

private theorem left_peak (p : ℂ) (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℂ → ℝ, q p = a ∧ ∀ z : ℂ, z.re ≤ p.re →
      RealPartAt q z ∧ q z ≤ a ∧ (r ≤ dist z p → q z ≤ b) := by
  let c := Real.sqrt (1 + r^2)
  have hc : 1 < c := by
    unfold c
    simpa using Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_right 1 (sq_pos_of_pos hr))
  have hd : 0 < 1 - c⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hc)
  let k := max 0 (a - b) / (1 - c⁻¹)
  have hk : 0 ≤ k := div_nonneg (le_max_left _ _) hd.le
  let F (z : ℂ) := (a : ℂ) + (k : ℂ) * ((1 - (z - p))⁻¹ - 1)
  refine ⟨fun z => (F z).re, by simp [F], fun z hz => ?_⟩
  have hone : 1 ≤ ‖1 - (z - p)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re, Complex.one_re, Complex.sub_re]
    linarith
  have hn : 1 - (z - p) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hone)
  have ha : AnalyticAt ℂ F z :=
    analyticAt_const.fun_add (analyticAt_const.fun_mul
      (((analyticAt_const.fun_sub (analyticAt_id.fun_sub analyticAt_const)).fun_inv hn).fun_sub
        analyticAt_const))
  refine ⟨⟨F,ha,Eventually.of_forall fun _ => rfl⟩,?_⟩
  have hf : (F z).re = a + k * (((1 - (z - p))⁻¹).re - 1) := by
    simp [F, Complex.mul_re]
  have hu := Complex.re_le_norm ((1 - (z - p))⁻¹)
  rw [norm_inv] at hu
  dsimp only
  rw [hf]
  constructor
  · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hk
      (sub_nonpos.mpr (hu.trans (inv_le_one_of_one_le₀ hone))))
  intro hfar
  have hc' : c ≤ ‖1 - (z - p)‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩
    rw [dist_eq_norm] at hfar
    have hsq := pow_le_pow_left₀ hr.le hfar 2
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hsq
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left (hu.trans (inv_anti₀ (zero_lt_one.trans hc) hc')) hk
  have he : k * (1 - c⁻¹) = max 0 (a - b) := div_mul_cancel₀ _ hd.ne'
  linarith [le_max_right 0 (a - b)]

namespace PerronAtlas

variable {ι S : Type*} [TopologicalSpace S] {A : PerronAtlas ι S} {u : S → ℝ}

/-- A straight edge where the local expression of the ceiling is continuous
is regular. Only a neighborhood in this chart needs to be isolated from
other points of the surface. -/
theorem Minorant.edge (hu : A.Minorant u) {i : ι} {p : ℂ}
    (hleft : ∀ z ∈ A.domain i, z.re ≤ p.re)
    (hc : ContinuousWithinAt (A.offset i) (A.domain i) p)
    {b : ℝ} (hb : ∀ z ∈ A.domain i, b ≤ A.view i u z)
    {K : Set S} (hK : IsClosed K)
    (hs : ∀ᶠ z in 𝓝[A.domain i] p, A.point i z ∈ K)
    (hmem : ∀ j y, y ∈ A.domain j → A.point j y ∈ K → A.point j y ∈ A.point i '' A.domain i) :
    Tendsto (A.view i A.solution) (𝓝[A.domain i] p) (𝓝 (A.offset i p)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨a',haa,ha'⟩ := exists_between ha
    have hnear := (hc.tendsto.eventually (lt_mem_nhds ha')).and hs
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    obtain ⟨q,hq,hqp⟩ := left_peak p a' b hr
    let f (z : ℂ) := max (A.view i u z) (q z)
    have hqA (z : ℂ) (hz : z ∈ A.domain i) := hqp z (hleft z hz)
    have hfar (z : ℂ) (hz : z ∈ A.domain i) (hd : r ≤ dist z p) :
        f z = A.view i u z := max_eq_left (((hqA z hz).2.2 hd).trans (hb z hz))
    have hf : ContinuousOn f (A.domain i) := (hu.cont i).sup
      (fun z hz => (hqA z hz).1.continuousAt.continuousWithinAt)
    have hmax (z : ℂ) (hz : z ∈ A.domain i) : f z ≤ A.offset i z := by
      have h0 : A.view i u z ≤ A.offset i z := add_le_of_nonpos_left (hu.nonpos _)
      rcases lt_or_ge (dist z p) r with hd|hd
      · exact max_le h0 ((hqA z hz).2.1.trans (hsub ⟨mem_ball.mpr hd,hz⟩).1.le)
      · rw [hfar z hz hd]
        exact h0
    have hreg (z : ℂ) (hz : z ∈ A.domain i) (hl : A.view i u z < f z) : RealPartAt f z := by
      have hlt := (lt_max_iff.mp hl).resolve_left (lt_irrefl _)
      have hloc := (hu.cont i).continuousAt ((A.op i).mem_nhds hz)
      have hlt' := hloc.eventually_lt (hqA z hz).1.continuousAt hlt
      exact (hqA z hz).1.congr (hlt'.mono fun _ ht => (max_eq_right ht.le).symm)
    have hfix (z : ℂ) (hz : z ∈ A.domain i) (hn : A.point i z ∉ K) : f z = A.view i u z :=
      hfar z hz (le_of_not_gt fun hd => hn (hsub ⟨mem_ball.mpr hd,hz⟩).2)
    obtain ⟨v,hv,he⟩ := hu.replace hf (fun _ _ => le_max_left _ _) hmax hreg hK hfix hmem
    have hqnear := (hqp p le_rfl).1.continuousAt.tendsto.eventually
      (lt_mem_nhds (show a < q p by rwa [hq]))
    filter_upwards [hqnear.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with z hqz hz
    have hle : A.view i v z ≤ A.view i A.solution z :=
      add_le_add_right (hv.solution_bounds _).1 _
    rw [he hz] at hle
    exact hqz.trans_le ((le_max_right _ _).trans hle)
  · intro a ha
    filter_upwards [hc.tendsto.eventually (gt_mem_nhds ha)] with z hz
    exact lt_of_le_of_lt (add_le_of_nonpos_left (hu.solution_bounds _).2) hz

end PerronAtlas
end
end FiniteJulia
