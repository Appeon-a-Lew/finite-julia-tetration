import FiniteJulia.Tip.EdgePeak
import FiniteJulia.Tip.EdgeVanishing

/-! Reduction of the weighted bound to exclusion of peaks at the upper tip. -/

open Complex Filter Finset Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia

/-- Both weighted components vanish when normalized circle points converge
to the upper welding tip. -/
def UpperTipVanishes (δ : ℝ) (Z X Y : ℂ → ℂ) : Prop :=
  ∀ (l : Ultrafilter ℕ) (n : ℕ → ℕ) (B : ℕ → ℝ),
    EdgeNormalization l δ Z X Y n B → Tendsto n (l : Filter ℕ) atTop →
    ∀ w : ℕ → ℂ, (∀ᶠ i in (l : Filter ℕ), ‖w i‖ = 1) →
      Tendsto w (l : Filter ℕ) (𝓝 (weldingUnit δ)) →
      Tendsto (fun i => ‖edgePoly δ (w i)‖ *
        ‖juliaEval (n i) (X (w i)) / (B i : ℂ)‖ ^ 2) (l : Filter ℕ) (𝓝 0) ∧
      Tendsto (fun i => ‖edgePoly δ (w i)‖ *
        ‖juliaEval (n i) (exp (X (w i))) / (B i : ℂ)‖ ^ 2) (l : Filter ℕ) (𝓝 0)

private theorem juliaEval_conj (n : ℕ) (z : ℂ) : juliaEval n (conj z) = conj (juliaEval n z) := by
  rw [juliaEval, juliaEval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1), map_sum]
  apply sum_congr rfl
  intro k _
  obtain ⟨q, hq⟩ := juliaPoly_rational n k
  simp only [hq, map_mul, map_pow, map_ratCast]

private theorem edgePoly_conj (δ : ℝ) (z : ℂ) : edgePoly δ (conj z) = conj (edgePoly δ z) := by
  simp only [edgePoly, map_mul, map_sub, conj_conj]
  exact mul_comm _ _

private theorem weighted_regular_vanishing {l : Ultrafilter ℕ} {δ : ℝ} {Z X Y : ℂ → ℂ}
    {n : ℕ → ℕ} {B : ℕ → ℝ} (h : EdgeNormalization l δ Z X Y n B) {b : ℂ}
    (hb : ‖b‖ = 1) (hb₁ : b ≠ weldingUnit δ) (hb₂ : b ≠ conj (weldingUnit δ))
    {w : ℕ → ℂ} (hw : Tendsto w (l : Filter ℕ) (𝓝 b))
    (hw₁ : ∀ᶠ i in (l : Filter ℕ), ‖w i‖ = 1) :
    Tendsto (fun i => ‖edgePoly δ (w i)‖ *
      ‖juliaEval (n i) (X (w i)) / (B i : ℂ)‖ ^ 2) (l : Filter ℕ) (𝓝 0) ∧
    Tendsto (fun i => ‖edgePoly δ (w i)‖ *
      ‖juliaEval (n i) (exp (X (w i))) / (B i : ℂ)‖ ^ 2) (l : Filter ℕ) (𝓝 0) := by
  let p (i : ℕ) (z : ℂ) := juliaEval (n i) z / (B i : ℂ)
  have hY := h.regular_peak hb hb₁ hb₂ hw hw₁
  have hX : ContinuousAt X b := (h.regular.xin b hb.le hb₁ hb₂).1.continuousAt
  have hcore {T : ℂ → ℂ} (hT : ContinuousAt T b) (ht : T b ∈ liveCore X) :
      Tendsto (fun i => p i (T (w i))) (l : Filter ℕ) (𝓝 0) := by
    obtain ⟨hg, he⟩ := h.vanishes (T b) ht
    have hf := hg.tendsto (hT.tendsto.comp hw)
    have hv : germLim l p (T b) = 0 := he.limUnder_eq
    rw [hv] at hf
    exact hf
  have hmatch {T : ℂ → ℂ} (hT : ∀ᶠ z in 𝓝 b, 1 ≤ ‖z‖ → Y z = T z) :
      Tendsto (fun i => p i (T (w i))) (l : Filter ℕ) (𝓝 0) := by
    apply hY.congr'
    filter_upwards [hw.eventually hT, hw₁] with i hi hi'
    exact congrArg (p i) (hi hi'.ge)
  have hweight {T : ℂ → ℂ} (hT : Tendsto (fun i => p i (T (w i))) (l : Filter ℕ) (𝓝 0)) :
      Tendsto (fun i => ‖edgePoly δ (w i)‖ * ‖p i (T (w i))‖ ^ 2) (l : Filter ℕ) (𝓝 0) := by
    have ha : Tendsto (fun i => ‖edgePoly δ (w i)‖) (l : Filter ℕ) (𝓝 ‖edgePoly δ b‖) :=
      ((analyticAt_edgePoly δ b).continuousAt.tendsto.comp hw).norm
    have hb : Tendsto (fun i => ‖p i (T (w i))‖ ^ 2) (l : Filter ℕ) (𝓝 0) := by
      simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hT.norm.pow 2
    simpa only [mul_zero] using ha.mul hb
  rcases (h.contact b hb hb₁ hb₂).2 with ⟨hm, hc⟩ | ⟨hm, hc⟩
  · exact ⟨hweight (T := X) (hmatch (T := X) hm),
      hweight (T := fun z => exp (X z)) (hcore (T := fun z => exp (X z)) hX.cexp hc)⟩
  · exact ⟨hweight (T := X) (hcore (T := X) hX hc),
      hweight (T := fun z => exp (X z)) (hmatch (T := fun z => exp (X z)) hm)⟩

private theorem weighted_lower_tip_vanishing {δ : ℝ} {Z X Y : ℂ → ℂ}
    (ht : UpperTipVanishes δ Z X Y) {l : Ultrafilter ℕ} {n : ℕ → ℕ} {B : ℕ → ℝ}
    (h : EdgeNormalization l δ Z X Y n B) (hn : Tendsto n (l : Filter ℕ) atTop)
    {w : ℕ → ℂ} (hw : Tendsto w (l : Filter ℕ) (𝓝 (conj (weldingUnit δ))))
    (hw₁ : ∀ᶠ i in (l : Filter ℕ), ‖w i‖ = 1) :
    Tendsto (fun i => ‖edgePoly δ (w i)‖ *
      ‖juliaEval (n i) (X (w i)) / (B i : ℂ)‖ ^ 2) (l : Filter ℕ) (𝓝 0) ∧
    Tendsto (fun i => ‖edgePoly δ (w i)‖ *
      ‖juliaEval (n i) (exp (X (w i))) / (B i : ℂ)‖ ^ 2) (l : Filter ℕ) (𝓝 0) := by
  let v (i : ℕ) := conj (w i)
  have hv : Tendsto v (l : Filter ℕ) (𝓝 (weldingUnit δ)) := by
    simpa only [v, Function.comp_apply, conj_conj] using continuous_conj.continuousAt.tendsto.comp hw
  have hv₁ : ∀ᶠ i in (l : Filter ℕ), ‖v i‖ = 1 :=
    hw₁.mono (fun _ hi => (norm_conj _).trans hi)
  obtain ⟨hx, he⟩ := ht l n B h hn v hv₁ hv
  constructor
  · apply hx.congr'
    filter_upwards [hw₁] with i hi
    change ‖edgePoly δ (conj (w i))‖ * ‖juliaEval (n i) (X (conj (w i))) / (B i : ℂ)‖ ^ 2 = _
    rw [edgePoly_conj, norm_conj, h.charts.xs _ hi.le, juliaEval_conj, norm_div, norm_conj, norm_div]
  · apply he.congr'
    filter_upwards [hw₁] with i hi
    change ‖edgePoly δ (conj (w i))‖ *
      ‖juliaEval (n i) (exp (X (conj (w i)))) / (B i : ℂ)‖ ^ 2 = _
    rw [edgePoly_conj, norm_conj, h.charts.xs _ hi.le, exp_conj, juliaEval_conj, norm_div, norm_conj, norm_div]

private theorem exists_weighted_peak (δ : ℝ) {X : ℂ → ℂ}
    (hX : DiffContOnCl ℂ X (ball 0 1)) (n : ℕ) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
      let M := max (‖edgePoly δ v‖ * ‖juliaEval n (X v)‖ ^ 2)
        (‖edgePoly δ v‖ * ‖juliaEval n (exp (X v))‖ ^ 2)
      ‖edgePoly δ w‖ * ‖juliaEval n (X w)‖ ^ 2 ≤ M ∧
      ‖edgePoly δ w‖ * ‖juliaEval n (exp (X w))‖ ^ 2 ≤ M := by
  let A (w : ℂ) := edgePoly δ w * juliaEval n (X w) ^ 2
  let E (w : ℂ) := edgePoly δ w * juliaEval n (exp (X w)) ^ 2
  have hE : DiffContOnCl ℂ (exp ∘ X) (ball 0 1) := differentiable_exp.comp_diffContOnCl hX
  have hP : Differentiable ℂ (juliaEval n) := (juliaPoly n).differentiable
  have hEd : Differentiable ℂ (edgePoly δ) := fun w => (analyticAt_edgePoly δ w).differentiableAt
  have ha := hP.comp_diffContOnCl hX
  have he := hP.comp_diffContOnCl hE
  have hA' : DiffContOnCl ℂ A (ball 0 1) :=
    DiffContOnCl.mk_ball (hEd.differentiableOn.mul (ha.differentiableOn.pow 2))
      (hEd.continuous.continuousOn.mul (ha.continuousOn_ball.pow 2))
  have hE' : DiffContOnCl ℂ E (ball 0 1) :=
    DiffContOnCl.mk_ball (hEd.differentiableOn.mul (he.differentiableOn.pow 2))
      (hEd.continuous.continuousOn.mul (he.continuousOn_ball.pow 2))
  let W (w : ℂ) := max ‖A w‖ ‖E w‖
  have hpair : ContinuousOn (fun w => (‖A w‖, ‖E w‖)) (closedBall (0 : ℂ) 1) :=
    hA'.continuousOn_ball.norm.prodMk hE'.continuousOn_ball.norm
  have hW : ContinuousOn W (sphere (0 : ℂ) 1) :=
    (continuous_max.comp_continuousOn hpair).mono sphere_subset_closedBall
  have hne : (sphere (0 : ℂ) 1).Nonempty := ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩
  obtain ⟨v, hv, hv'⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hne hW
  refine ⟨v, mem_sphere_zero_iff_norm.mp hv, fun w hw => ?_⟩
  have hcl : w ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr hw
  have h₁ : ‖A w‖ ≤ W v :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hA' (fun z hz =>
      (le_max_left _ _).trans (hv' (frontier_ball_subset_sphere hz))) hcl
  have h₂ : ‖E w‖ ≤ W v :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hE' (fun z hz =>
      (le_max_right _ _).trans (hv' (frontier_ball_subset_sphere hz))) hcl
  have hboth : ‖A w‖ ≤ W v ∧ ‖E w‖ ≤ W v := ⟨h₁, h₂⟩
  simpa only [A, E, W, norm_mul, norm_pow] using hboth

private theorem normalized_weight (a : ℝ) (z : ℂ) {B : ℝ} (hB : 0 ≤ B) :
    a * ‖z / (B : ℂ)‖ ^ 2 = (a * ‖z‖ ^ 2) / B ^ 2 := by
  rw [norm_div, Complex.norm_of_nonneg hB, div_pow, mul_div_assoc]

/-- Excluding upper-tip peaks suffices for a single weighted bound for all
degrees on both chart images of the closed unit disk. -/
theorem uniform_edge_bound_of_tip_vanishing {δ : ℝ} {Z X Y : ℂ → ℂ}
    (hX : LiftedCharts δ Z X Y) (hR : RegularLift δ X Y)
    (hcontact : ∀ w : ℂ, ‖w‖ = 1 → w ≠ weldingUnit δ → w ≠ conj (weldingUnit δ) →
      ChartContact (liveCore X) X Y w)
    (hTip : UpperTipVanishes δ Z X Y) :
    ∃ B : ℝ, 0 < B ∧ ∀ n w, ‖w‖ ≤ 1 →
      ‖edgePoly δ w‖ * ‖juliaEval n (X w) / (B : ℂ)‖ ^ 2 ≤ 1 ∧
      ‖edgePoly δ w‖ * ‖juliaEval n (exp (X w)) / (B : ℂ)‖ ^ 2 ≤ 1 := by
  classical
  choose v hv hmax using fun n => exists_weighted_peak δ hX.inside n
  let A (n : ℕ) (w : ℂ) := ‖edgePoly δ w‖ * ‖juliaEval n (X w)‖ ^ 2
  let E (n : ℕ) (w : ℂ) := ‖edgePoly δ w‖ * ‖juliaEval n (exp (X w))‖ ^ 2
  let M (n : ℕ) := max (A n (v n)) (E n (v n))
  have hM (n : ℕ) : 0 ≤ M n := (by dsimp [A]; positivity : 0 ≤ A n (v n)).trans (le_max_left _ _)
  by_cases hbd : ∃ C : ℝ, ∀ n, M n ≤ C
  · obtain ⟨C, hC⟩ := hbd
    let W := max C 1
    have hW : 0 < W := zero_lt_one.trans_le (le_max_right _ _)
    refine ⟨Real.sqrt W, Real.sqrt_pos.mpr hW, fun n w hw => ?_⟩
    have h₁ : A n w ≤ W := ((hmax n w hw).1.trans (hC n)).trans (le_max_left _ _)
    have h₂ : E n w ≤ W := ((hmax n w hw).2.trans (hC n)).trans (le_max_left _ _)
    rw [normalized_weight _ _ (Real.sqrt_nonneg _), normalized_weight _ _ (Real.sqrt_nonneg _),
      Real.sq_sqrt hW.le, div_le_one hW, div_le_one hW]
    exact ⟨h₁, h₂⟩
  push_neg at hbd
  let cutoff (i : ℕ) := (∑ k ∈ range (i + 1), M k) + ((i : ℝ) + 1)^2
  choose n hn using fun i => hbd (cutoff i)
  have hn' (i : ℕ) : i ≤ n i := by
    by_contra! hni
    have hs : M (n i) ≤ ∑ k ∈ range (i + 1), M k :=
      single_le_sum (fun k _ => hM k) (mem_range.mpr (by omega))
    have hcut : (∑ k ∈ range (i + 1), M k) ≤ cutoff i :=
      le_add_of_nonneg_right (sq_nonneg _)
    exact (hn i).not_ge (hs.trans hcut)
  let B (i : ℕ) := Real.sqrt (M (n i))
  have hBpos (i : ℕ) : 0 < B i := by
    have hc : 0 < cutoff i := add_pos_of_nonneg_of_pos (sum_nonneg (fun k _ => hM k)) (by positivity)
    exact Real.sqrt_pos.mpr (hc.trans (hn i))
  have hBi (i : ℕ) : (i : ℝ) ≤ B i := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) (hM _)).mpr
    have hh : ((i : ℝ) + 1)^2 ≤ cutoff i := le_add_of_nonneg_left (sum_nonneg (fun k _ => hM k))
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) 2).trans
      (hh.trans (hn i).le)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hlt : Tendsto (fun i : ℕ => i) (l : Filter ℕ) atTop :=
    (tendsto_id (x := (atTop : Filter ℕ))).mono_left (Ultrafilter.of_le _)
  have hnl : Tendsto n (l : Filter ℕ) atTop := tendsto_atTop_mono hn' hlt
  have hBl : Tendsto B (l : Filter ℕ) atTop :=
    tendsto_atTop_mono hBi (tendsto_natCast_atTop_atTop.comp hlt)
  have hBsq (i : ℕ) : (B i)^2 = M (n i) := Real.sq_sqrt (hM _)
  have hweight (i : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (X w) / (B i : ℂ)‖ ^ 2 ≤ 1 ∧
      ‖edgePoly δ w‖ * ‖juliaEval (n i) (exp (X w)) / (B i : ℂ)‖ ^ 2 ≤ 1 := by
    rw [normalized_weight _ _ (hBpos i).le, normalized_weight _ _ (hBpos i).le,
      div_le_one (sq_pos_of_pos (hBpos i)), div_le_one (sq_pos_of_pos (hBpos i)), hBsq]
    exact hmax (n i) w hw
  have hNorm := edge_normalization_of_weight hX hR hcontact hnl hBl hweight
  let w (i : ℕ) := v (n i)
  have hwl : ∀ᶠ i in (l : Filter ℕ), ‖w i‖ = 1 := Eventually.of_forall fun i => hv (n i)
  have hmap : sphere (0 : ℂ) 1 ∈ l.map w :=
    Ultrafilter.mem_map.mpr (hwl.mono (fun _ hi => mem_sphere_zero_iff_norm.mpr hi))
  obtain ⟨b, hb, hconv⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds' (l.map w) hmap
  have hconv' : Tendsto w (l : Filter ℕ) (𝓝 b) := hconv
  let A' (i : ℕ) := ‖edgePoly δ (w i)‖ * ‖juliaEval (n i) (X (w i)) / (B i : ℂ)‖ ^ 2
  let E' (i : ℕ) := ‖edgePoly δ (w i)‖ * ‖juliaEval (n i) (exp (X (w i))) / (B i : ℂ)‖ ^ 2
  have hpeak (i : ℕ) : max (A' i) (E' i) = 1 := by
    dsimp only [A', E']
    rw [normalized_weight _ _ (hBpos i).le, normalized_weight _ _ (hBpos i).le,
      max_div_div_right (sq_nonneg _)]
    change M (n i) / (B i)^2 = 1
    rw [← hBsq, div_self (sq_pos_of_pos (hBpos i)).ne']
  have hvan : Tendsto A' (l : Filter ℕ) (𝓝 0) ∧ Tendsto E' (l : Filter ℕ) (𝓝 0) := by
    by_cases hbu : b = weldingUnit δ
    · exact hTip l n B hNorm hnl w hwl (hbu ▸ hconv')
    by_cases hbv : b = conj (weldingUnit δ)
    · exact weighted_lower_tip_vanishing hTip hNorm hnl (hbv ▸ hconv') hwl
    exact weighted_regular_vanishing hNorm (mem_sphere_zero_iff_norm.mp hb) hbu hbv hconv' hwl
  have ht := hvan.1.max hvan.2
  rw [max_self] at ht
  exact (zero_ne_one (tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun i => (hpeak i).symm))))).elim

end FiniteJulia
