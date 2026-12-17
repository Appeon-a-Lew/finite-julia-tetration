import FiniteJulia.Welding.WeldingTrace

/-! Weighted bounds for the interior residual and exterior polynomial after
division by the common chart power. -/

open Bornology Complex Filter Finset Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia
noncomputable section

def edgePoly (δ : ℝ) (w : ℂ) : ℂ :=
  (w - weldingUnit δ) * (w - conj (weldingUnit δ))

def liveCore (X : ℂ → ℂ) : Set ℂ :=
  X '' ball (0 : ℂ) 1 ∪ (Complex.exp ∘ X) '' ball (0 : ℂ) 1

def edgeExterior (Y : ℂ → ℂ) (n : ℕ) (B : ℝ) (w : ℂ) : ℂ :=
  juliaEval n (Y w) / ((B : ℂ) * w ^ n)

private def edgeResidualRaw (X : ℂ → ℂ) (n : ℕ) (B : ℝ) (w : ℂ) : ℂ :=
  residual (fun z => juliaEval n z / (B : ℂ)) (X w) / w ^ n

/-- The quotient of the normalized residual, with its removable value at zero. -/
noncomputable def edgeResidual (X : ℂ → ℂ) (n : ℕ) (B : ℝ) : ℂ → ℂ :=
  Function.update (edgeResidualRaw X n B) 0 (limUnder (𝓝[≠] (0 : ℂ)) (edgeResidualRaw X n B))

theorem edgeResidual_eq {X : ℂ → ℂ} {n : ℕ} {B : ℝ} {w : ℂ} (hw : w ≠ 0) :
    edgeResidual X n B w = residual (fun z => juliaEval n z / (B : ℂ)) (X w) / w ^ n :=
  Function.update_of_ne hw _ _

theorem edgePoly_ne_zero {δ : ℝ} {w : ℂ}
    (hw : w ≠ weldingUnit δ) (hw' : w ≠ conj (weldingUnit δ)) : edgePoly δ w ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr hw) (sub_ne_zero.mpr hw')

theorem analyticAt_edgePoly (δ : ℝ) (w : ℂ) : AnalyticAt ℂ (edgePoly δ) w :=
  (analyticAt_id.fun_sub analyticAt_const).fun_mul (analyticAt_id.fun_sub analyticAt_const)

private theorem edgePoly_reciprocal (δ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    edgePoly δ w = w ^ 2 * edgePoly δ w⁻¹ := by
  let u := weldingUnit δ
  have hu : u * conj u = 1 := by
    rw [Complex.mul_conj', show ‖u‖ = 1 from weldingUnit_norm δ, Complex.ofReal_one, one_pow]
  have he (v : ℂ) : edgePoly δ v = v ^ 2 - (u + conj u) * v + 1 := by
    change (v - u) * (v - conj u) = _
    linear_combination hu
  have hw' := mul_inv_cancel₀ hw
  rw [he, he]
  calc
    _ = 1 - (u + conj u) * w + w ^ 2 := by ring
    _ = (w * w⁻¹)^2 - (u + conj u) * w * (w * w⁻¹) + w ^ 2 := by rw [hw', one_pow, mul_one]
    _ = _ := by ring

theorem edgeResidual_differentiableAt {X : ℂ → ℂ} {n : ℕ} {B : ℝ} {w : ℂ}
    (hX : DifferentiableAt ℂ X w) (hw : w ≠ 0) :
    DifferentiableAt ℂ (edgeResidual X n B) w := by
  have hp : Differentiable ℂ (residual (fun z => juliaEval n z / (B : ℂ))) := by
    unfold residual juliaEval
    fun_prop
  apply (((hp (X w)).comp w hX).fun_div (differentiableAt_id.pow n)
    (pow_ne_zero _ hw)).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hw] with z hz
  exact edgeResidual_eq hz

theorem edgeResidual_diffCont {X : ℂ → ℂ} (hX : DiffContOnCl ℂ X (ball 0 1))
    (hX₀ : X 0 = 0) (n : ℕ) (B : ℝ) :
    DiffContOnCl ℂ (edgeResidual X n B) (ball 0 1) := by
  obtain ⟨_, _, g, hg, heq⟩ := juliaPoly_system n
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hN := isOpen_ball.mem_nhds h0
  have hXdiff := hX.differentiableAt isOpen_ball h0
  let F (w : ℂ) := dslope X 0 w ^ n * g (X w) / (B : ℂ)
  have hFd : DifferentiableAt ℂ F 0 := by
    have hs := ((Complex.differentiableOn_dslope hN).mpr hX.differentiableOn).differentiableAt hN
    exact ((hs.pow n).mul ((hX₀ ▸ hg.differentiableAt).comp 0 hXdiff)).div_const _
  have hslope (w : ℂ) : w * dslope X 0 w = X w := by
    simpa only [sub_zero, smul_eq_mul, hX₀] using sub_smul_dslope X 0 w
  have hnear : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → edgeResidualRaw X n B w = F w := by
    have ht : Tendsto X (𝓝 0) (𝓝 0) := by simpa only [hX₀] using hXdiff.continuousAt.tendsto
    filter_upwards [ht.eventually heq] with w hw hw0
    have hlin : residual (fun z => juliaEval n z / (B : ℂ)) (X w) =
        residual (juliaPoly n).eval (X w) / (B : ℂ) := by
      rw [residual, residual, sub_div, mul_div_assoc]
      rfl
    rw [edgeResidualRaw, hlin, hw, show X w ^ n = w ^ n * dslope X 0 w ^ n by
      rw [← hslope w, mul_pow]]
    have hh : w ^ n ≠ 0 := pow_ne_zero _ hw0
    dsimp only [F]
    field_simp
  have hPunc : edgeResidualRaw X n B =ᶠ[𝓝[≠] (0 : ℂ)] F := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with w hw hw0
    exact hw hw0
  have hVal : limUnder (𝓝[≠] (0 : ℂ)) (edgeResidualRaw X n B) = F 0 :=
    ((hFd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hPunc.symm).limUnder_eq
  have hEd : DifferentiableAt ℂ (edgeResidual X n B) 0 := by
    apply hFd.congr_of_eventuallyEq
    filter_upwards [hnear] with w hw
    by_cases hw0 : w = 0
    · subst w
      simpa only [edgeResidual, Function.update_self] using hVal
    · exact (edgeResidual_eq hw0).trans (hw hw0)
  apply DiffContOnCl.mk_ball
  · intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hEd.differentiableWithinAt
    · exact (edgeResidual_differentiableAt (hX.differentiableAt isOpen_ball hw) hw0).differentiableWithinAt
  · intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hEd.continuousAt.continuousWithinAt
    · have hdiff : Differentiable ℂ (residual (fun z => juliaEval n z / (B : ℂ))) := by
        unfold residual juliaEval
        fun_prop
      have hc : ContinuousWithinAt (edgeResidualRaw X n B) (closedBall 0 1) w :=
        ((hdiff.continuous.continuousAt.comp_continuousWithinAt (hX.continuousOn_ball w hw)).div
          ((continuous_id.pow n).continuousAt.continuousWithinAt) (pow_ne_zero _ hw0))
      apply hc.congr_of_eventuallyEq _ (edgeResidual_eq hw0)
      have hnear0 : ∀ᶠ z : ℂ in 𝓝 w, z ≠ 0 := isOpen_ne.mem_nhds hw0
      filter_upwards [hnear0.filter_mono (nhdsWithin_le_nhds (s := closedBall (0 : ℂ) 1))]
        with z hz
      exact edgeResidual_eq hz

/-- The weighted residual quotient is uniformly bounded throughout the
closed disk whenever the two weighted chart evaluations are bounded there. -/
theorem edge_residual_bound {δ : ℝ} {X : ℂ → ℂ}
    (hX : DiffContOnCl ℂ X (ball 0 1)) (hX₀ : X 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (B : ℝ),
      (∀ w : ℂ, ‖w‖ ≤ 1 →
        ‖edgePoly δ w‖ * ‖juliaEval n (X w) / (B : ℂ)‖ ^ 2 ≤ 1 ∧
        ‖edgePoly δ w‖ * ‖juliaEval n (exp (X w)) / (B : ℂ)‖ ^ 2 ≤ 1) →
      ∀ w : ℂ, ‖w‖ ≤ 1 → ‖edgePoly δ w‖ * ‖edgeResidual X n B w‖ ^ 2 ≤ C := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_exp.continuousOn.comp hX.continuousOn_ball.neg (mapsTo_univ _ _))
  let C := 2 * (A ^ 2 + 1)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0 (mem_closedBall_self zero_le_one))
  refine ⟨C, by dsimp [C]; positivity, fun n B hb w hw => ?_⟩
  let p (z : ℂ) := juliaEval n z / (B : ℂ)
  let G (z : ℂ) := edgePoly δ z * edgeResidual X n B z ^ 2
  have he : Differentiable ℂ (edgePoly δ) := fun z => (analyticAt_edgePoly δ z).differentiableAt
  have hd := edgeResidual_diffCont hX hX₀ n B
  have hG : DiffContOnCl ℂ G (ball 0 1) :=
    DiffContOnCl.mk_ball (he.differentiableOn.mul (hd.differentiableOn.pow _))
      (he.continuous.continuousOn.mul (hd.continuousOn_ball.pow _))
  have hGz : ‖G w‖ ≤ C := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG ?_ ?_
    · intro z hz
      have hzn := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz)
      have hz0 := norm_ne_zero_iff.mp (hzn.trans_ne one_ne_zero)
      obtain ⟨h₁, h₂⟩ := hb z hzn.le
      have hA' := hA z (mem_closedBall_zero_iff.mpr hzn.le)
      rw [show G z = edgePoly δ z * edgeResidual X n B z ^ 2 from rfl, norm_mul, norm_pow,
        edgeResidual_eq hz0, norm_div, norm_pow, hzn, one_pow, div_one]
      let Q := ‖edgePoly δ z‖
      let a := ‖exp (-X z)‖ * ‖p (exp (X z))‖
      let b := ‖p (X z)‖
      have hab : ‖residual p (X z)‖ ≤ a + b := by
        exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
      have ha : Q * a ^ 2 ≤ A ^ 2 := calc
        _ = ‖exp (-X z)‖ ^ 2 * (Q * ‖p (exp (X z))‖ ^ 2) := by dsimp [a]; ring
        _ ≤ A ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA' 2)
          h₂ (by positivity) (sq_nonneg _)
        _ = _ := mul_one _
      change Q * b ^ 2 ≤ 1 at h₁
      calc
        Q * ‖residual p (X z)‖ ^ 2 ≤ Q * (a + b) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hab 2) (norm_nonneg _)
        _ ≤ Q * (2 * (a ^ 2 + b ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a - b)]) (norm_nonneg _)
        _ = 2 * (Q * a ^ 2 + Q * b ^ 2) := by ring
        _ ≤ C := by dsimp only [C]; linarith only [ha, h₁]
    · rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.mpr hw
  simpa only [G, norm_mul, norm_pow] using hGz

/-- The weighted exterior quotient grows at most quadratically in the
radius. The chart has been normalized by its pole at infinity. -/
theorem edge_exterior_bound {δ : ℝ} {Y : ℂ → ℂ} (hY : ExteriorChart Y)
    {n : ℕ} {B : ℝ}
    (hb : ∀ w : ℂ, ‖w‖ = 1 → ‖edgePoly δ w‖ * ‖edgeExterior Y n B w‖ ^ 2 ≤ 1)
    {w : ℂ} (hw : 1 ≤ ‖w‖) : ‖edgePoly δ w‖ * ‖edgeExterior Y n B w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  obtain ⟨g, hg, he⟩ := hY
  let p := juliaPoly n
  let F (v : ℂ) := (∑ k ∈ range (n + 1), p.coeff k * v ^ (n - k) * g v ^ k) / (B : ℂ)
  have hF : DiffContOnCl ℂ F (ball 0 1) := by
    apply DiffContOnCl.mk_ball
    · apply DifferentiableOn.div_const
      apply DifferentiableOn.fun_sum
      intro k _
      exact ((differentiableOn_const _).mul (differentiableOn_id.pow _)).mul (hg.differentiableOn.pow _)
    · apply ContinuousOn.div_const
      apply continuousOn_finset_sum
      intro k _
      exact (continuousOn_const.mul (continuous_id.continuousOn.pow _)).mul (hg.continuousOn_ball.pow _)
  have hFeq {v : ℂ} (hv : v ≠ 0) (hvinv : 1 ≤ ‖v⁻¹‖) :
      F v = edgeExterior Y n B v⁻¹ := by
    change (∑ k ∈ range (n + 1), p.coeff k * v ^ (n - k) * g v ^ k) / (B : ℂ) =
      p.eval (Y v⁻¹) / ((B : ℂ) * v⁻¹ ^ n)
    rw [he _ hvinv, inv_inv, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1),
      inv_pow, div_mul_eq_div_div, div_inv_eq_mul, div_mul_eq_mul_div, mul_comm _ (v ^ n), mul_sum]
    congr 1
    apply sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hpow : v ^ n * v⁻¹ ^ k = v ^ (n - k) := by
      calc
        _ = (v ^ (n - k) * v ^ k) * v⁻¹ ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
        _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, mul_one]
    rw [mul_pow, ← hpow]
    ring
  let G (v : ℂ) := edgePoly δ v * F v ^ 2
  have hE : Differentiable ℂ (edgePoly δ) := fun z => (analyticAt_edgePoly δ z).differentiableAt
  have hG : DiffContOnCl ℂ G (ball 0 1) :=
    DiffContOnCl.mk_ball (hE.differentiableOn.mul (hF.differentiableOn.pow _))
      (hE.continuous.continuousOn.mul (hF.continuousOn_ball.pow _))
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
  have hwi : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw
  have hGmax : ‖G w⁻¹‖ ≤ 1 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG
    · intro v hv
      have hvn := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hv)
      have hv0 := norm_ne_zero_iff.mp (hvn.trans_ne one_ne_zero)
      have hvi : ‖v⁻¹‖ = 1 := by rw [norm_inv, hvn, inv_one]
      have hEeq : ‖edgePoly δ v‖ = ‖edgePoly δ v⁻¹‖ := by
        rw [edgePoly_reciprocal δ hv0, norm_mul, norm_pow, hvn, one_pow, one_mul]
      simpa only [G, norm_mul, norm_pow, hEeq, hFeq hv0 hvi.ge] using hb v⁻¹ hvi
    · rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.mpr hwi
  have hF' := hFeq (inv_ne_zero hw0) (by rwa [inv_inv])
  rw [inv_inv] at hF'
  calc
    ‖edgePoly δ w‖ * ‖edgeExterior Y n B w‖ ^ 2 =
        ‖w‖ ^ 2 * ‖G w⁻¹‖ := by
      rw [edgePoly_reciprocal δ hw0, norm_mul, norm_pow, show G w⁻¹ = _ from rfl,
        norm_mul, norm_pow, hF', mul_assoc]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hGmax (sq_nonneg ‖w‖)

end
end FiniteJulia
