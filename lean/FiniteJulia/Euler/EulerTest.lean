import FiniteJulia.Euler.EulerOperator
import FiniteJulia.Euler.EulerPrefix
import FiniteJulia.Euler.EulerBound
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Euler moment estimates for analytic test functions. -/

open Finset Polynomial Filter Topology
open scoped BigOperators

namespace FiniteJulia

noncomputable section

private theorem eulerStep_analytic {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Set.Ioi 0)) (e : ℕ) :
    AnalyticOnNhd ℝ (eulerStep e f) (Set.Ioi 0) := by
  intro x hx
  have hlin : AnalyticAt ℝ (fun y : ℝ => y / (e : ℝ)) x := by
    simpa only [div_eq_mul_inv] using (analyticAt_id (𝕜 := ℝ) (z := x)).mul
      (analyticAt_const (v := ((e : ℝ)⁻¹)))
  exact (hf x hx).sub (hlin.mul (hf x hx).deriv)

private theorem eulerStep_congr {f g : ℝ → ℝ} (h : Set.EqOn f g (Set.Ioi 0)) (e : ℕ) :
    Set.EqOn (eulerStep e f) (eulerStep e g) (Set.Ioi 0) := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g :=
    Filter.Eventually.mono (Ioi_mem_nhds (show 0 < x from hx)) (fun _ hy => h hy)
  simp only [eulerStep, h hx, he.deriv_eq]

private theorem eulerApply_congr {f g : ℝ → ℝ} (h : Set.EqOn f g (Set.Ioi 0)) (E : List ℕ) :
    Set.EqOn (eulerApply E f) (eulerApply E g) (Set.Ioi 0) := by
  induction E generalizing f g with
  | nil => exact h
  | cons e E ih => exact ih (eulerStep_congr h e)

private theorem eulerApply_linear (E : List ℕ) (a b : ℝ) {f g : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Set.Ioi 0)) (hg : AnalyticOnNhd ℝ g (Set.Ioi 0)) :
    Set.EqOn (eulerApply E (fun x => a * f x + b * g x))
      (fun x => a * eulerApply E f x + b * eulerApply E g x) (Set.Ioi 0) := by
  induction E generalizing f g with
  | nil => intro x _; rfl
  | cons e E ih =>
    have hstep : Set.EqOn (eulerStep e (fun x => a * f x + b * g x))
        (fun x => a * eulerStep e f x + b * eulerStep e g x) (Set.Ioi 0) := by
      intro x hx
      have hdf := (hf x hx).differentiableAt
      have hdg := (hg x hx).differentiableAt
      simp only [eulerStep]
      rw [deriv_fun_add (hdf.const_mul a) (hdg.const_mul b), deriv_const_mul a hdf, deriv_const_mul b hdg]
      ring
    exact (eulerApply_congr hstep E).trans (ih (eulerStep_analytic hf e) (eulerStep_analytic hg e))

private def polyEulerStep (e : ℕ) (p : ℝ[X]) : ℝ[X] :=
  p - C ((e : ℝ)⁻¹) * (p.derivative * X)

private def polyEulerApply : List ℕ → ℝ[X] → ℝ[X]
  | [], p => p
  | e :: es, p => polyEulerApply es (polyEulerStep e p)

private theorem polyEulerStep_coeff (e k : ℕ) (p : ℝ[X]) :
    (polyEulerStep e p).coeff k = (1 - (k : ℝ) / (e : ℝ)) * p.coeff k := by
  cases k with
  | zero => simp [polyEulerStep]
  | succ k =>
    simp only [polyEulerStep, coeff_sub, coeff_C_mul, coeff_mul_X, coeff_derivative]
    push_cast
    ring

private theorem polyEulerApply_coeff (E : List ℕ) (p : ℝ[X]) (k : ℕ) :
    (polyEulerApply E p).coeff k =
      (E.map (fun e : ℕ => (1 : ℝ) - (k : ℝ) / (e : ℝ))).prod * p.coeff k := by
  induction E generalizing p with
  | nil => simp [polyEulerApply]
  | cons e E ih =>
    simp only [polyEulerApply, ih, polyEulerStep_coeff, List.map_cons, List.prod_cons]
    ring

private theorem eulerApply_poly_eval (E : List ℕ) (p : ℝ[X]) :
    eulerApply E (fun x => p.eval x) = fun x => (polyEulerApply E p).eval x := by
  induction E generalizing p with
  | nil => rfl
  | cons e E ih =>
    have he : eulerStep e (fun x => p.eval x) = fun x => (polyEulerStep e p).eval x := by
      funext x
      simp only [eulerStep, polyEulerStep, eval_sub, eval_mul, eval_C, eval_X, p.deriv]
      ring
    change eulerApply E (eulerStep e fun x => p.eval x) =
      fun x => (polyEulerApply E (polyEulerStep e p)).eval x
    rw [he, ih]

private theorem polyEulerApply_kills (E : List ℕ) (hE : ∀ e ∈ E, 0 < e)
    {p : ℝ[X]} (hp : p.support ⊆ E.toFinset) :
    polyEulerApply E p = 0 := by
  ext k
  rw [polyEulerApply_coeff, coeff_zero]
  by_cases hk : k ∈ p.support
  · have hmem : k ∈ E := List.mem_toFinset.mp (hp hk)
    have hprod : (E.map (fun e : ℕ => (1 : ℝ) - (k : ℝ) / (e : ℝ))).prod = 0 := by
      apply List.prod_eq_zero
      apply List.mem_map.mpr
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (hE k hmem).ne'
      exact ⟨k, hmem, by simp [div_self hk']⟩
    rw [hprod, zero_mul]
  · rw [notMem_support_iff.mp hk, mul_zero]

private theorem polyEulerApply_one_sub (E : List ℕ) (hE : ∀ e ∈ E, 0 < e)
    {p : ℝ[X]} (hp : p.support ⊆ E.toFinset) :
    polyEulerApply E (1 - p) = 1 := by
  ext k
  have hz := congrArg (fun r : ℝ[X] => r.coeff k) (polyEulerApply_kills E hE hp)
  change (polyEulerApply E p).coeff k = 0 at hz
  rw [polyEulerApply_coeff] at hz
  rw [polyEulerApply_coeff, coeff_sub, mul_sub, hz, sub_zero]
  by_cases hk : k = 0
  · subst k
    simp
  · simp [coeff_one, hk]

private theorem eulerStep_rolle {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Set.Ioi 0))
    {e : ℕ} (he : 0 < e) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hfa : f a = 0) (hfb : f b = 0) :
    ∃ z ∈ Set.Ioo a b, eulerStep e f z = 0 := by
  let g (x : ℝ) := f x / x ^ e
  have hgc : ContinuousOn g (Set.Icc a b) := by
    apply ContinuousOn.div
    · exact hf.continuousOn.mono (fun x hx => ha.trans_le hx.1)
    · exact (continuous_id.pow e).continuousOn
    · exact fun z hz => pow_ne_zero _ (ha.trans_le hz.1).ne'
  obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_zero hab hgc (by simp [g, hfa, hfb])
  have hzpos := ha.trans hz.1
  have hnp : z ^ e ≠ 0 := pow_ne_zero _ hzpos.ne'
  have hd : HasDerivAt g
      ((deriv f z * z ^ e - f z * ((e : ℝ) * z ^ (e - 1))) / (z ^ e) ^ 2) z :=
    ((hf z hzpos).differentiableAt.hasDerivAt).div (hasDerivAt_pow e z) hnp
  rw [hd.deriv, div_eq_zero_iff] at hz'
  have hnum := hz'.resolve_right (pow_ne_zero _ hnp)
  have hp : z ^ e = z ^ (e - 1) * z := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt he), pow_succ]
  have hmain : deriv f z * z = f z * (e : ℝ) := by
    apply (mul_right_cancel₀ (pow_ne_zero (e - 1) hzpos.ne'))
    have hh := sub_eq_zero.mp hnum
    rw [hp] at hh
    calc
      _ = deriv f z * (z ^ (e - 1) * z) := by ring
      _ = _ := hh.trans (by ring)
  refine ⟨z, hz, ?_⟩
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  apply sub_eq_zero.mpr
  field_simp [he']
  rw [mul_comm z]
  exact hmain.symm

private theorem eulerApply_has_zero {E : List ℕ} (hE : ∀ e ∈ E, 0 < e)
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Set.Ioi 0)) {Z : Finset ℝ}
    (hpos : ∀ z ∈ Z, 0 < z) (hroot : ∀ z ∈ Z, f z = 0)
    (hc : E.length + 1 ≤ Z.card) :
    ∃ z : ℝ, 0 < z ∧ eulerApply E f z = 0 := by
  induction E generalizing f Z with
  | nil =>
    obtain ⟨z, hz⟩ := card_pos.mp (by simpa using hc)
    exact ⟨z, hpos z hz, hroot z hz⟩
  | cons e E ih =>
    let w := Z.orderEmbOfCardLe hc
    have hmem (i : Fin ((e :: E).length + 1)) : w i ∈ Z := orderEmbOfCardLe_mem _ _ _
    have hinter (i : Fin (E.length + 1)) :
        ∃ z ∈ Set.Ioo (w i.castSucc) (w i.succ), eulerStep e f z = 0 :=
      eulerStep_rolle hf (hE e (List.mem_cons_self ..)) (hpos _ (hmem _))
        (w.strictMono (Fin.castSucc_lt_succ i)) (hroot _ (hmem _)) (hroot _ (hmem _))
    choose z hz hzero using hinter
    have hmono : StrictMono z := by
      intro a b hab
      have hle : a.succ ≤ b.castSucc := by
        change a.val + 1 ≤ b.val
        exact hab
      exact (hz a).2.trans ((w.monotone hle).trans_lt (hz b).1)
    let U := univ.image z
    have hcU : E.length + 1 ≤ U.card := by simp [U, card_image_of_injective _ hmono.injective]
    refine ih (fun k hk => hE k (List.mem_cons_of_mem _ hk)) (eulerStep_analytic hf e)
      (Z := U) ?_ ?_ hcU
    · intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact (hpos _ (hmem _)).trans (hz i).1
    · intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact hzero i


private theorem exists_interp_weights (G K : Finset ℕ) (hGK : G.card = K.card)
    (hKpos : ∀ k ∈ K, 0 < k) {j : ℕ} (hjK : j ∉ K) :
    ∃ w : ℕ → ℝ, w j = 1 ∧
      ∀ r : ℝ[X], r.support ⊆ G → ∑ k ∈ insert j K, w k * r.eval (k : ℝ) = 0 := by
  classical
  choose L hLsupp hL using fun k : K =>
    exists_nat_interp G K hGK hKpos (fun l => if l = k then (1 : ℝ) else 0)
  let w (k : ℕ) : ℝ := if hk : k ∈ K then -(L ⟨k, hk⟩).eval (j : ℝ) else 1
  refine ⟨w, by simp [w, hjK], fun r hr => ?_⟩
  let A := ∑ k : K, C (r.eval (k.val : ℝ)) * L k
  have hA : A.support ⊆ G := by
    intro e he
    by_contra heG
    apply mem_support_iff.mp he
    simp only [A, finset_sum_coeff, coeff_C_mul]
    exact sum_eq_zero fun k _ => by
      rw [notMem_support_iff.mp (fun h => heG (hLsupp k h)), mul_zero]
  have heq : r = A := by
    apply nat_interp_eq hGK.le hKpos hr hA
    intro k hk
    have hh (z : K) : (L z).eval (k : ℝ) = if (⟨k, hk⟩ : K) = z then 1 else 0 :=
      hL z ⟨k, hk⟩
    simp only [A, eval_finset_sum, eval_mul, eval_C, hh, mul_ite, mul_one, mul_zero,
      sum_ite_eq, mem_univ, if_true]
  have hval : r.eval (j : ℝ) = ∑ k : K, (L k).eval (j : ℝ) * r.eval (k.val : ℝ) := by
    calc
      _ = A.eval (j : ℝ) := by rw [← heq]
      _ = _ := by
        simp only [A, eval_finset_sum, eval_mul, eval_C]
        exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [sum_insert hjK]
  simp only [w, dif_neg hjK, one_mul]
  rw [← Finset.sum_attach K, Finset.attach_eq_univ]
  simp [-Finset.univ_eq_attach, neg_mul, sum_neg_distrib, ← hval]

private theorem const_interp_error {G K : Finset ℕ} {j : ℕ} (hGK : G.card = K.card)
    (hKpos : ∀ k ∈ K, 0 < k) (hjpos : 0 < j) (hjK : j ∉ K) (hmin : ∀ k ∈ K, j ≤ k)
    {p : ℝ[X]} (hp : p.support ⊆ G) (hval : ∀ k : K, p.eval (k.val : ℝ) = 1) :
    |1 - p.eval (j : ℝ)| ≤ 1 := by
  obtain ⟨w, hwj, hw⟩ := exists_interp_weights G K hGK hKpos hjK
  have hz (k : ℕ) (hk : k ∈ G) : ∑ u ∈ insert j K, w u * (u : ℝ) ^ k = 0 := by
    simpa only [eval_X_pow] using hw (X ^ k)
      (by rw [support_X_pow one_ne_zero]; exact singleton_subset_iff.mpr hk)
  have hs : ∑ k ∈ insert j K, w k = 1 - p.eval (j : ℝ) := by
    have hh := hw p hp
    rw [sum_insert hjK, hwj, one_mul] at hh
    have hh' : ∑ k ∈ K, w k * p.eval (k : ℝ) = ∑ k ∈ K, w k := by
      exact sum_congr rfl fun k hk => by rw [hval ⟨k, hk⟩, mul_one]
    rw [hh'] at hh
    rw [sum_insert hjK, hwj]
    linarith
  have hcont : Continuous (fun x : ℝ => |∑ k ∈ insert j K, w k * x ^ k|) := by fun_prop
  have hlim := hcont.continuousAt (x := (1 : ℝ)) |>.continuousWithinAt (s := Set.Iio 1)
  have hbound : ∀ᶠ x in 𝓝[Set.Iio 1] (1 : ℝ), |∑ k ∈ insert j K, w k * x ^ k| ≤ 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one),
      @self_mem_nhdsWithin ℝ _ 1 (Set.Iio 1)] with x hx hx1
    have hh := euler_moment_bound (J := insert j K) (E := G) (u := j) (c := w)
      (mem_insert_self _ _) (fun k hk => (mem_insert.mp hk).elim (fun h => h ▸ le_rfl) (hmin k))
      hjpos (by rw [card_insert_of_notMem hjK, hGK]) hz hx hx1
    rw [hwj, abs_one, one_mul] at hh
    exact hh.trans (pow_le_one₀ hx.le hx1.le)
  simpa [hs] using le_of_tendsto hlim hbound

private theorem polynomial_analytic (p : ℝ[X]) :
    AnalyticOnNhd ℝ (fun x => p.eval x) (Set.Ioi 0) :=
  (AnalyticOnNhd.eval_polynomial p).mono (Set.subset_univ _)

private theorem test_interp_error {E : List ℕ} {G K : Finset ℕ}
    (hE : ∀ e ∈ E, 0 < e) (hGE : G ⊆ E.toFinset) (hGK : G.card = K.card)
    (hKcard : K.card = E.length) (hKpos : ∀ k ∈ K, 0 < k)
    {f : ℝ → ℝ} (ha : AnalyticOnNhd ℝ f (Set.Ioi 0)) {B : ℝ}
    (hb : ∀ x : ℝ, 0 < x → |eulerApply E f x| ≤ B)
    {p q : ℝ[X]} (hp : p.support ⊆ G) (hq : q.support ⊆ G)
    (hpval : ∀ k : K, p.eval (k : ℝ) = f k.val)
    (hqval : ∀ k : K, q.eval (k : ℝ) = 1)
    {j : ℕ} (hjpos : 0 < j) (hjK : j ∉ K) (hmin : ∀ k ∈ K, j ≤ k) :
    |f j - p.eval (j : ℝ)| ≤ B := by
  let a := 1 - q.eval (j : ℝ)
  let b := f j - p.eval (j : ℝ)
  let F (y : ℝ) := f y - p.eval y
  let Q (y : ℝ) := (1 - q).eval y
  let g (y : ℝ) := a * F y + (-b) * Q y
  have hF : AnalyticOnNhd ℝ F (Set.Ioi 0) := fun y hy =>
    (ha y hy).sub (polynomial_analytic p y hy)
  have hQ : AnalyticOnNhd ℝ Q (Set.Ioi 0) := polynomial_analytic (1 - q)
  have hg : AnalyticOnNhd ℝ g (Set.Ioi 0) := fun y hy =>
    (analyticAt_const.mul (hF y hy)).add (analyticAt_const.mul (hQ y hy))
  let Z := (insert j K).image (fun k : ℕ => (k : ℝ))
  have hZ (z : ℝ) (hz : z ∈ Z) : 0 < z := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    rcases mem_insert.mp hk with rfl | hk
    · exact_mod_cast hjpos
    · exact_mod_cast hKpos k hk
  have hroots (z : ℝ) (hz : z ∈ Z) : g z = 0 := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    rcases mem_insert.mp hk with rfl | hk
    · simp only [g, a, b, F, Q, eval_sub, eval_one]
      ring
    · have hp' := hpval ⟨k, hk⟩
      have hq' := hqval ⟨k, hk⟩
      simp [g, F, Q, hp', hq']
  have hZcard : E.length + 1 ≤ Z.card := by
    dsimp [Z]
    rw [card_image_of_injective _ Nat.cast_injective, card_insert_of_notMem hjK, hKcard]
  obtain ⟨z, hz, hz'⟩ := eulerApply_has_zero hE hg hZ hroots hZcard
  have hFz : eulerApply E F z = eulerApply E f z := by
    have hh := eulerApply_linear E 1 (-1) ha (polynomial_analytic p) hz
    have he : (fun y : ℝ => 1 * f y + (-1 : ℝ) * p.eval y) = F := by
      funext y
      simp [F, sub_eq_add_neg]
    rw [he, eulerApply_poly_eval E p, polyEulerApply_kills E hE (hp.trans hGE)] at hh
    simpa using hh
  have hQz : eulerApply E Q z = 1 := by
    change eulerApply E (fun y => (1 - q).eval y) z = 1
    rw [eulerApply_poly_eval E (1 - q), polyEulerApply_one_sub E hE (hq.trans hGE)]
    simp
  have hlin := eulerApply_linear E a (-b) hF hQ hz
  change eulerApply E g z = a * eulerApply E F z + (-b) * eulerApply E Q z at hlin
  rw [hz', hFz, hQz, mul_one] at hlin
  have hb' : b = a * eulerApply E f z := by linarith
  change |b| ≤ B
  rw [hb', abs_mul]
  have ha' : |a| ≤ 1 := const_interp_error hGK hKpos hjpos hjK hmin hq hqval
  exact (mul_le_mul ha' (hb z hz) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The Euler derivative bound controls the test sum by the coefficients
preceding the final group of interpolation nodes. -/
theorem euler_test_bound {J : Finset ℕ} {E : List ℕ} {c : ℕ → ℝ}
    (he : E.Nodup) (hposE : ∀ e ∈ E, 0 < e) (hpos : ∀ j ∈ J, 0 < j)
    (hm : ∀ e ∈ E, ∑ j ∈ J, c j * (j : ℝ) ^ e = 0)
    {f : ℝ → ℝ} (ha : AnalyticOnNhd ℝ f (Set.Ioi 0)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x : ℝ, 0 < x → |eulerApply E f x| ≤ B) :
    |∑ j ∈ J, c j * f j| ≤
      B * ∑ j ∈ J, if (J.filter (· < j)).card + E.length < J.card then |c j| else 0 := by
  classical
  let t := J.card - E.length
  let K := J.filter (fun j => t ≤ (J.filter (· < j)).card)
  have hK : K ⊆ J := filter_subset _ _
  have hcard : K.card = J.card - t := tail_card J t
  have hEcard : E.toFinset.card = E.length := List.toFinset_card_of_nodup he
  obtain ⟨G, hGE, hGK⟩ := exists_subset_card_eq (s := E.toFinset)
    (show K.card ≤ E.toFinset.card by rw [hcard, hEcard]; dsimp [t]; omega)
  have hKpos (j : ℕ) (hj : j ∈ K) : 0 < j := hpos j (hK hj)
  obtain ⟨p, hp, hpval⟩ := exists_nat_interp G K hGK hKpos (fun k => f k.val)
  obtain ⟨q, hq, hqval⟩ := exists_nat_interp G K hGK hKpos (fun _ => 1)
  have hzero : ∑ j ∈ J, c j * p.eval (j : ℝ) = 0 := by
    simp only [eval_eq_sum, Polynomial.sum_def, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro e he'
    calc
      _ = p.coeff e * ∑ j ∈ J, c j * (j : ℝ) ^ e := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hm e (List.mem_toFinset.mp (hGE (hp he'))), mul_zero]
  have hdiff : ∑ j ∈ J, c j * f j = ∑ j ∈ J, c j * (f j - p.eval (j : ℝ)) := by
    simp only [mul_sub, sum_sub_distrib, hzero, sub_zero]
  rw [hdiff, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  by_cases hjK : j ∈ K
  · have hv := hpval ⟨j, hjK⟩
    change p.eval (j : ℝ) = f j at hv
    rw [hv, sub_self, mul_zero, abs_zero]
    split <;> positivity
  · have hlt : (J.filter (· < j)).card < t :=
      lt_of_not_ge (fun h => hjK (mem_filter.mpr ⟨hj, h⟩))
    have hcount : K.card = E.length := by rw [hcard]; dsimp [t] at *; omega
    have hmin (k : ℕ) (hk : k ∈ K) : j ≤ k := by
      by_contra! h'
      have hle : (J.filter (· < k)).card ≤ (J.filter (· < j)).card :=
        card_le_card (fun l hl => mem_filter.mpr ⟨(mem_filter.mp hl).1, (mem_filter.mp hl).2.trans h'⟩)
      exact (not_le_of_gt hlt) ((mem_filter.mp hk).2.trans hle)
    have hlt' : (J.filter (· < j)).card + E.length < J.card := by dsimp [t] at hlt; omega
    rw [if_pos hlt', abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left
      (test_interp_error hposE hGE hGK hcount hKpos ha hb hp hq hpval hqval (hpos j hj) hjK hmin)
      (abs_nonneg _)

end

end FiniteJulia
