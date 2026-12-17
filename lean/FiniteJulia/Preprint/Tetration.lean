import FiniteJulia.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Supplement to *Kneser's Tetration from Finite Julia Systems*.

Run from the root of the Lean project with `lake env lean lean/FiniteJulia/Preprint/Tetration.lean`.
The real integral is normalized on [0,1]. Its inverse has height shifted by one.
All assertions about division and inversion are made where the denominators
are nonzero and the inverse is unique, eventually in the degree.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate

namespace FiniteJulia.Reconstruction
noncomputable section

abbrev J := Icc (0 : ℝ) 1

def poly (n : ℕ) (x : ℝ) : ℝ := (juliaEval n x).re
def field (x : ℝ) : ℝ := (P x).re
def abel (x : ℝ) : ℝ := (kneser x).re
def slope (x : ℝ) : ℝ := (deriv kneser x).re

/-- Unnormalized integral and its normalization to the unit interval. -/
def mass (g : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..x, (g t)⁻¹
def coord (g : ℝ → ℝ) (x : ℝ) := mass g x / mass g 1

/-- The inverse is taken on the *argument* interval [0,1]. -/
def root (b : ℝ → ℝ) := invFunOn b J
def approximate (n : ℕ) (h : ℝ) := Real.exp (root (coord (poly n)) h)
def kneserValue (h : ℝ) := Real.exp (root (fun x => abel x + 1) h)

private theorem zero_mem : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
private theorem one_mem : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩

private theorem disk_mem {x : ℝ} (hx : x ∈ J) : (x : ℂ) ∈ disk upperFixedPoint := by
  change ‖(x : ℂ)‖ < R
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2.trans_lt upperFixedPoint_spec.one_lt

theorem poly_real (n : ℕ) (x : ℝ) : (poly n x : ℂ) = juliaEval n x := by
  have hc : conj (juliaEval n (x : ℂ)) = juliaEval n x := by
    rw [juliaEval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (juliaPoly_system n).1), map_sum]
    apply Finset.sum_congr rfl
    intro k _
    obtain ⟨q,hq⟩ := juliaPoly_rational n k
    simp only [hq, map_mul, map_pow, map_ratCast, Complex.conj_ofReal]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hc).symm

private theorem slope_real {x : ℝ} (hx : x ∈ J) : (slope x : ℂ) = deriv kneser x := by
  have hd := (kneser_chart.holo _ (disk_mem hx)).differentiableAt.hasDerivAt.conj_conj
  rw [Complex.conj_ofReal] at hd
  have he : kneser =ᶠ[𝓝 (x : ℂ)] conj ∘ kneser ∘ conj := by
    filter_upwards [(disk_open _).eventually_mem (disk_mem hx)] with w hw
    simp [Function.comp_def, kneser_chart.conj_eq w hw]
  exact Complex.ext rfl (conj_eq_iff_im.mp (hd.congr_of_eventuallyEq he).deriv.symm).symm

private theorem slope_ne {x : ℝ} (hx : x ∈ J) : slope x ≠ 0 := by
  apply Complex.ofReal_ne_zero.mp
  rw [slope_real hx]
  exact kneser_chart.conformal _ (disk_mem hx)

private theorem field_eq {x : ℝ} (hx : x ∈ J) : field x = slope 1 / slope x := by
  have h1 := slope_real one_mem
  rw [Complex.ofReal_one] at h1
  unfold field P target
  rw [← h1, ← slope_real hx, ← Complex.ofReal_div, Complex.ofReal_re]

private theorem field_cont : ContinuousOn field J := by
  intro x hx
  exact (Complex.continuous_re.continuousAt.comp
    ((P_analytic _ (mem_ball_zero_iff.mpr (disk_mem hx))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt)).continuousWithinAt

theorem field_pos (x : ℝ) (hx : x ∈ J) : 0 < field x := by
  have h0 : field 0 = 1 := by simp [field, P_zero]
  by_contra! h
  have hu := intermediate_value_Icc' hx.1
    (field_cont.mono (Icc_subset_Icc (le_refl _) hx.2)) (show 0 ∈ Icc (field x) (field 0)
      from ⟨h, h0.symm ▸ zero_le_one⟩)
  obtain ⟨t,ht,he⟩ := hu
  have ht' : t ∈ J := ⟨ht.1, ht.2.trans hx.2⟩
  rw [field_eq ht'] at he
  exact (div_ne_zero (slope_ne one_mem) (slope_ne ht')) he

private theorem poly_cont (n : ℕ) : ContinuousOn (poly n) J := by
  unfold poly juliaEval
  fun_prop

theorem field_limit : TendstoUniformlyOn poly field atTop J := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp julia_kneser_limits.2.1 ε hε] with n hn
  intro x hx
  rw [Real.dist_eq]
  exact (Complex.abs_re_le_norm (P x - juliaEval n x)).trans_lt
    (by rw [← dist_eq_norm]; exact hn x hx)

theorem eventual_pos : ∀ᶠ n in atTop, ∀ x ∈ J, 0 < poly n x := by
  obtain ⟨m,hm,h⟩ := isCompact_Icc.exists_forall_le' field_cont field_pos
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp field_limit m hm] with n hn x hx
  have hdist := hn x hx
  rw [Real.dist_eq, abs_lt] at hdist
  linarith [h x hx]

/-- Compactness makes sequential tests with moving arguments sufficient. -/
private theorem uniform_test {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (hc : ContinuousOn f J)
    (h : ∀ v : ℕ → ℕ, StrictMono v → ∀ x ∈ J, ∀ g : ℕ → ℝ,
      Tendsto g atTop (𝓝[J] x) → Tendsto (fun n => F (v n) (g n)) atTop (𝓝 (f x))) :
    TendstoUniformlyOn F f atTop J := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hbad
  have h' : ∃ᶠ n in atTop, ∃ x ∈ J, ε ≤ dist (f x) (F n x) := by
    simpa [Filter.Frequently, not_lt] using hbad
  obtain ⟨v,hv,hv'⟩ := extraction_of_frequently_atTop h'
  choose t ht ht' using hv'
  obtain ⟨x,hx,u,hu,hu'⟩ := isCompact_Icc.tendsto_subseq ht
  have hg : Tendsto (t ∘ u) atTop (𝓝[J] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu', Eventually.of_forall fun n => ht _⟩
  have hd := (show Tendsto (f ∘ t ∘ u) atTop (𝓝 (f x)) from
    (hc x hx).tendsto.comp hg).dist (h _ (hv.comp hu) x hx _ hg)
  rw [dist_self] at hd
  obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact (ht' (u n)).not_gt hn

private theorem reindex {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (h : TendstoUniformlyOn F f atTop J) {v : ℕ → ℕ} (hv : StrictMono v) :
    TendstoUniformlyOn (F ∘ v) f atTop J :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    hv.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)

private theorem inv_cont {g : ℝ → ℝ} (hc : ContinuousOn g J) (hp : ∀ x ∈ J, 0 < g x) :
    ContinuousOn (fun t => (g t)⁻¹) J :=
  hc.inv₀ fun x hx => (hp x hx).ne'

theorem reciprocal_limit :
    TendstoUniformlyOn (fun n x => (poly n x)⁻¹) (fun x => (field x)⁻¹) atTop J := by
  apply uniform_test (inv_cont field_cont field_pos)
  intro v hv x hx g hg
  exact ((reindex field_limit hv).tendsto_comp (field_cont x hx) hg).inv₀ (field_pos x hx).ne'

private theorem integrable {g : ℝ → ℝ} (hc : ContinuousOn g J) (hp : ∀ x ∈ J, 0 < g x)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => (g t)⁻¹) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hxy]
  exact (inv_cont hc hp).mono (Icc_subset_Icc hx.1 hy.2)

private theorem mass_cont {g : ℝ → ℝ} (hc : ContinuousOn g J) (hp : ∀ x ∈ J, 0 < g x) :
    ContinuousOn (mass g) J := by
  have hi : IntegrableOn (fun t => (g t)⁻¹) (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact (inv_cont hc hp).integrableOn_Icc
  simpa [mass, uIcc_of_le zero_le_one, J] using
    intervalIntegral.continuousOn_primitive_interval hi

private theorem mass_mono {g : ℝ → ℝ} (hc : ContinuousOn g J) (hp : ∀ x ∈ J, 0 < g x) :
    StrictMonoOn (mass g) J := by
  intro x hx y hy hxy
  have hs : Icc x y ⊆ J := Icc_subset_Icc hx.1 hy.2
  have hi : 0 < ∫ t in x..y, (g t)⁻¹ := intervalIntegral.integral_pos hxy
    ((inv_cont hc hp).mono hs)
    (fun t ht => (inv_pos.mpr (hp t (hs ⟨ht.1.le, ht.2⟩))).le)
    ⟨x, left_mem_Icc.mpr hxy.le, inv_pos.mpr (hp x hx)⟩
  unfold mass
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable hc hp zero_mem hx hx.1)
    (integrable hc hp hx hy hxy.le)]
  exact lt_add_of_pos_right _ hi

private theorem mass_one_pos {g : ℝ → ℝ} (hc : ContinuousOn g J) (hp : ∀ x ∈ J, 0 < g x) :
    0 < mass g 1 := by
  simpa [mass] using mass_mono hc hp zero_mem one_mem zero_lt_one

theorem mass_limit : TendstoUniformlyOn (fun n => mass (poly n)) (mass field) atTop J := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp reciprocal_limit (ε/2) (half_pos hε),
    eventual_pos] with n hn hp x hx
  rw [dist_eq_norm, mass, mass, ← intervalIntegral.integral_sub
    (integrable field_cont field_pos zero_mem hx hx.1) (integrable (poly_cont n) hp zero_mem hx hx.1)]
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2) ?_)
  · rw [sub_zero, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_right (half_pos hε).le hx.2).trans_lt (half_lt_self hε)
  · intro t ht
    rw [uIoc_of_le hx.1] at ht
    rw [← dist_eq_norm]
    exact (hn t ⟨ht.1.le, ht.2.trans hx.2⟩).le

theorem coord_limit :
    TendstoUniformlyOn (fun n => coord (poly n)) (coord field) atTop J := by
  have hc := mass_cont field_cont field_pos
  apply uniform_test (hc.div_const _)
  intro v hv x hx g hg
  exact ((reindex mass_limit hv).tendsto_comp (hc x hx) hg).div
    ((reindex mass_limit hv).tendsto_at one_mem) (mass_one_pos field_cont field_pos).ne'

private theorem abel_deriv {x : ℝ} (hx : x ∈ J) : HasDerivAt abel (slope x) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (kneser_chart.holo _ (disk_mem hx)).differentiableAt.hasDerivAt.comp_ofReal

private theorem slope_cont : ContinuousOn slope J := by
  intro x hx
  exact (Complex.continuous_re.continuousAt.comp
    ((kneser_chart.holo _ (disk_mem hx)).deriv.continuousAt.comp
      Complex.continuous_ofReal.continuousAt)).continuousWithinAt

private theorem abel_zero : abel 0 = -1 := by simp [abel, kneser_zero]
private theorem abel_one : abel 1 = 0 := by simp [abel, kneser_chart.normal]

theorem mass_exact (x : ℝ) (hx : x ∈ J) : mass field x = (abel x + 1) / slope 1 := by
  have hs : uIcc 0 x ⊆ J := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc le_rfl hx.2
  have he : EqOn (fun t => (field t)⁻¹) (fun t => slope t / slope 1) (uIcc 0 x) := by
    intro t ht
    simp only [field_eq (hs ht), inv_div]
  rw [mass, intervalIntegral.integral_congr he, intervalIntegral.integral_div,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => abel_deriv (hs ht))
      (slope_cont.mono hs).intervalIntegrable, abel_zero, sub_neg_eq_add]

theorem normalization_limit :
    Tendsto (fun n => mass (poly n) 1) atTop (𝓝 ((slope 1)⁻¹)) := by
  simpa only [mass_exact 1 one_mem, abel_one, zero_add, one_div] using mass_limit.tendsto_at one_mem

theorem coord_exact : EqOn (coord field) (fun x => abel x + 1) J := by
  intro x hx
  rw [coord, mass_exact x hx, mass_exact 1 one_mem, abel_one, zero_add]
  field_simp [slope_ne one_mem]

/-- The normalized primitive of the reciprocal tends to A+1. -/
theorem normalized_integral :
    TendstoUniformlyOn (fun n => coord (poly n)) (fun x => abel x + 1) atTop J :=
  coord_limit.congr_right coord_exact

/-- A real coordinate with a unique inverse on the whole interval, including both ends. -/
structure UnitCoord (b : ℝ → ℝ) : Prop where
  cont : ContinuousOn b J
  mono : StrictMonoOn b J
  zero : b 0 = 0
  one : b 1 = 1

theorem valid_coord {g : ℝ → ℝ} (hc : ContinuousOn g J) (hp : ∀ x ∈ J, 0 < g x) :
    UnitCoord (coord g) := by
  have h1 := mass_one_pos hc hp
  refine ⟨(mass_cont hc hp).div_const _, ?_, by simp [coord,mass], div_self h1.ne'⟩
  exact fun _ hx _ hy hxy => div_lt_div_of_pos_right (mass_mono hc hp hx hy hxy) h1

theorem exact_coord : UnitCoord (fun x => abel x + 1) := by
  have hc := valid_coord field_cont field_pos
  refine ⟨hc.cont.congr coord_exact.symm, ?_, by simp [abel_zero], by simp [abel_one]⟩
  intro x hx y hy hxy
  rw [← coord_exact hx, ← coord_exact hy]
  exact hc.mono hx hy hxy

theorem eventual_coord : ∀ᶠ n in atTop, UnitCoord (coord (poly n)) :=
  eventual_pos.mono fun n hn => valid_coord (poly_cont n) hn

namespace UnitCoord
variable {b : ℝ → ℝ} (hb : UnitCoord b)
include hb

theorem solve {t : ℝ} (ht : t ∈ J) : root b t ∈ J ∧ b (root b t) = t := by
  have hex := intermediate_value_Icc zero_le_one hb.cont
    (show t ∈ Icc (b 0) (b 1) by rw [hb.zero, hb.one]; exact ht)
  exact ⟨invFunOn_mem hex, invFunOn_eq hex⟩

theorem solve_iff {x t : ℝ} (hx : x ∈ J) (ht : t ∈ J) :
    b x = t ↔ x = root b t := by
  have he := hb.solve ht
  exact ⟨fun h => hb.mono.injOn hx he.1 (h.trans he.2.symm),
    fun h => h.symm ▸ he.2⟩

/-- Compactness keeps pairs of arguments separated whenever their distance
is at least ε. Applying this to the two inverse images costs no derivative bound. -/
theorem separation {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ J, ∀ y ∈ J, dist (b x) (b y) < δ → dist x y < ε := by
  let S : Set (ℝ × ℝ) := J ×ˢ J ∩ {p | ε ≤ dist p.1 p.2}
  have hs : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hfst : ContinuousOn (fun p : ℝ × ℝ => b p.1) S :=
    hb.cont.comp continuous_fst.continuousOn (fun _ h => h.1.1)
  have hsnd : ContinuousOn (fun p : ℝ × ℝ => b p.2) S :=
    hb.cont.comp continuous_snd.continuousOn (fun _ h => h.1.2)
  have hc : ContinuousOn (fun p : ℝ × ℝ => dist (b p.1) (b p.2)) S :=
    continuous_dist.comp_continuousOn (hfst.prodMk hsnd)
  have hp : ∀ p ∈ S, 0 < dist (b p.1) (b p.2) := by
    intro p h
    apply dist_pos.mpr
    exact fun heq => (dist_pos.mp (lt_of_lt_of_le he h.2))
      (hb.mono.injOn h.1.1 h.1.2 heq)
  obtain ⟨δ,hδ,h⟩ := hs.exists_forall_le' hc hp
  exact ⟨δ,hδ,fun x hx y hy hxy => lt_of_not_ge fun h' =>
    (h (x,y) ⟨⟨hx,hy⟩,h'⟩).not_gt hxy⟩

theorem inverse_limit {B : ℕ → ℝ → ℝ} (hB : ∀ᶠ n in atTop, UnitCoord (B n))
    (h : TendstoUniformlyOn B b atTop J) :
    TendstoUniformlyOn (fun n => root (B n)) (root b) atTop J := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := hb.separation hε
  filter_upwards [hB, Metric.tendstoUniformlyOn_iff.mp h δ hδ] with n hn hh t ht
  obtain ⟨hx,hxt⟩ := hb.solve ht
  obtain ⟨hy,hyt⟩ := hn.solve ht
  apply hs _ hx _ hy
  rw [hxt, dist_comm]
  simpa only [hyt] using hh _ hy

end UnitCoord

/-- The unique root of the limiting integral is the Kneser value at height h-1. -/
theorem kneser_spec {h : ℝ} (hh : h ∈ J) :
    ∃! x : ℝ, x ∈ J ∧ kneser (x : ℂ) = ((h - 1 : ℝ) : ℂ) := by
  have hreal (x : ℝ) (hx : x ∈ J) : (abel x : ℂ) = kneser x := by
    have he := kneser_chart.conj_eq _ (disk_mem hx)
    rw [Complex.conj_ofReal] at he
    exact Complex.ext rfl (Complex.conj_eq_iff_im.mp he.symm).symm
  obtain ⟨hx,he⟩ := exact_coord.solve hh
  refine ⟨_, ⟨hx, ?_⟩, ?_⟩
  · rw [← hreal _ hx, eq_sub_of_add_eq he]
  · rintro x ⟨hx', hx''⟩
    rw [← hreal _ hx', Complex.ofReal_inj] at hx''
    exact (exact_coord.solve_iff hx' hh).mp (by rw [hx'', sub_add_cancel])

theorem root_limit :
    TendstoUniformlyOn (fun n => root (coord (poly n)))
      (root (fun x => abel x + 1)) atTop J :=
  exact_coord.inverse_limit eventual_coord normalized_integral

/-- The polynomial and inverse integral determine a unique answer for every
height in [0,1], simultaneously for all sufficiently large degrees. -/
theorem eventual_roots :
    ∀ᶠ n in atTop, (∀ x ∈ J, 0 < poly n x) ∧ 0 < mass (poly n) 1 ∧
      ∀ h ∈ J, ∃! x : ℝ, x ∈ J ∧ coord (poly n) x = h := by
  filter_upwards [eventual_pos, eventual_coord] with n hp hc
  refine ⟨hp, mass_one_pos (poly_cont n) hp, fun h hh => ?_⟩
  exact ⟨_, hc.solve hh, fun _ hx => (hc.solve_iff hx.1 hh).mp hx.2⟩

/-- Every fixed height slab [k-1,k], starting at k=0. -/
theorem slab_limit (k : ℕ) :
    TendstoUniformlyOn
      (fun n h => Real.exp^[k] (root (coord (poly n)) h))
      (fun h => Real.exp^[k] (root (fun x => abel x + 1) h)) atTop J := by
  have hc : UniformContinuousOn (Real.exp^[k]) J :=
    isCompact_Icc.uniformContinuousOn_of_continuous (Real.continuous_exp.iterate k).continuousOn
  exact hc.comp_tendstoUniformlyOn_eventually
    (eventual_coord.mono fun _ hn _ hh => (hn.solve hh).1)
    (fun _ hh => (exact_coord.solve hh).1) root_limit

/-- Unconditional uniform convergence to real base-e Kneser tetration
on the closed height interval [0,1]. -/
theorem tetration_limit : TendstoUniformlyOn approximate kneserValue atTop J :=
  slab_limit 1

/-- Extend the inverse from heights [-1,0] by finitely many exponentials,
or by a single logarithm below height -1. We use this on (-2,∞). -/
def extend (b : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y < -1 then Real.log (root b (y + 2))
  else Real.exp^[⌊y+1⌋₊] (root b ((y+1) - ⌊y+1⌋₊))

def T := extend (fun x => abel x + 1)
def Tn (n : ℕ) := extend (coord (poly n))

namespace UnitCoord
variable {b : ℝ → ℝ} (hb : UnitCoord b)
include hb

theorem root_zero : root b 0 = 0 :=
  ((hb.solve_iff zero_mem zero_mem).mp hb.zero).symm

theorem root_one : root b 1 = 1 :=
  ((hb.solve_iff one_mem one_mem).mp hb.one).symm

theorem root_mono : StrictMonoOn (root b) J := by
  intro x hx y hy h
  obtain ⟨hx',he⟩ := hb.solve hx
  obtain ⟨hy',he'⟩ := hb.solve hy
  exact (hb.mono.lt_iff_lt hx' hy').mp (by rwa [he,he'])

theorem root_pos {x : ℝ} (hx : x ∈ J) (h : 0 < x) : 0 < root b x := by
  simpa [hb.root_zero] using hb.root_mono zero_mem hx h

theorem base {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 0) : extend b h = root b (h + 1) := by
  unfold extend
  rw [if_neg hh.1.not_gt]
  rcases hh.2.eq_or_lt with rfl | ht
  · simp [hb.root_zero, hb.root_one]
  · rw [Nat.floor_eq_zero.mpr (by linarith : h + 1 < 1)]
    simp

theorem shift {y : ℝ} (hy : -2 < y) :
    extend b (y + 1) = Real.exp (extend b y) := by
  by_cases h : y < -1
  · rw [hb.base (show y+1 ∈ Icc (-1 : ℝ) 0 from ⟨by linarith,by linarith⟩),
      show y + 1 + 1 = y + 2 by ring]
    have hp := hb.root_pos (show y+2 ∈ J from ⟨by linarith,by linarith⟩) (by linarith)
    rw [extend, if_pos h, Real.exp_log hp]
  · simp only [extend, if_neg h, if_neg (by linarith : ¬ y + 1 < -1),
      Nat.floor_add_one (by linarith : 0 ≤ y + 1), Nat.cast_add, Nat.cast_one,
      add_sub_add_right_eq_sub, iterate_succ_apply']

theorem at_zero : extend b 0 = 1 := by
  rw [hb.base ⟨by norm_num, le_rfl⟩, zero_add, hb.root_one]

theorem on_unit {h : ℝ} (hh : h ∈ J) : extend b h = Real.exp (root b h) := by
  obtain ⟨hl,hu⟩ := hh
  have he := hb.shift (show -2 < h - 1 by linarith)
  rw [sub_add_cancel, hb.base (h := h - 1) ⟨by linarith,by linarith⟩,sub_add_cancel] at he
  exact he

end UnitCoord

theorem identifies_Kneser :
    T 0 = 1 ∧ (∀ y : ℝ, -2 < y → T (y+1) = Real.exp (T y)) ∧
    (∀ y ∈ Icc (-1 : ℝ) 0, T y ∈ J ∧ kneser (T y : ℂ) = (y : ℂ)) := by
  refine ⟨exact_coord.at_zero, fun _ hy => exact_coord.shift hy, ?_⟩
  intro y hy
  obtain ⟨hl,hu⟩ := hy
  have hh : y+1 ∈ J := ⟨by linarith,by linarith⟩
  obtain ⟨hx,he⟩ := exact_coord.solve hh
  rw [T, exact_coord.base ⟨hl, hu⟩]
  refine ⟨hx, ?_⟩
  have hr := kneser_chart.conj_eq _ (disk_mem hx)
  rw [Complex.conj_ofReal] at hr
  exact Complex.ext (add_right_cancel he) (Complex.conj_eq_iff_im.mp hr.symm)

/-- On compact height sets below -1 we stay uniformly away from the
singularity of the real logarithm at zero. -/
private theorem negative_limit {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    TendstoUniformlyOn (fun n t => Real.log (root (coord (poly n)) t))
      (fun t => Real.log (root (fun x => abel x + 1) t)) atTop (Icc d 1) := by
  let b := fun x => abel x + 1
  have hdJ : d ∈ J := ⟨hd.le,hd'⟩
  let m := root b d / 2
  have hm : 0 < m := half_pos (exact_coord.root_pos hdJ hd)
  have hs : Icc d 1 ⊆ J := Icc_subset_Icc hd.le le_rfl
  have hb (t : ℝ) (ht : t ∈ Icc d 1) : 2*m ≤ root b t := by
    rw [show 2*m = root b d by unfold m; ring]
    exact exact_coord.root_mono.monotoneOn hdJ (hs ht) ht.1
  have hc : UniformContinuousOn Real.log (Icc m 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (Real.continuousOn_log.mono
      (fun _ hx => (hm.trans_le hx.1).ne'))
  refine hc.comp_tendstoUniformlyOn_eventually ?_ ?_ (root_limit.mono hs)
  · filter_upwards [eventual_coord, Metric.tendstoUniformlyOn_iff.mp root_limit m hm]
      with n hn he t ht
    have hdist := he t (hs ht)
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨by change m ≤ _; linarith [hb t ht], (hn.solve (hs ht)).1.2⟩
  · intro t ht
    exact ⟨by change m ≤ root b t; linarith [hb t ht], (exact_coord.solve (hs ht)).1.2⟩

/-- Uniformity holds on every compact subset of the full real height domain. -/
theorem full_real_limit :
    TendstoLocallyUniformlyOn Tn T atTop (Ioi (-2 : ℝ)) := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).mpr
  intro K hK hk
  obtain ⟨a,ha,ha'⟩ := hk.exists_forall_le' continuousOn_id
    (show ∀ x ∈ K, -2 < id x from fun _ hx => hK hx)
  obtain ⟨b,hb⟩ := hk.bddAbove
  let d := min (a + 2) 1
  have hd : 0 < d := lt_min (by linarith) zero_lt_one
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hf : ∀ᶠ n in atTop, ∀ k ∈ Iic ⌊b+1⌋₊, ∀ h ∈ J,
      dist (Real.exp^[k] (root (fun x => abel x + 1) h))
        (Real.exp^[k] (root (coord (poly n)) h)) < ε :=
    (eventually_all_finite (Set.finite_Iic _)).mpr
      (fun k _ => Metric.tendstoUniformlyOn_iff.mp (slab_limit k) ε hε)
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.mp
    (negative_limit hd (min_le_right _ _)) ε hε] with n hn hn' y hy
  unfold T Tn extend
  by_cases h : y < -1
  · rw [if_pos h, if_pos h]
    have hy' : a ≤ y := ha' y hy
    exact hn' (y+2) ⟨(min_le_left _ _).trans (by linarith),by linarith⟩
  · rw [if_neg h, if_neg h]
    apply hn _ (Nat.floor_mono (add_le_add_right (hb hy) 1))
    exact ⟨sub_nonneg.mpr (Nat.floor_le (by linarith : 0 ≤ y + 1)),
      by linarith [Nat.lt_floor_add_one (y+1)]⟩

theorem finite_recurrence :
    ∀ᶠ n in atTop, Tn n 0 = 1 ∧ (∀ y : ℝ, -2 < y → Tn n (y+1) = Real.exp (Tn n y)) ∧
      (∀ h ∈ J, Tn n h = approximate n h) :=
  eventual_coord.mono fun _ hc => ⟨hc.at_zero, fun _ hy => hc.shift hy,
    fun _ hh => hc.on_unit hh⟩

open Asymptotics in
/-- A solver-independent formulation with the original three hypotheses.
The use of the real part is exact since the unique solutions are rational. -/
theorem finite_julia_tetration (p : ℕ → Polynomial ℂ)
    (hp : ∀ n : ℕ, 0 < n → (p n).natDegree ≤ n ∧ (p n).eval 0 = 1 ∧
      (fun z : ℂ => Complex.exp (-z) * (p n).eval (Complex.exp z) - (p n).eval z)
        =O[𝓝[≠] (0 : ℂ)] (fun z => z^n)) :
    let g := fun n (x : ℝ) => ((p n).eval (x : ℂ)).re
    (∀ᶠ n in atTop, (∀ x ∈ J, (g n x : ℂ) = (p n).eval (x : ℂ) ∧ 0 < g n x) ∧
      0 < mass (g n) 1 ∧ ∀ h ∈ J, ∃! x : ℝ, x ∈ J ∧ coord (g n) x = h) ∧
    TendstoUniformlyOn (fun n => coord (g n)) (fun x => abel x + 1) atTop J ∧
    TendstoUniformlyOn (fun n h => Real.exp (root (coord (g n)) h)) T atTop J ∧
    TendstoLocallyUniformlyOn (fun n => extend (coord (g n))) T atTop (Ioi (-2 : ℝ)) := by
  have he : ∀ᶠ n in atTop, p n = juliaPoly n :=
    (eventually_gt_atTop 0).mono fun n hn => juliaPoly_unique (juliaSystem_iff_bigO.mpr (hp n hn))
  dsimp only
  refine ⟨?_, normalized_integral.congr ?_, ?_, ?_⟩
  · filter_upwards [he,eventual_roots] with n hn h
    rw [hn]
    exact ⟨fun x hx => ⟨poly_real n x, h.1 x hx⟩,h.2⟩
  · filter_upwards [he] with n hn
    rw [hn]
    exact fun _ _ => rfl
  · apply (tetration_limit.congr_right (g := T) (fun _ hh => (exact_coord.on_unit hh).symm)).congr
    filter_upwards [he] with n hn
    rw [hn]
    exact fun _ _ => rfl
  · apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).mpr
    intro K hs hk
    apply ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).mp
      full_real_limit K hs hk).congr
    filter_upwards [he] with n hn
    rw [hn]
    exact fun _ _ => rfl

end
end FiniteJulia.Reconstruction
