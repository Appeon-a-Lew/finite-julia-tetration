import FiniteJulia.Kneser.AbelChart

/-! How the two end estimates control the Cauchy kernel. Using the inverse
coordinate changes the sign of the subtracted kernel times the coordinate.
This is where the subtraction at the lower end is used. -/
open Complex Set Filter Topology
open scoped Real ComplexConjugate
namespace FiniteJulia
noncomputable section

def disk (L : ℂ) := {z : ℂ | ‖z‖ < ‖L‖}

/-- Power estimate in a coordinate that goes to zero at q. -/
def SmallEnd (L : ℂ) (A W : ℂ → ℂ) (q : ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[disk L] q,
    ‖deriv A z‖ * ‖z - q‖ ≤ C ∧ ‖W z‖ ≤ C * ‖z - q‖ ^ beta L

structure EndBounds (L : ℂ) (A : ℂ → ℂ) : Prop where
  upper : SmallEnd L A (cylinder A) L
  lower : SmallEnd L A (cylinder A)⁻¹ (conj L)

/-- The coefficient of the differential before multiplying by the polynomial. -/
def weightedKernel (A : ℂ → ℂ) (x z : ℂ) :=
  deriv A z * kernel (cylinder A) x 1 z * deriv (cylinder A) z

variable {L x z q : ℂ} {A W : ℂ → ℂ}

theorem kernel_coord_inv (hn : ∀ z, W z ≠ 0) (hx : W z ≠ W x) (h1 : W z ≠ W 1) :
    W⁻¹ z * kernel W⁻¹ x 1 z = -(W z * kernel W x 1 z) := by
  have aux (y : ℂ) (hy : W z ≠ W y) :
      (W z)⁻¹ * ((W z)⁻¹ - (W y)⁻¹)⁻¹ = 1 - W z * (W z - W y)⁻¹ := by
    have hz := hn z
    have hny := hn y
    have hd := sub_ne_zero.mpr hy
    rw [← one_div, ← one_div (W y), div_sub_div _ _ hz hny, one_mul, mul_one, inv_div,
      ← neg_sub (W z)]
    field_simp
    ring
  simp only [kernel, Pi.inv_apply, mul_sub, aux x hx, aux 1 h1]
  ring

theorem upperKernel_norm (h : AbelChart L A) (hz : ‖z‖ < ‖L‖)
    (hw : W = cylinder A ∨ W = (cylinder A)⁻¹)
    (hx : W z ≠ W x) (h1 : W z ≠ W 1) :
    ‖weightedKernel A x z‖ = ‖2 * (π : ℂ) * I‖ * ‖deriv A z‖ ^ 2 *
      ‖W z‖ * ‖kernel W x 1 z‖ := by
  have aux : ‖W z * kernel W x 1 z‖ =
      ‖cylinder A z * kernel (cylinder A) x 1 z‖ := by
    rcases hw with rfl | rfl
    · rfl
    · rw [kernel_coord_inv (cylinder_ne_zero A)
        (fun e => hx (congrArg Inv.inv e)) (fun e => h1 (congrArg Inv.inv e)), norm_neg]
  rw [weightedKernel, h.cylinder_deriv hz, mul_assoc _ ‖W z‖, ← norm_mul, aux]
  simp only [norm_mul]
  ring

private theorem kernel_uniform_near_zero {X V : ℂ → ℂ} {p : ℂ}
    (hv : Tendsto V (𝓝[disk L] q) (𝓝 0))
    (hx : ContinuousAt X p) (hn : X p ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in (𝓝 p) ×ˢ (𝓝[disk L] q),
      V u.2 ≠ X u.1 ∧ ‖(V u.2 - X u.1)⁻¹‖ ≤ C := by
  have ht := (hv.comp (tendsto_snd (f := 𝓝 p))).sub
    (hx.tendsto.comp (tendsto_fst (g := 𝓝[disk L] q)))
  have hn' : (0 : ℂ) - X p ≠ 0 := by simpa using hn
  refine ⟨‖(0 - X p)⁻¹‖ + 1, by positivity, ?_⟩
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds hn'),
    (ht.inv₀ hn').norm.eventually (gt_mem_nhds (lt_add_one _))] with u hu hu'
  exact ⟨sub_ne_zero.mp hu, hu'.le⟩

theorem SmallEnd.tendsto (he : SmallEnd L A W q) (hb : 0 < beta L) :
    Tendsto W (𝓝[disk L] q) (𝓝 0) := by
  obtain ⟨C,_,h⟩ := he
  apply squeeze_zero_norm' (h.mono fun _ hz => hz.2)
  have hcont : Continuous (fun z : ℂ => C * ‖z - q‖ ^ beta L) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
      (fun _ => Or.inr hb.le))
  simpa only [sub_self, norm_zero, Real.zero_rpow hb.ne', mul_zero] using
    (hcont.tendsto q).mono_left (nhdsWithin_le_nhds (s := disk L))

theorem SmallEnd.kernel_bound (he : SmallEnd L A W q)
    (h : AbelChart L A) (hx : ‖x‖ < ‖L‖) (hq : ‖q‖ = ‖L‖)
    (hw : W = cylinder A ∨ W = (cylinder A)⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in (𝓝 x) ×ˢ (𝓝[disk L] q),
      ‖weightedKernel A u.1 u.2‖ ≤ C * ‖u.2 - q‖ ^ (beta L - 2) := by
  have hv := he.tendsto (by linarith [h.toUpperFixed.beta_gt_two])
  have aux : ∀ w : ℂ, ‖w‖ < ‖L‖ → ContinuousAt W w ∧ W w ≠ 0 := by
    intro w hw'
    have hh := (h.cylinder_holo hw').continuousAt
    have hn := cylinder_ne_zero A w
    rcases hw with rfl | rfl
    · exact ⟨hh,hn⟩
    · exact ⟨hh.inv₀ hn, inv_ne_zero hn⟩
  obtain ⟨C₁,h₁,hk₁⟩ := kernel_uniform_near_zero hv (aux _ hx).1 (aux _ hx).2
  obtain ⟨C₂,h₂,hk₂⟩ := kernel_uniform_near_zero (X := fun _ => W 1) (p := x) hv
    continuousAt_const (aux 1 (by simpa using h.toUpperFixed.one_lt)).2
  obtain ⟨C,hC,hend⟩ := he
  let D := ‖2 * (π : ℂ) * I‖
  refine ⟨(D + 1) * C ^ 2 * C * (C₁ + C₂), by dsimp [D]; positivity, ?_⟩
  filter_upwards [hk₁, hk₂, tendsto_snd.eventually (hend.and eventually_mem_nhdsWithin)]
    with u hu hv' hu'
  have hz : ‖u.2‖ < ‖L‖ := hu'.2
  have hs : 0 < ‖u.2 - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun e => (ne_of_lt hz) ((congrArg norm e).trans hq)))
  have hd := (le_div_iff₀ hs).mpr hu'.1.1
  have hk : ‖kernel W u.1 1 u.2‖ ≤ C₁ + C₂ :=
    (norm_sub_le _ _).trans (add_le_add hu.2 hv'.2)
  rw [upperKernel_norm h hz hw hu.1 hv'.1]
  calc
    _ ≤ (D + 1) * (C / ‖u.2 - q‖) ^ 2 *
        (C * ‖u.2 - q‖ ^ beta L) * (C₁ + C₂) := by
      have := hu'.1.2
      have hD : 0 ≤ D := norm_nonneg _
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ = _ := by
      rw [Real.rpow_sub hs, Real.rpow_two]
      ring

end
end FiniteJulia
