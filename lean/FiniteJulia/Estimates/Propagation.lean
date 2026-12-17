import FiniteJulia.Constants.FixedPoint
import FiniteJulia.Estimates.Contours

open Filter Set
open scoped Topology

namespace FiniteJulia

variable {p : ℕ → ℂ → ℂ} {P : ℂ → ℂ} {M : ℕ → ℝ} {β ν : ℝ}

/-- The contour majorant can be restricted to any subset. -/
theorem Covered.mono {S T : Set ℂ} (h : Covered p P M β ν S) (hTS : T ⊆ S) :
    Covered p P M β ν T := by
  induction h generalizing T with
  | cap C c hc bound =>
    exact .cap C c hc (fun n hn x hx => bound n hn x (hTS hx))
  | @union S U _ _ ihS ihU =>
    have hsplit : T ∩ S ∪ T ∩ U = T := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hTS]
    rw [← hsplit]
    exact .union (ihS inter_subset_right) (ihU inter_subset_right)
  | pull B D c hB hD hc fac eqn decay _ ih =>
    exact .pull B D c hB hD hc
      (fun x hx => fac x (hTS hx))
      (fun x hx => eqn x (hTS hx))
      (fun n hn x hx => decay n hn x (hTS hx))
      (ih (image_mono hTS))

private theorem covered_finset_iUnion {ι : Type*} {U : ι → Set ℂ}
    (t : Finset ι) (hU : ∀ i, Covered p P M β ν (U i)) :
    Covered p P M β ν (⋃ i ∈ t, U i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have he : Covered p P M β ν ∅ :=
      .cap 0 1 zero_lt_one (fun _ _ _ hx => (Set.notMem_empty _ hx).elim)
    simpa using he
  | insert i t _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hU i).union ih

/-- Local majorants on the right and local residual estimates on the left
give a contour majorant on every compact subset of the open norm ball. -/
theorem covered_compact_of_local {L : ℂ} (hL : Complex.exp L = L)
    (him : 0 < L.im) (hpi : L.im < Real.pi / 2)
    (heqn : ∀ x ∈ leftDomain L, residual P x = 0)
    (hdecay : ∀ x ∈ leftDomain L, ∃ S ∈ 𝓝 x, ∃ D c : ℝ, 0 ≤ D ∧ 0 < c ∧
      ∀ n : ℕ, 0 < n → ∀ z ∈ S, ‖residual (p n) z‖ ≤ D * Real.exp (-c * n) * M n)
    (hcap : ∀ x : ℂ, ‖x‖ < ‖L‖ → L.re ≤ x.re → ∃ S ∈ 𝓝 x, Covered p P M β ν S)
    {K : Set ℂ} (hK : IsCompact K) (hKball : K ⊆ Metric.ball 0 ‖L‖) :
    Covered p P M β ν K := by
  have hOpen : IsOpen (leftDomain L) :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have pullStep {x : ℂ} (hx : x ∈ leftDomain L)
      (hnext : ∃ T ∈ 𝓝 (Complex.exp x), Covered p P M β ν T) :
      ∃ S ∈ 𝓝 x, Covered p P M β ν S := by
    obtain ⟨V, hVn, D, c, hD, hc, hV⟩ := hdecay x hx
    obtain ⟨T, hTn, hT⟩ := hnext
    let S := (leftDomain L ∩ V) ∩ Complex.exp ⁻¹' T
    refine ⟨S, inter_mem (inter_mem (hOpen.mem_nhds hx) hVn)
      (Complex.continuous_exp.continuousAt.preimage_mem_nhds hTn), ?_⟩
    refine .pull (Real.exp ‖L‖) D c (Real.exp_pos _).le hD hc ?_
      (fun z hz => heqn z hz.1.1) (fun n hn z hz => hV n hn z hz.1.2) ?_
    · intro z hz
      rw [Complex.norm_exp, Complex.neg_re]
      exact Real.exp_le_exp.mpr ((neg_le_abs z.re).trans
        ((Complex.abs_re_le_norm z).trans hz.1.1.1.le))
    · refine hT.mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2
  -- Transfer a neighborhood majorant backwards through each step in the left domain.
  have pullOrbit (n : ℕ) (x : ℂ)
      (hprev : ∀ k < n, Complex.exp^[k] x ∈ leftDomain L)
      (hnext : ∃ T ∈ 𝓝 (Complex.exp^[n] x), Covered p P M β ν T) :
      ∃ S ∈ 𝓝 x, Covered p P M β ν S := by
    induction n generalizing x with
    | zero => simpa using hnext
    | succ n ih =>
      apply pullStep (by simpa using hprev 0 (Nat.zero_lt_succ n))
      apply ih (Complex.exp x)
      · intro k hk
        rw [← Function.iterate_succ_apply]
        exact hprev _ (Nat.succ_lt_succ hk)
      · rwa [← Function.iterate_succ_apply]
  obtain ⟨hre, hcos, hnorm⟩ := fixedPoint_bounds hL him hpi
  have hlocal (x : ℂ) (hx : x ∈ K) : ∃ S ∈ 𝓝 x, Covered p P M β ν S := by
    have hxnorm : ‖x‖ < ‖L‖ := mem_ball_zero_iff.mp (hKball hx)
    obtain ⟨n, hn, hright, hprev⟩ := finiteOrbit hL hre hcos him hnorm hxnorm
    exact pullOrbit n x hprev (hcap _ hn hright)
  choose U hUn hU using hlocal
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hUn
  exact (covered_finset_iUnion t (fun x : K => hU x x.2)).mono ht

end FiniteJulia
