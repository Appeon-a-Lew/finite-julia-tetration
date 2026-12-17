import FiniteJulia.Strip.PerronComparison
import Mathlib.Topology.Order.Lattice

/-! Local harmonic replacement with additive changes of coordinates.
In each chart a function is represented by its value plus a fixed offset.
On overlaps the difference of offsets must be locally harmonic. -/

namespace FiniteJulia

open Metric Set Filter Topology
noncomputable section

structure PerronAtlas (ι S : Type*) [TopologicalSpace S] where
  domain : ι → Set ℂ
  point : ι → ℂ → S
  offset : ι → ℂ → ℝ
  op : ∀ i, IsOpen (domain i)
  cont : ∀ i, ContinuousOn (point i) (domain i)
  inj : ∀ i, InjOn (point i) (domain i)
  change : ∀ i j x y, x ∈ domain i → y ∈ domain j → point i x = point j y →
    ∃ (g : ℂ → ℂ) (a : ℂ → ℝ), AnalyticAt ℂ g y ∧ g y = x ∧ RealPartAt a y ∧
      ∀ᶠ t in 𝓝 y, point i (g t) = point j t ∧ offset i (g t) + a t = offset j t

namespace PerronAtlas

variable {ι S : Type*} [TopologicalSpace S] (A : PerronAtlas ι S)

def view (i : ι) (u : S → ℝ) (z : ℂ) := u (A.point i z) + A.offset i z

structure Minorant (u : S → ℝ) : Prop where
  nonpos : ∀ s, u s ≤ 0
  cont : ∀ i, ContinuousOn (A.view i u) (A.domain i)
  lower : ∀ i, ∀ z ∈ A.domain i, LowerAt (A.view i u) z

variable {A} {u v : S → ℝ}

theorem Minorant.maximum (hu : A.Minorant u) (hv : A.Minorant v) :
    A.Minorant (fun s => max (u s) (v s)) := by
  have he (i : ι) : A.view i (fun s => max (u s) (v s)) =
      fun z => max (A.view i u z) (A.view i v z) := by
    funext z
    simp only [view, max_add_add_right]
  refine ⟨fun s => max_le (hu.nonpos s) (hv.nonpos s), fun i => ?_, fun i z hz => ?_⟩
  · rw [he]
    exact (hu.cont i).sup (hv.cont i)
  · rw [he]
    exact (hu.lower i z hz).max (hv.lower i z hz)

private theorem transfer {i j : ι} {x y : ℂ} (hx : x ∈ A.domain i) (hy : y ∈ A.domain j)
    (he : A.point i x = A.point j y) (h : RealPartAt (A.view i u) x) :
    RealPartAt (A.view j u) y := by
  obtain ⟨g,a,hg,hgx,ha,ht⟩ := A.change i j x y hx hy he
  have h' : RealPartAt (A.view i u) (g y) := hgx.symm ▸ h
  apply ((h'.comp hg).add ha).congr
  filter_upwards [ht] with t h
  simp only [Pi.add_apply,Function.comp_apply,view,add_assoc,h.1,h.2]

private theorem transfer_cont {i j : ι} {x y : ℂ} (hx : x ∈ A.domain i) (hy : y ∈ A.domain j)
    (he : A.point i x = A.point j y) (h : ContinuousAt (A.view i u) x) :
    ContinuousAt (A.view j u) y := by
  obtain ⟨g,a,hg,hgx,ha,ht⟩ := A.change i j x y hx hy he
  have h' : ContinuousAt (A.view i u) (g y) := hgx.symm ▸ h
  apply ((h'.comp hg.continuousAt).add ha.continuousAt).congr
  filter_upwards [ht] with t h
  simp only [Function.comp_apply,view,add_assoc,h.1,h.2]

/-- Replace one chart by a continuous majorant, harmonic wherever
the value increases. A closed set in the ambient space contains all
changes, and every represented point of that set belongs to this chart. -/
theorem Minorant.replace (hu : A.Minorant u) {i : ι} {f : ℂ → ℝ}
    (hc : ContinuousOn f (A.domain i))
    (hle : ∀ z ∈ A.domain i, A.view i u z ≤ f z)
    (hub : ∀ z ∈ A.domain i, f z ≤ A.offset i z)
    (hra : ∀ z ∈ A.domain i, A.view i u z < f z → RealPartAt f z)
    {K : Set S} (hK : IsClosed K)
    (hfix : ∀ z ∈ A.domain i, A.point i z ∉ K → f z = A.view i u z)
    (hmem : ∀ j y, y ∈ A.domain j → A.point j y ∈ K → A.point j y ∈ A.point i '' A.domain i) :
    ∃ v, A.Minorant v ∧ EqOn (A.view i v) f (A.domain i) := by
  classical
  let g := Function.invFunOn (A.point i) (A.domain i)
  let v (s : S) := if s ∈ A.point i '' A.domain i then
      f (g s) - A.offset i (g s) else u s
  have hv (z : ℂ) (hz : z ∈ A.domain i) :
      v (A.point i z) = f z - A.offset i z := by
    have hg : g (A.point i z) = z := (A.inj i).leftInvOn_invFunOn hz
    simp only [v, if_pos (mem_image_of_mem _ hz), hg]
  have he : EqOn (A.view i v) f (A.domain i) := fun z hz => by
    rw [view,hv z hz,sub_add_cancel]
  have hbound (s : S) : u s ≤ v s ∧ v s ≤ 0 := by
    by_cases hs : s ∈ A.point i '' A.domain i
    · obtain ⟨z,hz,rfl⟩ := hs
      rw [hv z hz]
      exact ⟨le_sub_iff_add_le.mpr (hle z hz),sub_nonpos.mpr (hub z hz)⟩
    · simp only [v, if_neg hs]
      exact ⟨le_rfl, hu.nonpos s⟩
  have hoff (s : S) (hs : s ∉ K) : v s = u s := by
    by_cases h : s ∈ A.point i '' A.domain i
    · obtain ⟨z,hz,rfl⟩ := h
      rw [hv z hz, hfix z hz hs, view, add_sub_cancel_right]
    · simp only [v, if_neg h]
  refine ⟨v,⟨fun s => (hbound s).2,fun j => ?_,fun j y hy => ?_⟩,he⟩
  · intro y hy
    by_cases h : A.point j y ∈ K
    · obtain ⟨x,hx,hxy⟩ := hmem j y hy h
      have hh := (hc.congr he).continuousAt ((A.op i).mem_nhds hx)
      exact (transfer_cont hx hy hxy hh).continuousWithinAt
    · have hh := ((A.cont j).continuousAt ((A.op j).mem_nhds hy)).tendsto
      apply ContinuousAt.continuousWithinAt
      apply ((hu.cont j).continuousAt ((A.op j).mem_nhds hy)).congr
      filter_upwards [hh.eventually_mem (hK.isOpen_compl.mem_nhds h)] with t ht
      exact congrArg (· + A.offset j t) (hoff _ ht).symm
  · rcases (hbound (A.point j y)).1.eq_or_lt with eq|lt
    · apply (hu.lower j y hy).touch (v := A.view j v) (congrArg (· + A.offset j y) eq)
      exact Eventually.of_forall fun t => add_le_add_right (hbound (A.point j t)).1 (A.offset j t)
    · have hk : A.point j y ∈ K := by
        by_contra hn
        exact lt.ne (hoff _ hn).symm
      obtain ⟨x,hx,hxy⟩ := hmem j y hy hk
      have hl : A.view i u x < f x := by
        rw [← he hx, view, view, hxy]
        exact add_lt_add_right lt _
      apply RealPartAt.lower
      apply transfer hx hy hxy
      exact (hra x hx hl).congr (((A.op i).eventually_mem hx).mono fun _ ht => (he ht).symm)

end PerronAtlas
end
end FiniteJulia
