import OMAStatements.S_mo_164371
import Mathlib
-- ID: mo-164371
-- UTC: 2026-12-23T05:07:30Z
-- SHA: 07de26981b800699d480ebf2cef49d204b0fb096
-- Model: GPT-6
-- Main checkout: 556ce3f1587c4479b37409aea777af3f5c024fa0
-- The case of a free countably complete ultrafilter remains open here.
open Filter Topology OMA.S_mo_164371
universe u

theorem OMA.partial_1 (X : Type u) [TopologicalSpace X] [DiscreteTopology X]
    (small : ∀ v : Ultrafilter X, (∀ x, ¬ ({x} : Set X) ∈ v) →
      ∃ f : X → ℕ, Tendsto f v atTop) : IsRealcompact X := by
  classical
  let e : X → (X → ℝ) → ℝ := fun x f => f x
  have inj : Function.Injective e := by
    intro x y h
    by_contra hn
    have := congrFun h (fun z => if x = z then (1 : ℝ) else 0)
    simp [e, hn] at this
  refine ⟨_, e, ⟨⟨isInducing_iff_nhds.mpr ?_, inj⟩, ?_⟩⟩
  · intro x
    refine le_antisymm (map_le_iff_le_comap.mp (continuous_of_discreteTopology (f := e)).continuousAt) ?_
    rw [nhds_discrete X, le_pure_iff]
    let f : X → ℝ := fun z => if x = z then 1 else 0
    refine mem_comap.mpr ⟨{g | 0 < g f}, (isOpen_lt continuous_const (continuous_apply f)).mem_nhds (by simp [e,f]), ?_⟩
    intro y hy
    by_contra hn
    change y ≠ x at hn
    change 0 < f y at hy
    simp [f, Ne.symm hn] at hy
  · rw [isClosed_iff_ultrafilter]
    intro z w hw hr
    obtain ⟨a, ha⟩ := Filter.nonempty_of_mem (show Set.range e ∈ (w : Filter _) from hr)
    obtain ⟨b, rfl⟩ := ha
    let : Nonempty X := ⟨b⟩
    let r := Function.invFun e
    have h : Tendsto e (↑(w.map r) : Filter X) (𝓝 z) := by
      change Tendsto e (Filter.map r w) _
      rw [tendsto_map'_iff]
      apply Tendsto.congr' _ (show Tendsto id w (𝓝 z) from hw)
      filter_upwards [show Set.range e ∈ (w : Filter _) from hr] with y hy
      exact (Function.invFun_eq hy).symm
    by_contra hz
    have free : ∀ x, ¬ ({x} : Set X) ∈ w.map r := by
      intro x hx
      have hx' : Tendsto e (↑(w.map r) : Filter X) (𝓝 (e x)) :=
        tendsto_const_nhds.congr' (by filter_upwards [show {x} ∈ (↑(w.map r) : Filter X) from hx] with y hy; rw [Set.mem_singleton_iff.mp hy])
      exact hz ⟨x, tendsto_nhds_unique hx' h⟩
    obtain ⟨f, hf⟩ := small _ free
    exact not_tendsto_atTop_of_tendsto_nhds (tendsto_pi_nhds.mp h (fun x => (f x : ℝ))) (tendsto_natCast_atTop_atTop.comp hf)

theorem OMA.partial_2 (X : Type u) [TopologicalSpace X]
    (small : ∀ v : Ultrafilter X, (∀ x, ¬ ({x} : Set X) ∈ v) →
      ∃ f : X → ℕ, Tendsto f v atTop) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X), IsRealcompactProjectiveCover p := by
  refine ⟨X, ⊥, id, ?_, ?_, Function.surjective_id, ?_, ?_⟩
  · let : TopologicalSpace X := ⊥
    let : DiscreteTopology X := ⟨rfl⟩
    exact OMA.partial_1 X small
  · exact continuous_bot
  · intro P t _ f _ hf
    exact ⟨Function.surjInv hf, continuous_bot, funext (Function.surjInv_eq hf)⟩
  · intro q _ h
    exact ⟨@Homeomorph.refl X ⊥, h.symm⟩

#print axioms OMA.partial_1
#print axioms OMA.partial_2
