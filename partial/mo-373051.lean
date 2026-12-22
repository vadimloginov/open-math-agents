import OMAStatements.S_mo_373051
import Mathlib
-- ID: mo-373051
-- UTC: 2026-12-22T19:04:39Z
-- Source: b347485f88b7f576d040e3fba66f5062e1eb1fa1
-- Model: GPT-6
-- Density can be tested upstairs on the union of projective fibers.
-- Still needed: a nonprojective compact Kahler example admitting a projective
-- deformation and an obstruction to this density in every deformation.

open OMA.S_mo_373051 Filter Topology

theorem OMA.partial_1 {n : ℕ} {X : Type} [TopologicalSpace X]
    {A : Atlas (n + 1) X} {π : X → ℂ}
    (ha : ComplexAtlas A) (hp : ProperSubmersion A π) (P : Set ℂ) :
    Metric.ball 0 1 ⊆ closure P ↔ Dense (π ⁻¹' P) := by
  constructor
  · intro h x
    have hx : π x ∈ closure P := h (by rw [← hp.2.1]; exact Set.mem_range_self x)
    obtain ⟨hz, hf⟩ := hp.2.2.2 x
    let u : ℂ → Coordinate (n + 1) := fun t _ => t - π x
    have ht : Tendsto u (𝓝 (π x)) (𝓝 (A x x)) := by
      rw [hz]
      apply tendsto_pi_nhds.mpr
      intro i
      simpa [u] using (show Tendsto (fun z : ℂ => z) (𝓝 (π x)) (𝓝 (π x)) from tendsto_id).sub
        (tendsto_const_nhds (x := π x))
    have hm := (A x).map_source (ha.1 x)
    have hs := ((A x).continuousAt_symm hm).tendsto.comp ht
    rw [(A x).left_inv (ha.1 x)] at hs
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨t, ⟨ht', hv⟩, hP⟩ := mem_closure_iff_nhds.mp hx _
      (inter_mem (ht ((A x).open_target.mem_nhds hm)) (hs hV))
    refine ⟨(A x).symm (u t), hv, ?_⟩
    change π ((A x).symm (u t)) ∈ P
    rw [hf _ ((A x).map_target ht'), (A x).right_inv ht']
    simpa [u] using hP
  · intro h
    rw [← hp.2.1]
    rintro _ ⟨x, rfl⟩
    exact hp.1.closure_preimage_subset P (h x)
