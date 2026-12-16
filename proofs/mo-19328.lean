import OMAStatements.S_mo_19328
import Mathlib

-- Problem: mo-19328
-- Upstream: https://mathoverflow.net/questions/19328
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_19328 Metric Set Topology Filter

theorem OMA.solution : type_of% @OMA.S_mo_19328.main := by
  intro Y t c sep X _ _ n _ _ _ _
  let : UniformSpace Y := uniformSpaceOfCompactR1
  have he : IsUniformInducing (incl n) :=
    (isUniformEmbedding_set_inclusion ball_subset_closedBall).isUniformInducing
  constructor
  · rintro ⟨h, F, hF, hEq, _⟩
    refine ⟨h, ?_⟩
    rw [show Subtype.val ∘ h = F ∘ incl n from funext fun x => (hEq x).symm]
    exact (CompactSpace.uniformContinuous_of_continuous hF).comp he.uniformContinuous
  rintro ⟨h, hu⟩
  have hd : DenseRange (incl n) := by
    apply (denseRange_inclusion_iff ball_subset_closedBall).2
    rw [closure_ball _ one_ne_zero]
  refine ⟨h, _, (uniformContinuous_uniformly_extend he hd hu).continuous,
    uniformly_extend_of_ind he hd hu, ?_⟩
  intro z hz
  by_contra hn
  let y : ↥(Xᶜ) := ⟨_, hn⟩
  let L := comap (incl n) (𝓝 z)
  have : NeBot L := (he.isDenseInducing hd).comap_nhds_neBot z
  have ht : Tendsto h L (𝓝 y) :=
    tendsto_subtype_rng.2 (uniformly_extend_spec he hd hu z)
  have hi : Tendsto (incl n) L (𝓝 (incl n (h.symm y))) := by
    simpa [Function.comp_def] using
      (he.uniformContinuous.continuous.tendsto _).comp ((h.symm.continuous.tendsto y).comp ht)
  have eq : incl n (h.symm y) = z := tendsto_nhds_unique hi tendsto_comap
  have hb : z.val ∈ ball 0 1 := eq ▸ show (incl n (h.symm y)).val ∈ ball 0 1 from
    (h.symm y).property
  exact (ne_of_lt (mem_ball.mp hb)) (mem_sphere.mp hz)
