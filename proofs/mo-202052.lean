import OMAStatements.S_mo_202052
import Mathlib

-- Problem: mo-202052
-- Upstream: https://mathoverflow.net/questions/202052
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_202052

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202052.main) := by
  classical
  intro h
  have hs : IsSimpleCStar ℂ := ⟨inferInstance, fun I _ _ => eq_bot_or_eq_top I⟩
  have hf : {z : ℂ | IsStarProjection z}.Finite := by
    apply ((Set.finite_singleton (1 : ℂ)).insert 0).subset
    intro z hz
    exact IsIdempotentElem.iff_eq_zero_or_one.mp (IsStarProjection.isIdempotentElem hz)
  let : Finite (Projections ℂ) := hf.to_subtype
  let : DiscreteTopology (Projections ℂ) := Finite.instDiscreteTopology
  have hg : HasGrassComponent ℂ 2 2 := by
    refine ⟨⟨0, IsStarProjection.zero _⟩, ?_⟩
    rw [connectedComponent_eq_singleton]
    let : Unique (Grass 2 2) := by
      refine ⟨⟨⟨1, IsStarProjection.one _, by simp⟩⟩, ?_⟩
      intro p
      apply Subtype.ext
      change p.val = 1
      have sur : Function.Surjective p.val.mulVecLin := by
        apply LinearMap.range_eq_top.mp
        apply Submodule.eq_top_of_finrank_eq
        simpa [Matrix.rank] using p.property.2
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [Matrix.one_mulVec]
      obtain ⟨v, hv⟩ := sur (Pi.single i 1)
      change p.val.mulVec v = _ at hv
      rw [← hv, Matrix.mulVec_mulVec, p.property.1.isIdempotentElem.eq]
    exact ⟨Homeomorph.homeomorphOfUnique _ _⟩
  obtain ⟨p, ⟨e⟩⟩ := h ℂ hs 2 2 le_rfl hg 1 (by decide)
  rw [connectedComponent_eq_singleton] at e
  let q (i : Fin 2) : Grass 1 2 := by
    refine ⟨Matrix.diagonal (fun j => if j = i then (1 : ℂ) else 0), ⟨?_, ?_⟩, ?_⟩
    · simp [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
    · ext a b
      simp [Matrix.star_apply, Matrix.diagonal_apply, eq_comm]
      split_ifs <;> simp <;> grind
    · rw [Matrix.rank_diagonal, Fintype.card_subtype]
      simp [Finset.filter_eq']
  have he : q 0 = q 1 := e.symm.injective (Subsingleton.elim _ _)
  have he' := congrArg (fun x : Grass 1 2 => x.val 0 0) he
  simp [q] at he'
