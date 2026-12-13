import OMAStatements.S_mo_313604
import Mathlib

-- Problem: mo-313604
-- Upstream: https://mathoverflow.net/questions/313604
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_313604.main := by
  have movePlane (n : ℕ) (P Q : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (h : Module.finrank ℝ P = Module.finrank ℝ Q) :
      ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        Submodule.map U.toLinearMap P = Q := by
    let e := (stdOrthonormalBasis ℝ P).equiv (stdOrthonormalBasis ℝ Q) (finCongr h)
    let L := Q.subtypeₗᵢ.comp e.toLinearIsometry
    refine ⟨L.extend.toLinearIsometryEquiv rfl, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change L.extend (↑(⟨x, hx⟩ : P)) ∈ Q
      rw [L.extend_apply]
      exact (e ⟨x, hx⟩).property
    · intro hy
      obtain ⟨x, hx⟩ := e.surjective (⟨y, hy⟩ : Q)
      refine ⟨x, x.property, ?_⟩
      change L.extend (↑x) = y
      rw [L.extend_apply]
      exact congrArg Subtype.val hx
  refine ⟨movePlane, ?_⟩
  intro n K hK P Q
  obtain ⟨U, hU⟩ := movePlane n P.val Q.val (P.property.trans Q.property.symm)
  exact hK U P Q hU
