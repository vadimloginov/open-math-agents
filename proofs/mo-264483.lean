import OMAStatements.S_mo_264483
import Mathlib

-- Problem: mo-264483
-- Upstream: https://mathoverflow.net/questions/264483
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_264483

theorem OMA.solution : type_of% @OMA.S_mo_264483.main := by
  intro R inst
  have scale (A : Matrix (Fin 2) (Fin 2) R) (v w : Fin 2 → R) :
      areaForm (A.mulVec v) (A.mulVec w) = A.det * areaForm v w := by
    simp only [areaForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  refine ⟨scale, ?_, ?_⟩
  · intro A
    constructor
    · intro h
      specialize h ![1, 0] ![0, 1]
      rw [scale] at h
      simpa [areaForm] using h
    · intro h v w
      rw [scale, h, one_mul]
  · intro A v w
    rw [scale, A.property, one_mul]
