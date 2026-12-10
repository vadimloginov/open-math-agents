import OMAStatements.S_mo_118626
import Mathlib

-- Problem: mo-118626
-- Upstream: https://mathoverflow.net/questions/118626
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_118626.main := by
  intro n hn A hA
  have hH : A.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  refine ⟨hH.eigenvalues ⟨0, hn⟩, ⇑(hH.eigenvectorBasis ⟨0, hn⟩), ?_, hH.mulVec_eigenvectorBasis _⟩
  intro h
  apply hH.eigenvectorBasis.orthonormal.ne_zero ⟨0, hn⟩
  ext i
  exact congrFun h i
