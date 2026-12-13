import OMAStatements.S_mo_383050
import Mathlib

-- Problem: mo-383050
-- Upstream: https://mathoverflow.net/questions/383050
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_383050 Equiv.Perm

theorem OMA.solution : type_of% @OMA.S_mo_383050.main := by
  intro k
  refine ⟨rfl, fun σ τ => rfl, ?_⟩
  intro σ
  have h : LinearMap.toMatrix' (blockPerm σ) =
      (1 : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ).submatrix
        (Equiv.prodCongrLeft (fun _ : Fin 2 => σ⁻¹)) id := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.submatrix_apply, Matrix.one_apply]
    change (Pi.single j 1 : Fin k × Fin 2 → ℝ) (σ⁻¹ i.1, i.2) = if (σ⁻¹ i.1, i.2) = j then 1 else 0
    rw [Pi.single_apply]
  rw [← LinearMap.det_toMatrix', h, Matrix.det_permute, sign_prodCongrLeft]
  simp [Int.units_sq]
