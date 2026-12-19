import OMAStatements.S_mo_134419
import Mathlib

-- Problem: mo-134419
-- Upstream: https://mathoverflow.net/questions/134419
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_134419.main := by
  intro k₀ k R B _ _ _ _ _ _ τ σ d j A u v ω s t h c hv hc h1 h2 hs y
  have hinjC : Function.Injective (σ.mapMatrix A).mulVec := by
    intro x x' hx
    apply hs
    have e1 := h2 x
    have e2 := h2 x'
    rw [hx, e2] at e1
    exact (smul_right_injective B (pow_ne_zero j hc) e1).symm
  have hu : IsUnit (σ.mapMatrix A) := Matrix.mulVec_injective_iff_isUnit.mp hinjC
  have hdet : IsUnit A.det := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det] at hu
    exact isUnit_iff_ne_zero.mpr (fun h0 => by simp [h0] at hu)
  have hk : IsUnit (τ.mapMatrix A) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hdet.map τ
  have hinj : Function.Injective (τ.mapMatrix A).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hk
  have hsurj : Function.Surjective (τ.mapMatrix A).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hk
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨x, ?_, ?_⟩
  · show u x * ω ^ j = v y
    rw [← h1, hx]
  · intro x' hx'
    apply hinj
    apply hv
    rw [h1, hx', hx]
