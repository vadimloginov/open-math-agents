import OMAStatements.S_mo_495439
import Mathlib

-- Problem: mo-495439
-- Upstream: https://mathoverflow.net/questions/495439
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495439.main) := by
  intro h
  let R : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.mk₂ ℝ (fun u v => Matrix.vecMulVec u v - Matrix.vecMulVec v u)
      (by intros; ext; simp [Matrix.vecMulVec_apply]; ring)
      (by intros; ext; simp [Matrix.vecMulVec_apply]; ring)
      (by intros; ext; simp [Matrix.vecMulVec_apply]; ring)
      (by intros; ext; simp [Matrix.vecMulVec_apply]; ring)
  obtain ⟨T, hT, hS, hR⟩ := h 2 le_rfl R
    (by
      intro u v
      rw [LieAlgebra.Orthogonal.mem_so]
      ext i j; simp [R, Matrix.vecMulVec_apply]
      linarith [mul_comm (u j) (v i), mul_comm (v j) (u i)])
    (by intro u; ext; simp [R])
    (by
      intro u v w; ext i
      fin_cases i <;> simp [R, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_two] <;> ring)
  have key : ∀ w a b c, T w (Pi.single a 1) c b = 0 := by
    intro w a b c
    have sk : ∀ x i j, T w x i j = - T w x j i := by
      intro x i j
      have := congrFun₂ ((LieAlgebra.Orthogonal.mem_so _ _ _).1 (hT w x)) j i
      simpa using this
    have sy : ∀ a b c : Fin 2, T w (Pi.single a 1) c b = T w (Pi.single b 1) c a := by
      intro a b c
      have := congrFun (hS w (Pi.single a 1) (Pi.single b 1)) c
      simpa [Matrix.mulVec_single_one] using this
    have := sy a b c
    rw [sk _ c a, sy b c a, sk _ a b, sy c a b, sk _ b c] at this
    linarith
  have h0 := congrFun₂ (hR (Pi.single 0 1) (Pi.single 1 1)) 0 1
  have e1 : T (Pi.single 0 1) (Pi.single 1 1) 0 1 = 0 := key _ 1 1 0
  have e2 : T (Pi.single 1 1) (Pi.single 0 1) 0 1 = 0 := key _ 0 1 0
  simp [R, Matrix.vecMulVec_apply, e1, e2] at h0
