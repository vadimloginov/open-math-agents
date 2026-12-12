import OMAStatements.S_mo_198958
import Mathlib

-- Problem: mo-198958
-- Upstream: https://mathoverflow.net/questions/198958
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_198958.main := by
  intro A B _ _ _
  let ε : B ⊗[A] B →ₐ[A] B :=
    Algebra.TensorProduct.lift (AlgHom.id A B) (AlgHom.id A B) (fun _ _ => Commute.all _ _)
  let Δ : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B) :=
    Algebra.TensorProduct.map (AlgHom.id A B) Algebra.TensorProduct.includeRight
  let μL : B ⊗[A] (B ⊗[A] B) →ₐ[A] B ⊗[A] B :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (AlgHom.id A _)
      (fun _ _ => Commute.all _ _)
  let μR : B ⊗[A] (B ⊗[A] B) →ₐ[A] B ⊗[A] B :=
    Algebra.TensorProduct.map (AlgHom.id A B) ε
  refine ⟨ε, Δ, μL, μR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rfl
  · intro x y
    rfl
  · intro x y z
    simp [μL, Algebra.TensorProduct.tmul_mul_tmul]
  · intro x y z
    rfl
  · apply Algebra.TensorProduct.ext'
    intro x y
    simp [μL, Δ, Algebra.TensorProduct.tmul_mul_tmul]
  · apply Algebra.TensorProduct.ext'
    intro x y
    simp [μR, Δ, ε]
  · intro x
    simp [ε]
