import OMAStatements.S_mo_208205
import Mathlib

-- Problem: mo-208205
-- Upstream: https://mathoverflow.net/questions/208205
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_208205.main := by
  intro G L _ _ _ _ r b
  let P := (G × Fin r) → ℤ
  let e := Pi.basisFun ℤ (G × Fin r)
  let T : G → P →ₗ[ℤ] P := fun g => e.constr ℤ fun p => e (g * p.1, p.2)
  have he (g : G) (p : G × Fin r) : T g (e p) = e (g * p.1, p.2) := by
    simp only [T, Module.Basis.constr_basis]
  let act : DistribMulAction G P := {
    smul := fun g x => T g x
    one_smul := by
      have h : T 1 = LinearMap.id := e.ext fun i => by simp [he]
      intro x
      exact LinearMap.congr_fun h x
    mul_smul := by
      intro g k x
      have h : T (g * k) = (T g).comp (T k) :=
        e.ext fun i => by simp [he, mul_assoc]
      exact LinearMap.congr_fun h x
    smul_zero := fun g => map_zero (T g)
    smul_add := fun g => map_add (T g)
  }
  let φ : P →ₗ[ℤ] L := e.constr ℤ fun p => p.1 • b p.2
  have hp (p : G × Fin r) : φ (e p) = p.1 • b p.2 := by simp only [φ, Module.Basis.constr_basis]
  refine ⟨P, inferInstance, act, e, φ, he, ?_, ?_⟩
  · intro g x
    have h : φ.comp (T g) = (DistribSMul.toLinearMap ℤ L g).comp φ := by
      apply e.ext
      intro i
      change φ (T g (e i)) = g • φ (e i)
      rw [he, hp, hp]
      exact mul_smul _ _ _
    exact LinearMap.congr_fun h x
  · let s : L →ₗ[ℤ] P := b.constr ℤ fun i => e (1, i)
    have h : φ.comp s = LinearMap.id := by
      apply b.ext
      intro i
      simp [s, hp]
    exact fun y => ⟨s y, LinearMap.congr_fun h y⟩
