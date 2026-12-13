import OMAStatements.S_mo_142591
import Mathlib

-- Problem: mo-142591
-- Upstream: https://mathoverflow.net/questions/142591
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_142591.main := by
  intro k B G _ _ _ _ _ _ _ hc
  let R : B →ₗ[k] B :=
    { toFun := fun b => (Fintype.card G : k)⁻¹ • ∑ g : G, g • b
      map_add' := by
        intro x y
        simp only [smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply, smul_comm (M := G) (N := k), ← Finset.smul_sum]
        exact smul_comm _ _ _ }
  have inv (b : B) (g : G) : g • R b = R b := by
    change g • ((Fintype.card G : k)⁻¹ • ∑ h : G, h • b) = _
    rw [smul_comm g, Finset.smul_sum]
    simp only [smul_smul]
    exact congrArg (fun x : B => (Fintype.card G : k)⁻¹ • x)
      (Equiv.sum_comp (Equiv.mulLeft g) (fun h => h • b))
  have fixed (a : B) (ha : ∀ g : G, g • a = a) : R a = a := by
    change (Fintype.card G : k)⁻¹ • (∑ g : G, g • a) = a
    simp only [ha, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hc]
  refine ⟨R, fun _ => rfl, inv, fixed, fun b => fixed _ (inv b), ?_⟩
  intro a b ha
  change (Fintype.card G : k)⁻¹ • (∑ g : G, g • (a * b)) =
    a * ((Fintype.card G : k)⁻¹ • ∑ g : G, g • b)
  simp only [smul_mul', ha, ← Finset.mul_sum, mul_smul_comm]
