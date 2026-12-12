import OMAStatements.S_mo_477092
import Mathlib

-- Problem: mo-477092
-- Upstream: https://mathoverflow.net/questions/477092
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_477092.main := by
  intro k L _ _ _
  constructor
  · intro X
    let _ : LieRing (X → L) :=
      { toAddCommGroup := inferInstance
        bracket := fun f g x => ⁅f x, g x⁆
        add_lie := fun f g h => funext fun x => add_lie (f x) (g x) (h x)
        lie_add := fun f g h => funext fun x => lie_add (f x) (g x) (h x)
        lie_self := fun f => funext fun x => lie_self (f x)
        leibniz_lie := fun f g h => funext fun x => leibniz_lie (f x) (g x) (h x) }
    let _ : LieAlgebra k (X → L) := {
      lie_smul := fun t f g => funext fun x => lie_smul t (f x) (g x) }
    refine ⟨inferInstance, inferInstance, fun _ _ _ => rfl, ?_⟩
    intro M _ _ _ _
    let _ : LieRingModule (X → L) (X → M) := {
      bracket := fun f m x => ⁅f x, m x⁆
      add_lie := fun f g m => funext fun x => add_lie (f x) (g x) (m x)
      lie_add := fun f m n => funext fun x => lie_add (f x) (m x) (n x)
      leibniz_lie := fun f g m => funext fun x => leibniz_lie (f x) (g x) (m x) }
    let _ : LieModule k (X → L) (X → M) := {
      smul_lie := fun t f m => funext fun x => smul_lie t (f x) (m x)
      lie_smul := fun t f m => funext fun x => lie_smul t (f x) (m x) }
    exact ⟨inferInstance, inferInstance, fun _ _ _ => rfl⟩
  · intro A _ _
    exact ⟨inferInstance, inferInstance, fun _ _ _ _ => rfl⟩
