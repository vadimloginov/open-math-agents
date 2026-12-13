import OMAStatements.S_mo_374132
import Mathlib

-- Problem: mo-374132
-- Upstream: https://mathoverflow.net/questions/374132
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_374132.main := by
  intro K R M N _ _ _ _ _ _ _ _ _ _ _ φ ψ hφ
  constructor
  · refine ⟨{
      toFun := fun r => (φ r, ψ r)
      map_zero' := Prod.ext (map_zero φ) (map_zero ψ)
      map_one' := Prod.ext (map_one φ) (map_one ψ)
      map_add' := fun x y => Prod.ext (map_add φ x y) (map_add ψ x y)
      map_mul' := fun x y => Prod.ext (map_mul φ x y) (map_mul ψ x y)
      commutes' := fun k => Prod.ext (φ.commutes k) (ψ.commutes k)
      map_star' := fun x => Prod.ext (map_star φ x) (map_star ψ x)
    }, ?_, fun _ => rfl⟩
    exact fun _ _ h => hφ (congrArg Prod.fst h)
  · intro ι F _ _ _ ψs
    refine ⟨{
      toFun := fun r => (φ r, fun i => ψs i r)
      map_zero' := Prod.ext (map_zero φ) (funext fun i => map_zero (ψs i))
      map_one' := Prod.ext (map_one φ) (funext fun i => map_one (ψs i))
      map_add' := fun x y => Prod.ext (map_add φ x y) (funext fun i => map_add (ψs i) x y)
      map_mul' := fun x y => Prod.ext (map_mul φ x y) (funext fun i => map_mul (ψs i) x y)
      commutes' := fun k => Prod.ext (φ.commutes k) (funext fun i => (ψs i).commutes k)
      map_star' := fun x => Prod.ext (map_star φ x) (funext fun i => map_star (ψs i) x)
    }, ?_, fun _ => rfl⟩
    exact fun _ _ h => hφ (congrArg Prod.fst h)
