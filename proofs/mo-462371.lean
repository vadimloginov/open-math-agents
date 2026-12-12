import OMAStatements.S_mo_462371
import Mathlib

-- Problem: mo-462371
-- Upstream: https://mathoverflow.net/questions/462371
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_462371.main := by
  intro R M N _ _ _ _ _ π hπ
  refine ⟨{
    toFun := fun S => ⟨S.comap π, by
      intro x hx
      change π x ∈ S
      rw [LinearMap.mem_ker.mp hx]
      exact S.zero_mem⟩
    invFun := fun L => L.1.map π
    left_inv := fun S => Submodule.map_comap_eq_of_surjective hπ S
    right_inv := fun L => Subtype.ext (Submodule.comap_map_eq_self L.2)
    map_rel_iff' := by
      intro S T
      exact LinearMap.comap_le_comap_iff (LinearMap.range_eq_top.mpr hπ)
  }, fun _ => rfl, fun _ => rfl⟩
