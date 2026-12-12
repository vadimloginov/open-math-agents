import OMAStatements.S_mo_491711
import Mathlib

-- Problem: mo-491711
-- Upstream: https://mathoverflow.net/questions/491711
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_491711.main := by
  refine ⟨fun X U => ⟨id, U.map_id⟩, ?_, ?_, ?_⟩
  · rintro X Y Z U V W ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f ∘ g, (W.map_map g f).symm⟩
  · intro X Y x V
    refine ⟨fun _ => x, Ultrafilter.coe_injective ?_⟩
    rw [Ultrafilter.coe_map, Ultrafilter.coe_pure, Filter.map_const]
  · rintro X Y U y ⟨f, rfl⟩
    exact ⟨f y, Ultrafilter.map_pure f y⟩
