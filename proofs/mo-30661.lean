import OMAStatements.S_mo_30661
import Mathlib

-- Problem: mo-30661
-- Upstream: https://mathoverflow.net/questions/30661
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_30661

lemma key {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology X]
    (hY : ∀ s : Set Y, IsOpen s → s = ∅ ∨ s = Set.univ) (x1 x2 : X) (hne : x1 ≠ x2)
    (h : X ≃ₜ Y) : False := by
  have ho := hY (h '' {x1}) (h.isOpenMap _ (isOpen_discrete _))
  rcases ho with ho | ho
  · have : h x1 ∈ h '' {x1} := Set.mem_image_of_mem _ rfl
    rw [ho] at this; exact this
  · have : h x2 ∈ h '' {x1} := by rw [ho]; trivial
    obtain ⟨y, hy, hxy⟩ := this
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hne (h.injective hxy)

end OMA.Aux_mo_30661

theorem OMA.solution : type_of% @OMA.S_mo_30661.main := by
  refine ⟨Option Bool, Option Bool, ⊥, ⊤, id, continuous_top, Function.bijective_id,
    ⟨fun h => ?_⟩⟩
  exact @OMA.Aux_mo_30661.key (Option Bool) (Option Bool) ⊥ ⊤ (@DiscreteTopology.mk _ ⊥ rfl) (fun s hs => (TopologicalSpace.isOpen_top_iff s).mp hs)
    (some true) none (by simp) h
