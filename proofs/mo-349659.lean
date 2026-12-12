import OMAStatements.S_mo_349659
import Mathlib

-- Problem: mo-349659
-- Upstream: https://mathoverflow.net/questions/349659
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




open OMA.S_mo_349659

theorem OMA.solution : type_of% @OMA.S_mo_349659.main := by
  intro G inst
  refine ⟨⟨⟨⊥, rfl⟩, ?_, ?_⟩, ⟨⟨⊥, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro H K hK hH
    change H = ⊥ at hH
    exact le_bot_iff.mp (hH ▸ hK : K ≤ ⊥)
  · intro g H hH
    change H = ⊥ at hH
    simp [hH]
  · change Finite (⊥ : Subgroup G)
    infer_instance
  · intro H K hK hH
    change Finite H at hH
    exact Finite.of_injective (Subgroup.inclusion hK) (Subgroup.inclusion_injective hK)
  · intro g H hH
    change Finite H at hH
    exact (show (H : Set G).Finite from hH).image (conjHom g) |>.to_subtype
  · intro C hC
    refine ⟨⟨⊥, Set.mem_sInter.mpr ?_⟩, ?_, ?_⟩
    · intro F hF
      obtain ⟨H, hH⟩ := (hC F hF).1
      exact (hC F hF).2.1 H ⊥ bot_le hH
    · intro H K hK hH
      exact Set.mem_sInter.mpr fun F hF =>
        (hC F hF).2.1 H K hK (Set.mem_sInter.mp hH F hF)
    · intro g H hH
      exact Set.mem_sInter.mpr fun F hF =>
        (hC F hF).2.2 g H (Set.mem_sInter.mp hH F hF)
