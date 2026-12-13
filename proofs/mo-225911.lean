import OMAStatements.S_mo_225911
import Mathlib

-- Problem: mo-225911
-- Upstream: https://mathoverflow.net/questions/225911
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_225911

namespace OMA.Aux_mo_225911

lemma bounded {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : Finset V, IsIndepSet G S ∧ S.card = k} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨S, _, rfl⟩
  exact Finset.card_le_univ S

lemma attained {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsIndepSet G S ∧ S.card = indepNum G :=
  Nat.sSup_mem (show Set.Nonempty {k : ℕ | ∃ S : Finset V, IsIndepSet G S ∧ S.card = k} from
    ⟨0, ∅, by simp [IsIndepSet], rfl⟩) (bounded G)

end OMA.Aux_mo_225911

open OMA.Aux_mo_225911

theorem OMA.solution : type_of% @OMA.S_mo_225911.main := by
  intro V W _ _ G H
  have prodInd : ∀ (S : Finset V) (T : Finset W), IsIndepSet G S → IsIndepSet H T →
      IsIndepSet (strongProd G H) (S ×ˢ T) ∧ (S ×ˢ T).card = S.card * T.card := by
    intro S T hS hT
    refine ⟨?_, Finset.card_product S T⟩
    intro p hp q hq h
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    exact h.1 (Prod.ext (h.2.1.resolve_right (hS _ hp₁ _ hq₁))
      (h.2.2.resolve_right (hT _ hp₂ _ hq₂)))
  refine ⟨prodInd, ?_⟩
  · obtain ⟨S, hS, eS⟩ := attained G
    obtain ⟨T, hT, eT⟩ := attained H
    exact le_csSup (bounded (strongProd G H))
      ⟨S ×ˢ T, (prodInd S T hS hT).1, by rw [Finset.card_product, eS, eT]⟩
