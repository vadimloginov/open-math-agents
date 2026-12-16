import OMAStatements.S_mo_176680
import Mathlib

-- Problem: mo-176680
-- Upstream: https://mathoverflow.net/questions/176680
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_176680.main := by
  intro n x
  have h := Fintype.card_embedding_eq (α := Fin n) (β := Fin x)
  rw [Fintype.card_fin, Fintype.card_fin] at h
  rw [← h, ← Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin n) (Fin x)),
    Fintype.card_subtype]
  unfold OMA.S_mo_176680.properCliqueColourings
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc i j hij
    by_contra hne
    exact hc i j hne hij
  · intro hc i j hne hij
    exact hne (hc hij)
