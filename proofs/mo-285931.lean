import OMAStatements.S_mo_285931
import Mathlib

-- Problem: mo-285931
-- Upstream: https://mathoverflow.net/questions/285931
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_285931.main := by
  intro α
  constructor
  · intro h s hs
    constructor
    intro e
    apply hs.2
    intro x _
    obtain ⟨y, rfl⟩ := Finite.surjective_of_injective
      (Subtype.val_injective.comp e.injective) x
    exact (e y).property
  · intro h
    by_contra hf
    let : Infinite α := ⟨hf⟩
    obtain ⟨e⟩ : Nonempty (Option α ≃ α) :=
      Cardinal.eq.mp (Cardinal.mk_option.trans Cardinal.mk_add_one_eq)
    let f : α → α := e ∘ some
    have hs : Set.range f ⊂ Set.univ := by
      refine ⟨Set.subset_univ _, ?_⟩
      intro sub
      obtain ⟨x, hx⟩ := sub (Set.mem_univ (e none))
      have he : some x = none := e.injective hx
      cases he
    exact (h _ hs).false (Equiv.ofInjective f (e.injective.comp (Option.some_injective α)))
