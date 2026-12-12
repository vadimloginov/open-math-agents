import OMAStatements.S_mo_490872
import Mathlib

-- Problem: mo-490872
-- Upstream: https://mathoverflow.net/questions/490872
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_490872.main := by
  intro H _ G L
  let f : G ⧸ L.subgroupOf G → H ⧸ L :=
    Quotient.map' G.subtype fun a b => by
      simp only [QuotientGroup.leftRel_eq]
      exact id
  refine ⟨f, ⟨fun _ => rfl, ?_, ?_⟩, ?_⟩
  · intro g q
    induction q using Quotient.inductionOn
    rfl
  · intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        change ((a : H) : H ⧸ L) = ((b : H) : H ⧸ L) →
          (a : G ⧸ L.subgroupOf G) = (b : G ⧸ L.subgroupOf G)
        rw [QuotientGroup.eq, QuotientGroup.eq]
        exact id
  · intro j hj
    funext q
    induction q using Quotient.inductionOn with
    | _ g => exact hj.1 g
