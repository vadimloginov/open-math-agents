import OMAStatements.S_mo_246955
import Mathlib

-- Problem: mo-246955
-- Upstream: https://mathoverflow.net/questions/246955
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_246955

open OMA.S_mo_246955

variable {P : Type} [PartialOrder P]

def liftOpen (U : RegularOpens P) : RegularOpens (P × ℕᵒᵈ) :=
  ⟨{x | x.1 ∈ U.val}, by
    constructor
    · exact fun x hx y hy => U.property.1 x.1 hx y.1 hy.1
    · intro x h
      apply U.property.2 x.1
      intro q hq
      obtain ⟨r, hr, hu⟩ := h (q, x.2) ⟨hq, le_rfl⟩
      exact ⟨r.1, hr.1, hu⟩⟩

theorem fiber (U : RegularOpens (P × ℕᵒᵈ)) (p : P) (i j : ℕᵒᵈ)
    (h : (p, i) ∈ U.val) : (p, j) ∈ U.val := by
  apply U.property.2
  intro q hq
  exact ⟨(q.1, q.2 ⊓ i), ⟨le_rfl, inf_le_left⟩,
    U.property.1 _ h _ ⟨hq.1, inf_le_right⟩⟩

def restrictOpen (U : RegularOpens (P × ℕᵒᵈ)) : RegularOpens P :=
  ⟨{p | (p, OrderDual.toDual 0) ∈ U.val}, by
    constructor
    · intro p hp q hq
      exact U.property.1 _ hp _ ⟨hq, le_rfl⟩
    · intro p h
      apply U.property.2
      intro q hq
      obtain ⟨r, hr, hu⟩ := h q.1 hq.1
      exact ⟨(r, q.2), ⟨hr, le_rfl⟩, fiber U r (OrderDual.toDual 0) q.2 hu⟩⟩

def iso (P : Type) [PartialOrder P] :
    RegularOpens P ≃o RegularOpens (P × ℕᵒᵈ) where
  toFun := liftOpen
  invFun := restrictOpen
  left_inv _ := rfl
  right_inv U := by
    apply Subtype.ext
    ext x
    exact ⟨fiber U x.1 (OrderDual.toDual 0) x.2,
      fiber U x.1 x.2 (OrderDual.toDual 0)⟩
  map_rel_iff' := by
    intro U V
    constructor
    · intro h p hp
      exact h (show (p, OrderDual.toDual 0) ∈ (liftOpen U).val from hp)
    · intro h x hx
      exact h (show x.1 ∈ U.val from hx)

end OMA.Aux_mo_246955

theorem OMA.solution : type_of% @OMA.S_mo_246955.main := by
  rintro P _ ⟨p⟩
  refine ⟨P × ℕᵒᵈ, inferInstance, ⟨OMA.Aux_mo_246955.iso P⟩, ?_⟩
  intro h
  obtain ⟨q, hq⟩ := h (fun n => (p, OrderDual.toDual n))
    (fun n => ⟨le_rfl, Nat.le_succ n⟩)
  exact Nat.not_succ_le_self (OrderDual.ofDual q.2)
    (hq (OrderDual.ofDual q.2 + 1)).2
