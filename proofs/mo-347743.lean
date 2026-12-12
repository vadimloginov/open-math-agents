import OMAStatements.S_mo_347743
import Mathlib

-- Problem: mo-347743
-- Upstream: https://mathoverflow.net/questions/347743
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_347743
namespace OMA.Aux_mo_347743

abbrev D := ℕ ⊕ₗ ℤ

theorem splitD {P : D → Prop} (x : D)
    (l : ∀ n : ℕ, P (toLex (.inl n))) (r : ∀ z : ℤ, P (toLex (.inr z))) : P x := by
  obtain ⟨y, rfl⟩ := toLex.surjective x
  cases y with
  | inl n => exact l n
  | inr z => exact r z

def nextD (x : D) : D := toLex ((ofLex x).map Nat.succ (· + 1))

def model : DiscreteOrder where
  carrier := D
  instLinearOrder := inferInstance
  zero := toLex (.inl 0)
  succ := nextD
  zero_le x := by
    refine splitD x (fun n => ?_) (fun z => ?_)
    · exact Sum.Lex.inl_le_inl_iff.mpr (Nat.zero_le n)
    · exact Sum.Lex.inl_le_inr _ _
  lt_succ x := by
    cases x using splitD
    · rename_i n; exact Sum.Lex.inl_lt_inl_iff.mpr (Nat.lt_succ_self n)
    · rename_i z; exact Sum.Lex.inr_lt_inr_iff.mpr (show z < z + 1 by omega)
  lt_succ_iff x y := by
    cases x using splitD <;> cases y using splitD
    · exact Sum.Lex.inl_lt_inl_iff.trans
        (Nat.lt_succ_iff.trans Sum.Lex.inl_le_inl_iff.symm)
    · exact iff_of_true (Sum.Lex.inl_lt_inr _ _) (Sum.Lex.inl_le_inr _ _)
    · exact iff_of_false Sum.Lex.not_inr_lt_inl Sum.Lex.not_inr_le_inl
    · rename_i z w; exact Sum.Lex.inr_lt_inr_iff.trans
        ((show z < w + 1 ↔ z ≤ w by omega).trans Sum.Lex.inr_le_inr_iff.symm)
  zero_or_succ x := by
    cases x using splitD
    · rename_i n; cases n with
      | zero => exact Or.inl rfl
      | succ n => exact Or.inr ⟨toLex (.inl n), rfl⟩
    · rename_i z; refine Or.inr ⟨toLex (.inr (z - 1)), ?_⟩
      change toLex (Sum.inr z : ℕ ⊕ ℤ) = toLex (.inr (z - 1 + 1))
      rw [sub_add_cancel]

def leftSide (x : D) : Prop := (ofLex x).isLeft = true

theorem failure : ¬ TI_omega2 model (fun a _ => leftSide a) ∧
    ¬ OrdInd model (fun a => ∀ _ : model.carrier, leftSide a) := by
  have bad : ¬ leftSide (toLex (.inr 0)) := by unfold leftSide; decide
  constructor
  · intro h
    apply bad
    refine h ?_ (toLex (.inr 0) : D) model.zero
    intro a b
    cases a using splitD
    · exact fun _ => rfl
    rename_i z
    intro ih
    exact ih (toLex (.inr (z - 1)) : D) b
      (Or.inl (Sum.Lex.inr_lt_inr_iff.mpr (show z - 1 < z by omega)))
  · intro h
    apply bad
    refine h (fun _ => rfl) ?_ (toLex (.inr 0) : D) model.zero
    intro a
    cases a using splitD
    · exact fun _ _ => rfl
    · exact fun ih b => ih b

end OMA.Aux_mo_347743

open OMA.Aux_mo_347743

theorem OMA.solution : type_of% @OMA.S_mo_347743.main := by
  refine ⟨?_, model, (fun a _ => leftSide a), failure⟩
  intro M C hc
  let := M.instLinearOrder
  constructor
  · intro ti
    constructor
    · intro R hr a step b
      refine ti _ (hc.2 R hr a) ?_ M.zero b
      intro x y ih
      exact step y fun z hz => ih x z (.inr ⟨rfl, hz⟩)
    · intro R hr base step
      apply ti R hr
      intro a b ih
      rcases M.zero_or_succ a with rfl | ⟨x, rfl⟩
      · exact base b
      · exact step x (fun y => ih x y (.inl (M.lt_succ x))) b
  · rintro ⟨strong, ordinary⟩ R hr step
    have row (x : M.carrier) (prev : ∀ y : M.carrier, y < x → ∀ b, R y b) :
        ∀ b, R x b := by
      apply strong R hr x
      intro b ih
      apply step
      intro y c h
      rcases h with lt | ⟨eq, lt⟩
      · exact prev y lt c
      · change y = x at eq
        subst y
        exact ih c lt
    intro a b
    refine ordinary _ (hc.1 R hr) ?_ ?_ a b a le_rfl
    · intro c x hx
      exact row x (fun y hy => False.elim
        ((not_lt_of_ge (M.zero_le y)) (lt_of_lt_of_le hy hx))) c
    · intro z ih c x hx
      exact row x (fun y hy d => ih d y
        ((M.lt_succ_iff y z).mp (lt_of_lt_of_le hy hx))) c
