import OMAStatements.S_mo_473540
import Mathlib
-- ID: mo-473540
-- UTC: 2026-12-22T17:15:44Z
-- SHA: acc091da5503f7490304e395bd577fb21dffe9fd
-- Model: GPT-6

open CategoryTheory OMA.S_mo_473540

theorem OMA.solution : type_of% @OMA.S_mo_473540.main := by
  constructor
  · let M : Base := Discrete.mk ()
    let c : Classes := Quot.mk _ (SingleObj.star _)
    have h : Subsingleton Classes := by
      constructor
      intro x y
      induction x using Quot.inductionOn with
      | _ X =>
        induction y using Quot.inductionOn with
        | _ Y =>
          have e : X = Y := Subsingleton.elim _ _
          subst Y
          rfl
    let e (X : Baseᵒᵖ) : Classes ≃ (X.unop ⟶ M) :=
      { toFun := fun _ => eqToHom (Subsingleton.elim _ _)
        invFun := fun _ => c
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
    refine ⟨M, ⟨NatIso.ofComponents (fun X => (e X).toIso) ?_⟩⟩
    intro X Y f
    ext z
    exact Subsingleton.elim (α := Y.unop ⟶ M) _ _
  · rintro ⟨E, ⟨i⟩⟩
    let e : Unit ≃ (E ⟶ E) := (i.app (Opposite.op E)).toEquiv
    have h : Subsingleton (E ⟶ E) := e.symm.injective.subsingleton
    change Subsingleton (Multiplicative (ZMod 2)) at h
    exact not_subsingleton _ h
