import OMAStatements.S_mo_289903
import Mathlib

-- Problem: mo-289903
-- Upstream: https://mathoverflow.net/questions/289903
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory Limits HomotopicalAlgebra Opposite OMA.S_mo_289903

namespace OMA.Aux_mo_289903

abbrev model : ModelCategory Prop := by
  let _ := cof
  let _ := fib
  let _ := weq
  exact {
    categoryWithCofibrations := cof
    categoryWithFibrations := fib
    categoryWithWeakEquivalences := weq
    cm3c := inferInstanceAs (MorphismProperty.isomorphisms Prop).IsStableUnderRetracts
    cm2 := by refine { toIsStableUnderComposition := ?_, toHasOfPostcompProperty := ?_, toHasOfPrecompProperty := ?_ } <;> constructor <;> intros <;> trivial
    cm3a := by constructor; intros; trivial
    cm3b := by constructor; intros; trivial
    cm4a i p hi _ _ := by
      have : IsIso i := hi.mem
      exact HasLiftingProperty.of_left_iso i p
    cm4b i p hi _ _ := by
      have : IsIso i := hi.mem
      exact HasLiftingProperty.of_left_iso i p
    cm5a := ⟨fun {X _} f => ⟨⟨X, 𝟙 X, f, Category.id_comp f,
      ⟨show IsIso (𝟙 X) from inferInstance, trivial⟩, trivial⟩⟩⟩
    cm5b := ⟨fun {X _} f => ⟨⟨X, 𝟙 X, f, Category.id_comp f,
      show IsIso (𝟙 X) from inferInstance, ⟨trivial, trivial⟩⟩⟩⟩
  }

def oper : ThinOperad where
  operations n := n = 1
  unit := rfl
  substitute n k hn hk := by
    subst n
    simpa using hk 0

lemma fails {O : ThinOperad} (h : IsIdentityOperad O) :
    ¬ ReedyCofibrant h (bar h True) := by
  let _ := algebraColimits h
  let F := (algebraEquivalence h).functor
  let D := latchingForget 0 ⋙ bar h True
  have empty (j : LatchingIndex 0) : False := Nat.not_lt_zero _ j.prop.2
  let c : Cocone D := {
    pt := (algebraEquivalence h).inverse.obj False
    ι := { app := fun j => (empty j).elim
           naturality := by intro j; exact (empty j).elim }
  }
  intro hr
  let f := F.map (latchingMap (bar h True) 0)
  have : IsIso f := hr 0
  exact leOfHom (inv f ≫ F.map (colimit.desc D c)) True.intro

end OMA.Aux_mo_289903

open OMA.Aux_mo_289903

theorem OMA.solution : type_of% @OMA.S_mo_289903.main := by
  let h : IsIdentityOperad oper := fun _ => Iff.rfl
  let _ := model
  let _ := algebraCof h
  let _ := algebraFib h
  let _ := algebraWeq h
  exact ⟨model, oper, h, ModelCategory.transport (algebraEquivalence h) rfl rfl rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, fails h⟩
