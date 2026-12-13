import OMAStatements.S_mo_318996
import Mathlib

-- Problem: mo-318996
-- Upstream: https://mathoverflow.net/questions/318996
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits OMA.S_mo_318996

namespace OMA.Aux_mo_318996

abbrev I := ULift.{1} Bool
abbrev C := (Discrete I)ᵒᵖ ⥤ Type 1

def family (i : I) := { _x : I // i.down = true }

def X : C := (Discrete.opposite I).functor ⋙ Discrete.functor family

def Y : C := (Functor.const _).obj (ULift.{1} Unit)

def reset : X ⟶ X :=
  Functor.whiskerLeft (Discrete.opposite I).functor
    (Discrete.natTrans (F := Discrete.functor family) (G := Discrete.functor family)
      (fun _ => TypeCat.ofHom fun x => ⟨⟨false⟩, x.property⟩))

theorem different : reset ≠ 𝟙 X := by
  intro h
  let i : (Discrete I)ᵒᵖ := Opposite.op (Discrete.mk ⟨true⟩)
  let x : family ⟨true⟩ := ⟨⟨true⟩, rfl⟩
  have he := congrArg (fun f : X ⟶ X => f.app i x) h
  change (⟨⟨false⟩, rfl⟩ : family ⟨true⟩) = x at he
  exact Bool.false_ne_true (congrArg (fun z => z.val.down) he)

theorem impossible (f : Y ⟶ X) : False := by
  let i : (Discrete I)ᵒᵖ := Opposite.op (Discrete.mk ⟨false⟩)
  have x : family ⟨false⟩ := f.app i (ULift.up ())
  exact Bool.false_ne_true x.property

theorem obstruction (M : MaterialUniverse) (e : M.Obj ≌ C) : False := by
  let a := e.inverse.obj X
  let b := e.inverse.obj Y
  have h : Nonempty (Elements M.mem a.asSet) := by
    by_contra hn
    apply different
    apply e.inverse.map_injective
    apply Subtype.ext
    funext x
    exact (hn ⟨x⟩).elim
  obtain ⟨x⟩ := h
  let f : b ⟶ a := (⟨fun _ => x, M.constant b.asSet x⟩ : MaterialUniverse.Hom b a)
  exact impossible ((e.counitIso.app Y).inv ≫ e.functor.map f ≫ (e.counitIso.app X).hom)

end OMA.Aux_mo_318996

open OMA.Aux_mo_318996

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_318996.main) := by
  intro h
  obtain ⟨M, ⟨e⟩⟩ := h C inferInstance
    (FunctorToTypes.monoidalClosed.{1,1,1} (C := (Discrete I)ᵒᵖ)) inferInstance
  exact obstruction M e
