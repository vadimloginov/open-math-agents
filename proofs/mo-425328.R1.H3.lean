import OMAReductions.R_mo_425328_R1
import Mathlib

-- Step mo-425328.R1.H3: hypothesis H3 of reduction mo-425328.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_425328


namespace OMA.AuxStep
open OMA.S_mo_425328

inductive Edge : Bool → Bool → Type
  | refl (b : Bool) : Edge b b
  | step : Edge false true

def arrow : SmallCat where
  Obj := Bool
  Hom := Edge
  id := Edge.refl
  comp := fun f g => by
    cases f with
    | refl => exact g
    | step => cases g; exact Edge.step
  id_comp := by intros; rfl
  comp_id := by intro x y f; cases f <;> rfl
  comp_assoc := by
    intro w x y z f g h
    cases f with
    | refl => rfl
    | step => cases g; cases h; rfl

def walk {A : SmallCat} {x y : A.Obj} (f : A.Hom x y) : CatFunctor arrow A where
  obj := fun b => cond b y x
  map := fun {i j} e => by
    change Edge i j at e
    cases e with
    | refl b => exact A.id _
    | step => exact f
  map_id := by intro i; rfl
  map_comp := by
    intro i j k e d
    change Edge i j at e
    change Edge j k at d
    cases e with
    | refl => exact (A.id_comp _).symm
    | step => cases d; exact (A.comp_id f).symm

def constF (A B : SmallCat) (b : B.Obj) : CatFunctor A B where
  obj _ := b
  map _ := B.id b
  map_id _ := rfl
  map_comp _ _ := (B.id_comp _).symm

theorem fixed (T : ∀ A : SmallCat, CatFunctor A A)
    (nat : ∀ {A B} (F : CatFunctor A B), (T A).comp F = F.comp (T B))
    (A : SmallCat) : T A = CatFunctor.id A := by
  have obj (B : SmallCat) (b : B.Obj) : (T B).obj b = b :=
    congrArg (fun F => F.obj PUnit.unit) (nat (constF terminalCat B b)).symm
  have ha : T arrow = CatFunctor.id arrow := by
    have ho := funext (obj arrow)
    generalize T arrow = G at ho ⊢
    obtain ⟨o,m,i,c⟩ := G
    change o = _ at ho
    subst o
    have hm : @m = @(CatFunctor.id arrow).map := by
      funext x y e
      change Edge x y at e
      have u (a b : Edge x y) : a = b := by cases a <;> cases b <;> rfl
      exact u _ _
    cases hm
    rfl
  have hw {x y : A.Obj} (f : A.Hom x y) : (walk f).comp (T A) = walk f := by
    rw [← nat, ha]; rfl
  have ho := funext (obj A)
  generalize T A = G at ho hw ⊢
  obtain ⟨o,m,i,c⟩ := G
  change o = _ at ho
  subst o
  have hm : @m = @(CatFunctor.id A).map := by
    funext x y f
    have h := congrArg (fun F : CatFunctor arrow A =>
      (⟨F.obj false, F.obj true, F.map Edge.step⟩ : Σ a b, A.Hom a b)) (hw f)
    change (⟨x,y,m f⟩ : Σ a b, A.Hom a b) = ⟨x,y,f⟩ at h
    change m f = f
    simpa using h
  cases hm
  rfl

theorem assocF {A B C D : SmallCat} (f : CatFunctor A B) (g : CatFunctor B C)
    (h : CatFunctor C D) : (f.comp g).comp h = f.comp (g.comp h) := rfl

theorem cancel {A B C : SmallCat} (e : CatIso A B) {f g : CatFunctor B C}
    (h : e.toFun.comp f = e.toFun.comp g) : f = g := by
  have t := congrArg (fun k => e.invFun.comp k) h
  rw [← assocF, ← assocF, e.right_inv] at t
  exact t

theorem endo (M : MonoidalBiclosedCat) (s : CatFunctor M.unit M.unit) :
    s = CatFunctor.id M.unit := by
  let L := M.leftUnitor
  let S := fun A => M.tensorMap s (CatFunctor.id A)
  let T := fun A => (L A).invFun.comp ((S A).comp (L A).toFun)
  have rel (A) : (L A).toFun.comp (T A) = (S A).comp (L A).toFun := by
    unfold T
    rw [← assocF, (L A).left_inv]
    rfl
  have nat {A B} (F : CatFunctor A B) : (T A).comp F = F.comp (T B) := by
    have comm : (S A).comp (M.tensorMap (CatFunctor.id M.unit) F) =
        (M.tensorMap (CatFunctor.id M.unit) F).comp (S B) := by
      unfold S
      rw [← M.tensorMap_comp, ← M.tensorMap_comp]
      rfl
    have n : (M.tensorMap (CatFunctor.id M.unit) F).comp (L B).toFun =
        (L A).toFun.comp F := M.leftUnitor_nat F
    apply cancel (L A)
    rw [← assocF, rel, assocF, ← n, ← assocF, comm, assocF,
      ← rel, ← assocF, n, assocF]
  have h := rel M.unit
  rw [fixed T nat] at h
  have hs : S M.unit = CatFunctor.id (M.tensor M.unit M.unit) := by
    have t := congrArg (fun k => k.comp (L M.unit).invFun) h
    rw [assocF, assocF] at t
    change (L M.unit).toFun.comp (L M.unit).invFun =
      (S M.unit).comp ((L M.unit).toFun.comp (L M.unit).invFun) at t
    rw [(L M.unit).left_inv] at t
    exact t.symm
  apply cancel (M.rightUnitor M.unit)
  rw [← M.rightUnitor_nat]
  unfold S at hs
  rw [hs]
  rfl

end OMA.AuxStep

open OMA.S_mo_425328 OMA.AuxStep in
theorem OMA.solution : OMA.R_mo_425328_R1.H3 := by
  intro M
  have ne : Nonempty M.unit.Obj := by
    by_contra h
    have empty (x : M.unit.Obj) : False := h ⟨x⟩
    let F : CatFunctor M.unit (M.lHom terminalCat M.unit) :=
      { obj := fun x => (empty x).elim
        map := fun {x _} _ => (empty x).elim
        map_id := fun x => (empty x).elim
        map_comp := fun {x _ _} _ _ => (empty x).elim }
    exact h ⟨((M.lAdj terminalCat M.unit M.unit).symm F).obj
      ((M.rightUnitor terminalCat).invFun.obj PUnit.unit)⟩
  obtain ⟨x⟩ := ne
  refine ⟨⟨constF M.unit terminalCat PUnit.unit, constF terminalCat M.unit x,
    endo M _, ?_⟩⟩
  rfl
