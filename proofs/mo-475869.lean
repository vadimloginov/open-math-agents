import OMAStatements.S_mo_475869
import Mathlib

-- Problem: mo-475869
-- Upstream: https://mathoverflow.net/questions/475869
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_475869
open OMA.S_mo_475869
universe u v
variable {E : Cat.{v}} {S : Cat.{u}} (t : GeomMorphism E S)

def tr {X : S.Obj} {Y : E.Obj} :
    S.Hom X (t.dirImg.obj Y) ≃ E.Hom (t.invImg.obj X) Y where
  toFun f := E.comp (t.invImg.map f) (t.adj.counit.app Y)
  invFun g := S.comp (t.adj.unit.app X) (t.dirImg.map g)
  left_inv f := by
    have h := t.adj.unit.naturality f
    dsimp [idFunctor, compFunctor] at h
    dsimp only
    erw [t.dirImg.map_comp, ← S.assoc, ← h, S.assoc, t.adj.right_triangle, S.comp_id]
  right_inv g := by
    have h := t.adj.counit.naturality g
    dsimp [idFunctor, compFunctor] at h
    dsimp only
    erw [t.invImg.map_comp, E.assoc, h, ← E.assoc, t.adj.left_triangle, E.id_comp]

lemma post {X : S.Obj} {Y Z : E.Obj} (f : S.Hom X (t.dirImg.obj Y)) (g : E.Hom Y Z) :
    tr t (S.comp f (t.dirImg.map g)) = E.comp (tr t f) g := by
  have h := t.adj.counit.naturality g
  dsimp [idFunctor, compFunctor] at h
  dsimp only [tr, Equiv.coe_fn_mk]
  erw [t.invImg.map_comp, E.assoc, h, E.assoc]

lemma term : PreservesTerminal (shapeCatMonad t).endofunctor := by
  intro T h X
  obtain ⟨⟨a⟩, b⟩ := t.invImg_preserves_terminal T h (t.invImg.obj X)
  exact ⟨⟨(tr t).symm a⟩, fun f g => (tr t).injective (b _ _)⟩

lemma pb : PreservesPullbacks (shapeCatMonad t).endofunctor := by
  intro P X Y Z p q f g h
  obtain ⟨c,d⟩ := t.invImg_preserves_pullbacks p q f g h
  dsimp only [shapeCatMonad, compFunctor]
  refine ⟨by erw [← t.dirImg.map_comp, ← t.dirImg.map_comp, c], ?_⟩
  intro W a b e
  have k := congrArg (tr t) e
  erw [post, post] at k
  obtain ⟨⟨l,r,s⟩,uniq⟩ := d _ _ _ k
  constructor
  · refine ⟨(tr t).symm l, (tr t).injective ?_, (tr t).injective ?_⟩
    · erw [post, Equiv.apply_symm_apply, r]
    · erw [post, Equiv.apply_symm_apply, s]
  · intro i j i₁ i₂ j₁ j₂
    apply (tr t).injective
    apply uniq
    all_goals erw [← post]; apply congrArg; assumption

variable {M : CatMonad S}

lemma extH {A B : EMObj M} {f g : EMHom M A B} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  congr

def coun (N : CatMonad S) :
    NatTrans (compFunctor (emFree N) (emForget N)) (idFunctor (EMCat N)) where
  app A := ⟨A.act, A.act_mult.symm⟩
  naturality f := extH f.comm.symm

def realize (T : LexMonad S) : GeomMorphism (EMCat T.monad) S where
  invImg := emFree T.monad
  dirImg := emForget T.monad
  adj := ⟨T.monad.unit, coun T.monad, fun X => extH (T.monad.right_unit X),
    fun A => A.act_unit⟩
  invImg_preserves_terminal := by
    intro X h A
    have ht := T.preserves_terminal X h
    obtain ⟨⟨a⟩,b⟩ := ht A.carrier
    exact ⟨⟨⟨a, (ht _).2 _ _⟩⟩, fun f g => extH (b _ _)⟩
  invImg_preserves_pullbacks := by
    intro P X Y Z p q f g h
    obtain ⟨c,d⟩ := T.preserves_pullbacks p q f g h
    refine ⟨extH c, ?_⟩
    intro W a b e
    obtain ⟨⟨l,r,s⟩,uniq⟩ := d W.carrier a.hom b.hom (congrArg EMHom.hom e)
    constructor
    · refine ⟨⟨l, ?_⟩, extH r, extH s⟩
      let F := T.monad.endofunctor
      have eqn {D : S.Obj} (m : S.Hom P D)
          (z : EMHom T.monad W ((emFree T.monad).obj D))
          (hz : S.comp l (F.map m) = z.hom) :
          S.comp (S.comp (F.map l) (T.monad.mult.app P)) (F.map m) =
            S.comp W.act z.hom := by
        have n : S.comp (F.map (F.map m)) (T.monad.mult.app D) =
            S.comp (T.monad.mult.app P) (F.map m) := T.monad.mult.naturality m
        erw [S.assoc, ← n, ← S.assoc, ← F.map_comp, hz]
        exact z.comm.symm
      exact (d _ (S.comp W.act a.hom) (S.comp W.act b.hom) (by erw [S.assoc W.act a.hom, S.assoc W.act b.hom,
        show S.comp a.hom (F.map f) = S.comp b.hom (F.map g) from congrArg EMHom.hom e])).2
        _ _ ((S.assoc _ _ _).trans (congrArg (S.comp W.act) r))
        ((S.assoc _ _ _).trans (congrArg (S.comp W.act) s)) (eqn p a r) (eqn q b s)
    · intro i j i₁ i₂ j₁ j₂
      exact extH (uniq _ _ (congrArg EMHom.hom i₁) (congrArg EMHom.hom i₂)
        (congrArg EMHom.hom j₁) (congrArg EMHom.hom j₂))

def comparison : CatFunctor E (EMCat (shapeCatMonad t)) where
  obj X := ⟨t.dirImg.obj X, t.dirImg.map (t.adj.counit.app X), t.adj.right_triangle X, by
    have h := congrArg t.dirImg.map (t.adj.counit.naturality (t.adj.counit.app X))
    erw [t.dirImg.map_comp, t.dirImg.map_comp] at h
    exact h⟩
  map f := ⟨t.dirImg.map f, by
    have h := congrArg t.dirImg.map (t.adj.counit.naturality f)
    erw [t.dirImg.map_comp, t.dirImg.map_comp] at h
    exact h.symm⟩
  map_id X := extH (t.dirImg.map_id X)
  map_comp f g := extH (t.dirImg.map_comp f g)

lemma equivEM (i : NatTrans M.endofunctor (idFunctor S))
    (a : ∀ X, S.comp (M.unit.app X) (i.app X) = S.id X)
    (b : ∀ X, S.comp (i.app X) (M.unit.app X) = S.id (M.endofunctor.obj X)) :
    IsCatEquivalence (emForget M) := by
  have inv (A : EMObj M) : S.comp A.act (M.unit.app A.carrier) =
      S.id (M.endofunctor.obj A.carrier) := by
    have h : A.act = i.app A.carrier := by
      calc
        _ = S.comp (S.comp (i.app A.carrier) (M.unit.app A.carrier)) A.act := by
          erw [b, S.id_comp]
        _ = _ := by erw [S.assoc, A.act_unit, S.comp_id]
    erw [h, b]
  let j : NatTrans (idFunctor (EMCat M)) (compFunctor (emFree M) (emForget M)) :=
    { app := fun A => ⟨M.unit.app A.carrier, (inv A).trans (M.right_unit _).symm⟩
      naturality := fun f => extH (M.unit.naturality f.hom) }
  exact ⟨emFree M, j, coun M, i, M.unit, fun A => extH A.act_unit,
    fun A => extH (inv A), b, a⟩

def diag : CatFunctor SetCat SetProdCat where
  obj X := (X,X)
  map f := (f,f)
  map_id _ := rfl
  map_comp _ _ := rfl

def prodF : CatFunctor SetProdCat SetCat where
  obj X := X.1 × X.2
  map f := fun x => (f.1 x.1, f.2 x.2)
  map_id _ := rfl
  map_comp _ _ := rfl

def square : GeomMorphism SetProdCat SetCat where
  invImg := diag
  dirImg := prodF
  adj :=
    { unit := { app := fun _ x => (x,x), naturality := fun _ => rfl }
      counit := { app := fun _ => (Prod.fst, Prod.snd), naturality := fun _ => rfl }
      left_triangle := fun _ => rfl
      right_triangle := fun _ => rfl }
  invImg_preserves_terminal := by
    intro X h W
    obtain ⟨⟨a⟩,ha⟩ := h W.1
    obtain ⟨⟨b⟩,hb⟩ := h W.2
    exact ⟨⟨(a,b)⟩, fun i j => Prod.ext (ha _ _) (hb _ _)⟩
  invImg_preserves_pullbacks := by
    intro P X Y Z p q f g h
    refine ⟨Prod.ext h.1 h.1, ?_⟩
    intro W a b e
    obtain ⟨⟨i,r,s⟩,hi⟩ := h.2 W.1 a.1 b.1 (congrArg Prod.fst e)
    obtain ⟨⟨j,u,v⟩,hj⟩ := h.2 W.2 a.2 b.2 (congrArg Prod.snd e)
    refine ⟨⟨(i,j), Prod.ext r u, Prod.ext s v⟩, ?_⟩
    intro k l c d m n
    exact Prod.ext (hi k.1 l.1 (congrArg Prod.fst c) (congrArg Prod.fst d)
      (congrArg Prod.fst m) (congrArg Prod.fst n))
      (hj k.2 l.2 (congrArg Prod.snd c) (congrArg Prod.snd d)
      (congrArg Prod.snd m) (congrArg Prod.snd n))

def opt : CatMonad SetCat where
  endofunctor :=
    { obj := Option
      map := fun f => Option.map f
      map_id := fun _ => by funext x; cases x <;> rfl
      map_comp := fun _ _ => by funext x; cases x <;> rfl }
  unit := { app := fun _ => some, naturality := fun _ => rfl }
  mult :=
    { app := fun _ => Option.join
      naturality := fun _ => by funext x; cases x <;> rfl }
  assoc := fun _ => by funext x; cases x <;> rfl
  left_unit := fun _ => rfl
  right_unit := fun _ => by funext x; cases x <;> rfl

lemma bad : ¬ PreservesTerminal opt.endofunctor := by
  intro h
  have ht : IsTerminal SetCat Unit :=
    fun _ => ⟨⟨fun _ => ()⟩, fun _ _ => funext fun _ => Subsingleton.elim _ _⟩
  have e := (h Unit ht Unit).2 (fun _ => none) (fun _ => some ())
  have : (none : Option Unit) = some () := congrFun e ()
  contradiction

end OMA.Aux_mo_475869

open OMA.Aux_mo_475869 in
theorem OMA.solution : type_of% @OMA.S_mo_475869.main := by
  refine ⟨fun t => ⟨term t, pb t⟩, fun T => ⟨realize T, rfl, rfl, rfl⟩,
    fun t => ⟨⟨comparison t, rfl, rfl⟩, ?_⟩, ⟨square, ?_⟩, ⟨opt, bad, ?_⟩⟩
  · rintro ⟨i,a,b⟩
    exact equivEM (M := OMA.S_mo_475869.shapeCatMonad t) i a b
  · rintro ⟨i,_,b⟩
    have e : (i.app Bool (true,false), i.app Bool (true,false)) = (true,false) :=
      congrFun (b Bool) (true,false)
    have h : true = false := (congrArg Prod.fst e).symm.trans (congrArg Prod.snd e)
    contradiction
  · intro E t e
    exact bad (e ▸ term t)
