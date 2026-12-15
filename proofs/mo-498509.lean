import OMAStatements.S_mo_498509
import Mathlib

-- Problem: mo-498509
-- Upstream: https://mathoverflow.net/questions/498509
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_498509
namespace OMA.Aux_mo_498509
variable {A B C D : Cat} {L : Functor A B} {R : Functor B A}
  (a : Adjunction L R)

def up {X : A.Obj} {Y : B.Obj} (f : B.Hom (L.obj X) Y) :=
  A.comp (R.map f) (a.unit.app X)

def dn {X : A.Obj} {Y : B.Obj} (f : A.Hom X (R.obj Y)) :=
  B.comp (a.counit.app Y) (L.map f)

lemma un {X Y : A.Obj} (f : A.Hom X Y) :
    A.comp (R.map (L.map f)) (a.unit.app X) = A.comp (a.unit.app Y) f :=
  a.unit.naturality f

lemma cn {X Y : B.Obj} (f : B.Hom X Y) :
    B.comp f (a.counit.app X) = B.comp (a.counit.app Y) (L.map (R.map f)) :=
  a.counit.naturality f

lemma du {X : A.Obj} {Y : B.Obj} (f : B.Hom (L.obj X) Y) :
    dn a (up a f) = f := by
  unfold dn up
  erw [L.map_comp, ← B.comp_assoc, ← cn, B.comp_assoc, a.left_triangle, B.comp_id]

lemma ud {X : A.Obj} {Y : B.Obj} (f : A.Hom X (R.obj Y)) :
    up a (dn a f) = f := by
  unfold dn up
  erw [R.map_comp, A.comp_assoc, un, ← A.comp_assoc, a.right_triangle, A.id_comp]

lemma inj {X : A.Obj} {Y : B.Obj} {f g : A.Hom X (R.obj Y)}
    (h : dn a f = dn a g) : f = g := by
  erw [← ud a f, ← ud a g, h]

lemma precomp {X Z : A.Obj} {Y : B.Obj} (f : A.Hom X (R.obj Y)) (g : A.Hom Z X) :
    dn a (A.comp f g) = B.comp (dn a f) (L.map g) := by
  unfold dn
  erw [L.map_comp, B.comp_assoc]
  rfl

variable {M : Functor C D} {S : Functor D C} (b : Adjunction M S)
  {G : Functor B D} {H : Functor A C}
  (t : NatTrans (compFunctor M H) (compFunctor G L))

lemma nat {X Y : A.Obj} (f : A.Hom X Y) :
    D.comp (G.map (L.map f)) (t.app X) = D.comp (t.app Y) (M.map (H.map f)) :=
  t.naturality f

lemma form (X : B.Obj) : ksMorphismApp a b t X =
    up b (D.comp (G.map (a.counit.app X)) (t.app (R.obj X))) := by
  unfold ksMorphismApp up
  erw [S.map_comp, C.comp_assoc]
  rfl

lemma trans (X : B.Obj) : dn b (ksMorphismApp a b t X) =
    D.comp (G.map (a.counit.app X)) (t.app (R.obj X)) := by
  erw [form, du]
  rfl

def ks : NatTrans (compFunctor H R) (compFunctor S G) where
  app := ksMorphismApp a b t
  naturality := by
    intro X Y f
    change C.comp (S.map (G.map f)) _ = C.comp _ (H.map (R.map f))
    erw [form, form]
    unfold up
    erw [← C.comp_assoc, ← S.map_comp, ← D.comp_assoc, ← G.map_comp, cn a,
      G.map_comp, D.comp_assoc, nat t, ← D.comp_assoc, S.map_comp, C.comp_assoc,
      un b, C.comp_assoc]
    rfl

variable {K : Functor C A} {T : Functor A C} (k : Adjunction K T)

def chain : Adjunction (compFunctor L K) (compFunctor T R) where
  unit := {
    app := fun X => up k (a.unit.app (K.obj X))
    naturality := by
      intro X Y f
      dsimp only [compFunctor, idFunctor, up]
      erw [← C.comp_assoc, ← T.map_comp, un a, T.map_comp, C.comp_assoc, un k,
        C.comp_assoc]
      rfl }
  counit := {
    app := fun X => dn a (k.counit.app (R.obj X))
    naturality := by
      intro X Y f
      dsimp only [compFunctor, idFunctor, dn]
      erw [← B.comp_assoc, cn a, B.comp_assoc, ← L.map_comp, cn k, L.map_comp,
        B.comp_assoc]
      rfl }
  left_triangle := by
    intro X
    dsimp only [compFunctor, dn]
    erw [B.comp_assoc, ← L.map_comp]
    exact (congrArg (fun z => B.comp (a.counit.app (L.obj (K.obj X))) (L.map z))
      (du k (a.unit.app (K.obj X)))).trans (a.left_triangle _)
  right_triangle := by
    intro X
    dsimp only [compFunctor, up]
    erw [← C.comp_assoc, ← T.map_comp]
    exact (congrArg (fun z => C.comp (T.map z) (k.unit.app (T.obj (R.obj X))))
      (ud a (k.counit.app (R.obj X)))).trans (k.right_triangle _)

variable {P : Functor A B} {Q : Functor B A} (p : Adjunction P Q)

def mate (u : NatTrans P L) (X : B.Obj) : A.Hom (R.obj X) (Q.obj X) :=
  up p (B.comp (a.counit.app X) (u.app (R.obj X)))

lemma cancelMate (u : NatTrans P L) (v : NatTrans L P)
    (e : ∀ Z, B.comp (u.app Z) (v.app Z) = B.id (L.obj Z)) (X : B.Obj) :
    A.comp (mate p a v X) (mate a p u X) = A.id (R.obj X) := by
  apply inj a
  unfold mate
  erw [precomp, du, B.comp_assoc, ← v.naturality, ← B.comp_assoc]
  change B.comp (dn p (up p (B.comp (a.counit.app X) (u.app (R.obj X)))))
    (v.app (R.obj X)) = _
  erw [du, B.comp_assoc, e, B.comp_id]
  unfold dn
  erw [L.map_id, B.comp_id]

variable {N : Functor D B} {U : Functor B D} (n : Adjunction N U)
  (u : NatTrans (compFunctor N M) (compFunctor L K))

lemma doubleMate (X : B.Obj) :
    (ks a b (ks k n u)).app X = mate (chain a k) (chain n b) u X := by
  change ksMorphismApp a b (ks k n u) X = _
  dsimp only [ksMorphismApp, ks, mate, chain, up, dn, compFunctor]
  repeat first | erw [Functor.map_comp] | erw [Cat.comp_assoc]
  rfl

lemma shext {F J : SierpSheaf} {f g : SierpHom F J} (h : f.mapC = g.mapC)
    (e : f.mapO.toFun = g.mapO.toFun) : f = g := by
  obtain ⟨_, ⟨_, _, _⟩, _⟩ := f
  obtain ⟨_, ⟨_, _, _⟩, _⟩ := g
  dsimp at h e
  subst_vars
  rfl

def iadj : Adjunction iShriek iUpper where
  unit := {
    app := fun _ => ⟨fun x => ⟨x, rfl⟩, fun _ _ => rfl, rfl⟩
    naturality := fun _ => rfl }
  counit := {
    app := fun F => ⟨⟨fun x => x.1, fun _ _ => rfl, rfl⟩,
      ⟨fun _ => F.stalkO.zero, fun _ _ => (F.stalkO.zero_add _).symm, rfl⟩,
      fun x => x.2⟩
    naturality := by
      intro F J f
      have h : (fun _ : PUnit => f.mapO.toFun F.stalkO.zero) =
          (fun _ => J.stalkO.zero) := funext fun _ => f.mapO.map_zero
      exact shext rfl h }
  left_triangle := fun _ => rfl
  right_triangle := fun _ => rfl

def aadj : Adjunction (idFunctor AbCat) (idFunctor AbCat) :=
  ⟨⟨AbCat.id, fun _ => rfl⟩, ⟨AbCat.id, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

def betaIso : NatIso (compFunctor iInv iShriek)
    (compFunctor (idFunctor AbCat) (idFunctor AbCat)) :=
  ⟨⟨AbCat.id, fun _ => rfl⟩, ⟨AbCat.id, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

lemma postcomp {X : A.Obj} {Y Z : B.Obj} (f : B.Hom Y Z) (g : A.Hom X (R.obj Y)) :
    dn a (A.comp (R.map f) g) = B.comp f (dn a g) := by
  unfold dn
  erw [L.map_comp, ← B.comp_assoc, ← cn, B.comp_assoc]
  rfl

lemma splitDn {X : C.Obj} {Y : B.Obj} (f : C.Hom X (T.obj (R.obj Y))) :
    dn (chain a k) f = dn a (dn k f) := by
  dsimp only [dn, chain, compFunctor]
  erw [B.comp_assoc, L.map_comp]

variable {E F : Cat} {I : Functor E A} {J : Functor A E}
  {W : Functor F C} {V : Functor C F} {Z : Functor E F}
  (s : NatTrans (compFunctor W Z) (compFunctor H I))

def paste : NatTrans (compFunctor (compFunctor M W) Z)
    (compFunctor G (compFunctor L I)) where
  app := fun X => D.comp (t.app (I.obj X)) (M.map (s.app X))
  naturality := by
    intro X Y f
    dsimp only [compFunctor]
    erw [← D.comp_assoc, nat t, D.comp_assoc, ← M.map_comp, nat s, M.map_comp,
      D.comp_assoc]
    rfl

lemma pasted (i : Adjunction I J) (w : Adjunction W V) (X : B.Obj) :
    ksMorphismApp (chain a i) (chain b w) (paste t s) X =
      F.comp (V.map (ksMorphismApp a b t X)) (ksMorphismApp i w s (R.obj X)) := by
  apply inj (chain b w)
  erw [trans, splitDn, postcomp, trans, precomp, trans]
  dsimp only [chain, dn, paste, compFunctor]
  erw [G.map_comp, D.comp_assoc, ← D.comp_assoc (G.map (L.map _)), nat t,
    D.comp_assoc, ← M.map_comp, D.comp_assoc]
  rfl

end OMA.Aux_mo_498509
open OMA.Aux_mo_498509

theorem OMA.solution : type_of% @OMA.S_mo_498509.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B A D C L R a M S b G H t
    refine ⟨ks a b t, fun _ => rfl, trans a b t, ?_⟩
    intro v h X
    exact inj b ((h X).trans (trans a b t X).symm)
  · refine ⟨iadj, aadj, betaIso, fun _ _ => rfl, ?_⟩
    rintro ⟨ψ, e⟩
    have h := congrArg (fun f : AbHom intAbGrp intAbGrp => f.toFun (1 : Int)) e
    have z : (ψ.toFun (1 : Int)).1 = (0 : Int) := (ψ.toFun (1 : Int)).2
    exact (show (0 : Int) ≠ 1 by decide) (z.symm.trans h)
  · intro B A D C L R a M S b N U n K T k α
    let m := ks a b (ks k n α.hom)
    let v := ks n k (ks b a α.inv)
    have h : ∀ X, C.comp (v.app X) (m.app X) = C.id (T.obj (R.obj X)) := by
      intro X
      unfold v m
      erw [doubleMate, doubleMate]
      exact cancelMate (chain a k) (chain n b) α.hom α.inv α.hom_inv X
    have e : ∀ X, C.comp (m.app X) (v.app X) = C.id (S.obj (U.obj X)) := by
      intro X
      unfold v m
      erw [doubleMate, doubleMate]
      exact cancelMate (chain n b) (chain a k) α.inv α.hom α.inv_hom X
    refine ⟨ks k n α.hom, ⟨m, v, h, e⟩, fun _ => rfl, fun _ => rfl, ?_⟩
    intro X
    change (ks a b (ks k n α.hom)).app X = _
    erw [doubleMate]
    dsimp only [mate, up, chain, dn, compFunctor, canonicalRightMateApp]
    erw [U.map_comp, S.map_comp, C.comp_assoc]
    rfl
  · intro B A E D C F L R a I J i M S b W V w G H Z t s
    exact ⟨chain a i, chain b w, paste t s, fun _ => rfl, pasted a b t s i w⟩
