import OMAStatements.S_mo_506096
import Mathlib

-- Problem: mo-506096
-- Upstream: https://mathoverflow.net/questions/506096
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_506096
namespace OMA.Aux_mo_506096

def T : PointedTwoCat where
  pt := ()
  twoCat := {
    Obj := Unit
    Hom1 := fun _ _ => Bool
    Hom2 := fun f g => PLift (f = true → g = true)
    id1 := fun _ => true
    comp1 := fun g f => g && f
    id1_comp1 := fun f => by cases f <;> rfl
    comp1_id1 := fun f => by cases f <;> rfl
    comp1_assoc := fun h g f => by cases h <;> rfl
    id2 := fun _ => ⟨fun h => h⟩
    vcomp2 := fun b a => ⟨fun h => b.down (a.down h)⟩
    id2_vcomp2 := fun _ => rfl
    vcomp2_id2 := fun _ => rfl
    vcomp2_assoc := fun _ _ _ => rfl
    hcomp2 := fun b a => ⟨fun h => Bool.and_eq_true_iff.mpr
      ⟨b.down (Bool.and_eq_true_iff.mp h).1, a.down (Bool.and_eq_true_iff.mp h).2⟩⟩
    hcomp2_id2 := fun _ _ => rfl
    interchange := fun _ _ _ _ => rfl
    hcomp2_id1_left := fun a => by apply Subsingleton.elim
    hcomp2_id1_right := fun a => by apply Subsingleton.elim }

def I : PointedTwoFunctor T T where
  obj := fun x => x
  map1 := fun f => f
  map2 := fun a => a
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map_pt := rfl

def K : PointedTwoFunctor T T where
  obj := fun x => x
  map1 := fun _ => true
  map2 := fun _ => T.twoCat.id2 true
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map_pt := rfl

def z : StrictTwoNatTrans K I where
  comp1 := fun _ => false
  nat1 := fun f => by change false = (f && false); cases f <;> rfl
  nat2 := fun _ => by
    change @Eq (PLift _) _ _
    apply Subsingleton.elim

def P : PointedCat where
  cat := {
    Obj := Unit
    Hom := fun _ _ => Bool
    id := fun _ => true
    comp := fun g f => g && f
    id_comp := fun f => by cases f <;> rfl
    comp_id := fun f => by cases f <;> rfl
    comp_assoc := fun h _ _ => by cases h <;> rfl }
  pt := ()

def L : PointedFunctor P P :=
  ⟨⟨fun x => x, fun f => f, fun _ => rfl, fun _ _ => rfl⟩, rfl⟩
def R : PointedFunctor P P :=
  ⟨⟨fun x => x, fun _ => true, fun _ => rfl, fun _ _ => rfl⟩, rfl⟩

def M : StrictMonCat where
  cat := endCat T
  unit := true
  tensor := fun x y => x && y
  tensorHom := fun a b => T.twoCat.hcomp2 (X := ()) (Y := ()) (Z := ()) a b
  tensorHom_id := fun _ _ => rfl
  tensorHom_comp := fun _ _ _ _ => rfl
  tensor_unit_left := fun x => by cases x <;> rfl
  tensor_unit_right := fun x => by cases x <;> rfl
  tensor_assoc := fun x y w => by cases x <;> rfl

def A : StrictMonFunctor M M := ⟨endFunctor I, rfl, fun _ _ => rfl⟩
def B : StrictMonFunctor M M := ⟨endFunctor K, rfl, fun _ _ => rfl⟩
def up : MonNatTrans A B :=
  ⟨⟨fun _ => ⟨fun _ => rfl⟩, fun _ => rfl⟩, rfl⟩

def botF : CatFunctor M.cat M.cat :=
  ⟨fun _ => false, fun _ => M.cat.id false, fun _ => rfl, fun _ _ => rfl⟩
def adjBot : Adjunction botF B.functor :=
  ⟨up.trans.app, fun _ => rfl, fun _ => ⟨fun h => nomatch h⟩, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩
def adjId : Adjunction A.functor A.functor :=
  ⟨M.cat.id, fun _ => rfl, M.cat.id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
def down : NatTrans botF A.functor := ⟨adjBot.counit, fun _ => rfl⟩


lemma slide {C D : PointedCat} {F G : PointedFunctor C D}
    (α : NatTrans F.functor G.functor) (a : D.cat.Hom D.pt D.pt)
    (ha : castHom F.map_pt G.map_pt (α.app C.pt) = a) (f : C.cat.Hom C.pt C.pt) :
    D.cat.comp a (endMap F f) = D.cat.comp (endMap G f) a := by
  subst a
  have aux {X Y Z : D.cat.Obj} (p : X = Z) (q : Y = Z)
      (u : D.cat.Hom X Y) (v : D.cat.Hom X X) (w : D.cat.Hom Y Y)
      (h : D.cat.comp u v = D.cat.comp w u) :
      D.cat.comp (castHom p q u) (castHom p p v) =
      D.cat.comp (castHom q q w) (castHom p q u) := by
    cases p; cases q; exact h
  exact aux F.map_pt G.map_pt _ _ _ (α.natural f)

lemma moved {E : StrictTwoCat} {X Y : E.Obj} {a b c d : E.Hom1 X Y}
    (p : a = c) (q : b = d) (u : E.Hom2 a b) (v : E.Hom2 c d)
    (h : q ▸ (p ▸ u) = v) : HEq u v := by
  cases p; cases q; exact heq_of_eq h

lemma objEq {E : StrictTwoCat} {X Y Z : E.Obj} (p : X = Z) (q : Y = Z)
    (a : E.Hom1 X Y) (ha : castHom1 p q a = E.id1 Z)
    (f : E.Hom1 X X) (g : E.Hom1 Y Y) (h : E.comp1 a f = E.comp1 g a) :
    castHom1 p p f = castHom1 q q g := by
  cases p; cases q
  change a = _ at ha
  subst a
  rw [E.id1_comp1, E.comp1_id1] at h
  exact h

lemma cellEq {E : StrictTwoCat} {X Y Z : E.Obj} (p : X = Z) (q : Y = Z)
    (a : E.Hom1 X Y) (ha : castHom1 p q a = E.id1 Z)
    {f f' : E.Hom1 X X} {g g' : E.Hom1 Y Y} (u : E.Hom2 f f') (v : E.Hom2 g g')
    (h : HEq (E.hcomp2 (E.id2 a) u) (E.hcomp2 v (E.id2 a))) :
    HEq (castEndHom2 p u) (castEndHom2 q v) := by
  cases p; cases q
  change a = _ at ha
  subst a
  exact (moved (E.id1_comp1 f) (E.id1_comp1 f') _ u (E.hcomp2_id1_left u)).symm.trans
    (h.trans (moved (E.comp1_id1 g) (E.comp1_id1 g') _ v (E.hcomp2_id1_right v)))

lemma same {C D : SmallCat} (F G : CatFunctor C D)
    (ho : ∀ x, F.obj x = G.obj x)
    (hm : ∀ {x y} (f : C.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with | mk o m i c =>
    cases G with | mk o' m' i' c' =>
      have e : o = o' := funext ho
      subst o'
      have e' : @m = @m' := by
        funext x y f
        exact eq_of_heq (hm f)
      subst m'
      rfl


lemma transEq {C D : SmallCat} {F G : CatFunctor C D} (a b : NatTrans F G)
    (h : ∀ X, a.app X = b.app X) : a = b := by
  cases a; cases b
  cases funext h
  rfl

lemma cancel {C D : SmallCat} {G : CatFunctor C D} {GR : CatFunctor D C}
    (j : Adjunction G GR) {X : C.Obj} {Y : D.Obj} (f : D.Hom (G.obj X) Y) :
    D.comp (j.counit Y) (G.map (C.comp (GR.map f) (j.unit X))) = f := by
  rw [G.map_comp, ← D.comp_assoc, ← j.counit_nat, D.comp_assoc,
    j.triangle_left, D.comp_id]

end OMA.Aux_mo_506096
open OMA.Aux_mo_506096

theorem OMA.solution : type_of% @OMA.S_mo_506096.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro C D F G α a b ha hab _
    have conj (f : C.cat.Hom C.pt C.pt) :
        endMap G f = D.cat.comp (D.cat.comp a (endMap F f)) b := by
      rw [slide α a ha, D.cat.comp_assoc, hab, D.cat.comp_id]
    refine ⟨conj, ?_⟩
    intro comm f
    rw [conj, comm a, D.cat.comp_assoc, hab, D.cat.comp_id]
  · exact ⟨P, P, L, R, ⟨fun _ => false, fun _ => rfl⟩,
      fun u v => by cases u <;> cases v <;> rfl, false, Bool.false_ne_true⟩
  · intro C D F G α f
    have h := slide (F := F.toPointed) (G := G.toPointed) α.trans _ α.unit_coh f
    exact (D.cat.id_comp _).symm.trans (h.trans (D.cat.comp_id _))
  · refine ⟨M, M, A, B, up, false, ?_⟩
    rintro ⟨inv, _⟩
    exact Bool.false_ne_true (PLift.down inv rfl)
  · intro C D F G α ha
    have e : endFunctor F = endFunctor G := by
      apply same
      · intro f
        exact objEq F.map_pt G.map_pt _ ha _ _ (α.nat1 f)
      · intro f g θ
        exact cellEq F.map_pt G.map_pt _ ha (F.map2 θ) (G.map2 θ)
          (moved (α.nat1 f) (α.nat1 g) _ _ (α.nat2 θ))
    rw [e]
    exact ⟨NatTrans.id _⟩
  · exact ⟨T, T, K, I, z, fun t => Bool.false_ne_true (PLift.down (t.app false) rfl)⟩
  · intro C D F FR j
    apply transEq
    intro Y
    simp only [mate, NatTrans.id, D.comp_id, j.triangle_right]
  · intro C D F G H FR GR HR i j k β α
    apply transEq
    intro Y
    let b := (mate j k β).app Y
    have hb : D.comp (j.counit Y) (G.map b) =
        D.comp (k.counit Y) (β.app (HR.obj Y)) := cancel j _
    change C.comp (FR.map (D.comp (k.counit Y)
      (D.comp (β.app (HR.obj Y)) (α.app (HR.obj Y))))) (i.unit (HR.obj Y)) =
      C.comp (C.comp (FR.map (D.comp (j.counit Y) (α.app (GR.obj Y))))
        (i.unit (GR.obj Y))) b
    rw [C.comp_assoc, i.unit_nat, ← C.comp_assoc, ← FR.map_comp,
      D.comp_assoc, α.natural, ← D.comp_assoc (j.counit Y), hb, D.comp_assoc]
  · exact ⟨M.cat, M.cat, botF, A.functor, B.functor, A.functor, adjBot, adjId,
      down, fun t => Bool.false_ne_true (PLift.down (t.app false) rfl)⟩

