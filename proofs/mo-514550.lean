import OMAStatements.S_mo_514550
import Mathlib

-- Problem: mo-514550
-- Upstream: https://mathoverflow.net/questions/514550
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_514550
open OMA.S_mo_514550

def Bijection.reverse {A B : Type} (e : Bijection A B) : Bijection B A :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

def Bijection.chain {A B E : Type} (e : Bijection A B) (f : Bijection B E) :
    Bijection A E :=
  ⟨fun a => f.toFun (e.toFun a), fun b => e.invFun (f.invFun b),
    fun a => by rw [f.left_inv, e.left_inv],
    fun b => by rw [e.right_inv, f.right_inv]⟩

theorem bij_inj {A B : Type} (e : Bijection A B) : Function.Injective e.toFun := by
  intro a b h
  rw [← e.left_inv a, ← e.left_inv b, h]

theorem bij_inv_inj {A B : Type} (e : Bijection A B) : Function.Injective e.invFun := by
  intro a b h
  rw [← e.right_inv a, ← e.right_inv b, h]

theorem cone_ext {D : SmallCat} {C : Cat} {F : DiagramFunctor D C} {X Y : C.Obj}
    {a b : Cone F X Y} (h : ∀ d, a.leg d = b.leg d) : a = b := by
  cases a
  cases b
  congr
  exact funext h

theorem cocone_ext {D : SmallCat} {C : Cat} {G : OpDiagramFunctor D C} {X Y : C.Obj}
    {a b : Cocone G X Y} (h : ∀ d, a.leg d = b.leg d) : a = b := by
  cases a
  cases b
  congr
  exact funext h

theorem part1 (D : SmallCat) (C : Cat) (F : DiagramFunctor D C) (G : OpDiagramFunctor D C)
    (L : LimitData F) (K : ColimitData G) :
    Nonempty (StarEquiv F G) ↔ Nonempty (Adjunction K.colimG L.limF) := by
  constructor
  · rintro ⟨s⟩
    refine ⟨⟨fun X Y => Bijection.chain (Bijection.chain (K.univ X Y) (s.equiv X Y))
      (Bijection.reverse (L.univ X Y)), ?_, ?_⟩⟩
    · intro X' X Y f h
      apply bij_inj (L.univ X' Y)
      change (L.univ X' Y).toFun ((L.univ X' Y).invFun
        ((s.equiv X' Y).toFun ((K.univ X' Y).toFun (C.comp (K.colimG.map f) h)))) =
        (L.univ X' Y).toFun (C.comp f ((L.univ X Y).invFun
        ((s.equiv X Y).toFun ((K.univ X Y).toFun h))))
      rw [Bijection.right_inv, K.natural_left, s.natural_left, L.natural_left, Bijection.right_inv]
    · intro X Y Y' h g
      apply bij_inj (L.univ X Y')
      change (L.univ X Y').toFun ((L.univ X Y').invFun
        ((s.equiv X Y').toFun ((K.univ X Y').toFun (C.comp h g)))) =
        (L.univ X Y').toFun (C.comp ((L.univ X Y).invFun
        ((s.equiv X Y).toFun ((K.univ X Y).toFun h))) (L.limF.map g))
      rw [Bijection.right_inv, K.natural_right, s.natural_right, L.natural_right, Bijection.right_inv]
  · rintro ⟨a⟩
    refine ⟨⟨fun X Y => Bijection.chain (Bijection.chain (Bijection.reverse (K.univ X Y))
      (a.homEquiv X Y)) (L.univ X Y), ?_, ?_⟩⟩
    · intro X' X Y f ψ
      obtain ⟨h, rfl⟩ : ∃ h, (K.univ X Y).toFun h = ψ :=
        ⟨_, (K.univ X Y).right_inv ψ⟩
      rw [← K.natural_left]
      change (L.univ X' Y).toFun ((a.homEquiv X' Y).toFun
        ((K.univ X' Y).invFun ((K.univ X' Y).toFun (C.comp (K.colimG.map f) h)))) =
        ((L.univ X Y).toFun ((a.homEquiv X Y).toFun
        ((K.univ X Y).invFun ((K.univ X Y).toFun h)))).precomp f
      rw [Bijection.left_inv, Bijection.left_inv, a.natural_left, L.natural_left]
    · intro X Y Y' ψ g
      obtain ⟨h, rfl⟩ : ∃ h, (K.univ X Y).toFun h = ψ :=
        ⟨_, (K.univ X Y).right_inv ψ⟩
      rw [← K.natural_right]
      change (L.univ X Y').toFun ((a.homEquiv X Y').toFun
        ((K.univ X Y').invFun ((K.univ X Y').toFun (C.comp h g)))) =
        ((L.univ X Y).toFun ((a.homEquiv X Y).toFun
        ((K.univ X Y).invFun ((K.univ X Y).toFun h)))).postcomp g
      rw [Bijection.left_inv, Bijection.left_inv, a.natural_right, L.natural_right]

def adjDiagramStar {D : SmallCat} {C : Cat} (A : AdjDiagram D C) : StarEquiv A.F A.G where
  equiv X Y :=
    { toFun := fun ψ =>
        { leg := fun d => ((A.adj d).homEquiv X Y).toFun (ψ.leg d)
          comm := by
            intro d d' α
            erw [← A.mate α X Y, ψ.comm α] }
      invFun := fun θ =>
        { leg := fun d => ((A.adj d).homEquiv X Y).invFun (θ.leg d)
          comm := by
            intro d d' α
            apply bij_inj ((A.adj d').homEquiv X Y)
            erw [A.mate, Bijection.right_inv, Bijection.right_inv, θ.comm] }
      left_inv := fun ψ => cocone_ext (fun d => ((A.adj d).homEquiv X Y).left_inv (ψ.leg d))
      right_inv := fun θ => cone_ext (fun d => ((A.adj d).homEquiv X Y).right_inv (θ.leg d)) }
  natural_left := by
    intro X' X Y f ψ
    apply cone_ext
    intro d
    exact (A.adj d).natural_left f (ψ.leg d)
  natural_right := by
    intro X Y Y' ψ g
    apply cone_ext
    intro d
    exact (A.adj d).natural_right (ψ.leg d) g

section Mates
variable {D : SmallCat} {C : Cat} (F : DiagramFunctor D C)
  (Gobj : D.Obj → EndoFunctor C) (adj : ∀ d : D.Obj, Adjunction (Gobj d) (F.eval d))

def mateMap {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj) :
    C.Hom ((Gobj d').obj X) ((Gobj d).obj X) :=
  ((adj d').homEquiv X ((Gobj d).obj X)).invFun
    (C.comp (((adj d).homEquiv X ((Gobj d).obj X)).toFun (C.id _)) (F.mapD α _))

theorem mate_spec {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y) :
    ((adj d').homEquiv X Y).toFun (C.comp (mateMap F Gobj adj α X) h) =
    C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y) := by
  erw [(adj d').natural_right]
  unfold mateMap
  erw [Bijection.right_inv, C.comp_assoc]
  change C.comp _ (C.comp (F.mapD α _) (F.mapC d' h)) = _
  erw [← F.interchange, ← C.comp_assoc]
  change C.comp (C.comp (((adj d).homEquiv X ((Gobj d).obj X)).toFun (C.id _))
    ((F.eval d).map h)) (F.mapD α Y) = _
  erw [← (adj d).natural_right, C.id_comp]

theorem mate_unique {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj)
    (m : C.Hom ((Gobj d').obj X) ((Gobj d).obj X))
    (hm : ∀ (Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
      ((adj d').homEquiv X Y).toFun (C.comp m h) =
      C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y)) :
    m = mateMap F Gobj adj α X := by
  apply bij_inj ((adj d').homEquiv X ((Gobj d).obj X))
  have h := hm _ (C.id ((Gobj d).obj X))
  have h' := mate_spec F Gobj adj α X _ (C.id ((Gobj d).obj X))
  erw [C.comp_id] at h h'
  exact h.trans h'.symm

theorem mate_id (d : D.Obj) (X : C.Obj) :
    mateMap F Gobj adj (D.id d) X = C.id ((Gobj d).obj X) := by
  symm
  apply mate_unique
  intro Y h
  erw [C.id_comp, F.mapD_id, C.comp_id]

theorem mate_comp {a b c : D.Obj} (α : D.Hom a b) (β : D.Hom b c) (X : C.Obj) :
    mateMap F Gobj adj (D.comp α β) X =
      C.comp (mateMap F Gobj adj β X) (mateMap F Gobj adj α X) := by
  symm
  apply mate_unique
  intro Y h
  erw [C.comp_assoc, mate_spec, mate_spec, C.comp_assoc, F.mapD_comp]
  rfl

theorem mate_interchange {d d' : D.Obj} (α : D.Hom d d') {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (mateMap F Gobj adj α X) ((Gobj d).map f) =
      C.comp ((Gobj d').map f) (mateMap F Gobj adj α Y) := by
  apply bij_inj ((adj d').homEquiv X ((Gobj d).obj Y))
  erw [mate_spec, (adj d').natural_left]
  have h := mate_spec F Gobj adj α Y ((Gobj d).obj Y) (C.id ((Gobj d).obj Y))
  erw [C.comp_id] at h
  erw [h, ← C.comp_assoc, ← (adj d).natural_left, C.comp_id]
  rfl

end Mates

def initialLimit {D : SmallCat} {C : Cat} (I : InitialObj D) (F : DiagramFunctor D C) :
    LimitData F where
  limF := F.eval I.init
  univ X Y :=
    { toFun := fun h =>
        { leg := fun d => C.comp h (F.mapD (I.toObj d) Y)
          comm := by
            intro d d' α
            erw [C.comp_assoc, ← F.mapD_comp, I.unique d' (D.comp (I.toObj d) α)] }
      invFun := fun θ => θ.leg I.init
      left_inv := by
        intro h
        have he := I.unique I.init (D.id I.init)
        change C.comp h (F.mapD (I.toObj I.init) Y) = h
        erw [← he, F.mapD_id, C.comp_id]
      right_inv := fun θ => cone_ext (fun d => θ.comm (I.toObj d)) }
  natural_left := by
    intro X' X Y f h
    apply cone_ext
    intro d
    exact C.comp_assoc f h (F.mapD (I.toObj d) Y)
  natural_right := by
    intro X Y Y' h g
    apply cone_ext
    intro d
    change C.comp (C.comp h (F.mapC I.init g)) (F.mapD (I.toObj d) Y') =
      C.comp (C.comp h (F.mapD (I.toObj d) Y)) (F.mapC d g)
    erw [C.comp_assoc, C.comp_assoc, F.interchange]
    rfl

def initialColimit {D : SmallCat} {C : Cat} (I : InitialObj D) (G : OpDiagramFunctor D C) :
    ColimitData G where
  colimG := G.eval I.init
  univ X Y :=
    { toFun := fun h =>
        { leg := fun d => C.comp (G.mapD (I.toObj d) X) h
          comm := by
            intro d d' α
            erw [← C.comp_assoc, ← G.mapD_comp, I.unique d' (D.comp (I.toObj d) α)] }
      invFun := fun ψ => ψ.leg I.init
      left_inv := by
        intro h
        have he := I.unique I.init (D.id I.init)
        change C.comp (G.mapD (I.toObj I.init) X) h = h
        erw [← he, G.mapD_id, C.id_comp]
      right_inv := fun ψ => cocone_ext (fun d => ψ.comm (I.toObj d)) }
  natural_left := by
    intro X' X Y f h
    apply cocone_ext
    intro d
    change C.comp (G.mapD (I.toObj d) X') (C.comp (G.mapC I.init f) h) =
      C.comp (G.mapC d f) (C.comp (G.mapD (I.toObj d) X) h)
    erw [← C.comp_assoc, ← C.comp_assoc, G.interchange]
  natural_right := by
    intro X Y Y' h g
    apply cocone_ext
    intro d
    exact (C.comp_assoc (G.mapD (I.toObj d) X) h g).symm

theorem initial_iff (D : SmallCat) (I : InitialObj D) (C : Cat)
    (F : DiagramFunctor D C) (G : OpDiagramFunctor D C) :
    Nonempty (StarEquiv F G) ↔ Nonempty (Adjunction (G.eval I.init) (F.eval I.init)) :=
  part1 D C F G (initialLimit I F) (initialColimit I G)

def constantF (D : SmallCat) (C : Cat) (E : EndoFunctor C) : DiagramFunctor D C where
  obj := fun _ => E.obj
  mapD := fun _ X => C.id (E.obj X)
  mapC := fun _ {_ _} f => E.map f
  mapD_id := fun _ _ => rfl
  mapD_comp := fun _ _ _ => (C.id_comp _).symm
  mapC_id := fun _ => E.map_id
  mapC_comp := fun _ => E.map_comp
  interchange := fun {_ _} _ {_ _} _ => (C.comp_id _).trans (C.id_comp _).symm

def constantG (D : SmallCat) (C : Cat) (E : EndoFunctor C) : OpDiagramFunctor D C where
  obj := fun _ => E.obj
  mapD := fun _ X => C.id (E.obj X)
  mapC := fun _ {_ _} f => E.map f
  mapD_id := fun _ _ => rfl
  mapD_comp := fun _ _ _ => (C.id_comp _).symm
  mapC_id := fun _ => E.map_id
  mapC_comp := fun _ => E.map_comp
  interchange := fun {_ _} _ {_ _} _ => (C.id_comp _).trans (C.comp_id _).symm

def constantAdj (D : SmallCat) (C : Cat) (L R : EndoFunctor C) (a : Adjunction L R) :
    AdjDiagram D C where
  F := constantF D C R
  G := constantG D C L
  adj := fun _ => ⟨a.homEquiv, a.natural_left, a.natural_right⟩
  mate := by
    intro d d' α X Y h
    change (a.homEquiv X Y).toFun (C.comp (C.id _) h) =
      C.comp ((a.homEquiv X Y).toFun h) (C.id _)
    erw [C.id_comp, C.comp_id]

def typeProd : EndoFunctor typeCat where
  obj := fun X => X × X
  map := fun f p => (f p.1, f p.2)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def typeSum : EndoFunctor typeCat where
  obj := fun X => X ⊕ X
  map := fun f => Sum.map f f
  map_id := by
    intro X
    funext x
    cases x <;> rfl
  map_comp := by
    intro X Y Z f g
    funext x
    cases x <;> rfl

def sumProdAdj : Adjunction typeSum typeProd where
  homEquiv X Y :=
    { toFun := fun f x => (f (.inl x), f (.inr x))
      invFun := fun f => Sum.elim (fun x => (f x).1) (fun x => (f x).2)
      left_inv := by
        intro f
        funext x
        cases x <;> rfl
      right_inv := fun _ => rfl }
  natural_left := fun _ _ => rfl
  natural_right := fun _ _ => rfl

def typeArrowAdj : AdjDiagram arrowCat typeCat := constantAdj arrowCat typeCat typeSum typeProd sumProdAdj

def equivOfBijection {A B : Type} (e : Bijection A B) : A ≃ B :=
  ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩

theorem arrowNontrivial :
    (∃ X : Type, ¬Nonempty (Bijection (typeArrowAdj.F.obj false X) X) ∧
      ¬Nonempty (Bijection (typeArrowAdj.F.obj false X) Unit)) := by
  refine ⟨Bool, ?_, ?_⟩
  · rintro ⟨e⟩
    have h := Fintype.card_congr (equivOfBijection (show Bijection (Bool × Bool) Bool from e))
    norm_num at h
  · rintro ⟨e⟩
    have h := Fintype.card_congr (equivOfBijection (show Bijection (Bool × Bool) Unit from e))
    norm_num at h

def arrowInit : InitialObj arrowCat where
  init := false
  toObj := fun _ => ⟨Or.inl rfl⟩
  unique := by
    intro d a
    cases a
    rfl

def identityFunctor (C : Cat) : EndoFunctor C where
  obj := id
  map := id
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def arrowF : DiagramFunctor arrowCat typeCat := constantF arrowCat typeCat (identityFunctor typeCat)

def arrowGObj (d : Bool) (X : Type) : Type := if d then Empty else X

def arrowGMapC (d : Bool) {X Y : Type} (f : X → Y) : arrowGObj d X → arrowGObj d Y := by
  cases d
  · exact f
  · exact id

def arrowGMapD {a b : Bool} (α : arrowCat.Hom a b) (X : Type) : arrowGObj b X → arrowGObj a X := by
  cases a <;> cases b
  · exact id
  · exact Empty.elim
  · exact False.elim (by simpa using α.down)
  · exact id

def arrowG : OpDiagramFunctor arrowCat typeCat where
  obj := arrowGObj
  mapD := arrowGMapD
  mapC := arrowGMapC
  mapD_id := by
    intro d X
    cases d <;> rfl
  mapD_comp := by
    intro a b c α β X
    cases a <;> cases b <;> cases c
    all_goals first | rfl | exact False.elim (by simpa using α.down) |
      exact False.elim (by simpa using β.down)
  mapC_id := by
    intro d X
    cases d <;> rfl
  mapC_comp := by
    intro d X Y Z f g
    cases d <;> rfl
  interchange := by
    intro a b α X Y f
    cases a <;> cases b
    · rfl
    · exact funext (fun x => Empty.elim x)
    · exact False.elim (by simpa using α.down)
    · rfl

theorem arrowStar : Nonempty (StarEquiv arrowF arrowG) := by
  apply (initial_iff arrowCat arrowInit typeCat arrowF arrowG).2
  exact ⟨⟨fun X Y => ⟨id, id, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩⟩

theorem arrowNotAdj : ¬Nonempty (Adjunction (arrowG.eval true) (arrowF.eval true)) := by
  rintro ⟨a⟩
  let e : Bijection (Empty → Bool) (Unit → Bool) := a.homEquiv Unit Bool
  have h : e.invFun (fun _ => true) = e.invFun (fun _ => false) :=
    funext (fun x => Empty.elim x)
  have hh := congrFun (bij_inv_inj e h) ()
  exact Bool.noConfusion hh

def spanCone (P : PointedCat) (X Y : P.cat.Obj) : Cone (pointedSpanF P) X Y where
  leg := fun d => match d with
    | .left => P.toZero X
    | .right => P.toZero X
    | .center => P.cat.comp (P.toZero X) (P.fromZero Y)
  comm := by
    intro d d' α
    change SpanHom d d' at α
    cases α with
    | id d => cases d <;> exact P.cat.comp_id _
    | leftToCenter => rfl
    | rightToCenter => rfl

def spanCocone (P : PointedCat) (X Y : P.cat.Obj) : Cocone (pointedSpanG P) X Y where
  leg := fun d => match d with
    | .left => P.fromZero Y
    | .right => P.fromZero Y
    | .center => P.cat.comp (P.toZero X) (P.fromZero Y)
  comm := by
    intro d d' α
    change SpanHom d d' at α
    cases α with
    | id d => cases d <;> exact P.cat.id_comp _
    | leftToCenter => rfl
    | rightToCenter => rfl

theorem spanCone_unique (P : PointedCat) (X Y : P.cat.Obj) (θ : Cone (pointedSpanF P) X Y) :
    θ = spanCone P X Y := by
  apply cone_ext
  intro d
  change SpanObj at d
  cases d with
  | left => exact P.toZero_unique _ _
  | right => exact P.toZero_unique _ _
  | center =>
    have h := θ.comm SpanHom.leftToCenter
    change P.cat.comp (θ.leg SpanObj.left) (P.fromZero Y) = θ.leg SpanObj.center at h
    erw [P.toZero_unique X (θ.leg SpanObj.left)] at h
    exact h.symm

theorem spanCocone_unique (P : PointedCat) (X Y : P.cat.Obj)
    (ψ : Cocone (pointedSpanG P) X Y) : ψ = spanCocone P X Y := by
  apply cocone_ext
  intro d
  change SpanObj at d
  cases d with
  | left => exact P.fromZero_unique _ _
  | right => exact P.fromZero_unique _ _
  | center =>
    have h := ψ.comm SpanHom.leftToCenter
    change P.cat.comp (P.toZero X) (ψ.leg SpanObj.left) = ψ.leg SpanObj.center at h
    erw [P.fromZero_unique Y (ψ.leg SpanObj.left)] at h
    exact h.symm

def spanStar (P : PointedCat) : StarEquiv (pointedSpanF P) (pointedSpanG P) where
  equiv X Y :=
    { toFun := fun _ => spanCone P X Y
      invFun := fun _ => spanCocone P X Y
      left_inv := fun ψ => (spanCocone_unique P X Y ψ).symm
      right_inv := fun θ => (spanCone_unique P X Y θ).symm }
  natural_left := fun _ _ => (spanCone_unique P _ _ _).symm
  natural_right := fun _ _ => (spanCone_unique P _ _ _).symm

def identityAdj (C : Cat) : Adjunction (identityFunctor C) (identityFunctor C) where
  homEquiv _ _ := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  natural_left := fun _ _ => rfl
  natural_right := fun _ _ => rfl

theorem discreteStar (C : Cat) : Nonempty (StarEquiv (discreteDiagF C) (discreteDiagG C)) :=
  ⟨adjDiagramStar (constantAdj discreteTwoCat C (identityFunctor C) (identityFunctor C) (identityAdj C))⟩

def zeroCone {D : SmallCat} (P : PointedCat) (F : DiagramFunctor D P.cat) (Y : P.cat.Obj) :
    Cone F P.zero Y where
  leg := fun d => P.fromZero (F.obj d Y)
  comm := fun _ => P.fromZero_unique _ _

def zeroCocone {D : SmallCat} (P : PointedCat) (G : OpDiagramFunctor D P.cat) (X : P.cat.Obj) :
    Cocone G X P.zero where
  leg := fun d => P.toZero (G.obj d X)
  comm := fun _ => P.toZero_unique _ _

theorem zeroCone_unique {D : SmallCat} (P : PointedCat) (F : DiagramFunctor D P.cat) (Y : P.cat.Obj)
    (θ : Cone F P.zero Y) : θ = zeroCone P F Y :=
  cone_ext (fun _ => P.fromZero_unique _ _)

theorem zeroCocone_unique {D : SmallCat} (P : PointedCat) (G : OpDiagramFunctor D P.cat) (X : P.cat.Obj)
    (ψ : Cocone G X P.zero) : ψ = zeroCocone P G X :=
  cocone_ext (fun _ => P.toZero_unique _ _)

theorem rigidity (P : PointedCat) (D : SmallCat)
    (F : DiagramFunctor D P.cat) (G : OpDiagramFunctor D P.cat)
    (h : Nonempty (StarEquiv F G)) :
    (∀ X : P.cat.Obj, Nonempty (Cone F X P.zero) ∧ ∀ θ₁ θ₂ : Cone F X P.zero, θ₁ = θ₂) ∧
    (∀ Y : P.cat.Obj, Nonempty (Cocone G P.zero Y) ∧ ∀ ψ₁ ψ₂ : Cocone G P.zero Y, ψ₁ = ψ₂) := by
  obtain ⟨s⟩ := h
  constructor
  · intro X
    refine ⟨⟨(s.equiv X P.zero).toFun (zeroCocone P G X)⟩, ?_⟩
    intro θ₁ θ₂
    apply bij_inv_inj (s.equiv X P.zero)
    exact (zeroCocone_unique P G X _).trans (zeroCocone_unique P G X _).symm
  · intro Y
    refine ⟨⟨(s.equiv P.zero Y).invFun (zeroCone P F Y)⟩, ?_⟩
    intro ψ₁ ψ₂
    apply bij_inj (s.equiv P.zero Y)
    exact (zeroCone_unique P F Y _).trans (zeroCone_unique P F Y _).symm

end OMA.Aux_mo_514550

open OMA.S_mo_514550 OMA.Aux_mo_514550 in
theorem OMA.solution : type_of% @OMA.S_mo_514550.main := by
  refine ⟨part1, ⟨fun _ _ A => ⟨adjDiagramStar A⟩, ?_⟩, ⟨initial_iff, ?_, ?_⟩,
    ⟨fun P => ⟨spanStar P⟩, discreteStar, rigidity⟩⟩
  · intro D C F Gobj adj
    refine ⟨mateMap F Gobj adj, mate_id F Gobj adj, mate_comp F Gobj adj,
      mate_interchange F Gobj adj, mate_spec F Gobj adj, ?_⟩
    intro mapD' h d d' α X
    exact mate_unique F Gobj adj α X (mapD' α X) (h α X)
  · exact ⟨typeArrowAdj, arrowNontrivial, ⟨adjDiagramStar typeArrowAdj⟩⟩
  · exact ⟨arrowF, arrowG, arrowStar, arrowNotAdj⟩
