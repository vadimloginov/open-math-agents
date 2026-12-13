import OMAStatements.S_mo_68728
import Mathlib

-- Problem: mo-68728
-- Upstream: https://mathoverflow.net/questions/68728
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_68728
namespace OMA.Aux_mo_68728
universe u
variable {C : Strict2Cat.{u}} {c : C.Obj} {X Y Z W : LaxSliceObj C c}

structure Box (C : Strict2Cat.{u}) (a b : C.Obj) where
  src : C.Hom a b
  dst : C.Hom a b
  val : C.TwoCell src dst

variable {a b d e : C.Obj} {f g h k : C.Hom a b}
def B (t : C.TwoCell f g) : Box C a b := ⟨_,_,t⟩

theorem unB {x y : C.TwoCell f g} (p : B x = B y) : x = y := by
  cases Box.mk.inj p with
  | intro _ q => exact eq_of_heq q.2

theorem bc (p : f = h) (q : g = k) (t : C.TwoCell f g) :
    B (castEq p q t) = B t := by cases p; cases q; rfl

theorem bv {f' g' h' : C.Hom a b} {x : C.TwoCell g h} {y : C.TwoCell f g}
    {x' : C.TwoCell g' h'} {y' : C.TwoCell f' g'}
    (p : B x = B x') (q : B y = B y') :
    B (C.str.vcomp x y) = B (C.str.vcomp x' y') := by
  have r := congrArg Box.src p
  have s := congrArg Box.dst p
  have t := congrArg Box.src q
  change g = g' at r
  change h = h' at s
  change f = f' at t
  subst g' h' f'
  rw [unB p, unB q]

theorem bh {f' g' : C.Hom a b} {i j i' j' : C.Hom b d}
    {x : C.TwoCell i j} {y : C.TwoCell f g}
    {x' : C.TwoCell i' j'} {y' : C.TwoCell f' g'}
    (p : B x = B x') (q : B y = B y') :
    B (C.str.hcomp x y) = B (C.str.hcomp x' y') := by
  obtain ⟨r,s,_⟩ := Box.mk.inj p
  obtain ⟨t,u,_⟩ := Box.mk.inj q
  subst i' j' f' g'
  rw [unB p, unB q]

theorem ha {i j : C.Hom b d} {l m : C.Hom d e}
    (z : C.TwoCell l m) (y : C.TwoCell i j) (x : C.TwoCell f g) :
    B (C.str.hcomp (C.str.hcomp z y) x) = B (C.str.hcomp z (C.str.hcomp y x)) :=
  (bc _ _ _).symm.trans (congrArg B (C.str.hcomp_assoc z y x))

theorem hext {u v : LaxSliceHom C c X Y} (p : u.map = v.map)
    (q : B u.cell = B v.cell) : u = v := by
  cases u; cases v; cases p; cases unB q; rfl

theorem lid (u : LaxSliceHom C c X Y) : laxSliceComp1 C c (laxSliceId1 C c Y) u = u := by
  apply hext (C.str.id1_comp1 u.map)
  unfold laxSliceComp1 laxSliceId1
  dsimp only
  refine (bv ((bc _ _ _).trans (bh (bc _ _ _) rfl)) rfl).trans ?_
  rw [C.str.hcomp_id2, C.str.id2_vcomp]

theorem rid (u : LaxSliceHom C c X Y) : laxSliceComp1 C c u (laxSliceId1 C c X) = u := by
  apply hext (C.str.comp1_id1 u.map)
  dsimp only [laxSliceComp1, laxSliceId1]
  have p := C.str.hcomp_id1_right u.cell
  refine (bv ((bc _ _ _).trans ((bc _ _ _).symm.trans (congrArg B p))) (bc _ _ _)).trans ?_
  rw [C.str.vcomp_id2]

theorem ass (w : LaxSliceHom C c Z W) (v : LaxSliceHom C c Y Z)
    (u : LaxSliceHom C c X Y) :
    laxSliceComp1 C c (laxSliceComp1 C c w v) u =
      laxSliceComp1 C c w (laxSliceComp1 C c v u) := by
  apply hext (C.str.comp1_assoc w.map v.map u.map)
  dsimp only [laxSliceComp1]
  refine (bv (bc _ _ _) rfl).trans ?_
  have whisk {i j l : C.Hom Y.dom c} (x : C.TwoCell j l) (y : C.TwoCell i j) :=
    C.str.interchange x y (C.str.id2 u.map) (C.str.id2 u.map)
  simp only [C.str.id2_vcomp] at whisk
  rw [whisk, C.str.vcomp_assoc]
  apply bv
  · refine (bh (bc _ _ _) rfl).trans ((ha _ _ _).trans ?_)
    rw [C.str.hcomp_id2]
    exact (bc _ _ _).symm
  · exact bv (bc _ _ _).symm rfl

variable {u v w : LaxSliceHom C c X Y}
theorem te {x y : LaxSliceTwoCell C c u v} (p : B x.two = B y.two) : x = y := by
  cases x; cases y; cases unB p; rfl

theorem tc {u' v' : LaxSliceHom C c X Y} (p : u = u') (q : v = v')
    (x : LaxSliceTwoCell C c u v) : B (castEq p q x).two = B x.two := by
  cases p; cases q; rfl

def si (u : LaxSliceHom C c X Y) : LaxSliceTwoCell C c u u :=
  ⟨C.str.id2 _, by rw [C.str.hcomp_id2, C.str.id2_vcomp]⟩

def sv (y : LaxSliceTwoCell C c v w) (x : LaxSliceTwoCell C c u v) :
    LaxSliceTwoCell C c u w :=
  ⟨C.str.vcomp y.two x.two, by
    have p := C.str.interchange (C.str.id2 Y.arrow) (C.str.id2 Y.arrow) y.two x.two
    rw [C.str.id2_vcomp] at p
    rw [p, C.str.vcomp_assoc, x.coh, y.coh]⟩

def sh {r s : LaxSliceHom C c Y Z} (y : LaxSliceTwoCell C c r s)
    (x : LaxSliceTwoCell C c u v) :
    LaxSliceTwoCell C c (laxSliceComp1 C c r u) (laxSliceComp1 C c s v) := by
  refine ⟨C.str.hcomp y.two x.two, ?_⟩
  apply unB
  dsimp only [laxSliceComp1]
  rw [← C.str.vcomp_assoc]
  refine (bv (bv (ha _ _ _).symm (bc _ _ _)) rfl).trans ?_
  rw [← C.str.interchange, y.coh, C.str.vcomp_id2]
  have p := C.str.interchange s.cell (C.str.id2 Y.arrow) (C.str.id2 v.map) x.two
  rw [C.str.vcomp_id2, C.str.id2_vcomp] at p
  rw [p, C.str.vcomp_assoc, x.coh]
  exact bv (bc _ _ _).symm rfl

def slice (C : Strict2Cat.{u}) (c : C.Obj) : Strict2Cat.{u} where
  Obj := LaxSliceObj C c
  Hom := LaxSliceHom C c
  TwoCell := LaxSliceTwoCell C c
  str := {
    id1 := laxSliceId1 C c
    comp1 := laxSliceComp1 C c
    id1_comp1 := lid
    comp1_id1 := rid
    comp1_assoc := ass
    id2 := si
    vcomp := sv
    hcomp := sh
    id2_vcomp := fun x => te (congrArg B (C.str.id2_vcomp x.two))
    vcomp_id2 := fun x => te (congrArg B (C.str.vcomp_id2 x.two))
    vcomp_assoc := fun z y x => te (congrArg B (C.str.vcomp_assoc z.two y.two x.two))
    hcomp_id2 := fun v u => te (congrArg B (C.str.hcomp_id2 v.map u.map))
    interchange := fun z y x t => te (congrArg B (C.str.interchange z.two y.two x.two t.two))
    hcomp_id1_left := fun x => te ((tc _ _ _).trans
      ((bc _ _ _).symm.trans (congrArg B (C.str.hcomp_id1_left x.two))))
    hcomp_id1_right := fun x => te ((tc _ _ _).trans
      ((bc _ _ _).symm.trans (congrArg B (C.str.hcomp_id1_right x.two))))
    hcomp_assoc := fun z y x => te ((tc _ _ _).trans (ha z.two y.two x.two)) }

def forget (C : Strict2Cat.{u}) (c : C.Obj) : Strict2Functor (slice C c) C where
  mapObj x := x.dom
  mapHom u := u.map
  map_id1 _ := rfl
  map_comp1 _ _ := rfl
  mapTwo x := x.two
  map_id2 _ := rfl
  map_vcomp _ _ := rfl
  map_hcomp _ _ := rfl

variable {A : Strict2Cat.{u}}
theorem cells (p : u = v) : B u.cell = B v.cell := by cases p; rfl

def toC (K : Strict2Functor A (slice C c)) :
    (F : Strict2Functor A C) × LaxCone A C c F :=
  ⟨comp2Functor (forget C c) K, {
    leg := fun x => (K.mapObj x).arrow
    cell := fun h => (K.mapHom h).cell
    cell_id1 := fun x => unB ((bc _ _ _).trans
      ((cells (K.map_id1 x)).trans (bc rfl (C.str.comp1_id1 (K.mapObj x).arrow).symm (C.str.id2 _))))
    cell_comp1 := fun k h => unB ((bc _ _ _).trans (cells (K.map_comp1 k h)))
    cell_two := fun t => (K.mapTwo t).coh }⟩

def fromC (P : (F : Strict2Functor A C) × LaxCone A C c F) :
    Strict2Functor A (slice C c) where
  mapObj x := ⟨P.1.mapObj x, P.2.leg x⟩
  mapHom h := ⟨P.1.mapHom h, P.2.cell h⟩
  map_id1 x := hext (P.1.map_id1 x)
    (((bc _ _ _).symm.trans (congrArg B (P.2.cell_id1 x))).trans (bc rfl _ _).symm)
  map_comp1 k h := hext (P.1.map_comp1 k h)
    ((bc _ _ _).symm.trans (congrArg B (P.2.cell_comp1 k h)))
  mapTwo t := ⟨P.1.mapTwo t, P.2.cell_two t⟩
  map_id2 h := te (congrArg B (P.1.map_id2 h))
  map_vcomp y x := te (congrArg B (P.1.map_vcomp y x))
  map_hcomp y x := te ((tc _ _ _).trans
    ((bc _ _ _).symm.trans (congrArg B (P.1.map_hcomp y x))))

theorem discrete (p : IsLocallyDiscrete C) (c : C.Obj) :
    IsLocallyDiscrete (slice C c) := by
  constructor
  · intro X Y u v t
    have q : ∀ (u v : LaxSliceHom C c X Y), u.map = v.map → u = v := by
      rintro ⟨i,x⟩ ⟨j,y⟩ rfl
      rw [p.2 x y]
    exact q u v (p.1 t.two)
  · intro X Y u v x y
    exact te (congrArg B (p.2 x.two y.two))

def strict (p : IsLocallyDiscrete C) (u : LaxSliceHom C c X Y) : StrictSliceHom C c X Y :=
  ⟨u.map, (p.1 u.cell).symm⟩
def lax (s : StrictSliceHom C c X Y) : LaxSliceHom C c X Y :=
  ⟨s.map, castEq rfl s.comm.symm (C.str.id2 X.arrow)⟩


inductive M where
  | one | lo | hi
deriving DecidableEq

open M
def mul : M → M → M
  | one, x => x
  | lo, _ => lo
  | hi, _ => hi
def rel (x y : M) := x = y ∨ x = lo ∧ y = hi

theorem transM {x y z : M} (q : rel y z) (p : rel x y) : rel x z := by
  rcases p with rfl | ⟨rfl,rfl⟩
  · exact q
  rcases q with rfl | ⟨h,_⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · cases h

theorem horM {i j k l : M} (p : rel i j) (q : rel k l) : rel (mul i k) (mul j l) := by
  rcases p with rfl | ⟨rfl,rfl⟩
  · cases i
    · exact q
    · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inr ⟨rfl,rfl⟩

def exampleCat : Strict2Cat.{0} where
  Obj := Unit
  Hom _ _ := M
  TwoCell i j := PLift (rel i j)
  str := {
    id1 := fun _ => one
    comp1 := mul
    id1_comp1 := fun _ => rfl
    comp1_id1 := fun i => by cases i <;> rfl
    comp1_assoc := fun i j k => by cases i <;> rfl
    id2 := fun _ => ⟨Or.inl rfl⟩
    vcomp := fun y x => ⟨transM y.down x.down⟩
    hcomp := fun y x => ⟨horM y.down x.down⟩
    id2_vcomp := fun _ => rfl
    vcomp_id2 := fun _ => rfl
    vcomp_assoc := fun _ _ _ => rfl
    hcomp_id2 := fun _ _ => rfl
    interchange := fun _ _ _ _ => rfl
    hcomp_id1_left := fun _ => Subsingleton.elim _ _
    hcomp_id1_right := fun _ => Subsingleton.elim _ _
    hcomp_assoc := fun _ _ _ => Subsingleton.elim _ _ }

abbrev O (C : Strict2Cat.{u}) (c : C.Obj) :=
  LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)
abbrev H {C : Strict2Cat.{u}} {c : C.Obj} (x y : O C c) :=
  LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) x y
abbrev T {C : Strict2Cat.{u}} {c : C.Obj} {x y : O C c} (i j : H x y) :=
  LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) i j

def dn (x : O C c) : LaxSliceObj C c := ⟨x.left,x.hom⟩
def up (x : LaxSliceObj C c) : O C c := ⟨x.dom,PUnit.unit,x.arrow⟩
variable {x y z t : O C c} {i j l : H x y}
def D (i : H x y) : LaxSliceHom C c (dn x) (dn y) :=
  ⟨i.mapLeft, castEq (C.str.id1_comp1 x.hom) rfl i.cell⟩
def U (u : LaxSliceHom C c X Y) : H (up X) (up Y) :=
  ⟨u.map,PUnit.unit,castEq (C.str.id1_comp1 X.arrow).symm rfl u.cell⟩

theorem DU (u : LaxSliceHom C c X Y) : D (U u) = u :=
  hext rfl ((bc (C.str.id1_comp1 X.arrow) rfl (U u).cell).trans (bc _ rfl u.cell))

theorem UD (i : H x y) : U (D i) = i := by
  have p := unB ((bc (C.str.id1_comp1 x.hom).symm rfl (D i).cell).trans
    (bc (C.str.id1_comp1 x.hom) rfl i.cell))
  exact congrArg (fun a => LaxCommaHom.mk i.mapLeft i.mapRight a : _ → H x y) p

theorem de (p : D i = D j) : i = j :=
  (UD i).symm.trans ((congrArg U p).trans (UD j))

theorem ce {r s : T i j} (p : B r.twoLeft = B s.twoLeft) : r = s := by
  cases r; cases s; cases unB p; rfl

theorem cc {i' j' : H x y} (p : i = i') (q : j = j') (r : T i j) :
    B (castEq p q r).twoLeft = B r.twoLeft := by cases p; cases q; rfl

theorem dc (i : H x y) : B (D i).cell = B i.cell :=
  bc (C.str.id1_comp1 x.hom) rfl i.cell

theorem uc (u : LaxSliceHom C c X Y) : B (U u).cell = B u.cell :=
  bc (C.str.id1_comp1 X.arrow).symm rfl u.cell

theorem cohT (r : T i j) :
    C.str.vcomp (C.str.hcomp (C.str.id2 y.hom) r.twoLeft) i.cell = j.cell := by
  refine r.coh.trans ?_
  change C.str.vcomp j.cell (C.str.hcomp (C.str.id2 (C.str.id1 c)) (C.str.id2 x.hom)) = _
  erw [C.str.hcomp_id2, C.str.vcomp_id2]

def dt (r : T i j) : LaxSliceTwoCell C c (D i) (D j) :=
  ⟨r.twoLeft, unB ((bv rfl (dc i)).trans ((congrArg B (cohT r)).trans (dc j).symm))⟩

def mkT (a : C.TwoCell i.mapLeft j.mapLeft)
    (p : B (C.str.vcomp (C.str.hcomp (C.str.id2 y.hom) a) i.cell) = B j.cell) : T i j :=
  ⟨a,PUnit.unit,by
    change C.str.vcomp (C.str.hcomp (C.str.id2 y.hom) a) i.cell =
      C.str.vcomp j.cell (C.str.hcomp (C.str.id2 (C.str.id1 c)) (C.str.id2 x.hom))
    erw [C.str.hcomp_id2, C.str.vcomp_id2]
    exact unB p⟩

def ut (r : LaxSliceTwoCell C c u v) : T (U u) (U v) :=
  mkT r.two ((bv rfl (uc u)).trans ((congrArg B r.coh).trans (uc v).symm))

def ci (i : H x y) : T i i :=
  mkT (C.str.id2 _) (by erw [C.str.hcomp_id2, C.str.id2_vcomp]; rfl)

def cv (s : T j l) (r : T i j) : T i l :=
  mkT (C.str.vcomp s.twoLeft r.twoLeft)
    ((bv rfl (dc i).symm).trans ((congrArg B (sv (dt s) (dt r)).coh).trans (dc l)))

def cp (j : H y z) (i : H x y) : H x z := U (laxSliceComp1 C c (D j) (D i))
theorem dp (j : H y z) (i : H x y) :
    D (cp j i) = laxSliceComp1 C c (D j) (D i) := DU _

def ch {m n : H y z} (s : T m n) (r : T i j) : T (cp m i) (cp n j) :=
  ut (sh (dt s) (dt r))

def comma (C : Strict2Cat.{u}) (c : C.Obj) : Strict2Cat.{u} where
  Obj := O C c
  Hom := H
  TwoCell := T
  str := {
    id1 := fun x => U (laxSliceId1 C c (dn x))
    comp1 := cp
    id1_comp1 := fun i => de ((dp _ _).trans (by erw [DU, lid]))
    comp1_id1 := fun i => de ((dp _ _).trans (by erw [DU, rid]))
    comp1_assoc := fun k j i => de ((dp _ _).trans (by erw [dp, dp, dp, ass]))
    id2 := ci
    vcomp := cv
    hcomp := ch
    id2_vcomp := fun r => ce (congrArg B (C.str.id2_vcomp r.twoLeft))
    vcomp_id2 := fun r => ce (congrArg B (C.str.vcomp_id2 r.twoLeft))
    vcomp_assoc := fun r s t => ce (congrArg B (C.str.vcomp_assoc r.twoLeft s.twoLeft t.twoLeft))
    hcomp_id2 := fun j i => ce (congrArg B (C.str.hcomp_id2 j.mapLeft i.mapLeft))
    interchange := fun r s t a => ce (congrArg B (C.str.interchange r.twoLeft s.twoLeft t.twoLeft a.twoLeft))
    hcomp_id1_left := fun r => ce ((cc _ _ _).trans
      ((bc _ _ _).symm.trans (congrArg B (C.str.hcomp_id1_left r.twoLeft))))
    hcomp_id1_right := fun r => ce ((cc _ _ _).trans
      ((bc _ _ _).symm.trans (congrArg B (C.str.hcomp_id1_right r.twoLeft))))
    hcomp_assoc := fun r s t => ce ((cc _ _ _).trans (ha r.twoLeft s.twoLeft t.twoLeft)) }

def forward (C : Strict2Cat.{u}) (c : C.Obj) :
    Strict2Functor (slice C c) (comma C c) where
  mapObj := up
  mapHom := U
  map_id1 _ := rfl
  map_comp1 v u := by
    change U (laxSliceComp1 C c v u) = U (laxSliceComp1 C c (D (U v)) (D (U u)))
    erw [DU, DU]
    rfl
  mapTwo := ut
  map_id2 _ := rfl
  map_vcomp _ _ := rfl
  map_hcomp _ _ := ce (cc _ _ _)

def backward (C : Strict2Cat.{u}) (c : C.Obj) :
    Strict2Functor (comma C c) (slice C c) where
  mapObj := dn
  mapHom := D
  map_id1 _ := DU _
  map_comp1 := dp
  mapTwo := dt
  map_id2 _ := rfl
  map_vcomp _ _ := rfl
  map_hcomp _ _ := te (tc _ _ _)

theorem fid
    (m : {a b : A.Obj} → A.Hom a b → A.Hom a b)
    (mi : ∀ a, m (A.str.id1 a) = A.str.id1 a)
    (mc : ∀ {a b d : A.Obj} (g : A.Hom b d) (f : A.Hom a b),
      m (A.str.comp1 g f) = A.str.comp1 (m g) (m f))
    (n : {a b : A.Obj} → {f g : A.Hom a b} → A.TwoCell f g → A.TwoCell (m f) (m g))
    (ni nv nh : _)
    (p : ∀ {a b : A.Obj} (f : A.Hom a b), m f = f)
    (q : ∀ {a b : A.Obj} {f g : A.Hom a b} (r : A.TwoCell f g),
      castEq (p f) (p g) (n r) = r) :
    (Strict2Functor.mk (fun x => x) m mi mc n ni nv nh : Strict2Functor A A) = id2Functor A := by
  have pm : @m = fun {_ _} f => f := by funext a b f; exact p f
  subst m
  have pn : @n = fun {_ _ _ _} r => r := by funext a b f g r; exact q r
  subst n
  rfl

def iso (C : Strict2Cat.{u}) (c : C.Obj) : Strict2Iso (slice C c) (comma C c) where
  toFun := forward C c
  invFun := backward C c
  left_inv := by
    let F := comp2Functor (backward C c) (forward C c)
    exact fid (A := slice C c) F.mapHom F.map_id1 F.map_comp1 F.mapTwo F.map_id2
      F.map_vcomp F.map_hcomp DU (fun r => te (tc _ _ _))
  right_inv := by
    let F := comp2Functor (forward C c) (backward C c)
    exact fid (A := comma C c) F.mapHom F.map_id1 F.map_comp1 F.mapTwo F.map_id2
      F.map_vcomp F.map_hcomp UD (fun r => ce (cc _ _ _))

theorem impossibleM (p : rel hi lo) : False := by
  rcases p with h | ⟨h,_⟩ <;> cases h

end OMA.Aux_mo_68728

open OMA.Aux_mo_68728 OMA.Aux_mo_68728.M

theorem OMA.solution : type_of% @OMA.S_mo_68728.main := by
  constructor
  · intro C c
    refine ⟨(slice C c).str, rfl, ?_, ?_, ?_, ?_, ⟨(comma C c).str, ⟨iso C c⟩⟩, ?_, ?_⟩
    · intros; rfl
    · intros; rfl
    · intros; rfl
    · intros; exact HEq.rfl
    · intro A
      exact ⟨toC, fromC, fun _ => rfl, fun _ => rfl⟩
    · intro p
      refine ⟨discrete p c, ?_⟩
      intro X Y
      exact ⟨strict p, lax, fun u => hext rfl (congrArg B (p.2 _ _)), fun _ => rfl, fun _ => rfl⟩
  · refine ⟨exampleCat, (), ⟨(),lo⟩, ⟨(),hi⟩, ⟨⟨one, ⟨Or.inr ⟨rfl,rfl⟩⟩⟩⟩,
      ?_, ?_, ⟨⟨one, ⟨Or.inr ⟨rfl,rfl⟩⟩⟩⟩, ?_⟩
    · intro s
      exact impossibleM (Or.inl s.comm)
    · intro s
      exact impossibleM s.cell.down
    · intro s
      exact impossibleM s.cell.down
