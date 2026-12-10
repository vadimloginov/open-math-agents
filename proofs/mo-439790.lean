import OMAStatements.S_mo_439790
import Mathlib

-- Problem: mo-439790
-- Upstream: https://mathoverflow.net/questions/439790
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_439790
open OMA.S_mo_439790

section Abstract
variable {C D : Cat.{1}} {P : C.Obj → Prop}
  {F G : CatFunctor C D} {R S : CatFunctor D C}
  (a : Adjunction F R) (b : Adjunction G S) (e : SubcatNatIso P F G)

def transfer {X : C.Obj} (hX : P X) (E : D.Obj) (h : C.Hom X (R.obj E)) :
    C.Hom X (S.obj E) :=
  b.homEquiv X E (D.comp ((a.homEquiv X E).symm h) (e.app X hX).inv)

def reverseTransfer {X : C.Obj} (hX : P X) (E : D.Obj) (h : C.Hom X (S.obj E)) :
    C.Hom X (R.obj E) :=
  a.homEquiv X E (D.comp ((b.homEquiv X E).symm h) (e.app X hX).hom)

theorem transfer_reverse {X : C.Obj} (hX : P X) (E : D.Obj) (h : C.Hom X (S.obj E)) :
    transfer a b e hX E (reverseTransfer a b e hX E h) = h := by
  unfold transfer reverseTransfer
  rw [Equiv.symm_apply_apply, D.assoc, (e.app X hX).hom_inv, D.comp_id, Equiv.apply_symm_apply]

theorem reverse_transfer {X : C.Obj} (hX : P X) (E : D.Obj) (h : C.Hom X (R.obj E)) :
    reverseTransfer a b e hX E (transfer a b e hX E h) = h := by
  unfold transfer reverseTransfer
  rw [Equiv.symm_apply_apply, D.assoc, (e.app X hX).inv_hom, D.comp_id, Equiv.apply_symm_apply]

theorem inv_nat {X Y : C.Obj} (hX : P X) (hY : P Y) (u : C.Hom X Y) :
    D.comp (e.app Y hY).inv (G.map u) = D.comp (F.map u) (e.app X hX).inv := by
  calc
    D.comp (e.app Y hY).inv (G.map u) =
      D.comp (e.app Y hY).inv (D.comp (G.map u) (D.comp (e.app X hX).hom (e.app X hX).inv)) := by
        rw [(e.app X hX).hom_inv, D.comp_id]
    _ = D.comp (e.app Y hY).inv (D.comp (D.comp (G.map u) (e.app X hX).hom) (e.app X hX).inv) := by
      rw [D.assoc]
    _ = D.comp (e.app Y hY).inv (D.comp (D.comp (e.app Y hY).hom (F.map u)) (e.app X hX).inv) := by
      rw [e.nat hX hY u]
    _ = D.comp (F.map u) (e.app X hX).inv := by
      rw [← D.assoc, ← D.assoc, (e.app Y hY).inv_hom, D.id_comp]

theorem adj_left_inv {L : CatFunctor C D} {T : CatFunctor D C}
    (adj : Adjunction L T) {X Y : C.Obj} {E : D.Obj}
    (u : C.Hom X Y) (h : C.Hom Y (T.obj E)) :
    (adj.homEquiv X E).symm (C.comp h u) =
      D.comp ((adj.homEquiv Y E).symm h) (L.map u) := by
  apply (adj.homEquiv X E).injective
  rw [Equiv.apply_symm_apply, adj.nat_left, Equiv.apply_symm_apply]

theorem adj_right_inv {L : CatFunctor C D} {T : CatFunctor D C}
    (adj : Adjunction L T) {X : C.Obj} {E E' : D.Obj}
    (v : D.Hom E E') (h : C.Hom X (T.obj E)) :
    (adj.homEquiv X E').symm (C.comp (T.map v) h) =
      D.comp v ((adj.homEquiv X E).symm h) := by
  apply (adj.homEquiv X E').injective
  rw [Equiv.apply_symm_apply, adj.nat_right, Equiv.apply_symm_apply]

theorem transfer_left {X Y : C.Obj} (hX : P X) (hY : P Y)
    (E : D.Obj) (u : C.Hom X Y) (h : C.Hom Y (R.obj E)) :
    transfer a b e hX E (C.comp h u) =
      C.comp (transfer a b e hY E h) u := by
  unfold transfer
  rw [adj_left_inv a, ← b.nat_left, D.assoc, D.assoc, inv_nat e hX hY u]

theorem reverse_left {X Y : C.Obj} (hX : P X) (hY : P Y)
    (E : D.Obj) (u : C.Hom X Y) (h : C.Hom Y (S.obj E)) :
    reverseTransfer a b e hX E (C.comp h u) =
      C.comp (reverseTransfer a b e hY E h) u := by
  unfold reverseTransfer
  rw [adj_left_inv b, ← a.nat_left, D.assoc, D.assoc, e.nat hX hY u]

theorem transfer_right {X : C.Obj} (hX : P X) {E E' : D.Obj}
    (v : D.Hom E E') (h : C.Hom X (R.obj E)) :
    transfer a b e hX E' (C.comp (R.map v) h) =
      C.comp (S.map v) (transfer a b e hX E h) := by
  unfold transfer
  rw [adj_right_inv a, D.assoc, b.nat_right]

def mate (E : D.Obj) (hR : P (R.obj E)) (hS : P (S.obj E)) :
    CatIso C (R.obj E) (S.obj E) where
  hom := transfer a b e hR E (C.id _)
  inv := reverseTransfer a b e hS E (C.id _)
  hom_inv := by
    rw [← transfer_left a b e hS hR, C.id_comp, transfer_reverse]
  inv_hom := by
    rw [← reverse_left a b e hR hS, C.id_comp, reverse_transfer]

end Abstract

theorem partOne : part1_yoneda_homotopy_pushforward_iso := by
  intro C D P F G R S a b e
  refine ⟨mate a b e, ?_⟩
  intro E E' v hR hS hR' hS'
  change C.comp (transfer a b e hR' E' (C.id _)) (R.map v) =
    C.comp (S.map v) (transfer a b e hR E (C.id _))
  rw [← transfer_left a b e hR hR', C.id_comp, ← transfer_right a b e, C.comp_id]

theorem partTwo : part2_homotopy_invariance_of_pullback_on_local_systems := by
  intro X Y C f g H E
  have hi (x : X.Pt) : C.comp (E.transport (Y.symm (H.track x))) (E.transport (H.track x)) =
      C.id (E.stalk (f.pt x)) := by
    rw [← E.transport_trans, Y.trans_symm, E.transport_refl]
  have hj (x : X.Pt) : C.comp (E.transport (H.track x)) (E.transport (Y.symm (H.track x))) =
      C.id (E.stalk (g.pt x)) := by
    rw [← E.transport_trans, Y.symm_trans, E.transport_refl]
  have hn {x y : X.Pt} (p : X.Path x y) :
      C.comp (E.transport (H.track y)) (E.transport (f.mapPath p)) =
        C.comp (E.transport (g.mapPath p)) (E.transport (H.track x)) := by
    rw [← E.transport_trans, ← E.transport_trans, H.nat]
  let toHom : LocalSystemHom (pullbackLocalSys f E) (pullbackLocalSys g E) :=
    ⟨fun x => E.transport (H.track x), fun p => hn p⟩
  let invHom : LocalSystemHom (pullbackLocalSys g E) (pullbackLocalSys f E) :=
    { atPt := fun x => E.transport (Y.symm (H.track x))
      comm := by
        intro x y p
        change C.comp (E.transport (Y.symm (H.track y))) (E.transport (g.mapPath p)) =
          C.comp (E.transport (f.mapPath p)) (E.transport (Y.symm (H.track x)))
        calc
          _ = C.comp (E.transport (Y.symm (H.track y)))
              (C.comp (E.transport (g.mapPath p))
                (C.comp (E.transport (H.track x)) (E.transport (Y.symm (H.track x))))) := by
              rw [hj, C.comp_id]
          _ = C.comp (E.transport (Y.symm (H.track y)))
              (C.comp (C.comp (E.transport (H.track y)) (E.transport (f.mapPath p)))
                (E.transport (Y.symm (H.track x)))) := by
              rw [← C.assoc (E.transport (g.mapPath p)), ← hn p]
          _ = _ := by rw [← C.assoc, ← C.assoc, hi, C.id_comp] }
  exact ⟨toHom, invHom, fun _ => rfl, hi, hj, fun E2 u x => u.comm (H.track x)⟩

end OMA.Aux_mo_439790

namespace OMA.Aux_mo_439790
open OMA.S_mo_439790

def boolPG : PathGroupoid where
  Pt := Bool
  Path _ _ := PUnit
  refl _ := PUnit.unit
  trans _ _ := PUnit.unit
  symm _ := PUnit.unit
  refl_trans _ := Subsingleton.elim _ _
  trans_refl _ := Subsingleton.elim _ _
  trans_assoc _ _ _ := rfl
  symm_trans _ := rfl
  trans_symm _ := rfl

def boolMap (f : Bool → Bool) : PGMap boolPG boolPG where
  pt := f
  mapPath _ := PUnit.unit
  map_refl _ := rfl
  map_trans _ _ := rfl

def boolHomotopy : PGHomotopy (boolMap id) (boolMap Bool.not) where
  track _ := PUnit.unit
  nat _ := rfl

def boolLocalSys : LocalSystem boolPG rawAbCat where
  stalk _ := intAbGrp
  transport _ := rawAbCat.id intAbGrp
  transport_refl _ := rfl
  transport_trans _ _ := rfl

def stalkEquiv (b : Bool) (F : boolSheafCat.Obj) (A : rawAbCat.Obj) :
    rawAbCat.Hom ((stalkFunctor b).obj F) A ≃
      boolSheafCat.Hom F ((skyscraperFunctor b).obj A) where
  toFun h c := match b, c with
    | false, false => h
    | false, true => ⟨fun _ => PUnit.unit⟩
    | true, false => ⟨fun _ => PUnit.unit⟩
    | true, true => h
  invFun k := by cases b <;> exact k _
  left_inv h := by cases b <;> rfl
  right_inv k := by
    funext c
    cases b <;> cases c <;> rfl

def stalkAdj (b : Bool) : Adjunction (stalkFunctor b) (skyscraperFunctor b) where
  homEquiv := stalkEquiv b
  nat_left u h := by
    funext c
    cases b <;> cases c <;> rfl
  nat_right v h := by
    funext c
    cases b <;> cases c <;> rfl

def lcHomEquiv (F : Bool → RawAbGrp) (i : CatIso rawAbCat (F false) (F true)) :
    rawAbCat.Hom (F false) intAbGrp ≃ rawAbCat.Hom (F true) intAbGrp where
  toFun h := rawAbCat.comp h i.inv
  invFun h := rawAbCat.comp h i.hom
  left_inv h := by
    change rawAbCat.comp (rawAbCat.comp h i.inv) i.hom = h
    exact (rawAbCat.assoc h i.inv i.hom).trans
      ((congrArg (fun k => rawAbCat.comp h k) i.inv_hom).trans (rawAbCat.comp_id h))
  right_inv h := by
    change rawAbCat.comp (rawAbCat.comp h i.hom) i.inv = h
    exact (rawAbCat.assoc h i.hom i.inv).trans
      ((congrArg (fun k => rawAbCat.comp h k) i.hom_inv).trans (rawAbCat.comp_id h))

theorem noIntZero (i : CatIso rawAbCat intAbGrp zeroAbGrp) : False := by
  have h (x : Int) : i.inv.fn (i.hom.fn x) = x :=
    congrArg (fun k : AbHom intAbGrp intAbGrp => k.fn x) i.inv_hom
  have eq : i.hom.fn (0 : Int) = i.hom.fn (1 : Int) :=
    Subsingleton.elim (α := PUnit) _ _
  have e : i.inv.fn (i.hom.fn (0 : Int)) = i.inv.fn (i.hom.fn (1 : Int)) :=
    congrArg i.inv.fn eq
  have h' : (0 : Int) = 1 := (h 0).symm.trans (e.trans (h 1))
  exact (by decide : (0 : Int) ≠ 1) h'

theorem noZeroInt (i : CatIso rawAbCat zeroAbGrp intAbGrp) : False :=
  noIntZero ⟨i.inv, i.hom, i.inv_hom, i.hom_inv⟩

theorem partThree : part3_concrete_positive_and_negative_witnesses := by
  constructor
  · refine ⟨boolPG, boolMap id, boolMap Bool.not, boolHomotopy, boolLocalSys, rfl, ?_, ?_⟩
    · intro h
      have q : false = true := congrFun h false
      cases q
    · obtain ⟨a, b, h1, h2, h3, _⟩ :=
        partTwo boolPG boolPG rawAbCat (boolMap id) (boolMap Bool.not) boolHomotopy boolLocalSys
      exact ⟨a, b, h1, h2, h3⟩
  · refine ⟨⟨stalkAdj false⟩, ⟨stalkAdj true⟩, ?_, ?_, ?_, ?_⟩
    · intro F ⟨i⟩
      exact ⟨(stalkEquiv false F intAbGrp).symm.trans
        ((lcHomEquiv F i).trans (stalkEquiv true F intAbGrp))⟩
    · intro ⟨i⟩
      exact noIntZero i
    · intro ⟨i⟩
      exact noZeroInt i
    · constructor
      intro i
      exact noIntZero
        ⟨i.hom false, i.inv false, congrFun i.hom_inv false, congrFun i.inv_hom false⟩

end OMA.Aux_mo_439790

theorem OMA.solution : type_of% @OMA.S_mo_439790.main := by
  exact ⟨OMA.Aux_mo_439790.partOne, OMA.Aux_mo_439790.partTwo, OMA.Aux_mo_439790.partThree⟩
