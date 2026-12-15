import OMAStatements.S_mo_288418
import Mathlib

-- Problem: mo-288418
-- Upstream: https://mathoverflow.net/questions/288418
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_288418
namespace OMA.Aux_mo_288418

variable {G : GroupData} {D : Cat.{1}} {B : RightGObj G D}
  {L M : Functor (gSetCat G) D}

theorem inj {A E : Type} (e : Bij A E) {x y : A} (h : e.toFun x = e.toFun y) : x = y := by
  rw [← e.left_inv x, h, e.left_inv]

theorem extG {X Y : GSet G} {f g : GSetHom X Y} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f
  cases g
  congr 1
  exact funext h

def eta (e : CobordismHomEquiv B L) (X : GSet G) :=
  (e.equiv X (L.obj X)).toFun (D.id _)

theorem formula (e : CobordismHomEquiv B L) {X : GSet G} {C : D.Obj}
    (f : D.Hom (L.obj X) C) :
    (e.equiv X C).toFun f = (gSetCat G).comp ((cobordismRightFunctor B).map f) (eta e X) := by
  unfold eta
  rw [← e.nat_right, D.comp_id]

theorem natural (e : CobordismHomEquiv B L) {X Y : GSet G} (u : GSetHom X Y) :
    (gSetCat G).comp ((cobordismRightFunctor B).map (L.map u)) (eta e X) =
    (gSetCat G).comp (eta e Y) u := by
  rw [← formula]
  unfold eta
  rw [← e.nat_left, D.id_comp]

def eps (e : CobordismHomEquiv B L) (C : D.Obj) :=
  (e.equiv ((cobordismRightFunctor B).obj C) C).invFun ((gSetCat G).id _)

theorem epsEq (e : CobordismHomEquiv B L) (C : D.Obj) :
    (e.equiv _ C).toFun (eps e C) = (gSetCat G).id _ := by
  exact (e.equiv _ C).right_inv _

def adj (e : CobordismHomEquiv B L) : Adjunction L (cobordismRightFunctor B) where
  unit := ⟨eta e, natural e⟩
  counit := {
    app := eps e
    naturality := by
      intro X Y f
      change D.comp f (eps e X) = D.comp (eps e Y) (L.map ((cobordismRightFunctor B).map f))
      apply inj (e.equiv _ _)
      rw [e.nat_right, e.nat_left, epsEq, epsEq]
  }
  left_triangle X := by
    change D.comp (eps e _) (L.map (eta e X)) = _
    apply inj (e.equiv _ _)
    rw [e.nat_left, epsEq]
    rfl
  right_triangle C := by
    exact (formula e (eps e C)).symm.trans (epsEq e C)

def homEq (a : Adjunction L (cobordismRightFunctor B)) : CobordismHomEquiv B L where
  equiv X C := {
    toFun f := (gSetCat G).comp ((cobordismRightFunctor B).map f) (a.unit.app X)
    invFun g := D.comp (a.counit.app C) (L.map g)
    left_inv f := by
      have h := a.counit.naturality f
      erw [L.map_comp, ← D.assoc, ← h, D.assoc, a.left_triangle, D.comp_id]
      rfl
    right_inv g := by
      have h := a.unit.naturality g
      erw [(cobordismRightFunctor B).map_comp, (gSetCat G).assoc, h,
        ← (gSetCat G).assoc, a.right_triangle, (gSetCat G).id_comp]
      rfl
  }
  nat_left := by
    intro X Y u C f
    have h := a.unit.naturality u
    change (gSetCat G).comp ((cobordismRightFunctor B).map (D.comp f (L.map u))) (a.unit.app X) = (gSetCat G).comp ((gSetCat G).comp ((cobordismRightFunctor B).map f) (a.unit.app Y)) u
    erw [(cobordismRightFunctor B).map_comp, (gSetCat G).assoc, h, (gSetCat G).assoc]
    rfl
  nat_right := by
    intro X U V v f
    change (gSetCat G).comp ((cobordismRightFunctor B).map (D.comp v f)) (a.unit.app X) = _
    erw [(cobordismRightFunctor B).map_comp, (gSetCat G).assoc]

theorem bijExt {A E : Type} {p q : Bij A E} (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  have k : p.invFun = q.invFun := by
    funext y
    apply inj p
    rw [p.right_inv, h, q.right_inv]
  have l := funext h
  cases p
  cases q
  congr

def correspondence : Bij (CobordismHomEquiv B L) (Adjunction L (cobordismRightFunctor B)) where
  toFun := adj
  invFun := homEq
  left_inv e := by
    have h : (homEq (adj e)).equiv = e.equiv := by
      funext X C
      apply bijExt
      intro f
      exact (formula e f).symm
    generalize homEq (adj e) = p at *
    cases p
    cases e
    congr
  right_inv a := by
    have h : (adj (homEq a)).unit = a.unit := by
      have k : (adj (homEq a)).unit.app = a.unit.app := by
        funext X
        change (gSetCat G).comp ((cobordismRightFunctor B).map (D.id _)) (a.unit.app X) = _
        erw [(cobordismRightFunctor B).map_id, (gSetCat G).id_comp]
      generalize (adj (homEq a)).unit = p at *
      generalize a.unit = q at *
      cases p
      cases q
      congr
    have j : (adj (homEq a)).counit = a.counit := by
      have k : (adj (homEq a)).counit.app = a.counit.app := by
        funext C
        change D.comp (a.counit.app C) (L.map ((gSetCat G).id _)) = _
        erw [L.map_id, D.comp_id]
      generalize (adj (homEq a)).counit = p at *
      generalize a.counit = q at *
      cases p
      cases q
      congr
    generalize adj (homEq a) = p at *
    cases p
    cases a
    congr

theorem preserves (e : CobordismHomEquiv B L) : PreservesColimits L := by
  intro J F c hc d
  let t : Cocone F := {
    pt := (cobordismRightFunctor B).obj d.pt
    leg j := (e.equiv _ _).toFun (d.leg j)
    comm := by
      intro i j u
      erw [← e.nat_left, d.comm]
  }
  obtain ⟨m, hm, hu⟩ := hc t
  refine ⟨(e.equiv c.pt d.pt).invFun m, ?_, ?_⟩
  · intro j
    apply inj (e.equiv (F.obj j) d.pt)
    erw [e.nat_left, Bij.right_inv]
    exact hm j
  · intro f hf
    apply inj (e.equiv c.pt d.pt)
    rw [Bij.right_inv]
    apply hu
    intro j
    erw [← e.nat_left, hf]

def compareMap (e : CobordismHomEquiv B L) (p : CobordismHomEquiv B M) : NatTrans L M where
  app X := (e.equiv X _).invFun (eta p X)
  naturality := by
    intro X Y u
    apply inj (e.equiv X _)
    rw [e.nat_left, e.nat_right, Bij.right_inv, Bij.right_inv]
    exact natural p u

theorem cancel (e : CobordismHomEquiv B L) (p : CobordismHomEquiv B M) (X : GSet G) :
    D.comp ((compareMap p e).app X) ((compareMap e p).app X) = D.id _ := by
  apply inj (e.equiv X _)
  rw [e.nat_right]
  unfold compareMap
  change (gSetCat G).comp _ ((e.equiv X _).toFun ((e.equiv X _).invFun (eta p X))) = _
  erw [Bij.right_inv, ← formula, Bij.right_inv]
  rfl

def orbit (X : GSet G) (x : X.Carrier) : GSetHom (freeGSet G) X :=
  ⟨fun g => X.act g x, fun g h => X.act_mul g h x⟩

theorem atOne {X : GSet G} (f : GSetHom (freeGSet G) X) (g : G.Carrier) :
    f.toFun g = X.act g (f.toFun G.one) := by
  have h := f.equivariant g G.one
  change f.toFun (G.mul g G.one) = _ at h
  rw [G.mul_one] at h
  exact h

def framed (e : CobordismHomEquiv B L) : Iso D (L.obj (freeGSet G)) B.obj := by
  let X := freeGSet G
  let u := orbit ((cobordismRightFunctor B).obj B.obj) (D.id B.obj)
  let f := (e.equiv X B.obj).invFun u
  let v : D.Hom B.obj (L.obj X) := (eta e X).toFun G.one
  have hf : (e.equiv X B.obj).toFun f = u := Bij.right_inv _ _
  refine ⟨f, v, ?_, ?_⟩
  · apply inj (e.equiv X _)
    erw [e.nat_right, hf]
    apply extG
    intro g
    erw [atOne, atOne ((e.equiv X _).toFun (D.id _))]
    have hu : u.toFun G.one = D.id B.obj :=
      ((cobordismRightFunctor B).obj B.obj).act_one _
    have hv : D.comp v (u.toFun G.one) = v := by rw [hu, D.comp_id]
    exact congrArg (((cobordismRightFunctor B).obj (L.obj X)).act g) hv
  · rw [formula] at hf
    exact (congrArg (fun t : GSetHom X ((cobordismRightFunctor B).obj B.obj) =>
      t.toFun G.one) hf).trans (((cobordismRightFunctor B).obj B.obj).act_one _)

def fixed (e : CobordismHomEquiv B L) (C : D.Obj) :
    Bij (D.Hom (L.obj (trivialGSet G)) C)
      { f : D.Hom B.obj C // ∀ g, D.comp f (B.act g) = f } where
  toFun f := ⟨((e.equiv _ C).toFun f).toFun (),
    fun g => (((e.equiv _ C).toFun f).equivariant g ()).symm⟩
  invFun x := (e.equiv _ C).invFun ⟨fun _ => x.val, fun g _ => (x.property g).symm⟩
  left_inv f := by
    apply inj (e.equiv _ C)
    rw [Bij.right_inv]
    apply extG
    intro y
    cases y
    rfl
  right_inv x := by
    apply Subtype.ext
    dsimp only
    rw [Bij.right_inv]

variable (T : ∀ X : GSet G, GTensor B X)

def liftMap {X Y : GSet G} (u : GSetHom X Y) : D.Hom (T X).obj (T Y).obj :=
  (T X).desc (C := (T Y).obj) ⟨fun x => (T Y).incl (u.toFun x), fun g x => by
    rw [u.equivariant]
    exact ((T Y).equivariant g _).symm⟩

theorem liftEq {X Y : GSet G} (u : GSetHom X Y) (x : X.Carrier) :
    D.comp (liftMap T u) ((T X).incl x) = (T Y).incl (u.toFun x) := by
  unfold liftMap
  rw [GTensor.desc_comp]

def tensor : Functor (gSetCat G) D where
  obj X := (T X).obj
  map u := liftMap T u
  map_id X := by
    symm
    unfold liftMap
    apply GTensor.desc_uniq
    intro x
    exact D.id_comp _
  map_comp g f := by
    symm
    unfold liftMap
    apply GTensor.desc_uniq
    intro x
    rw [D.assoc, GTensor.desc_comp, GTensor.desc_comp]

def tensorEq : CobordismHomEquiv B (tensor T) where
  equiv X C := {
    toFun f := ⟨fun x => D.comp f ((T X).incl x), fun g x => by
      erw [← (T X).equivariant, ← D.assoc]
      rfl⟩
    invFun := (T X).desc
    left_inv f := ((T X).desc_uniq _ f (fun _ => rfl)).symm
    right_inv p := extG ((T X).desc_comp p)
  }
  nat_left := by
    intro X Y u C f
    apply extG
    intro x
    change D.comp (D.comp f (liftMap T u)) ((T X).incl x) = D.comp f ((T Y).incl (u.toFun x))
    erw [D.assoc, liftEq]
  nat_right := by
    intro X U V v f
    apply extG
    intro x
    exact D.assoc v f ((T X).incl x)

abbrev Z := gSetCat z2Group
abbrev R := cobordismRightFunctor z2FramedObj

def evalZ (X : GSet z2Group) : GSetHom (R.obj X) X where
  toFun f := f.toFun z2Group.one
  equivariant g f := by
    change f.toFun (z2Group.mul z2Group.one g) = _
    rw [z2Group.one_mul]
    exact atOne f g

def orbitZ (X : GSet z2Group) : GSetHom X (R.obj X) where
  toFun := orbit X
  equivariant g x := by
    apply extG
    intro h
    exact (X.act_mul h g x).symm

def zAdj : Adjunction (Functor.id Z) R where
  unit := {
    app := orbitZ
    naturality := by
      intro X Y f
      apply extG
      intro x
      apply extG
      intro g
      exact f.equivariant g x
  }
  counit := {
    app := evalZ
    naturality := by intros; rfl
  }
  left_triangle X := extG X.act_one
  right_triangle X := by
    apply extG
    intro f
    apply extG
    intro g
    exact congrArg f.toFun (z2Group.one_mul g)

theorem impossible (f : GSetHom (trivialGSet z2Group) (freeGSet z2Group)) : False := by
  have h := f.equivariant true ()
  change f.toFun () = xor true (f.toFun ()) at h
  generalize f.toFun () = b at h
  cases b <;> contradiction

end OMA.Aux_mo_288418

open OMA.Aux_mo_288418

theorem OMA.solution : type_of% @OMA.S_mo_288418.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G D B L
    refine ⟨⟨correspondence⟩, ?_⟩
    rintro ⟨e⟩
    exact ⟨⟨framed e⟩, fun C => ⟨fixed e C⟩⟩
  · intro G D B L M
    constructor
    · rintro ⟨e⟩
      exact preserves e
    · rintro ⟨e⟩ ⟨p⟩
      exact ⟨⟨compareMap e p, compareMap p e, cancel e p, cancel p e⟩⟩
  · intro G D B T
    exact ⟨tensor T, ⟨adj (tensorEq T)⟩, preserves (tensorEq T)⟩
  · refine ⟨Functor.id Z, ⟨zAdj⟩, preserves (homEq zAdj), ?_⟩
    rintro ⟨i⟩
    exact impossible i.hom
  · rintro ⟨e⟩
    exact impossible (Z.comp (evalZ (freeGSet z2Group))
      ((e.equiv (trivialGSet z2Group) (freeGSet z2Group)).toFun (Z.id _)))
