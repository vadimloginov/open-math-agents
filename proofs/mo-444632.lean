import OMAStatements.S_mo_444632
import Mathlib

-- Problem: mo-444632
-- Upstream: https://mathoverflow.net/questions/444632
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_444632
open OMA.S_mo_444632

theorem represent {A B : Cat} (F : Functor A B) (P : B.Obj → A.Obj)
    (e : ∀ X Y, B.Hom (F.obj X) Y ≃ A.Hom X (P Y))
    (nat : ∀ {X Z Y} (h : A.Hom Z X) (f : B.Hom (F.obj X) Y),
      e Z Y (B.comp (F.map h) f) = A.comp h (e X Y f)) :
    ∃ R : Functor B A, (∀ Y, R.obj Y = P Y) ∧ Nonempty (Adjunction F R) := by
  let c := fun Y => (e (P Y) Y).symm (A.id (P Y))
  let m := fun {Y Z} (k : B.Hom Y Z) => e (P Y) Z (B.comp (c Y) k)
  have right : ∀ {X Y Z} (f : B.Hom (F.obj X) Y) (k : B.Hom Y Z),
      e X Z (B.comp f k) = A.comp (e X Y f) (m k) := by
    intro X Y Z f k
    have eq : B.comp (F.map (e X Y f)) (c Y) = f := by
      apply (e X Y).injective
      rw [nat, show e (P Y) Y (c Y) = _ from (e _ _).apply_symm_apply _, A.comp_id]
    unfold m
    rw [← nat, ← B.assoc, eq]
  let R : Functor B A := {
    obj := P
    map := m
    map_id := by
      intro Y
      unfold m c
      rw [B.comp_id, Equiv.apply_symm_apply]
    map_comp := by
      intro X Y Z f g
      exact (congrArg (e (P X) Z) (B.assoc (c X) f g).symm).trans (right _ g)
  }
  exact ⟨R, fun _ => rfl, ⟨{
    toRight := fun f => e _ _ f
    toLeft := fun g => (e _ _).symm g
    left_right := fun _ => Equiv.symm_apply_apply _ _
    right_left := fun _ => Equiv.apply_symm_apply _ _
    nat_left := nat
    nat_right := right
  }⟩⟩

variable {I C : Cat} {D : CatDiagram I} (K : ConeFunctor C D)
  (G : ∀ i, Functor (D.obj i) C) (a : ∀ i, Adjunction (K.F i) (G i))
  (M : PseudoLimObj D)

def step {X : C.Obj} {i j : I.Obj} (u : I.Hom i j)
    (f : (D.obj i).Hom ((K.F i).obj X) (M.obj i)) :=
  (D.obj j).comp ((K.θ u).inv.app X)
    ((D.obj j).comp ((D.map u).map f) (M.trans u).hom)

theorem square {X : C.Obj} {i j : I.Obj} (u : I.Hom i j)
    (f : (D.obj i).Hom ((K.F i).obj X) (M.obj i))
    (g : (D.obj j).Hom ((K.F j).obj X) (M.obj j)) :
    step K M u f = g ↔ (D.obj j).comp ((D.map u).map f) (M.trans u).hom =
      (D.obj j).comp ((K.θ u).hom.app X) g := by
  unfold step
  constructor
  · intro h
    rw [← h, ← Cat.assoc, NatIso.hom_inv, Cat.id_comp]
  · intro h
    rw [h, ← Cat.assoc, NatIso.inv_hom, Cat.id_comp]

theorem chain {X : C.Obj} {i j k : I.Obj} (u : I.Hom i j) (v : I.Hom j k)
    (f : (D.obj i).Hom ((K.F i).obj X) (M.obj i)) :
    step K M (I.comp u v) f = step K M v (step K M u f) := by
  have h := (square K M u f _).mp rfl
  have l := (square K M v (step K M u f) _).mp rfl
  apply (square K M _ _ _).mpr
  rw [M.trans_comp, K.θ_comp, ← Cat.assoc, (D.compIso u v).hom.naturality f]
  dsimp only [compFunctor]
  rw [Cat.assoc, Cat.assoc, ← Cat.assoc ((D.obj k)) ((D.map v).map _),
    ← Functor.map_comp, h, Functor.map_comp, Cat.assoc, l, Cat.assoc]

def arrow {i j : I.Obj} (u : I.Hom i j) :=
  (a j).toRight (step K M u ((a i).toLeft (C.id ((G i).obj (M.obj i)))))

theorem action {X : C.Obj} {i j : I.Obj} (u : I.Hom i j)
    (f : (D.obj i).Hom ((K.F i).obj X) (M.obj i)) :
    C.comp ((a i).toRight f) (arrow K G a M u) = (a j).toRight (step K M u f) := by
  let t := (a i).toRight f
  let b := (a i).toLeft (C.id ((G i).obj (M.obj i)))
  have hb : (D.obj i).comp ((K.F i).map t) b = f := by
    apply Function.LeftInverse.injective (show Function.LeftInverse
      (fun g => (a i).toLeft g) (fun g => (a i).toRight (X := X) (Y := M.obj i) g)
      from fun g => (a i).left_right g)
    dsimp only [b]
    rw [Adjunction.nat_left, Adjunction.right_left, Cat.comp_id]
  unfold arrow step
  rw [← Adjunction.nat_left, ← Cat.assoc, (K.θ u).inv.naturality]
  dsimp only [compFunctor]
  rw [Cat.assoc, ← (D.obj j).assoc ((D.map u).map _), ← Functor.map_comp, hb]

def diagram : Functor I C where
  obj i := (G i).obj (M.obj i)
  map := fun u => arrow K G a M u
  map_id := by
    intro i
    have h : ∀ {X : C.Obj} (f : (D.obj i).Hom ((K.F i).obj X) (M.obj i)),
        step K M (I.id i) f = f := by
      intro X f
      apply (square K M _ _ _).mpr
      rw [M.trans_id, K.θ_id]
      exact (D.idIso i).hom.naturality f
    unfold arrow
    rw [h, Adjunction.right_left]
  map_comp := by
    intro i j k u v
    unfold arrow at *
    rw [chain]
    exact (action K G a M v _).symm

variable (L : LimitCone (diagram K G a M)) {X : C.Obj}

def forward (f : PseudoLimHom ((inducedFunctor K).obj X) M) : C.Hom X L.pt :=
  L.lift (fun i => (a i).toRight (f.app i)) (by
    intro i j u
    exact (action K G a M u (f.app i)).trans
      (congrArg (fun g => (a j).toRight g)
        ((square K M u (f.app i) (f.app j)).mpr (f.compat u))))

theorem component (f : PseudoLimHom ((inducedFunctor K).obj X) M) (i : I.Obj) :
    C.comp (forward K G a M L f) (L.proj i) = (a i).toRight (f.app i) :=
  by
    unfold forward
    apply L.lift_proj
    intro i j u
    exact (action K G a M u (f.app i)).trans
      (congrArg (fun g => (a j).toRight g)
        ((square K M u (f.app i) (f.app j)).mpr (f.compat u)))

def backward (g : C.Hom X L.pt) : PseudoLimHom ((inducedFunctor K).obj X) M where
  app i := (a i).toLeft (C.comp g (L.proj i))
  compat := by
    intro i j u
    apply (square K M u _ _).mp
    have h := action K G a M u ((a i).toLeft (C.comp g (L.proj i)))
    erw [Adjunction.right_left, Cat.assoc, show arrow K G a M u =
      (diagram K G a M).map u from rfl, L.comm] at h
    erw [h, Adjunction.left_right]

def bij (X : C.Obj) :
    PseudoLimHom ((inducedFunctor K).obj X) M ≃ C.Hom X L.pt where
  toFun := forward K G a M L
  invFun := backward K G a M L
  left_inv := by
    intro f
    have ext : ∀ p q : PseudoLimHom ((inducedFunctor K).obj X) M,
        p.app = q.app → p = q := by
      rintro ⟨p,hp⟩ ⟨q,hq⟩ h
      cases h
      rfl
    apply ext
    funext i
    dsimp only [backward]
    erw [component, Adjunction.left_right]
  right_inv := by
    intro g
    apply L.lift_unique
    intro i
    erw [component]
    exact (a i).right_left _

end OMA.Aux_mo_444632

open OMA.S_mo_444632 OMA.Aux_mo_444632

theorem OMA.solution : type_of% @OMA.S_mo_444632.main := by
  intro I C D K
  refine ⟨fun i => rfl, ?_⟩
  intro G a
  refine ⟨diagram K G a, fun _ _ => rfl, ?_⟩
  intro L
  apply represent (inducedFunctor K) (fun M => (L M).pt)
    (fun X M => bij K G a M (L M) X)
  intro X Z M h f
  apply (L M).lift_unique
  intro i
  dsimp only [bij, Equiv.coe_fn_mk]
  erw [component, Cat.assoc, component]
  exact (a i).nat_left h (PseudoLimHom.app f i)
