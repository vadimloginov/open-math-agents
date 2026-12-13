import OMAStatements.S_mo_110048
import Mathlib

-- Problem: mo-110048
-- Upstream: https://mathoverflow.net/questions/110048
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_110048
open OMA.S_mo_110048
universe v

abbrev O := Fin 3 × Type v
abbrev B := ULift.{v} Bool
abbrev H (x y : O.{v}) := {f : B.{v} → B.{v} // x.1 < y.1 ∨ (x = y ∧ f = id)}

def C : LocallySmallCat.{v} where
  Obj := O
  Hom := H
  id _ := ⟨id, Or.inr ⟨rfl,rfl⟩⟩
  comp := fun {x y z} g f => ⟨g.val ∘ f.val, by
    rcases f with ⟨f,hf|⟨rfl,rfl⟩⟩
    · rcases g with ⟨g,hg|⟨rfl,rfl⟩⟩
      · exact Or.inl (lt_trans hf hg)
      · exact Or.inl hf
    · exact g.property⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def R {x y : O.{v}} (f g : H x y) :=
  f = g ∨ (x.1 = 0 ∧ y.1 = 2 ∧ x.2 ≠ y.2)

def D : TwoOneCat.{v} where
  base := C
  Hom2 f g := ULift.{v} (PLift (R f g))
  id2 _ := ⟨⟨Or.inl rfl⟩⟩
  vcomp β α := ⟨⟨by
    rcases α.down.down with rfl|h
    · exact β.down.down
    · exact Or.inr h⟩⟩
  inv2 α := ⟨⟨α.down.down.imp Eq.symm id⟩⟩
  id2_vcomp _ := rfl
  vcomp_id2 _ := rfl
  vcomp_assoc _ _ _ := rfl
  vcomp_inv2 _ := rfl
  inv2_vcomp _ := rfl
  whiskerL := fun {x y z} g {_ _} α => ⟨⟨by
    rcases α.down.down with rfl|h
    · exact Or.inl rfl
    rcases g.property with h'|⟨e,_⟩
    · have hy := h.2.1
      omega
    · subst z
      exact Or.inr h⟩⟩
  whiskerR := fun {x y z} {_ _} β f => ⟨⟨by
    rcases β.down.down with rfl|h
    · exact Or.inl rfl
    rcases f.property with h'|⟨e,_⟩
    · have hy := h.1
      omega
    · subst y
      exact Or.inr h⟩⟩
  whiskerL_id2 _ _ := rfl
  whiskerR_id2 _ _ := rfl
  whiskerL_vcomp := fun {_ _ _} _ {_ _ _} _ _ => rfl
  whiskerR_vcomp _ _ _ := rfl
  interchange _ _ := rfl

def U : OMA.S_mo_110048.Functor D.base SetCat.{v} where
  obj _ := B.{v}
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

def G : SmallGrpd.{v} where
  Obj := B.{v}
  Hom _ _ := PUnit
  id _ := .unit
  comp _ _ := .unit
  inv _ := .unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  comp_inv _ := rfl
  inv_comp _ := rfl

def T : TwoOneFunctor D grpdTwoOneCat.{v} where
  base :=
    { obj := fun _ => G
      map := fun f =>
        { obj := f.val
          map := fun _ => PUnit.unit
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map2 _ := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
  map2_id2 _ := rfl
  map2_vcomp _ _ := rfl

def mid : O.{v} := (1, B.{v})
def a (i : Type v) (b : Bool) : (HoCat D).Hom (0,i) mid :=
  Quot.mk (HoRel D) ⟨fun _ => ⟨b⟩, Or.inl (by exact Nat.zero_lt_one)⟩
def p (i : Type v) : (HoCat D).Hom mid (2,i) :=
  Quot.mk (HoRel D) ⟨id, Or.inl (by exact Nat.lt_succ_self 1)⟩

theorem obstruction : ¬ IsConcrete (HoCat D.{v}) := by
  rintro ⟨F,hF⟩
  let M : Type v := F.obj mid
  let K : Type v → M → M → Prop := fun i x y => F.map (p i) x = F.map (p i) y
  apply not_small_type.{v,0}
  apply small_of_injective (f := K)
  intro i j e
  by_contra hij
  have off : (HoCat D).comp (p j) (a i true) = (HoCat D).comp (p j) (a i false) :=
    Quot.sound ⟨⟨⟨Or.inr ⟨rfl,rfl,hij⟩⟩⟩⟩
  have eq := congrArg (fun f => F.map f) off
  have eq2 := (F.map_comp (p j) (a i true)).symm.trans (eq.trans (F.map_comp (p j) (a i false)))
  have on : (HoCat D).comp (p i) (a i true) = (HoCat D).comp (p i) (a i false) := by
    apply hF
    refine (F.map_comp (p i) (a i true)).trans (Eq.trans ?_ (F.map_comp (p i) (a i false)).symm)
    funext x
    change K i (F.map (a i true) x) (F.map (a i false) x)
    rw [e]
    exact congrFun eq2 x
  let readBit : (HoCat D).Hom (0,i) (2,i) → Bool :=
    Quot.lift (fun f => (f.val ⟨true⟩).down) (by
      rintro f g ⟨α⟩
      rcases α.down.down with rfl|h
      · rfl
      · exact (h.2.2 rfl).elim)
  exact Bool.noConfusion (show true = false from congrArg readBit on)

theorem sep (A : LocallySmallCat.{v}) (h : HasSeparatingFamily A) : IsConcrete A := by
  obtain ⟨I,L,det⟩ := h
  let F : OMA.S_mo_110048.Functor A SetCat.{v} :=
    { obj := fun X => Σ i, A.Hom (L i) X
      map := fun f t => ⟨t.1,A.comp f t.2⟩
      map_id := fun X => by
        funext t
        exact congrArg (Sigma.mk t.1) (A.id_comp t.2)
      map_comp := fun g f => by
        funext t
        exact congrArg (Sigma.mk t.1) (A.comp_assoc g f t.2) }
  refine ⟨F, ?_⟩
  intro X Y f g e
  apply det
  intro i k
  exact eq_of_heq (Sigma.mk.inj (congrFun e ⟨i,k⟩)).2

def back (A : LocallySmallCat.{v}) :
    OMA.S_mo_110048.Functor (HoCat (discTwoOneCat A)) A where
  obj X := X
  map := Quot.lift id (fun _ _ ⟨α⟩ => α.down.down)
  map_id _ := rfl
  map_comp g f := by
    induction g using Quot.ind
    induction f using Quot.ind
    rfl

theorem iso (A : LocallySmallCat.{v}) : CatIso A (HoCat (discTwoOneCat A)) := by
  let F : OMA.S_mo_110048.Functor A (HoCat (discTwoOneCat A)) :=
    { obj := id
      map := Quot.mk (HoRel (discTwoOneCat A))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  refine ⟨F,fun _ _ h => h,fun Y => ⟨Y,rfl⟩,?_,?_⟩
  · intro X Y f g e
    exact congrArg (fun q => (back A).map (X := X) (Y := Y) q) e
  · intro X Y q
    induction q using Quot.ind with
    | _ f => exact ⟨f,rfl⟩

theorem descend (E : TwoOneCat.{v}) (F : TwoOneFunctor E (discTwoOneCat SetCat))
    (h : IsFaithful (hoFunctor F)) : IsConcrete (HoCat E) := by
  let L := hoFunctor F
  let J := back SetCat.{v}
  let P : OMA.S_mo_110048.Functor (HoCat E) SetCat.{v} :=
    { obj := fun X => J.obj (L.obj X)
      map := fun f => J.map (L.map f)
      map_id := fun X => (congrArg (fun q => J.map q) (L.map_id X)).trans (J.map_id _)
      map_comp := fun g f =>
        (congrArg (fun q => J.map q) (L.map_comp g f)).trans (J.map_comp _ _) }
  refine ⟨P,?_⟩
  intro X Y f g e
  apply h
  change J.map (L.map f) = J.map (L.map g) at e
  have inj : IsFaithful J := by
    intro A B' a' b'
    induction a' using Quot.ind
    induction b' using Quot.ind
    exact fun he => congrArg (Quot.mk (HoRel (discTwoOneCat SetCat))) he
  exact inj _ _ e

end OMA.Aux_mo_110048

open OMA.S_mo_110048 OMA.Aux_mo_110048 in
theorem OMA.solution : type_of% @OMA.S_mo_110048.main := by
  refine ⟨⟨?_,sep⟩,⟨HoCat D,obstruction⟩,iso,descend,D,⟨U,?_⟩,⟨T,?_,?_⟩,obstruction⟩
  · rintro A ⟨I,L,h⟩
    apply sep
    refine ⟨I,L,?_⟩
    intro X Y f g e
    obtain ⟨i,rfl⟩ := h X
    exact (A.comp_id f).symm.trans ((e i (A.id _)).trans (A.comp_id g))
  · intro X Y f g e
    exact Subtype.ext e
  · intro X Y f g e
    exact Subtype.ext (congrArg (fun k : GrpdFunctor G G => k.obj) e)
  · intro X Y f g α β _
    rcases α with ⟨⟨ha⟩⟩
    rcases β with ⟨⟨hb⟩⟩
    rfl
