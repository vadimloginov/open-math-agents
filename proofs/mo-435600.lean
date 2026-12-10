import OMAStatements.S_mo_435600
import Mathlib

-- Problem: mo-435600
-- Upstream: https://mathoverflow.net/questions/435600
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_435600

open OMA.S_mo_435600

def toUnit (C : SmallCat) : Functor C unitCat where
  obj := fun _ => PUnit.unit
  map := fun _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

theorem unitFunctorUnique {C : SmallCat} (F G : Functor C unitCat) : F = G := by
  cases F with
  | mk fo fm fi fc =>
    cases G with
    | mk go gm gi gc =>
      have h : fo = go := funext fun _ => @Subsingleton.elim PUnit _ _ _
      subst go
      have h' : @fm = @gm := by
        funext X Y f
        exact @Subsingleton.elim PUnit _ _ _
      cases h'
      rfl

def unitTrans {C : SmallCat} (F G : Functor C unitCat) : NatTrans F G where
  app := fun _ => PUnit.unit
  naturality := fun _ => rfl

theorem unitTransUnique {C : SmallCat} {F G : Functor C unitCat}
    (a b : NatTrans F G) : a = b := by
  cases a with
  | mk aa an =>
    cases b with
    | mk ba bn =>
      have h : aa = ba := funext fun _ => @Subsingleton.elim PUnit _ _ _
      cases h
      rfl

def unitIso {C : SmallCat} (F G : Functor C unitCat) : NatIso F G where
  hom := unitTrans F G
  inv := unitTrans G F
  hom_inv := fun _ => rfl
  inv_hom := fun _ => rfl

theorem unitIsoUnique {C : SmallCat} {F G : Functor C unitCat}
    (a b : NatIso F G) : a = b := by
  cases a with
  | mk ah ai ahi aih =>
    cases b with
    | mk bh bi bhi bih =>
      cases unitTransUnique ah bh
      cases unitTransUnique ai bi
      rfl

def terminalNat {C : SmallCat} (P : IndexedCat C) :
    PseudoNat P (promote (termStrict C)) where
  comp := fun x => toUnit (P.fiber x)
  nat := fun _ => unitIso _ _

theorem terminalNatUnique {C : SmallCat} {P : IndexedCat C}
    (a b : PseudoNat P (promote (termStrict C))) : a = b := by
  cases a with
  | mk ac an =>
    cases b with
    | mk bc bn =>
      have h : ac = bc := funext fun _ => unitFunctorUnique _ _
      subst bc
      have h' : @an = @bn := by
        funext x y f
        exact unitIsoUnique _ _
      cases h'
      rfl

def terminalMod {C : SmallCat} {P : IndexedCat C}
    (a b : PseudoNat P (promote (termStrict C))) : Modification a b where
  app := fun _ => unitTrans _ _
  compat := fun _ _ => rfl

theorem terminalModUnique {C : SmallCat} {P : IndexedCat C}
    {a b : PseudoNat P (promote (termStrict C))} (m n : Modification a b) : m = n := by
  cases m with
  | mk ma mc =>
    cases n with
    | mk na nc =>
      have h : ma = na := funext fun _ => unitTransUnique _ _
      cases h
      rfl

def boolCat : SmallCat where
  Obj := PUnit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun f g => f || g
  id_comp := fun _ => rfl
  comp_id := fun f => by cases f <;> rfl
  assoc := fun f g h => by cases f <;> cases g <;> cases h <;> rfl

def constantBool : StrictCatFunctor unitCat where
  fiber := fun _ => boolCat
  reidx := fun _ => idFunctor boolCat
  reidx_id := fun _ => rfl
  reidx_comp := fun _ _ => rfl

def boolMod (b : Bool) :
    Modification (promoteNat (idStrictNat constantBool)) (promoteNat (idStrictNat constantBool)) where
  app := fun _ =>
    { app := fun _ => b
      naturality := fun f => by
        change (f || b) = (b || f)
        exact Bool.or_comm _ _ }
  compat := fun f a => by
    change (false || b) = (b || false)
    cases b <;> rfl

theorem idxReidxHEq {C : SmallCat} {P Q : IndexedCat C} (h : P = Q) :
    HEq (@P.reidx) (@Q.reidx) := by
  cases h
  rfl

end OMA.Aux_mo_435600

open OMA.S_mo_435600 OMA.Aux_mo_435600 in
theorem OMA.solution : type_of% @OMA.S_mo_435600.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C F G h
    cases F with
    | mk ff fr fi fc =>
      cases G with
      | mk gf gr gi gc =>
        have h' : ff = gf := congrArg IndexedCat.fiber h
        subst gf
        have hr : @fr = @gr := eq_of_heq (idxReidxHEq h)
        cases hr
        rfl
  · intro C F G a b h
    cases a with
    | mk ac an =>
      cases b with
      | mk bc bn =>
        have h' : ac = bc := congrArg PseudoNat.comp h
        cases h'
        rfl
  · intro C P
    refine ⟨⟨terminalNat P, trivial, ?_⟩, ?_⟩
    · intro y _
      exact terminalNatUnique _ _
    · intro a b
      refine ⟨terminalMod a b, trivial, ?_⟩
      intro y _
      exact terminalModUnique _ _
  · refine ⟨unitCat, constantBool, boolMod false, boolMod true, ?_⟩
    intro h
    have h' := congrArg (fun m => (m.app PUnit.unit).app PUnit.unit) h
    change false = true at h'
    contradiction
