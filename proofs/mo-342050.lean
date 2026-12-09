import OMAStatements.S_mo_342050
import Mathlib

-- Problem: mo-342050
-- Upstream: https://mathoverflow.net/questions/342050
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux342050
open OMA.S_mo_342050

theorem coemhom_ext {C : SmallCat} {M : MonadOn C} {A B : CoEMObj M} (f g : CoEMHom A B)
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

theorem coemstr_ext {C : SmallCat} {M : MonadOn C} {A : EMAlg M} (s t : CoEMStr M A)
    (h : s.coalg = t.coalg) : s = t := by
  cases s; cases t; cases h; rfl

def canonStr {C : SmallCat} (M : MonadOn C) (X : C.Obj) : CoEMStr M (freeAlg M X) where
  coalg := M.map (M.eta X)
  alg_comm := (M.mu_nat (M.eta X)).symm
  counit := M.mu_map_eta X
  coassoc := by
    show C.comp (M.map (M.eta X)) (M.map (M.map (M.eta X)))
      = C.comp (M.map (M.eta X)) (M.map (M.eta (M.T X)))
    rw [← M.map_comp, ← M.map_comp, M.eta_nat (M.eta X)]

def canonMap {C : SmallCat} (M : MonadOn C) {X Y : C.Obj} (f : C.Hom X Y) :
    CoEMHom (⟨freeAlg M X, canonStr M X⟩ : CoEMObj M) ⟨freeAlg M Y, canonStr M Y⟩ where
  hom := M.map f
  alg_comm := (M.mu_nat f).symm
  coalg_comm := by
    show C.comp (M.map (M.eta X)) (M.map (M.map f)) = C.comp (M.map f) (M.map (M.eta Y))
    rw [← M.map_comp, ← M.map_comp, M.eta_nat f]

def canonLift {C : SmallCat} (M : MonadOn C) : ComparisonLift M where
  str := canonStr M
  map := canonMap M
  map_id := M.map_id
  map_comp := M.map_comp
  forget_map := fun _ => rfl
  unit_compat := fun _ => rfl

theorem lift_unique {C : SmallCat} {M : MonadOn C} (L : ComparisonLift M) : L = canonLift M := by
  have hs : L.str = canonStr M := by
    funext X
    apply coemstr_ext
    rw [L.unit_compat, L.forget_map]
    rfl
  cases L with
  | mk str map map_id map_comp forget_map unit_compat =>
    simp only at hs
    subst hs
    unfold canonLift
    congr
    funext X Y f
    apply coemhom_ext
    exact forget_map f

theorem faithful_iff {C : SmallCat} {M : MonadOn C} (L : ComparisonLift M) :
    L.IsFaithful ↔ ∀ {X Y : C.Obj} (f g : C.Hom X Y), M.map f = M.map g → f = g := by
  constructor
  · intro h X Y f g hfg
    apply h
    apply coemhom_ext
    rw [L.forget_map, L.forget_map, hfg]
  · intro h X Y f g hfg
    apply h
    have := congrArg CoEMHom.hom hfg
    rwa [L.forget_map, L.forget_map] at this

theorem alg_id {C : SmallCat} (A : EMAlg (idMonad C)) : A.alg = C.id A.carrier := by
  exact (C.id_comp A.alg).symm.trans A.unit

theorem coalg_id {C : SmallCat} {A : EMAlg (idMonad C)} (s : CoEMStr (idMonad C) A) :
    s.coalg = C.id A.carrier := by
  have h := s.counit
  rw [alg_id A] at h
  exact (C.comp_id _).symm.trans h

def objEquiv (C : SmallCat) : C.Obj ≃ CoEMObj (idMonad C) where
  toFun X := ⟨freeAlg _ X, canonStr _ X⟩
  invFun A := A.toAlg.carrier
  left_inv X := rfl
  right_inv A := by
    rcases A with ⟨A, s⟩
    have ha := alg_id A
    have hs := coalg_id s
    rcases A with ⟨c, a, u, as⟩
    rcases s with ⟨co, ac, cu, cs⟩
    simp only at ha hs
    subst ha
    subst hs
    rfl

def homEquiv (C : SmallCat) (L : ComparisonLift (idMonad C)) (X Y : C.Obj) :
    C.Hom X Y ≃ CoEMHom (⟨freeAlg (idMonad C) X, L.str X⟩ : CoEMObj (idMonad C))
      ⟨freeAlg (idMonad C) Y, L.str Y⟩ where
  toFun f := ⟨f, by
      exact (C.id_comp f).trans (C.comp_id f).symm, by
      have hX : (L.str X).coalg = C.id X := coalg_id (L.str X)
      have hY : (L.str Y).coalg = C.id Y := coalg_id (L.str Y)
      show C.comp (L.str X).coalg f = C.comp f (L.str Y).coalg
      rw [hX, hY]
      exact (C.id_comp f).trans (C.comp_id f).symm⟩
  invFun g := g.hom
  left_inv f := rfl
  right_inv g := coemhom_ext _ _ rfl

def S : Bool → Type
  | true => Unit
  | false => Bool

def Ccat : SmallCat where
  Obj := Bool
  Hom a b := S a → S b
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def Mon : MonadOn Ccat where
  T _ := true
  map _ := (id : Unit → Unit)
  map_id _ := rfl
  map_comp _ _ := rfl
  eta _ := fun _ => (() : Unit)
  eta_nat _ := rfl
  mu _ := (id : Unit → Unit)
  mu_nat _ := rfl
  mu_eta _ := rfl
  mu_map_eta _ := rfl
  mu_assoc _ := rfl

theorem not_faithful (L : ComparisonLift Mon) : ¬ L.IsFaithful := by
  intro h
  let f0 : Ccat.Hom false false := fun b : Bool => b
  let g0 : Ccat.Hom false false := fun b : Bool => !b
  have := h f0 g0
    (coemhom_ext _ _ ((L.forget_map f0).trans
      ((rfl : Mon.map f0 = Mon.map g0).trans (L.forget_map g0).symm)))
  have h2 : (true : Bool) = !true := congrFun this true
  exact Bool.noConfusion h2

end OMA.Aux342050

open OMA.Aux342050 in
theorem OMA.solution : type_of% @OMA.S_mo_342050.main := by
  refine ⟨fun C M => ⟨canonLift M, trivial, fun L _ => lift_unique L⟩,
    fun C M L => faithful_iff L,
    fun C L => ⟨⟨objEquiv C⟩, fun X Y => ⟨homEquiv C L X Y⟩⟩,
    ⟨Ccat, Mon, not_faithful⟩⟩
