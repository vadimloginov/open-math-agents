import OMAStatements.S_mo_343587
import Mathlib

-- Problem: mo-343587
-- Upstream: https://mathoverflow.net/questions/343587
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_343587
namespace OMA.Aux_mo_343587
open CategoryTheory MonoidalCategory

variable (C : OMA.S_mo_343587.MonCat)

scoped instance cat : Category.{0} C.Obj where
  Hom := C.Hom
  id := C.id
  comp f g := C.comp g f
  id_comp := C.comp_id
  comp_id := C.id_comp
  assoc f g h := (C.comp_assoc h g f).symm

scoped instance mon : MonoidalCategory C.Obj where
  tensorObj := C.tensor
  whiskerLeft X _ _ f := C.tensorHom (C.id X) f
  whiskerRight f Y := C.tensorHom f (C.id Y)
  tensorHom := C.tensorHom
  tensorUnit := C.unit
  associator X Y Z := ⟨C.assoc X Y Z, C.assocInv X Y Z, C.assoc_inv X Y Z, C.inv_assoc X Y Z⟩
  leftUnitor X := ⟨C.lunit X, C.lunitInv X, C.lunit_inv X, C.inv_lunit X⟩
  rightUnitor X := ⟨C.runit X, C.runitInv X, C.runit_inv X, C.inv_runit X⟩
  tensorHom_def {X Y U V} f g := by
    have e := C.tensorHom_comp (C.id Y) f g (C.id U)
    rw [C.id_comp, C.comp_id] at e
    exact e
  id_tensorHom_id := C.tensorHom_id
  tensorHom_comp_tensorHom f g h k := (C.tensorHom_comp h f k g).symm
  whiskerLeft_id := C.tensorHom_id
  id_whiskerRight := C.tensorHom_id
  associator_naturality := C.assoc_nat
  leftUnitor_naturality := C.lunit_nat
  rightUnitor_naturality := C.runit_nat
  pentagon W X Y Z := (C.comp_assoc _ _ _).trans (C.pentagon W X Y Z).symm
  triangle := C.triangle

def liftObj (A : CenterObj C) : Center C.Obj :=
  ⟨A.obj, fun Y => ⟨A.hb.hom Y, A.hb.inv Y, A.hb.hom_inv Y, A.hb.inv_hom Y⟩,
    fun Y Z => by
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
      exact A.hb.hex Y Z,
    fun f => A.hb.nat f⟩

def lower (A : Center C.Obj) : OMA.S_mo_343587.HalfBraiding C A.1 where
  hom Y := (A.2.β Y).hom
  inv Y := (A.2.β Y).inv
  hom_inv Y := (A.2.β Y).hom_inv_id
  inv_hom Y := (A.2.β Y).inv_hom_id
  nat f := A.2.naturality f
  hex Y Z := by
    have e := A.2.monoidal Y Z
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc] at e
    exact e

def down {A B : Center C.Obj} (f : A ⟶ B) :
    CenterHom C ⟨A.1, lower C A⟩ ⟨B.1, lower C B⟩ :=
  ⟨f.f, f.comm⟩

def sectionOf (b : Braiding C) : MonoidalSection C where
  hb X := ⟨b.braid X, b.braidInv X, b.braid_inv X, b.inv_braid X,
    fun f => b.nat (C.id X) f, b.hex2 X⟩
  map_comm f Z := b.nat f (C.id Z)
  tensor_hb := b.hex1

def braidOf (s : MonoidalSection C) : Braiding C where
  braid X := (s.hb X).hom
  braidInv X := (s.hb X).inv
  braid_inv X := (s.hb X).hom_inv
  inv_braid X := (s.hb X).inv_hom
  hex1 := s.tensor_hb
  hex2 X := (s.hb X).hex
  nat {X Y U V} f g := by
    have e := C.tensorHom_comp (C.id Y) f g (C.id U)
    rw [C.id_comp, C.comp_id] at e
    rw [e, ← C.comp_assoc, (s.hb Y).nat, C.comp_assoc, s.map_comm,
      ← C.comp_assoc, ← C.tensorHom_comp, C.comp_id, C.id_comp]

abbrev R := ZMod 4
abbrev Arrow (x y : R) := { _a : R // x = y }

abbrev exampleCat : OMA.S_mo_343587.MonCat where
  Obj := R
  Hom := Arrow
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.val + g.val, g.property.trans f.property⟩
  id_comp := by intros; apply Subtype.ext; exact zero_add _
  comp_id := by intros; apply Subtype.ext; exact add_zero _
  comp_assoc := by intros; apply Subtype.ext; exact add_assoc _ _ _
  unit := 0
  tensor := (· + ·)
  tensorHom f g := ⟨f.val + g.val, congrArg₂ (· + ·) f.property g.property⟩
  tensorHom_id := by intros; apply Subtype.ext; exact zero_add _
  tensorHom_comp := by intros; apply Subtype.ext; exact add_add_add_comm _ _ _ _
  assoc x y z := ⟨0, add_assoc x y z⟩
  assocInv x y z := ⟨0, (add_assoc x y z).symm⟩
  assoc_inv := by intros; rfl
  inv_assoc := by intros; rfl
  assoc_nat := by intros; apply Subtype.ext; simp [add_assoc]
  lunit x := ⟨0, zero_add x⟩
  lunitInv x := ⟨0, (zero_add x).symm⟩
  lunit_inv := by intros; rfl
  inv_lunit := by intros; rfl
  lunit_nat := by intros; apply Subtype.ext; simp
  runit x := ⟨0, add_zero x⟩
  runitInv x := ⟨0, (add_zero x).symm⟩
  runit_inv := by intros; rfl
  inv_runit := by intros; rfl
  runit_nat := by intros; apply Subtype.ext; simp
  pentagon := by intros; rfl
  triangle := by intros; rfl
  lunit_tensor := by intros; rfl
  runit_tensor := by intros; rfl

def exampleBraid : Braiding exampleCat where
  braid x y := ⟨(x : R) * y, add_comm _ _⟩
  braidInv x y := ⟨-((x : R) * y), add_comm _ _⟩
  braid_inv := by intros; apply Subtype.ext; exact neg_add_cancel _
  inv_braid := by intros; apply Subtype.ext; exact add_neg_cancel _
  nat {x y u v} f g := by
    obtain ⟨a, rfl⟩ := f
    obtain ⟨b, rfl⟩ := g
    apply Subtype.ext
    change (x : R) * u + (a + b) = b + a + x * u
    ac_rfl
  hex1 := by intros; apply Subtype.ext; simp [exampleCat, add_mul]
  hex2 := by intros; apply Subtype.ext; simp [exampleCat, mul_add, add_comm]

end OMA.Aux_mo_343587

open OMA.Aux_mo_343587

theorem OMA.solution : type_of% @OMA.S_mo_343587.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α m n e d l r L R h
    have u := h d e e d
    rw [r, l, L, L, R, l] at u
    subst d
    have eq (a b : α) : m a b = n a b := by
      simpa only [l, r, L, R] using (h a e e b).symm
    refine ⟨rfl, eq, ?_, ?_⟩
    · intro a b c
      simpa only [← eq, l, r] using h a b e c
    · intro a b
      simpa only [← eq, l, r] using h e a b e
  · refine ⟨fun x y => if x = 0 then y else if y = 0 then x else 0,
      fun x => by simp, fun x => by simp; exact Eq.symm, 1, 1, 2, by decide⟩
  · intro C
    exact ⟨sectionOf C, braidOf C, fun _ => rfl, fun _ => rfl⟩
  · intro C
    constructor
    · exact ⟨lower C (CategoryTheory.Center.tensorUnit (C := C.Obj)), fun _ => rfl⟩
    · intro A B
      let a := liftObj C A
      let b := liftObj C B
      let i := CategoryTheory.Center.braiding a b
      have h := congrArg (fun f : CategoryTheory.Center.Hom
          (CategoryTheory.Center.tensorObj a b) (CategoryTheory.Center.tensorObj a b) => f.f) i.hom_inv_id
      change C.comp (down C i.inv).val (A.hb.hom B.obj) = C.id _ at h
      have unique (g : C.Hom (C.tensor B.obj A.obj) (C.tensor A.obj B.obj))
          (hg : C.comp g (A.hb.hom B.obj) = C.id _) : g = A.hb.inv B.obj := by
        calc
          _ = C.comp g (C.id (C.tensor B.obj A.obj)) := (C.comp_id _).symm
          _ = _ := by rw [← A.hb.inv_hom B.obj, ← C.comp_assoc, hg, C.id_comp]
      have hi := unique (down C i.inv).val h
      exact ⟨lower C (CategoryTheory.Center.tensorObj a b),
        lower C (CategoryTheory.Center.tensorObj b a), down C i.hom, down C i.inv,
        rfl, hi, h, (congrArg (fun g => C.comp (A.hb.hom B.obj) g) hi).trans (A.hb.inv_hom B.obj)⟩
  · refine ⟨exampleCat, exampleBraid, (1 : R), (1 : R), ?_⟩
    intro h
    have e := congrArg (fun f : Arrow (1 + 1) (1 + 1) => f.val) h
    change (1 : R) * 1 + 1 * 1 = 0 at e
    exact (by decide : (1 : R) * 1 + 1 * 1 ≠ 0) e
