import OMAStatements.S_mo_483387
import Mathlib

-- Problem: mo-483387
-- Upstream: https://mathoverflow.net/questions/483387
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_483387

open OMA.S_mo_483387

/-! ### Basic tools in a `PointedShiftCat` -/

def zm (C : PointedShiftCat) (A B : C.Obj) : C.Hom A B :=
  C.comp (C.fromZero B) (C.toZero A)

def sig (C : PointedShiftCat) (m : Nat) {A B : C.Obj} (f : C.Hom A B) :
    C.Hom (iterSusp C m A) (iterSusp C m B) :=
  match m with
  | 0 => f
  | k + 1 => C.suspMap (sig C k f)

def shiftUp (C : PointedShiftCat) {Y Z : C.Obj} (n m : Nat)
    (g : C.Hom Y (iterSusp C n Z)) : C.Hom (iterSusp C m Y) (iterSusp C (n + m) Z) :=
  match m with
  | 0 => g
  | k + 1 => C.suspMap (shiftUp C n k g)

theorem iterSusp_succ' (C : PointedShiftCat) (X : C.Obj) :
    ∀ n, iterSusp C n (C.suspObj X) = iterSusp C (n + 1) X
  | 0 => rfl
  | n + 1 => congrArg C.suspObj (iterSusp_succ' C X n)

theorem iterSusp_add (C : PointedShiftCat) (Y : C.Obj) (n : Nat) :
    ∀ m, iterSusp C m (iterSusp C n Y) = iterSusp C (n + m) Y
  | 0 => rfl
  | m + 1 => congrArg C.suspObj (iterSusp_add C Y n m)

theorem iterSusp_shift (C : PointedShiftCat) (X : C.Obj) (n m : Nat) :
    iterSusp C (n + m) (C.suspObj X) = iterSusp C (n + 1 + m) X :=
  (iterSusp_succ' C X (n + m)).trans (congrArg (fun j => iterSusp C j X) (Nat.succ_add n m).symm)

theorem sig_id (C : PointedShiftCat) (A : C.Obj) :
    ∀ m, sig C m (C.id A) = C.id (iterSusp C m A)
  | 0 => rfl
  | m + 1 => by
    show C.suspMap (sig C m (C.id A)) = _
    rw [sig_id C A m]
    exact C.susp_id _

theorem sig_comp (C : PointedShiftCat) {A B D : C.Obj} (g : C.Hom B D) (f : C.Hom A B) :
    ∀ m, sig C m (C.comp g f) = C.comp (sig C m g) (sig C m f)
  | 0 => rfl
  | m + 1 => by
    show C.suspMap (sig C m (C.comp g f)) = C.comp (C.suspMap (sig C m g)) (C.suspMap (sig C m f))
    rw [sig_comp C g f m]
    exact C.susp_comp _ _

theorem suspH (C : PointedShiftCat) {A A' B B' : C.Obj} (hA : A = A') (hB : B = B')
    {a : C.Hom A B} {a' : C.Hom A' B'} (h : HEq a a') : HEq (C.suspMap a) (C.suspMap a') := by
  subst hA; subst hB; obtain rfl := eq_of_heq h; exact HEq.rfl

theorem compH (C : PointedShiftCat) {A B B' Z Z' : C.Obj} (hB : B = B') (hZ : Z = Z')
    {a : C.Hom B Z} {a' : C.Hom B' Z'} {b : C.Hom A B} {b' : C.Hom A B'}
    (ha : HEq a a') (hb : HEq b b') : HEq (C.comp a b) (C.comp a' b') := by
  subst hB; subst hZ; obtain rfl := eq_of_heq ha; obtain rfl := eq_of_heq hb; exact HEq.rfl

theorem sigH (C : PointedShiftCat) (m : Nat) {A A' B B' : C.Obj} (hA : A = A') (hB : B = B')
    {a : C.Hom A B} {a' : C.Hom A' B'} (h : HEq a a') : HEq (sig C m a) (sig C m a') := by
  subst hA; subst hB; obtain rfl := eq_of_heq h; exact HEq.rfl

theorem zH (C : PointedShiftCat) (A : C.Obj) {B B' : C.Obj} (e : B = B') :
    HEq (zm C A B) (zm C A B') := by
  subst e; exact HEq.rfl

theorem cast_zm (C : PointedShiftCat) (A : C.Obj) {B B' : C.Obj} (e : B = B')
    (h : C.Hom A B = C.Hom A B') : cast h (zm C A B) = zm C A B' := by
  subst e; rfl

theorem shiftUp_heq (C : PointedShiftCat) {Y Z : C.Obj} (n : Nat)
    (g : C.Hom Y (iterSusp C n Z)) : ∀ m, HEq (shiftUp C n m g) (sig C m g)
  | 0 => HEq.rfl
  | m + 1 => suspH C rfl (iterSusp_add C Z n m).symm (shiftUp_heq C n g m)

theorem shiftUp_id (C : PointedShiftCat) (Y : C.Obj) (m : Nat) :
    HEq (shiftUp C (Y := Y) (Z := Y) 0 m (C.id Y)) (C.id (iterSusp C m Y)) :=
  (shiftUp_heq C (Y := Y) (Z := Y) 0 (C.id Y) m).trans (heq_of_eq (sig_id C Y m))

theorem shiftUp_assoc (C : PointedShiftCat) {X Y Z : C.Obj} (k n : Nat)
    (h : C.Hom Y (iterSusp C k Z)) (g : C.Hom X (iterSusp C n Y)) :
    ∀ m, HEq (shiftUp C (k + n) m (C.comp (shiftUp C k n h) g))
      (C.comp (shiftUp C k (n + m) h) (shiftUp C n m g))
  | 0 => HEq.rfl
  | m + 1 => (suspH C rfl (congrArg (fun j => iterSusp C j Z) (Nat.add_assoc k n m))
      (shiftUp_assoc C k n h g m)).trans (heq_of_eq (C.susp_comp _ _))

theorem shiftUp_compS (C : PointedShiftCat) {A B Z : C.Obj} (j : Nat)
    (a : C.Hom B (iterSusp C j Z)) (b : C.Hom A B) :
    ∀ m, shiftUp C j m (C.comp a b) = C.comp (shiftUp C j m a) (sig C m b)
  | 0 => rfl
  | m + 1 => by
    show C.suspMap (shiftUp C j m (C.comp a b)) =
      C.comp (C.suspMap (shiftUp C j m a)) (C.suspMap (sig C m b))
    rw [shiftUp_compS C j a b m]
    exact C.susp_comp _ _

theorem shiftUp_Scomp (C : PointedShiftCat) {B P Q : C.Obj} (n : Nat) (c : C.Hom P Q)
    (x : C.Hom B (iterSusp C n P)) :
    ∀ m, shiftUp C n m (C.comp (sig C n c) x) = C.comp (sig C (n + m) c) (shiftUp C n m x)
  | 0 => rfl
  | m + 1 => by
    show C.suspMap (shiftUp C n m (C.comp (sig C n c) x)) =
      C.comp (C.suspMap (sig C (n + m) c)) (C.suspMap (shiftUp C n m x))
    rw [shiftUp_Scomp C n c x m]
    exact C.susp_comp _ _

theorem shiftUp_cast (C : PointedShiftCat) {B X : C.Obj} (n m : Nat)
    (x : C.Hom B (iterSusp C n (C.suspObj X))) :
    HEq (shiftUp C n m x)
      (shiftUp C (n + 1) m (cast (congrArg (C.Hom B) (iterSusp_succ' C X n)) x)) :=
  (shiftUp_heq C n x m).trans ((sigH C m rfl (iterSusp_succ' C X n) (cast_heq _ x).symm).trans
    (shiftUp_heq C (n + 1) _ m).symm)

/-! ### Zero objects -/

theorem sub_loop (C : PointedShiftCat) {T : C.Obj} (hT : ∀ (A : C.Obj) (a b : C.Hom A T), a = b)
    (A : C.Obj) (a b : C.Hom A (C.loopObj (C.suspObj T))) : a = b := by
  have e : ∀ u : C.Hom A (C.loopObj (C.suspObj T)),
      u = C.comp (C.unit T) (C.comp (C.unitInv T) u) := by
    intro u; rw [C.comp_assoc, C.inv_unit, C.id_comp]
  rw [e a, e b, hT A (C.comp (C.unitInv T) a) (C.comp (C.unitInv T) b)]

theorem sub_susp (C : PointedShiftCat) {T : C.Obj} (hT : ∀ (A : C.Obj) (a b : C.Hom A T), a = b)
    (X : C.Obj) (f g : C.Hom X (C.suspObj T)) : f = g := by
  have e : ∀ u : C.Hom X (C.suspObj T),
      u = C.comp (C.comp (C.counit (C.suspObj T)) (C.suspMap (C.loopMap u))) (C.counitInv X) := by
    intro u; rw [← C.counit_nat, ← C.comp_assoc, C.counit_inv, C.comp_id]
  rw [e f, e g, sub_loop C hT _ (C.loopMap f) (C.loopMap g)]

theorem sub_zero (C : PointedShiftCat) :
    ∀ (n : Nat) (X : C.Obj) (f g : C.Hom X (iterSusp C n C.zero)), f = g
  | 0, _, f, g => (C.toZero_unique f).trans (C.toZero_unique g).symm
  | n + 1, X, f, g => sub_susp C (fun A a b => sub_zero C n A a b) X f g

theorem factor_zero (C : PointedShiftCat) {A T B : C.Obj} (hT : ∀ (u v : C.Hom A T), u = v)
    (a : C.Hom A T) (b : C.Hom T B) : C.comp b a = zm C A B := by
  show _ = C.comp (C.fromZero B) (C.toZero A)
  rw [hT a (C.comp (C.fromZero T) (C.toZero A)), C.comp_assoc,
    C.fromZero_unique (C.comp b (C.fromZero T))]

theorem comp_zm (C : PointedShiftCat) {A B D : C.Obj} (g : C.Hom B D) :
    C.comp g (zm C A B) = zm C A D := by
  show C.comp g (C.comp (C.fromZero B) (C.toZero A)) = C.comp (C.fromZero D) (C.toZero A)
  rw [C.comp_assoc, C.fromZero_unique (C.comp g (C.fromZero B))]

theorem zm_comp (C : PointedShiftCat) {A B D : C.Obj} (f : C.Hom A B) :
    C.comp (zm C B D) f = zm C A D := by
  show C.comp (C.comp (C.fromZero D) (C.toZero B)) f = C.comp (C.fromZero D) (C.toZero A)
  rw [← C.comp_assoc, C.toZero_unique (C.comp (C.toZero B) f)]

theorem shiftUp_zm (C : PointedShiftCat) {X Y Z : C.Obj} (n m : Nat)
    (f : C.Hom X (iterSusp C m Y)) :
    C.comp (shiftUp C n m (zm C Y (iterSusp C n Z))) f = zm C X (iterSusp C (n + m) Z) := by
  show C.comp (shiftUp C n m (C.comp (C.fromZero (iterSusp C n Z)) (C.toZero Y))) f = _
  rw [shiftUp_compS, ← C.comp_assoc]
  exact factor_zero C (sub_zero C m X) _ _

/-! ### Part 1: full subcategories -/

def subcat (S0 : PointedShiftCat) (U : FullShiftSubcat S0) : PointedShiftCat where
  Obj := { X : S0.Obj // U.P X }
  Hom X Y := S0.Hom X.1 Y.1
  id X := S0.id X.1
  comp g f := S0.comp g f
  id_comp f := S0.id_comp f
  comp_id f := S0.comp_id f
  comp_assoc h g f := S0.comp_assoc h g f
  zero := ⟨S0.zero, U.zero_mem⟩
  toZero X := S0.toZero X.1
  fromZero X := S0.fromZero X.1
  toZero_unique f := S0.toZero_unique f
  fromZero_unique f := S0.fromZero_unique f
  suspObj X := ⟨S0.suspObj X.1, U.susp_mem X.2⟩
  suspMap f := S0.suspMap f
  susp_id X := S0.susp_id X.1
  susp_comp g f := S0.susp_comp g f
  loopObj X := ⟨S0.loopObj X.1, U.loop_mem X.2⟩
  loopMap f := S0.loopMap f
  loop_id X := S0.loop_id X.1
  loop_comp g f := S0.loop_comp g f
  unit X := S0.unit X.1
  unitInv X := S0.unitInv X.1
  unit_inv X := S0.unit_inv X.1
  inv_unit X := S0.inv_unit X.1
  unit_nat f := S0.unit_nat f
  counit X := S0.counit X.1
  counitInv X := S0.counitInv X.1
  counit_inv X := S0.counit_inv X.1
  inv_counit X := S0.inv_counit X.1
  counit_nat f := S0.counit_nat f

/-! ### Part 2a: spectral enrichment -/

def specSusp (C : PointedShiftCat) {X Y : C.Obj} (n : Nat) (f : C.Hom X (iterSusp C n Y)) :
    C.Hom (C.suspObj X) (iterSusp C n (C.suspObj Y)) :=
  match n, f with
  | 0, f => C.suspMap f
  | _ + 1, _ => zm C _ _

def specLoop (C : PointedShiftCat) {X Y : C.Obj} (n : Nat) (f : C.Hom X (iterSusp C n Y)) :
    C.Hom (C.loopObj X) (iterSusp C n (C.loopObj Y)) :=
  match n, f with
  | 0, f => C.loopMap f
  | _ + 1, _ => zm C _ _

def toSpec (C : PointedShiftCat) : SpecEnrichedCat where
  Obj := C.Obj
  Map X Y n := C.Hom X (iterSusp C n Y)
  pt X Y n := zm C X (iterSusp C n Y)
  id X := C.id X
  comp := fun {_ _ _ m n} g f => C.comp (shiftUp C n m g) f
  id_comp := by
    intro X Y m f
    exact eq_of_heq ((cast_heq _ _).trans ((compH C rfl (iterSusp_add C Y 0 m).symm
      (shiftUp_id C Y m) HEq.rfl).trans (heq_of_eq (C.id_comp f))))
  comp_id := fun f => C.comp_id f
  comp_assoc := by
    intro W X Y Z m n k h g f
    apply eq_of_heq
    refine HEq.trans ?_ (cast_heq _ _).symm
    show HEq (C.comp (shiftUp C k (n + m) h) (C.comp (shiftUp C n m g) f))
      (C.comp (shiftUp C (k + n) m (C.comp (shiftUp C k n h) g)) f)
    rw [C.comp_assoc]
    exact compH C rfl (congrArg (fun j => iterSusp C j Z) (Nat.add_assoc k n m)).symm
      (shiftUp_assoc C k n h g m).symm HEq.rfl
  comp_pt_left := fun f => shiftUp_zm C _ _ f
  comp_pt_right := fun g => comp_zm C _
  zero := C.zero
  toZero_unique := fun {X n} f => sub_zero C n X _ _
  fromZero_unique := fun f => (C.fromZero_unique f).trans (C.fromZero_unique _).symm
  suspObj := C.suspObj
  suspMap := fun {_ _ n} f => specSusp C n f
  susp_id X := C.susp_id X
  susp_comp := by
    intro X Y Z m n g f
    cases n <;> cases m
    · exact C.susp_comp g f
    · exact (comp_zm C _).symm
    · exact (zm_comp C _).symm
    · exact (comp_zm C _).symm
  loopObj := C.loopObj
  loopMap := fun {_ _ n} f => specLoop C n f
  loop_id X := C.loop_id X
  loop_comp := by
    intro X Y Z m n g f
    cases n <;> cases m
    · exact C.loop_comp g f
    · exact (comp_zm C _).symm
    · exact (zm_comp C _).symm
    · exact (comp_zm C _).symm
  unit X := C.unit X
  unitInv X := C.unitInv X
  unit_inv X := C.unit_inv X
  inv_unit X := C.inv_unit X
  unit_nat f := C.unit_nat f
  counit X := C.counit X
  counitInv X := C.counitInv X
  counit_inv X := C.counit_inv X
  inv_counit X := C.inv_counit X
  counit_nat f := C.counit_nat f
  shiftFwd := fun {X Y n} f => cast (congrArg (C.Hom X) (iterSusp_succ' C Y n)) f
  shiftBwd := fun {X Y n} f => cast (congrArg (C.Hom X) (iterSusp_succ' C Y n).symm) f
  shift_bwd_fwd := fun f => eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  shift_fwd_bwd := fun f => eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  shift_nat_left := by
    intro W X Y m n g f
    apply eq_of_heq
    refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
    exact compH C rfl (iterSusp_shift C Y n m) (shiftUp_cast C n m g) HEq.rfl

/-! ### Part 2b: underlying category -/

def ofSpec (E : SpecEnrichedCat) : PointedShiftCat where
  Obj := E.Obj
  Hom X Y := E.Map X Y 0
  id := E.id
  comp g f := E.comp g f
  id_comp f := E.id_comp f
  comp_id f := E.comp_id f
  comp_assoc h g f := E.comp_assoc h g f
  zero := E.zero
  toZero X := E.pt X E.zero 0
  fromZero X := E.pt E.zero X 0
  toZero_unique f := E.toZero_unique f
  fromZero_unique f := E.fromZero_unique f
  suspObj := E.suspObj
  suspMap f := E.suspMap f
  susp_id := E.susp_id
  susp_comp g f := E.susp_comp g f
  loopObj := E.loopObj
  loopMap f := E.loopMap f
  loop_id := E.loop_id
  loop_comp g f := E.loop_comp g f
  unit := E.unit
  unitInv := E.unitInv
  unit_inv := E.unit_inv
  inv_unit := E.inv_unit
  unit_nat f := E.unit_nat f
  counit := E.counit
  counitInv := E.counitInv
  counit_inv := E.counit_inv
  inv_counit := E.inv_counit
  counit_nat f := E.counit_nat f

theorem specBij (E : SpecEnrichedCat) (X Y : E.Obj) :
    ∀ (n k j : Nat), k + n = j →
      ∃ (t : E.Map X (specIterSusp E n Y) k → E.Map X Y j)
        (u : E.Map X Y j → E.Map X (specIterSusp E n Y) k),
        (∀ f, u (t f) = f) ∧ (∀ g, t (u g) = g)
  | 0, k, j, h => by
    subst h
    exact ⟨fun f => f, fun g => g, fun _ => rfl, fun _ => rfl⟩
  | n + 1, k, j, h => by
    obtain ⟨t, u, h1, h2⟩ := specBij E X Y n (k + 1) j (by omega)
    exact ⟨fun f => t (E.shiftFwd f), fun g => E.shiftBwd (u g),
      fun f => (congrArg E.shiftBwd (h1 _)).trans (E.shift_bwd_fwd f),
      fun g => (congrArg t (E.shift_fwd_bwd _)).trans (h2 g)⟩

/-! ### Part 3: spectral Yoneda -/

def yo (C : PointedShiftCat) (X : C.Obj) : SpecPresheaf C where
  val A n := C.Hom A (iterSusp C n X)
  pt A n := zm C A (iterSusp C n X)
  gmap := fun {_ _ m n} f x => C.comp (shiftUp C n m x) f
  gmap_id _ _ x := C.comp_id x
  gmap_comp _ _ _ := C.comp_assoc _ _ _
  gmap_pt f := shiftUp_zm C _ _ f

def yoMap (C : PointedShiftCat) {X Y : C.Obj} (φ : C.Hom X Y) :
    SpecPresheafHom (yo C X) (yo C Y) where
  app A n x := C.comp (sig C n φ) x
  nat := by
    intro A B m n f x
    show C.comp (sig C (n + m) φ) (C.comp (shiftUp C n m x) f) =
      C.comp (shiftUp C n m (C.comp (sig C n φ) x)) f
    exact (C.comp_assoc _ _ _).trans
      (congrArg (fun t => C.comp t f) (shiftUp_Scomp C n φ x m).symm)
  pres_pt A n := comp_zm C _

theorem hom_ext {C : PointedShiftCat} {F G : SpecPresheaf C} :
    ∀ (α β : SpecPresheafHom F G), (∀ A n x, α.app A n x = β.app A n x) → α = β
  | ⟨a1, _, _⟩, ⟨a2, _, _⟩, h => by
    have : a1 = a2 := funext fun A => funext fun n => funext fun x => h A n x
    subst this; rfl

theorem appH {C : PointedShiftCat} {F G : SpecPresheaf C} (α : SpecPresheafHom F G) (A : C.Obj)
    {k k' : Nat} (e : k = k') {u : F.val A k} {u' : F.val A k'} (h : HEq u u') :
    HEq (α.app A k u) (α.app A k' u') := by
  subst e; obtain rfl := eq_of_heq h; exact HEq.rfl

theorem yo_ext (C : PointedShiftCat) {X Y : C.Obj} (α : SpecPresheafHom (yo C X) (yo C Y)) :
    yoMap C (α.app X 0 (C.id X)) = α := by
  apply hom_ext
  intro A n x
  have hn := α.nat (A := A) (B := X) (m := n) (n := 0) x (C.id X)
  have e1 : HEq (C.comp (sig C n (α.app X 0 (C.id X))) x)
      (C.comp (shiftUp C (Z := Y) 0 n (α.app X 0 (C.id X))) x) :=
    compH C rfl (iterSusp_add C Y 0 n) (shiftUp_heq C (Z := Y) 0 (α.app X 0 (C.id X)) n).symm HEq.rfl
  have e2 : HEq (C.comp (shiftUp C (Z := X) 0 n (C.id X)) x) x :=
    (compH C rfl (iterSusp_add C X 0 n).symm (shiftUp_id C X n) HEq.rfl).trans
      (heq_of_eq (C.id_comp x))
  have e3 : HEq (α.app A (0 + n) (C.comp (shiftUp C (Z := X) 0 n (C.id X)) x)) (α.app A n x) :=
    appH α A (Nat.zero_add n) e2
  exact eq_of_heq (e1.trans ((heq_of_eq hn).symm.trans e3))

theorem iso_of (C : PointedShiftCat) {F G : SpecPresheaf C} (φ : SpecPresheafHom F G)
    (ψ : ∀ A n, G.val A n → F.val A n) (h1 : ∀ A n x, ψ A n (φ.app A n x) = x)
    (h2 : ∀ A n y, φ.app A n (ψ A n y) = y) : SpecPresheafIso F G :=
  ⟨φ, { app := ψ
        nat := by
          intro A B m n f y
          calc ψ A (n + m) (G.gmap f y)
              = ψ A (n + m) (G.gmap f (φ.app B n (ψ B n y))) := by rw [h2]
            _ = ψ A (n + m) (φ.app A (n + m) (F.gmap f (ψ B n y))) := by rw [φ.nat]
            _ = F.gmap f (ψ B n y) := h1 _ _ _
        pres_pt := by
          intro A n
          rw [← φ.pres_pt A n, h1] }, h1, h2⟩

theorem iso_zero (C : PointedShiftCat) : SpecPresheafIso (yo C C.zero) (zeroPresheaf C) :=
  iso_of C { app := fun _ _ _ => PUnit.unit, nat := fun _ _ => rfl, pres_pt := fun _ _ => rfl }
    (fun A n _ => zm C A (iterSusp C n C.zero))
    (fun A n x => sub_zero C n A _ _) (fun _ _ y => by cases y; rfl)

theorem iso_susp (C : PointedShiftCat) (X : C.Obj) :
    SpecPresheafIso (yo C (C.suspObj X)) (shiftPresheaf (yo C X)) :=
  iso_of C
    { app := fun A n x => cast (congrArg (C.Hom A) (iterSusp_succ' C X n)) x
      nat := by
        intro A B m n f x
        apply eq_of_heq
        refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
        exact compH C rfl (iterSusp_shift C X n m) (shiftUp_cast C n m x) HEq.rfl
      pres_pt := fun A n => cast_zm C A (iterSusp_succ' C X n) _ }
    (fun A n y => cast (congrArg (C.Hom A) (iterSusp_succ' C X n).symm) y)
    (fun _ _ _ => eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
    (fun _ _ _ => eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))

theorem iso_loop (C : PointedShiftCat) (X : C.Obj) :
    SpecPresheafIso (shiftPresheaf (yo C (C.loopObj X))) (yo C X) :=
  iso_of C
    { app := fun A n x => C.comp (sig C n (C.counit X))
        (cast (congrArg (C.Hom A) (iterSusp_succ' C (C.loopObj X) n).symm) x)
      nat := by
        intro A B m n f x
        show C.comp (sig C (n + m) (C.counit X)) (cast _ (cast _ (C.comp (shiftUp C (n + 1) m x) f)))
          = C.comp (shiftUp C n m (C.comp (sig C n (C.counit X)) (cast _ x))) f
        rw [shiftUp_Scomp, ← C.comp_assoc]
        refine congrArg (C.comp _) (eq_of_heq ?_)
        refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
        exact compH C rfl (iterSusp_shift C (C.loopObj X) n m).symm
          ((shiftUp_heq C (n + 1) x m).trans ((sigH C m rfl
            (iterSusp_succ' C (C.loopObj X) n).symm (cast_heq _ x).symm).trans
            (shiftUp_heq C n _ m).symm)) HEq.rfl
      pres_pt := by
        intro A n
        show C.comp (sig C n (C.counit X)) (cast _ (zm C A (iterSusp C (n + 1) (C.loopObj X))))
          = zm C A (iterSusp C n X)
        rw [cast_zm C A (iterSusp_succ' C (C.loopObj X) n).symm, comp_zm] }
    (fun A n y => cast (congrArg (C.Hom A) (iterSusp_succ' C (C.loopObj X) n))
      (C.comp (sig C n (C.counitInv X)) y))
    (by
      intro A n x
      show cast _ (C.comp (sig C n (C.counitInv X)) (C.comp (sig C n (C.counit X)) (cast _ x))) = x
      rw [C.comp_assoc, ← sig_comp, C.inv_counit, sig_id, C.id_comp]
      exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
    (by
      intro A n y
      show C.comp (sig C n (C.counit X)) (cast _ (cast _ (C.comp (sig C n (C.counitInv X)) y))) = y
      rw [cast_cast, cast_eq]
      exact (C.comp_assoc _ _ _).trans ((congrArg (fun t => C.comp t y)
        ((sig_comp C _ _ n).symm.trans ((congrArg (sig C n) (C.counit_inv X)).trans
          (sig_id C X n)))).trans (C.id_comp y)))

end OMA.Aux_mo_483387

theorem OMA.solution : type_of% @OMA.S_mo_483387.main := by
  open OMA.S_mo_483387 OMA.Aux_mo_483387 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S0 U
    exact ⟨subcat S0 U, rfl, fun X Y => ⟨fun f => f, fun f => f, fun _ => rfl, fun _ => rfl⟩⟩
  · intro C
    exact ⟨toSpec C, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  · intro E
    exact ⟨ofSpec E, rfl,
      fun X Y n => Classical.choose (specBij E X Y n 0 n (Nat.zero_add n)),
      fun X Y n => Classical.choose (Classical.choose_spec (specBij E X Y n 0 n (Nat.zero_add n))),
      fun _ _ => rfl, fun _ => rfl,
      fun X Y n => (Classical.choose_spec (Classical.choose_spec
        (specBij E X Y n 0 n (Nat.zero_add n)))).1,
      fun X Y n => (Classical.choose_spec (Classical.choose_spec
        (specBij E X Y n 0 n (Nat.zero_add n)))).2⟩
  · intro C
    refine ⟨yo C, @fun X _ α => α.app X 0 (C.id X), @fun _ _ f => yoMap C f,
      @fun _ _ α => yo_ext C α, @fun _ _ f => C.comp_id f, ?_, ?_, iso_zero C, iso_susp C,
      iso_loop C⟩
    · intro X A n x
      show C.comp (sig C n (C.id X)) x = x
      exact (congrArg (fun t => C.comp t x) (sig_id C X n)).trans (C.id_comp x)
    · intro X Y Z g f A n x
      show C.comp (sig C n (C.comp g f)) x = C.comp (sig C n g) (C.comp (sig C n f) x)
      exact (congrArg (fun t => C.comp t x) (sig_comp C g f n)).trans (C.comp_assoc _ _ _).symm
