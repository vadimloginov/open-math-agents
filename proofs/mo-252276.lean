import OMAStatements.S_mo_252276
import Mathlib

-- Problem: mo-252276
-- Upstream: https://mathoverflow.net/questions/252276
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_252276
namespace OMA.Aux_mo_252276

lemma cancel (A : AbGroup) (x y : A.Carrier) :
    A.add x (A.add (A.neg x) y) = y := by
  rw [← A.add_assoc, A.add_comm x, A.add_left_neg, A.zero_add]

lemma inj {A B : AbGroup} (f : AbHom A B)
    (h : ∀ x, f.fn x = B.zero → x = A.zero) : IsInjective f := by
  intro x y e
  have t := h (A.add (A.neg x) y) (by rw [f.map_add, f.map_neg, e, B.add_left_neg])
  exact (A.add_zero x).symm.trans ((congrArg (A.add x) t.symm).trans (cancel A x y))

lemma five {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
        (f1 : AbHom A1 A2) (f2 : AbHom A2 A3) (f3 : AbHom A3 A4) (f4 : AbHom A4 A5)
        (g1 : AbHom B1 B2) (g2 : AbHom B2 B3) (g3 : AbHom B3 B4) (g4 : AbHom B4 B5)
        (φ1 : AbHom A1 B1) (φ2 : AbHom A2 B2) (φ3 : AbHom A3 B3)
        (φ4 : AbHom A4 B4) (φ5 : AbHom A5 B5) :
      ExactAt f1 f2 → ExactAt f2 f3 → ExactAt f3 f4 →
      ExactAt g1 g2 → ExactAt g2 g3 → ExactAt g3 g4 →
      (∀ x, φ2.fn (f1.fn x) = g1.fn (φ1.fn x)) →
      (∀ x, φ3.fn (f2.fn x) = g2.fn (φ2.fn x)) →
      (∀ x, φ4.fn (f3.fn x) = g3.fn (φ3.fn x)) →
      (∀ x, φ5.fn (f4.fn x) = g4.fn (φ4.fn x)) →
      IsSurjective φ1 → IsIso φ2 → IsIso φ4 → IsInjective φ5 →
      IsIso φ3 := by
  intro a b c d e l p q r s u v w z
  constructor
  · apply inj
    intro x hx
    obtain ⟨y, rfl⟩ := (b x).mp (w.1 _ _ (by rw [r, hx, g3.map_zero, φ4.map_zero]))
    obtain ⟨t, ht⟩ := (d _).mp ((q y).symm.trans hx)
    obtain ⟨i, rfl⟩ := u t
    exact (a y).mpr ⟨i, v.1 _ _ ((p i).trans ht)⟩
  · intro y
    obtain ⟨t, ht⟩ := w.2 (g3.fn y)
    obtain ⟨x, hx⟩ := (c t).mp (z _ _ (by
      rw [s, ht, φ5.map_zero]
      exact (l _).mpr ⟨y, rfl⟩))
    obtain ⟨j, hj⟩ := (e (B3.add (B3.neg (φ3.fn x)) y)).mp (by
      rw [g3.map_add, g3.map_neg, ← r, hx, ht, B4.add_left_neg])
    obtain ⟨i, rfl⟩ := v.2 j
    exact ⟨A3.add x (f2.fn i), by rw [φ3.map_add, q, hj, cancel]⟩

variable {G : DiscGroup} {E F : EquivHomologyTheory G}

lemma finiteIso (τ : HomologyNatTrans E F) (h : ∀ H k, IsIso (τ.atOrbit H k))
    (X : ProperFinGCW G) (n : Int) : IsIso (τ.atObj X n) := by
  induction X generalizing n with
  | empty =>
    exact ⟨fun x y _ => (E.empty_zero n x).trans (E.empty_zero n y).symm,
      fun y => ⟨_, (τ.atObj .empty n).map_zero.trans (F.empty_zero n y).symm⟩⟩
  | attachCell X d H ih =>
    obtain ⟨m, rfl⟩ : ∃ m : Int, n = m - 1 := ⟨n+1, by omega⟩
    exact five _ _ _ _ _ _ _ _ _ _ _ _ _
      (E.exact_at_base X d H m) (E.exact_at_attach X d H _) (E.exact_at_orbit X d H _)
      (F.exact_at_base X d H m) (F.exact_at_attach X d H _) (F.exact_at_orbit X d H _)
      (τ.comm_bdry X d H m) (τ.comm_incl X d H _) (τ.comm_quot X d H _)
      (τ.comm_bdry X d H _) (h H _).2 (ih _) (h H _) (ih _).1

lemma transfer {A B C D : AbGroup} (a : A = C) (b : B = D)
    (f : AbHom A B) (g : AbHom C D)
    (h : ∀ x, (b ▸ f.fn x : D.Carrier) = g.fn (a ▸ x)) (i : IsIso g) : IsIso f := by
  subst C D
  exact ⟨fun x y e => i.1 _ _ ((h x).symm.trans (e.trans (h y))),
    fun y => by obtain ⟨x, hx⟩ := i.2 y; exact ⟨x, (h x).trans hx⟩⟩

lemma colim {D : DirectedIndex} {S T : DirectSystem D} (f : DirectSystemMor S T)
    (h : ∀ i, IsIso (f.atIdx i)) : Function.Bijective (colimMapFn f) := by
  let g := fun i y => Classical.choose ((h i).2 y)
  have he : ∀ i y, (f.atIdx i).fn (g i y) = y := fun i y =>
    Classical.choose_spec ((h i).2 y)
  let inv : ColimCarrier T → ColimCarrier S := Quot.lift
    (fun p => Quot.mk (ColimRel S) ⟨p.1, g p.1 p.2⟩) (by
      intro p q ⟨k, a, b, e⟩
      apply Quot.sound
      refine ⟨k, a, b, (h k).1 _ _ ?_⟩
      rw [f.comm a, f.comm b, he, he, e])
  have left : Function.LeftInverse inv (colimMapFn f) := by
    rintro ⟨i, x⟩
    change Quot.mk (ColimRel S) ⟨i, g i ((f.atIdx i).fn x)⟩ = _
    rw [(h i).1 _ x (he i _)]
  refine ⟨left.injective, ?_⟩
  rintro ⟨i, y⟩
  refine ⟨Quot.mk _ ⟨i, g i y⟩, ?_⟩
  change Quot.mk (ColimRel T) ⟨i, (f.atIdx i).fn (g i y)⟩ = _
  rw [he]

lemma necessary (τ : HomologyNatTrans E F) (h : ∀ X n, IsIso (τ.atObj X n))
    (H : FinSubgroup G) (k : Int) : IsIso (τ.atOrbit H k) := by
  have t := five _ _ _ _ _ _ _ _ _ _ _ _ _
    (E.exact_at_attach .empty 0 H k) (E.exact_at_orbit .empty 0 H k)
    (E.exact_at_base .empty 0 H k)
    (F.exact_at_attach .empty 0 H k) (F.exact_at_orbit .empty 0 H k)
    (F.exact_at_base .empty 0 H k)
    (τ.comm_incl .empty 0 H k) (τ.comm_quot .empty 0 H k)
    (τ.comm_bdry .empty 0 H k) (τ.comm_incl .empty 0 H (k-1))
    (h _ _).2 (h _ _) (h _ _) (h _ _).1
  rw [show k - (↑(0 : Nat) : Int) = k by omega] at t
  exact t

def trivialGroup : AbGroup where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

def prod (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc _ _ _ := Prod.ext (A.add_assoc ..) (B.add_assoc ..)
  zero_add _ := Prod.ext (A.zero_add _) (B.zero_add _)
  add_zero _ := Prod.ext (A.add_zero _) (B.add_zero _)
  add_left_neg _ := Prod.ext (A.add_left_neg _) (B.add_left_neg _)
  add_comm _ _ := Prod.ext (A.add_comm ..) (B.add_comm ..)

def first (A B : AbGroup) : AbHom A (prod A B) where
  fn x := (x, B.zero)
  map_zero := rfl
  map_add _ _ := Prod.ext rfl (B.zero_add _).symm
  map_neg _ := Prod.ext rfl ((B.add_left_neg _).symm.trans (B.add_zero _))

def second (A B : AbGroup) : AbHom (prod A B) B :=
  ⟨Prod.snd, rfl, fun _ _ => rfl, fun _ => rfl⟩

def zeroMap (A B : AbGroup) : AbHom A B :=
  ⟨fun _ => B.zero, rfl, fun _ _ => (B.zero_add _).symm,
    fun _ => (B.add_left_neg _).symm.trans (B.add_zero _)⟩

def orbit (H : FinSubgroup z2Group) (k : Int) : AbGroup :=
  if k % 2 = 0 then
    if true ∈ H.elems then intProdAbGroup else intAbGroup
  else trivialGroup

def cells : ProperFinGCW z2Group → Int → AbGroup
  | .empty, _ => trivialGroup
  | .attachCell X d H, n => prod (cells X n) (orbit H (n-d))

def model : EquivHomologyTheory z2Group where
  H := cells
  orbitH := orbit
  empty_zero _ _ := rfl
  incl X d H n := first (cells X n) (orbit H (n-d))
  quot X d H n := second (cells X n) (orbit H (n-d))
  bdry _ _ _ _ := zeroMap _ _
  exact_at_attach X d H n := by
    rintro ⟨x, y⟩
    constructor
    · intro e
      exact ⟨x, Prod.ext rfl (Eq.symm e)⟩
    · rintro ⟨a, ha⟩
      exact (congrArg Prod.snd ha).symm
  exact_at_orbit X d H n y :=
    ⟨fun _ => ⟨((cells X n).zero, y), rfl⟩, fun _ => rfl⟩
  exact_at_base X d H n x := by
    constructor
    · intro e
      exact ⟨(orbit H (n-d)).zero, (congrArg Prod.fst e).symm⟩
    · rintro ⟨a, rfl⟩
      rfl

def ident (A : AbGroup) : AbHom A A :=
  ⟨id, rfl, fun _ _ => rfl, fun _ => rfl⟩

lemma identIso (A : AbGroup) : IsIso (ident A) :=
  ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

def identityTrans (T : EquivHomologyTheory G) : HomologyNatTrans T T :=
  ⟨fun _ _ => ident _, fun _ _ => ident _, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

def nullTrans (T : EquivHomologyTheory G) : HomologyNatTrans T T :=
  ⟨fun _ _ => zeroMap _ _, fun _ _ => zeroMap _ _,
    fun X d H n _ => (T.incl X d H n).map_zero.symm,
    fun X d H n _ => (T.quot X d H n).map_zero.symm,
    fun X d H n _ => (T.bdry X d H n).map_zero.symm⟩

end OMA.Aux_mo_252276

open OMA.Aux_mo_252276

theorem OMA.solution : type_of% @OMA.S_mo_252276.main := by
  refine ⟨@five, fun _ _ _ τ => finiteIso τ, ?_, ?_, fun _ _ _ τ => necessary τ⟩
  · intro G E F τ D n sys h
    exact colim sys.mor fun i => transfer (sys.objE i) (sys.objF i) _ _
      (sys.mor_eq i) (finiteIso τ h _ _)
  · refine ⟨model, model, identityTrans model, ⟨ident intAbGroup, identIso _⟩,
      ⟨ident intProdAbGroup, identIso _⟩, fun _ => rfl, fun _ _ => identIso _,
      nullTrans model, ?_⟩
    intro h
    have e := h.1 ((), (0, 0)) ((), (1, 0)) rfl
    exact absurd (congrArg (fun p : Unit × Int × Int => p.2.1) e) (by decide)
