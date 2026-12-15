import OMAStatements.S_mo_507760
import Mathlib

-- Problem: mo-507760
-- Upstream: https://mathoverflow.net/questions/507760
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_507760
namespace OMA.Aux_mo_507760
universe u
variable {G : Cat.{u}} {I : Cat} {Z X Y X' Y' : G.Obj}
  {a : G.Hom Z X} {b : G.Hom Z Y} {a' : G.Hom Z X'} {b' : G.Hom Z Y'}
  (P : PushoutIn G a b) (Q : PushoutIn G a' b')

def liftA (f : G.Hom X X') (g : G.Hom Y Y')
    (hf : G.comp a f = a') (hg : G.comp b g = b') : G.Hom P.apex Q.apex :=
  P.desc (G.comp f Q.inl) (G.comp g Q.inr) (by
    rw [← G.comp_assoc, ← G.comp_assoc, hf, hg, Q.comm])

variable (N : NerveFunctor G I)

def liftB (f : G.Hom X X') (g : G.Hom Y Y')
    (hf : G.comp a f = a') (hg : G.comp b g = b') :
    PShNat (pshPushout (N.map a) (N.map b)) (pshPushout (N.map a') (N.map b')) :=
  pshPushoutDesc
    { app := fun i x => Quot.mk _ (Sum.inl ((N.map f).app i x))
      natural := fun h x => congrArg (fun t => Quot.mk _ (Sum.inl t)) ((N.map f).natural h x) }
    { app := fun i x => Quot.mk _ (Sum.inr ((N.map g).app i x))
      natural := fun h x => congrArg (fun t => Quot.mk _ (Sum.inr t)) ((N.map g).natural h x) }
    (fun i z => by
      dsimp
      rw [← N.map_comp, ← N.map_comp, hf, hg]
      exact Quot.sound (PushoutRel.glue z))

lemma natExt {A B : Presheaf I} {p q : PShNat A B}
    (h : ∀ i x, p.app i x = q.app i x) : p = q := by
  cases p
  cases q
  congr
  exact funext fun i => funext (h i)

lemma square (f : G.Hom X X') (g : G.Hom Y Y')
    (hf : G.comp a f = a') (hg : G.comp b g = b') :
    pshNatComp (pushoutComparison N P) (N.map (liftA P Q f g hf hg)) =
    pshNatComp (liftB N f g hf hg) (pushoutComparison N Q) := by
  apply natExt
  intro i x
  induction x using Quot.ind with
  | _ s =>
    cases s with
    | inl t =>
      change (N.map (liftA P Q f g hf hg)).app i ((N.map P.inl).app i t) =
        (N.map Q.inl).app i ((N.map f).app i t)
      unfold liftA
      rw [← N.map_comp, P.desc_inl, N.map_comp]
    | inr t =>
      change (N.map (liftA P Q f g hf hg)).app i ((N.map P.inr).app i t) =
        (N.map Q.inr).app i ((N.map g).app i t)
      unfold liftA
      rw [← N.map_comp, P.desc_inr, N.map_comp]

lemma transfer (f : G.Hom X X') (g : G.Hom Y Y')
    (r : G.Hom X' X) (s : G.Hom Y' Y)
    (hf : G.comp a f = a') (hg : G.comp b g = b')
    (hr : G.comp a' r = a) (hs : G.comp b' s = b)
    (fr : G.comp f r = G.id X) (gs : G.comp g s = G.id Y)
    (F : Presheaf I)
    (H : IsBijective (fun t : PShNat (N.obj Q.apex) F => pshNatComp (pushoutComparison N Q) t)) :
    IsBijective (fun t : PShNat (N.obj P.apex) F => pshNatComp (pushoutComparison N P) t) := by
  have ha : G.comp (liftA P Q f g hf hg) (liftA Q P r s hr hs) = G.id P.apex := by
    refine (P.desc_uniq P.inl P.inr P.comm _ ?_ ?_).trans
      (P.desc_uniq P.inl P.inr P.comm _ (G.comp_id _) (G.comp_id _)).symm
    · unfold liftA
      rw [← G.comp_assoc, P.desc_inl, G.comp_assoc, Q.desc_inl, ← G.comp_assoc, fr, G.id_comp]
    · unfold liftA
      rw [← G.comp_assoc, P.desc_inr, G.comp_assoc, Q.desc_inr, ← G.comp_assoc, gs, G.id_comp]
  constructor
  · intro x y e
    have d := H.1 (pshNatComp (N.map (liftA Q P r s hr hs)) x)
      (pshNatComp (N.map (liftA Q P r s hr hs)) y) (by
        change pshNatComp (pshNatComp _ _) x = pshNatComp (pshNatComp _ _) y
        rw [square Q P N]
        exact congrArg (pshNatComp (liftB N r s hr hs)) e)
    apply natExt
    intro i t
    have l := congrArg (fun z => z.app i ((N.map (liftA P Q f g hf hg)).app i t)) d
    dsimp [pshNatComp] at l
    rwa [← N.map_comp, ha, N.map_id] at l
  · intro y
    obtain ⟨x, hx⟩ := H.2 (pshNatComp (liftB N r s hr hs) y)
    refine ⟨pshNatComp (N.map (liftA P Q f g hf hg)) x, ?_⟩
    change pshNatComp (pshNatComp (pushoutComparison N P) (N.map (liftA P Q f g hf hg))) x = _
    rw [square]
    refine (congrArg (pshNatComp (liftB N f g hf hg)) hx).trans ?_
    apply natExt
    intro i t
    induction t using Quot.ind with
    | _ v =>
      cases v with
      | inl w =>
        change y.app i (Quot.mk _ (Sum.inl ((N.map r).app i ((N.map f).app i w)))) = _
        rw [← N.map_comp, fr, N.map_id]
      | inr w =>
        change y.app i (Quot.mk _ (Sum.inr ((N.map s).app i ((N.map g).app i w)))) = _
        rw [← N.map_comp, gs, N.map_id]

lemma general (n : Nat) (S : GlobularCellSystem.{u} n) (A : PShMor S.Upsilon → Prop)
    (h : ∀ f, EqualDimPasting S f → A f)
    (i j k : Fin (n+1)) (ij : i.val < j.val) (ik : i.val < k.val) :
    IsLocalEquiv A (pastingMap S i j k ij ik).hom := by
  intro F l
  let m := Fin.last n
  have jm : j.val ≤ m.val := Nat.le_of_lt_succ j.isLt
  have km : k.val ≤ m.val := Nat.le_of_lt_succ k.isLt
  have im := Nat.lt_of_lt_of_le ij jm
  exact transfer (S.cellPushout i j k ij ik) (S.cellPushout i m m im im) S.nu
    _ _ _ _ (S.embed_tgt i j m ij jm) (S.embed_src i k m ik km)
    (S.retract_tgt i j m ij jm) (S.retract_src i k m ik km)
    (S.retract_embed j m jm) (S.retract_embed k m km) F
    (l _ (h _ ⟨i,m,im,rfl⟩))

def disc (T : Type) : PosetCat where
  Obj := T
  Hom x y := PLift (x = y)
  id1 _ := ⟨rfl⟩
  comp1 f g := ⟨f.down.trans g.down⟩
  id1_comp1 _ := rfl
  comp1_id1 _ := rfl
  comp1_assoc _ _ _ := rfl
  le2 _ _ := True
  le2_refl _ := trivial
  le2_trans _ _ := trivial
  le2_antisymm := by intros; exact Subsingleton.elim _ _
  comp1_mono _ _ := trivial

def free {T : Type} {D : PosetCat} (f : T → D.Obj) : PosetFunctor (disc T) D where
  obj := f
  map1 := fun {x y} h => h.down ▸ D.id1 (f x)
  map1_id _ := rfl
  map1_comp := by
    rintro x y z ⟨e⟩ ⟨d⟩
    cases e
    cases d
    exact (D.id1_comp1 _).symm
  map2 := by
    rintro x y ⟨e⟩ ⟨d⟩ _
    cases e
    exact D.le2_refl _

lemma uniq {T : Type} {D : PosetCat} {p q : PosetFunctor (disc T) D}
    (h : ∀ x, p.obj x = q.obj x) : p = q := by
  have aux (w : PosetFunctor (disc T) D) : w = free w.obj := by
    cases w with
    | mk o m hi hc hl =>
      unfold free
      congr
      funext x y t
      obtain ⟨e⟩ := t
      cases e
      exact hi x
  rw [aux p, aux q, funext h]

def D := disc Bool
def base : PosetFunctor D D := free (D := disc Bool) (fun _ => false)

def left : PosetFunctor D (disc (Option Bool)) :=
  free (D := disc (Option Bool)) fun x : Bool => if x then some false else none
def right : PosetFunctor D (disc (Option Bool)) :=
  free (D := disc (Option Bool)) fun x : Bool => if x then some true else none

def joinF {W : PosetCat} (p q : PosetFunctor D W) :
    PosetFunctor (disc (Option Bool)) W :=
  free (D := W) fun t : Option Bool => match t with
    | none => p.obj false
    | some false => p.obj true
    | some true => q.obj true

def wedge : PushoutIn posetCatCat (X := D) (Y := D) (Z := D) base base where
  apex := disc (Option Bool)
  inl := left
  inr := right
  comm := rfl
  desc p q _ := joinF p q
  desc_inl p q _ := by
    apply uniq
    intro x
    cases x <;> rfl
  desc_inr p q h := by
    apply uniq
    intro x
    cases x
    · have e := congrArg (fun t : PosetFunctor D _ => t.obj false) h
      exact e
    · rfl
  desc_uniq p q _ k l r := by
    apply uniq
    intro x
    change Option Bool at x
    have hl := fun t => congrArg (fun w : PosetFunctor D _ => w.obj t) l
    have hr := fun t => congrArg (fun w : PosetFunctor D _ => w.obj t) r
    match x with
    | none => exact hl false
    | some false => exact hl true
    | some true => exact hr true

def trivialPO : PushoutIn posetCatCat (posetCatCat.id D) (posetCatCat.id D) where
  apex := D
  inl := posetCatCat.id D
  inr := posetCatCat.id D
  comm := rfl
  desc p _ _ := p
  desc_inl _ _ _ := rfl
  desc_inr _ _ h := h
  desc_uniq _ _ _ _ l _ := l

def point : Cat.{0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def pairs : NerveFunctor posetCatCat point where
  obj A :=
    { obj := fun _ => A.Obj × A.Obj
      map := fun _ x => x
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  map f :=
    { app := fun _ x => (f.obj x.1, f.obj x.2)
      natural := fun _ _ => rfl }
  map_id _ _ _ := rfl
  map_comp _ _ _ _ := rfl

def boundary (i : Nat) : PosetFunctor D D :=
  match i with
  | 0 => base
  | _+1 => posetCatCat.id D

def po (i : Nat) : PushoutIn posetCatCat (X := D) (Y := D) (Z := D)
    (boundary i) (boundary i) := by
  cases i
  · exact wedge
  · exact trivialPO

def exampleS : GlobularCellSystem.{1} 2 where
  G := posetCatCat
  Upsilon := point
  nu := pairs
  cell _ := D
  srcIncl i _ _ := boundary i
  tgtIncl i _ _ := boundary i
  embed _ _ _ := posetCatCat.id D
  retract _ _ _ := posetCatCat.id D
  retract_embed _ _ _ := rfl
  embed_src _ _ _ _ _ := rfl
  embed_tgt _ _ _ _ _ := rfl
  retract_src _ _ _ _ _ := rfl
  retract_tgt _ _ _ _ _ := rfl
  cellPushout i _ _ _ _ := po i

end OMA.Aux_mo_507760
open OMA.Aux_mo_507760

theorem OMA.solution : type_of% @OMA.S_mo_507760.main := by
  refine ⟨general, ?_, exampleS, (), rfl, ?_, fun A h => general 2 exampleS A h _ _ _ _ _⟩
  · intro n S A F
    constructor
    · intro l f hf
      rcases hf with ha | ⟨i,j,k,ij,ik,rfl⟩
      · exact l f (.inl ha)
      · exact general n S (fun m => A m ∨ EqualDimPasting S m)
          (fun _ e => .inr e) i j k ij ik F l
    · intro l f hf
      apply l
      rcases hf with ha | ⟨i,m,im,rfl⟩
      · exact .inl ha
      · exact .inr ⟨i,m,m,im,im,rfl⟩
  · intro h
    obtain ⟨x,hx⟩ := h (some false, some true)
    induction x using Quot.ind with
    | _ s =>
      rcases s with ⟨x,y⟩ | ⟨x,y⟩
      · change Bool at y
        have e := congrArg Prod.snd hx
        change (if y then some false else none) = some true at e
        cases y <;> simp at e
      · change Bool at x
        have e := congrArg Prod.fst hx
        change (if x then some true else none) = some false at e
        cases x <;> simp at e
