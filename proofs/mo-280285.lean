import OMAStatements.S_mo_280285
import Mathlib

-- Problem: mo-280285
-- Upstream: https://mathoverflow.net/questions/280285
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_280285
open OMA.S_mo_280285

variable {A : Type} [Ring A] {D : DGAlg A} {M N E : DGMod D}

lemma az {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {f : X → Y}
    (h : ∀ x y, f (x+y) = f x + f y) : f 0 = 0 := by
  simpa using (add_left_cancel (a := f 0) (show f 0 + f 0 = f 0 + 0 by
    rw [← h, zero_add, add_zero]))

lemma an {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {f : X → Y}
    (h : ∀ x y, f (x+y) = f x + f y) (x : X) : f (-x) = -f x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← h, neg_add_cancel, az h]

lemma ac (e : IsAcyclic E) : IsAcyclic (shiftDG E) := by
  intro x hx
  change -E.d x = 0 at hx
  obtain ⟨y, hy⟩ := e x (neg_eq_zero.mp hx)
  refine ⟨-y, ?_⟩
  change -E.d (-y) = x
  rw [an E.d_add, neg_neg, hy]

lemma ps (p : IsKProjective D M) : IsKProjective D (shiftDG M) := by
  intro T e f
  let g : DGMor D M (shiftDG T) :=
    ⟨f.toFun, f.map_add, by
      intro a x
      have t := f.map_smul (D.ε a) x
      change f.toFun (M.smul (D.ε (D.ε a)) x) = _ at t
      erw [D.ε_invol] at t
      exact t, by
      intro x
      have t := f.map_d x
      change f.toFun (-M.d x) = _ at t
      erw [an f.map_add] at t
      exact neg_eq_iff_eq_neg.mp t⟩
  obtain ⟨h, r⟩ := p _ (ac e) g
  refine ⟨⟨fun x => -h.toFun x, fun x y => by erw [h.map_add, neg_add]; rfl, ?_⟩, ?_⟩
  · intro a x
    change -h.toFun (M.smul (D.ε a) x) = T.smul (D.ε a) (-h.toFun x)
    erw [h.map_smul, D.ε_invol, an (T.smul_add _)]
    rfl
  · intro x
    change f.toFun x = T.d (-h.toFun x) + (show T.carrier from -h.toFun (-M.d x))
    erw [an T.d_add, an h.map_add, neg_neg]
    exact r x

lemma ins (i : IsKInjective D M) : IsKInjective D (shiftDG M) := by
  intro T e f
  let g : DGMor D (shiftDG T) M :=
    ⟨f.toFun, f.map_add, by
      intro a x
      change f.toFun (T.smul (D.ε a) x) = M.smul a _
      erw [f.map_smul]
      change M.smul (D.ε (D.ε a)) _ = _
      erw [D.ε_invol], by
      intro x
      change f.toFun (-T.d x) = M.d (f.toFun x)
      erw [an f.map_add, f.map_d]
      exact neg_neg _⟩
  obtain ⟨h, r⟩ := i _ (ac e) g
  refine ⟨⟨fun x => -h.toFun x, fun x y => by erw [h.map_add, neg_add]; rfl, ?_⟩, ?_⟩
  · intro a x
    have t := h.map_smul (D.ε a) x
    change h.toFun (T.smul (D.ε (D.ε a)) x) = _ at t
    erw [D.ε_invol] at t
    change -h.toFun (T.smul a x) = M.smul (D.ε (D.ε a)) (-h.toFun x)
    erw [t, an (M.smul_add _), D.ε_invol]
  · intro x
    have t := r x
    change f.toFun x = M.d (h.toFun x) + h.toFun (-T.d x) at t
    change f.toFun x = -M.d (-h.toFun x) + -h.toFun (T.d x)
    erw [an M.d_add, neg_neg, t, an h.map_add]

def inc (q : DGMor D M N) : DGMor D N (coneDG q) where
  toFun y := (0,y)
  map_add x y := Prod.ext (zero_add _).symm rfl
  map_smul a x := Prod.ext (az (M.smul_add _)).symm rfl
  map_d x := by
    change (0,N.d x) = (-M.d 0,q.toFun 0 + N.d x)
    rw [az M.d_add, neg_zero, az q.map_add, zero_add]

def proj (q : DGMor D M N) : DGMor D (coneDG q) (shiftDG M) where
  toFun p := p.1
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_d _ := rfl

lemma ds (T : DGMod D) (x y : T.carrier) : T.d (x-y) = T.d x - T.d y := by
  rw [sub_eq_add_neg, T.d_add, an T.d_add, sub_eq_add_neg]

lemma ss (T : DGMod D) (a : A) (x y : T.carrier) :
    T.smul a (x-y) = T.smul a x - T.smul a y := by
  rw [sub_eq_add_neg, T.smul_add, an (T.smul_add _), sub_eq_add_neg]

lemma pc (q : DGMor D M N) (p : IsKProjective D M) (n : IsKProjective D N) :
    IsKProjective D (coneDG q) := by
  intro T e f
  obtain ⟨h, r⟩ := n T e (compDGMor f (inc q))
  change ∀ y, f.toFun (0,y) = T.d (h.toFun y) + h.toFun (N.d y) at r
  have split (x : M.carrier) (y : N.carrier) :
      f.toFun (x,y) = f.toFun (x,0) + f.toFun (0,y) := by
    erw [← f.map_add]
    change f.toFun (x,y) = f.toFun (x+0,0+y)
    rw [add_zero, zero_add]
  let g : DGMor D (shiftDG M) T := {
    toFun := fun x => f.toFun (x,0) - h.toFun (q.toFun x)
    map_add := by
      intro x y
      have t := f.map_add (x,0) (y,0)
      change f.toFun (x+y,(0 : N.carrier)+0) = _ at t
      rw [zero_add] at t
      erw [t, q.map_add, h.map_add]
      abel
    map_smul := by
      intro a x
      have t := f.map_smul a (x,0)
      change f.toFun (M.smul (D.ε a) x,N.smul a 0) = _ at t
      rw [az (N.smul_add a)] at t
      change f.toFun (M.smul (D.ε a) x,0) - h.toFun (q.toFun (M.smul (D.ε a) x)) = _
      erw [t, q.map_smul, h.map_smul, D.ε_invol, ss]
    map_d := by
      intro x
      have t := f.map_d (x,0)
      change f.toFun (-M.d x,q.toFun x + N.d 0) = _ at t
      erw [az N.d_add, add_zero, split, r] at t
      change f.toFun (-M.d x,0) - h.toFun (q.toFun (-M.d x)) = _
      erw [an q.map_add, q.map_d, an h.map_add, ds, ← t]
      abel }
  obtain ⟨k,s⟩ := ps p T e g
  refine ⟨⟨fun z => k.toFun z.1 + h.toFun z.2, ?_, ?_⟩, ?_⟩
  · intro x y
    change k.toFun (x.1+y.1) + h.toFun (x.2+y.2) = _
    erw [k.map_add, h.map_add]
    abel
  · intro a x
    exact (congrArg₂ (· + ·) (k.map_smul a x.1) (h.map_smul a x.2)).trans
      (T.smul_add _ _ _).symm
  · rintro ⟨x,y⟩
    have t := s x
    change f.toFun (x,0) - h.toFun (q.toFun x) = T.d (k.toFun x) + k.toFun (-M.d x) at t
    change f.toFun (x,y) = T.d (k.toFun x + h.toFun y) +
      (k.toFun (-M.d x) + h.toFun (q.toFun x + N.d y))
    erw [split, r, sub_eq_iff_eq_add.mp t, T.d_add, h.map_add]
    abel

lemma ic (q : DGMor D M N) (i : IsKInjective D M) (j : IsKInjective D N) :
    IsKInjective D (coneDG q) := by
  intro T e f
  obtain ⟨h,r⟩ := ins i T e (compDGMor (proj q) f)
  change ∀ x, (f.toFun x).1 = -M.d (h.toFun x) + (show M.carrier from h.toFun (T.d x)) at r
  let g : DGMor D T N := {
    toFun := fun x => (f.toFun x).2 - q.toFun (h.toFun x)
    map_add := by
      intro x y
      erw [f.map_add, h.map_add, q.map_add]
      change (f.toFun x).2 + (f.toFun y).2 - _ = _
      abel
    map_smul := by
      intro a x
      rw [f.map_smul, h.map_smul]
      change N.smul a (f.toFun x).2 - q.toFun (M.smul (D.ε (D.ε a)) (h.toFun x)) = _
      erw [D.ε_invol, q.map_smul, ss]
    map_d := by
      intro x
      rw [f.map_d]
      change q.toFun (f.toFun x).1 + N.d (f.toFun x).2 - _ = _
      erw [r, q.map_add, an q.map_add, q.map_d, ds]
      abel }
  obtain ⟨k,s⟩ := j T e g
  refine ⟨⟨fun x => (h.toFun x,k.toFun x), fun x y =>
    Prod.ext (h.map_add x y) (k.map_add x y), fun a x =>
    Prod.ext (h.map_smul a x) (k.map_smul a x)⟩, ?_⟩
  intro x
  refine Prod.ext (r x) ?_
  change (f.toFun x).2 = q.toFun (h.toFun x) + N.d (k.toFun x) + k.toFun (T.d x)
  have t := s x
  change (f.toFun x).2 - q.toFun (h.toFun x) = _ at t
  rw [sub_eq_iff_eq_add.mp t]
  abel

lemma liftP (q : DGMor D M N) (u : DGMor D E N) (p : IsKProjective D E)
    (e : IsQuasiIso q) : ∃ v : DGMor D E M, Homotopic u (compDGMor q v) := by
  obtain ⟨h,r⟩ := p _ e (compDGMor (inc q) u)
  let v : DGMor D E M := {
    toFun := fun x => (h.toFun x).1
    map_add := fun x y => congrArg Prod.fst (h.map_add x y)
    map_smul := by
      intro a x
      rw [h.map_smul]
      change M.smul (D.ε (D.ε a)) _ = _
      rw [D.ε_invol]
    map_d := by
      intro x
      have t := congrArg Prod.fst (r x)
      change (0 : M.carrier) = -M.d (h.toFun x).1 + (h.toFun (E.d x)).1 at t
      exact (neg_add_eq_zero.mp t.symm).symm }
  refine ⟨v, ⟨fun x => (h.toFun x).2, fun x y => congrArg Prod.snd (h.map_add x y),
    fun a x => congrArg Prod.snd (h.map_smul a x)⟩, ?_⟩
  intro x
  have t := congrArg Prod.snd (r x)
  change u.toFun x = q.toFun (h.toFun x).1 + N.d (h.toFun x).2 + (h.toFun (E.d x)).2 at t
  change u.toFun x - q.toFun (h.toFun x).1 = N.d (h.toFun x).2 + (h.toFun (E.d x)).2
  rw [t]
  abel

lemma extendI (q : DGMor D M N) (u : DGMor D M E) (i : IsKInjective D E)
    (e : IsQuasiIso q) : ∃ v : DGMor D N E, Homotopic u (compDGMor v q) := by
  let f : DGMor D (coneDG q) (shiftDG E) := {
    toFun := fun z => u.toFun z.1
    map_add := fun x y => u.map_add x.1 y.1
    map_smul := fun a x => u.map_smul (D.ε a) x.1
    map_d := by
      intro x
      change u.toFun (-M.d x.1) = -E.d (u.toFun x.1)
      rw [an u.map_add, u.map_d] }
  obtain ⟨h,r⟩ := ins i _ e f
  let b : M.carrier → E.carrier := fun x => h.toFun (x,0)
  let c : N.carrier → E.carrier := fun y => h.toFun (0,y)
  have ba (x y) : b (x+y) = b x + b y := by
    have t := h.map_add (x,0) (y,0)
    change h.toFun (x+y,(0 : N.carrier)+0) = _ at t
    rw [zero_add] at t
    exact t
  have ca (x y) : c (x+y) = c x + c y := by
    have t := h.map_add (0,x) (0,y)
    change h.toFun ((0 : M.carrier)+0,x+y) = _ at t
    rw [zero_add] at t
    exact t
  have eqn (x : M.carrier) (y : N.carrier) :
      u.toFun x = -E.d (h.toFun (x,y)) + (b (-M.d x) + c (q.toFun x + N.d y)) := by
    have split (a : M.carrier) (z : N.carrier) : h.toFun (a,z) = b a + c z := by
      have t := h.map_add (a,0) (0,z)
      change h.toFun (a+0,0+z) = _ at t
      rw [add_zero, zero_add] at t
      exact t
    exact (r (x,y)).trans (congrArg (fun w : E.carrier => -E.d (h.toFun (x,y)) + w)
      (split _ _))
  let v : DGMor D N E := {
    toFun := c
    map_add := ca
    map_smul := by
      intro a x
      have t := h.map_smul a (0,x)
      change h.toFun (M.smul (D.ε a) 0,N.smul a x) = E.smul (D.ε (D.ε a)) _ at t
      rw [az (M.smul_add _), D.ε_invol] at t
      exact t
    map_d := by
      intro y
      have t := eqn 0 y
      rw [az u.map_add, az M.d_add, neg_zero, az ba, zero_add, az q.map_add, zero_add] at t
      exact (neg_add_eq_zero.mp t.symm).symm }
  refine ⟨v, ⟨fun x => -b x, fun x y => by rw [ba, neg_add], ?_⟩, ?_⟩
  · intro a x
    have t := h.map_smul (D.ε a) (x,0)
    change h.toFun (M.smul (D.ε (D.ε a)) x,N.smul (D.ε a) 0) =
      E.smul (D.ε (D.ε (D.ε a))) _ at t
    rw [D.ε_invol, az (N.smul_add _)] at t
    rw [an (E.smul_add _)]
    exact congrArg Neg.neg t
  · intro x
    have t := eqn x 0
    rw [az N.d_add, add_zero, an ba] at t
    change u.toFun x = -E.d (b x) + _ at t
    change u.toFun x - c (q.toFun x) = E.d (-b x) + -b (M.d x)
    rw [an E.d_add,t]
    abel

lemma collapse {n : Nat} (h : HasKProjConeLen D M n) : IsKProjective D M := by
  induction h with
  | base p => exact p
  | cone q _ _ p n => exact pc q p n

lemma freeP (R : Type) [CommRing R] : IsKProjective (ringDGA R) (freeDG R) := by
  intro T e f
  have cycle : T.d (f.toFun (1 : R)) = 0 := (f.map_d (1 : R)).symm.trans (az f.map_add)
  obtain ⟨y,hy⟩ := e _ cycle
  refine ⟨⟨fun x => T.smul x y, fun x z => T.add_smul x z y,
    fun a x => T.mul_smul a x y⟩, ?_⟩
  intro x
  change f.toFun x = T.d (T.smul x y) + T.smul (0 : R) y
  have t := f.map_smul x (1 : R)
  change f.toFun ((show R from x) * (1 : R)) = _ at t
  erw [mul_one] at t
  have z : T.smul (0 : R) y = 0 := az (f := fun a : R => T.smul a y) (fun a b => T.add_smul a b y)
  have d : T.smul x (T.d y) = T.d (T.smul x y) := (smulEndo (R := R) x T).map_d y
  erw [z, add_zero, ← d, hy]
  exact t

lemma kos (R : Type) [CommRing R] (fs : List R) :
    HasKProjConeLen (ringDGA R) (koszulDG R fs) fs.length := by
  induction fs with
  | nil => exact .base (freeP R)
  | cons f fs ih => exact .cone (smulEndo f _) ih ih

end OMA.Aux_mo_280285

open OMA.S_mo_280285 OMA.Aux_mo_280285

theorem OMA.solution : type_of% @OMA.S_mo_280285.main := by
  refine ⟨fun _ _ _ q p n => ⟨ps p, pc q p n⟩, fun _ _ _ q i j => ⟨ins i, ic q i j⟩,
    fun _ _ _ _ q u => liftP q u, fun _ _ _ _ q u => extendI q u,
    fun _ _ _ h => collapse h, fun R _ fs => ⟨kos R fs, collapse (kos R fs)⟩, ?_⟩
  intro R _ f hf z hz
  apply hf
  have t := congrArg Prod.snd hz
  change f * (show R from z.1) + (0 : R) = 0 at t
  rwa [add_zero] at t
