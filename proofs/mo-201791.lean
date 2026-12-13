import OMAStatements.S_mo_201791
import Mathlib

-- Problem: mo-201791
-- Upstream: https://mathoverflow.net/questions/201791
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_201791
open OMA.S_mo_201791
variable {R : Type} [CommRing R] {A B D : RMod R}

def tr (h : A = B) : LinMap A B := h ▸ LinMap.id A

lemma trinv (h : A = B) (x : A.carrier) :
    (tr h.symm).toFun ((tr h).toFun x) = x := by cases h; rfl

def obj (M : Per2Complex R) (n : Int) := if n % 2 = 0 then M.even else M.odd

lemma per (M : Per2Complex R) (n : Int) : obj M n = obj M (n+2) := by
  unfold obj
  split <;> split <;> first | rfl | omega

def diff (M : Per2Complex R) (n : Int) : LinMap (obj M n) (obj M (n-1)) :=
  if h : n % 2 = 0 then
    (tr (show M.odd = obj M (n-1) by unfold obj; rw [if_neg (by omega)])).comp
      (M.d0.comp (tr (show obj M n = M.even by exact if_pos h)))
  else
    (tr (show M.even = obj M (n-1) by unfold obj; rw [if_pos (by omega)])).comp
      (M.d1.comp (tr (show obj M n = M.odd by exact if_neg h)))

lemma de (M : Per2Complex R) (n : Int) (h : n % 2 = 0) :
    HEq (diff M n) M.d0 := by
  rw [diff, dif_pos h]
  exact (show ∀ {X Y : RMod R} (a : M.odd = Y) (b : X = M.even),
    HEq ((tr a).comp (M.d0.comp (tr b))) M.d0 from
    fun a b => by cases a; cases b; rfl) _ _

lemma do' (M : Per2Complex R) (n : Int) (h : n % 2 ≠ 0) :
    HEq (diff M n) M.d1 := by
  rw [diff, dif_neg h]
  exact (show ∀ {X Y : RMod R} (a : M.even = Y) (b : X = M.odd),
    HEq ((tr a).comp (M.d1.comp (tr b))) M.d1 from
    fun a b => by cases a; cases b; rfl) _ _

lemma sq {X Y Z : RMod R} (f : LinMap X Y) (g : LinMap Y Z)
    (u : LinMap A B) (v : LinMap B A)
    (a : X = A) (b : Y = B) (c : Z = A) (s : HEq f u) (t : HEq g v)
    (h : ∀ x, v.toFun (u.toFun x) = A.zero) :
    ∀ x, g.toFun (f.toFun x) = Z.zero := by
  subst X Y Z
  cases s; cases t; exact h

lemma square (f : LinMap A B) {X Y : RMod R} (g : LinMap X Y)
    (a : A = X) (b : B = Y) (h : HEq f g) (x : A.carrier) :
    g.toFun ((tr a).toFun x) = (tr b).toFun (f.toFun x) := by
  subst X Y; cases h; rfl

lemma move (C : Int → RMod R) {i j : Int} (h : i = j) (x : (C i).carrier) :
    (h ▸ x : (C j).carrier) = (tr (congrArg C h)).toFun x := by cases h; rfl

lemma trcomp (a : A = B) (b : B = D) (x : A.carrier) :
    (tr b).toFun ((tr a).toFun x) = (tr (a.trans b)).toFun x := by
  cases a; cases b; rfl

def up (M : Per2Complex R) : BottDGMod R where
  obj := obj M
  diff := diff M
  beta n := tr (per M n)
  betaInv n := tr (per M n).symm
  beta_left_inv n := trinv _
  beta_right_inv n := trinv (per M n).symm
  diff_sq n := by
    by_cases h : n % 2 = 0
    · exact sq _ _ M.d0 M.d1 (if_pos h) (if_neg (by omega)) (if_pos (by omega))
        (de M n h) (do' M _ (by omega)) M.d1_d0
    · exact sq _ _ M.d1 M.d0 (if_neg h) (if_pos (by omega)) (if_neg (by omega))
        (do' M n h) (de M _ (by omega)) M.d0_d1
  beta_comm n x := by
    rw [move, trcomp]
    apply square
    by_cases h : n % 2 = 0
    · exact (de M n h).trans (de M _ (by omega)).symm
    · exact (do' M n h).trans (do' M _ (by omega)).symm

def down (C : BottDGMod R) : Per2Complex R where
  even := C.obj 0
  odd := C.obj 1
  d0 := (C.beta (0-1)).comp (C.diff 0)
  d1 := C.diff 1
  d1_d0 x := by
    have h := C.beta_comm (0-1) ((C.diff 0).toFun x)
    change (C.diff 1).toFun ((C.beta (0-1)).toFun ((C.diff 0).toFun x)) =
      (C.beta (0-1-1)).toFun ((C.diff (0-1)).toFun ((C.diff 0).toFun x)) at h
    have hz := (C.beta (0-1-1)).map_smul 0 (C.obj (0-1-1)).zero
    rw [RMod.zero_smul, RMod.zero_smul] at hz
    exact h.trans ((congrArg (C.beta (0-1-1)).toFun (C.diff_sq 0 x)).trans hz)
  d0_d1 x := by
    have hz := (C.beta (0-1)).map_smul 0 (C.obj (0-1)).zero
    rw [RMod.zero_smul, RMod.zero_smul] at hz
    exact (congrArg (C.beta (0-1)).toFun (C.diff_sq 1 x)).trans hz

lemma retract (M : Per2Complex R) : down (up M) = M := by rfl

structure Iso (A B : RMod R) where
  f : LinMap A B
  g : LinMap B A
  l : ∀ x, g.toFun (f.toFun x) = x
  r : ∀ x, f.toFun (g.toFun x) = x

def ident (A : RMod R) : Iso A A := ⟨LinMap.id A, LinMap.id A, fun _ => rfl, fun _ => rfl⟩

variable (U V : BottDGMod R)
abbrev P (n : Int) := Iso (U.obj n) (V.obj n)

def fw (n : Int) (e : P U V n) : P U V (n+2) where
  f := (V.beta n).comp (e.f.comp (U.betaInv n))
  g := (U.beta n).comp (e.g.comp (V.betaInv n))
  l x := by simp only [LinMap.comp, V.beta_left_inv, e.l, U.beta_right_inv]
  r x := by simp only [LinMap.comp, U.beta_left_inv, e.r, V.beta_right_inv]

def bw (n : Int) (e : P U V (n+2)) : P U V n where
  f := (V.betaInv n).comp (e.f.comp (U.beta n))
  g := (U.betaInv n).comp (e.g.comp (V.beta n))
  l x := by simp only [LinMap.comp, V.beta_right_inv, e.l, U.beta_left_inv]
  r x := by simp only [LinMap.comp, U.beta_right_inv, e.r, V.beta_left_inv]

variable (a : P U V 0) (b : P U V 1)
def seq (n : Int) : P U V n :=
  if h : n = 0 then h.symm ▸ a
  else if k : n = 1 then k.symm ▸ b
  else if t : n < 0 then bw U V n (seq (n+2))
  else (show n-2+2 = n by omega) ▸ fw U V (n-2) (seq (n-2))
termination_by (2*n-1).natAbs
decreasing_by all_goals omega

lemma seqpos (n : Int) (h : 0 ≤ n) :
    seq U V a b (n+2) = fw U V n (seq U V a b n) := by
  rw [seq, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  exact (show ∀ m : Int, ∀ e : m+2 = n+2,
    e ▸ fw U V m (seq U V a b m) = fw U V n (seq U V a b n) from by
      intro m e
      have : m = n := by omega
      subst m; rfl) _ _

lemma commute (n : Int) (x : (U.obj n).carrier) :
    (V.beta n).toFun ((seq U V a b n).f.toFun x) =
    (seq U V a b (n+2)).f.toFun ((U.beta n).toFun x) := by
  by_cases h : n < 0
  · rw [seq, dif_neg (by omega), dif_neg (by omega), dif_pos h]
    simp only [bw, LinMap.comp, V.beta_right_inv]
  · rw [seqpos U V a b n (by omega)]
    simp only [fw, LinMap.comp, U.beta_left_inv]

def Good (n : Int) := ∀ x, (V.diff n).toFun ((seq U V a b n).f.toFun x) =
    (seq U V a b (n-1)).f.toFun ((U.diff n).toFun x)

lemma slide (n m : Int) (h : n+2 = m) (x : (U.obj n).carrier) :
    (h ▸ (V.beta n).toFun ((seq U V a b n).f.toFun x) : (V.obj m).carrier) =
    (seq U V a b m).f.toFun (h ▸ (U.beta n).toFun x) := by
  subst m; exact commute U V a b n x

lemma step (n : Int) : Good U V a b n ↔ Good U V a b (n+2) := by
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ : ∃ x, (U.beta n).toFun x = y := ⟨_, U.beta_right_inv n y⟩
    rw [← commute, V.beta_comm, U.beta_comm, h, slide]
  · intro h x
    have t := h ((U.beta n).toFun x)
    rw [← commute, V.beta_comm, U.beta_comm, ← slide] at t
    have inj : Function.Injective (V.beta (n-1)).toFun :=
      Function.LeftInverse.injective (V.beta_left_inv (n-1))
    apply inj
    exact (show ∀ (i j : Int) (p : i = j) (u v : (V.obj i).carrier),
        (p ▸ u : (V.obj j).carrier) = (p ▸ v : (V.obj j).carrier) → u = v from
      by intro i j p; cases p; exact fun _ _ z => z) _ _ (by omega) _ _ t

lemma allGood (h : Good U V a b 0) (k : Good U V a b 1) (n : Int) :
    Good U V a b n := by
  by_cases z : n = 0
  · subst n; exact h
  by_cases o : n = 1
  · subst n; exact k
  by_cases t : n < 0
  · exact (step U V a b n).mpr (allGood h k (n+2))
  · have s := (step U V a b (n-2)).mp (allGood h k (n-2))
    rw [Int.sub_add_cancel] at s
    exact s
termination_by (2*n-1).natAbs
decreasing_by all_goals omega

lemma seq0 : seq U V a b 0 = a := by rw [seq, dif_pos rfl]
lemma seq1 : seq U V a b 1 = b := by rw [seq, dif_neg (by decide), dif_pos rfl]

def recover (C : BottDGMod R) : BottDGIso (up (down C)) C := by
  let W := up (down C)
  let i : P W C 0 := ident (C.obj 0)
  let j : P W C 1 := ident (C.obj 1)
  refine ⟨fun n => (seq W C i j n).f, fun n => (seq W C i j n).g,
    fun n => (seq W C i j n).l, fun n => (seq W C i j n).r,
    allGood W C i j ?_ ?_, commute W C i j⟩
  · intro x
    rw [seq0]
    apply Function.LeftInverse.injective (C.beta_left_inv (0-1))
    rw [commute]
    change _ = (seq W C i j 1).f.toFun _
    rw [seq1]
    rfl
  · intro x
    change _ = (seq W C i j 0).f.toFun _
    rw [seq1, seq0]
    rfl

lemma sz (M : RMod R) (r : R) : M.smul r M.zero = M.zero := by
  have h := M.mul_smul r 0 M.zero
  rw [mul_zero, M.zero_smul] at h
  exact h.symm

lemma mz (f : LinMap A B) : f.toFun A.zero = B.zero := by
  have h := f.map_smul 0 A.zero
  rw [A.zero_smul, B.zero_smul] at h
  exact h

lemma appendLC (g : Nat → D.carrier) (s t : List (R × Nat)) :
    linComb D g (s ++ t) = D.add (linComb D g s) (linComb D g t) := by
  induction s with
  | nil => exact (D.zero_add _).symm
  | cons x s ih =>
    simp only [linComb, List.cons_append, List.foldr_cons] at *
    rw [ih, D.add_assoc]

lemma liftLC (f : LinMap A D) (g : Nat → A.carrier) (u : Nat → D.carrier)
    (k : Nat → Nat) (h : ∀ i, u (k i) = f.toFun (g i)) (s : List (R × Nat)) :
    linComb D u (s.map fun p => (p.1, k p.2)) = f.toFun (linComb A g s) := by
  induction s with
  | nil => exact (mz f).symm
  | cons x s ih =>
    simp only [linComb, List.map_cons, List.foldr_cons] at *
    rw [ih, h, f.map_add, f.map_smul]

lemma combine (f : LinMap A D) (g : LinMap B D)
    (h : ∀ z, ∃ x y, D.add (f.toFun x) (g.toFun y) = z)
    (ha : CountablySpanned A) (hb : CountablySpanned B) : CountablySpanned D := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  let u := fun n : Nat => if n % 2 = 0 then f.toFun (a (n/2)) else g.toFun (b (n/2))
  refine ⟨u, fun z => ?_⟩
  obtain ⟨x,y,rfl⟩ := h z
  obtain ⟨s,rfl⟩ := ha x
  obtain ⟨t,rfl⟩ := hb y
  have p := liftLC f a u (fun i => 2*i) (by
    intro i; unfold u; rw [if_pos (by omega), show 2*i/2 = i by omega]) s
  have q := liftLC g b u (fun i => 2*i+1) (by
    intro i; unfold u; rw [if_neg (by omega), show (2*i+1)/2 = i by omega]) t
  rw [← p, ← q, ← appendLC]
  exact ⟨_,rfl⟩

lemma product (ha : CountablySpanned A) (hb : CountablySpanned B) :
    CountablySpanned (A.prod B) := by
  let f : LinMap A (A.prod B) := ⟨fun x => (x,B.zero),
    fun _ _ => Prod.ext rfl (B.zero_add _).symm, fun r _ => Prod.ext rfl (sz B r).symm⟩
  let g : LinMap B (A.prod B) := ⟨fun y => (A.zero,y),
    fun _ _ => Prod.ext (A.zero_add _).symm rfl, fun r _ => Prod.ext (sz A r).symm rfl⟩
  exact combine f g (fun z => ⟨z.1,z.2,Prod.ext (A.add_zero _) (B.zero_add _)⟩) ha hb

lemma power (ha : CountablySpanned A) (n : Nat) : CountablySpanned (A.pow n) := by
  induction n with
  | zero => exact ⟨fun _ _ => A.zero, fun _ => ⟨[], funext fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    let f : LinMap A (A.pow (n+1)) :=
      ⟨fun x => Fin.cases x (fun _ => A.zero),
       fun x y => funext (Fin.cases rfl (fun _ => (A.zero_add _).symm)),
       fun r x => funext (Fin.cases rfl (fun _ => (sz A r).symm))⟩
    let g : LinMap (A.pow n) (A.pow (n+1)) :=
      ⟨fun y => Fin.cases A.zero y,
       fun x y => funext (Fin.cases (A.zero_add _).symm (fun _ => rfl)),
       fun r x => funext (Fin.cases (sz A r).symm (fun _ => rfl))⟩
    exact combine f g (fun z => ⟨z 0, fun i => z i.succ,
      funext (Fin.cases (A.add_zero _) (fun _ => A.zero_add _))⟩) ha ih

lemma negsm (M : RMod R) (x : M.carrier) : M.neg x = M.smul (-1) x := by
  have h := M.add_smul 1 (-1) x
  rw [add_neg_cancel, M.zero_smul, M.one_smul] at h
  have t := congrArg (M.add (M.neg x)) h
  rw [M.add_zero, ← M.add_assoc, M.neg_add_cancel, M.zero_add] at t
  exact t

lemma nn (M : RMod R) (x : M.carrier) : M.neg (M.neg x) = x := by
  rw [negsm, negsm, ← M.mul_smul, neg_mul_neg, one_mul, M.one_smul]

lemma cancel (M : RMod R) (x : M.carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.neg_add_cancel]

def zeroMap (A B : RMod R) : LinMap A B :=
  ⟨fun _ => B.zero, fun _ _ => (B.zero_add _).symm, fun r _ => (sz B r).symm⟩

def same (M : Per2Complex R) : Per2Homotopy (Per2Hom.id M) (Per2Hom.id M) where
  s0 := zeroMap _ _
  s1 := zeroMap _ _
  htpy0 x := by simp only [Per2Hom.id, LinMap.id, zeroMap, mz, cancel, RMod.zero_add]
  htpy1 x := by simp only [Per2Hom.id, LinMap.id, zeroMap, mz, cancel, RMod.zero_add]

lemma extLin (f g : LinMap A B) (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

lemma doubleShift (M : Per2Complex R) : Per2Shift (Per2Shift M) = M := by
  cases M with
  | mk E O f g h k =>
    unfold Per2Shift
    congr 1
    · exact extLin _ _ (fun x => nn O (f.toFun x))
    · exact extLin _ _ (fun x => nn E (g.toFun x))

def inc (A B : RMod R) : LinMap A (A.prod (A.prod B)) :=
  ⟨fun x => (x,A.zero,B.zero),
    fun _ _ => Prod.ext rfl (Prod.ext (A.zero_add _).symm (B.zero_add _).symm),
    fun r _ => Prod.ext rfl (Prod.ext (sz A r).symm (sz B r).symm)⟩

def proj (A B : RMod R) : LinMap (A.prod (A.prod B)) A :=
  ⟨fun x => x.1, fun _ _ => rfl, fun _ _ => rfl⟩

def hom (A B : RMod R) : LinMap (A.prod (A.prod B)) (B.prod (B.prod A)) where
  toFun x := (B.zero,B.zero,A.neg x.2.1)
  map_add x y := by
    refine Prod.ext (B.zero_add _).symm (Prod.ext (B.zero_add _).symm ?_)
    dsimp only [RMod.prod]
    simp only [negsm, A.smul_add]
  map_smul r x := by
    refine Prod.ext (sz B r).symm (Prod.ext (sz B r).symm ?_)
    dsimp only [RMod.prod]
    rw [negsm, negsm, ← A.mul_smul, ← A.mul_smul, mul_comm]

lemma nz (A : RMod R) : A.neg A.zero = A.zero := by rw [negsm, sz]

lemma lastCoord (f : LinMap A B) (x : A.carrier) (y : B.carrier) :
    B.add (B.neg (f.toFun (A.neg x))) (B.neg (B.add (f.toFun x) y)) = B.neg y := by
  rw [negsm A, f.map_smul, ← negsm, nn, negsm B (B.add _ _), B.smul_add,
    ← negsm, ← negsm, ← B.add_assoc, cancel, B.zero_add]

def tilt (M : Per2Complex R) : Per2HomotopyEquiv (tiltComplex M) M := by
  let p : Per2Hom (tiltComplex M) M :=
    ⟨proj M.even M.odd, proj M.odd M.even, fun _ => rfl, fun _ => rfl⟩
  let i : Per2Hom M (tiltComplex M) :=
    ⟨inc M.even M.odd, inc M.odd M.even, by
      intro x
      simp only [tiltComplex, inc, mz, RMod.zero_add, nz], by
      intro x
      simp only [tiltComplex, inc, mz, RMod.zero_add, nz]⟩
  refine ⟨p, i, ⟨hom M.even M.odd, hom M.odd M.even, ?_, ?_⟩, same M⟩
  · intro x
    simp only [Per2Hom.comp, Per2Hom.id, LinMap.comp, LinMap.id, i, p, inc, proj,
      hom, tiltComplex, RMod.prod, mz, cancel, RMod.zero_add, RMod.add_zero, lastCoord]
  · intro x
    simp only [Per2Hom.comp, Per2Hom.id, LinMap.comp, LinMap.id, i, p, inc, proj,
      hom, tiltComplex, RMod.prod, mz, cancel, RMod.zero_add, RMod.add_zero, lastCoord]

end OMA.Aux_mo_201791

open OMA.Aux_mo_201791 OMA.S_mo_201791

theorem OMA.solution : type_of% @OMA.S_mo_201791.main := by
  refine ⟨fun R _ => ⟨up, down, retract, fun C => ⟨recover C⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro R _ M
    rw [doubleShift]
    exact ⟨⟨Per2Hom.id M, Per2Hom.id M, same M, same M⟩⟩
  · intro R _ F M N h
    obtain ⟨e⟩ := h
    exact ⟨⟨F.mapHom e.toFun, F.mapHom e.invFun, by
      rw [← F.map_comp, ← F.map_id]
      exact F.map_htpy e.leftHtpy, by
      rw [← F.map_comp, ← F.map_id]
      exact F.map_htpy e.rightHtpy⟩⟩
  · intro R _ m n M h k
    exact ⟨product (power h m) (power k n), product (power k m) (power h n)⟩
  · intro R _ M
    exact ⟨⟨tilt M⟩, fun h k => ⟨product h (product h k), product k (product k h)⟩⟩
