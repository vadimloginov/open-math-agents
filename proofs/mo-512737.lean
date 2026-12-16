import OMAStatements.S_mo_512737
import Mathlib

-- Problem: mo-512737
-- Upstream: https://mathoverflow.net/questions/512737
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_512737
namespace OMA.Aux_mo_512737
variable {C : SmallCat} {A B D E : C.Obj}
abbrev cl (p : ZigZag C A B) : Pi1 C A B := Quot.mk _ p

lemma assoc (h : Pi1 C D E) (g : Pi1 C B D) (f : Pi1 C A B) :
    pi1Comp (pi1Comp h g) f = pi1Comp h (pi1Comp g f) := by
  induction h using Quot.ind with | _ h =>
  induction g using Quot.ind with | _ g =>
  induction f using Quot.ind with | _ f =>
  apply congrArg cl
  induction h <;> simp_all [zzComp]

lemma lid (p : Pi1 C A B) : pi1Comp (pi1Id C B) p = p := by
  induction p using Quot.ind
  rfl

lemma rid (p : Pi1 C A B) : pi1Comp p (pi1Id C A) = p := by
  induction p using Quot.ind with | _ p =>
  apply congrArg cl
  induction p <;> simp_all [zzComp]

lemma eid (X : C.Obj) : pi1OfHom (C.id X) = pi1Id C X :=
  Quot.sound (.id_elim _)

lemma mul (g : C.Hom B D) (f : C.Hom A B) :
    pi1OfHom (C.comp g f) = pi1Comp (pi1OfHom g) (pi1OfHom f) :=
  Quot.sound (.comp_law g f _)

lemma left (f : C.Hom A B) (p : Pi1 C D A) :
    pi1Comp (pi1Inv (pi1OfHom f)) (pi1Comp (pi1OfHom f) p) = p := by
  induction p using Quot.ind with | _ p => exact Quot.sound (.invL f p)

lemma right (f : C.Hom A B) (p : Pi1 C D B) :
    pi1Comp (pi1OfHom f) (pi1Comp (pi1Inv (pi1OfHom f)) p) = p := by
  induction p using Quot.ind with | _ p => exact Quot.sound (.invR f p)

lemma cancel (f : C.Hom A B) {p q : Pi1 C D A}
    (h : pi1Comp (pi1OfHom f) p = pi1Comp (pi1OfHom f) q) : p = q := by
  simpa only [left] using congrArg (pi1Comp (pi1Inv (pi1OfHom f))) h

lemma natural (s : ∀ X, Pi1 C X X)
    (hs : ∀ {X Y} (f : C.Hom X Y), pi1Comp (s Y) (pi1OfHom f) =
      pi1Comp (pi1OfHom f) (s X)) (p : Pi1 C A B) :
    pi1Comp (s B) p = pi1Comp p (s A) := by
  induction p using Quot.ind with | _ p =>
  induction p with
  | nil => exact (rid _).trans (lid _).symm
  | fwd f p ih =>
    change pi1Comp _ (pi1Comp (pi1OfHom f) (cl p)) =
      pi1Comp (pi1Comp (pi1OfHom f) (cl p)) _
    rw [← assoc, hs, assoc, ih, assoc]
  | bwd f p ih =>
    change pi1Comp _ (pi1Comp (pi1Inv (pi1OfHom f)) (cl p)) =
      pi1Comp (pi1Comp (pi1Inv (pi1OfHom f)) (cl p)) _
    apply cancel f
    rw [← assoc, ← hs, assoc, right, assoc, right, ih]
def bridge {X Y : C.Obj} (h : X = Y) : C.Hom X Y := h ▸ C.id X

lemma move {X Y : C.Obj} (a : X = A) (b : Y = B) (f : C.Hom X Y) :
    C.comp (bridge b) f = C.comp (C.homCast a b f) (bridge a) := by
  subst A B
  exact (C.id_comp f).trans (C.comp_id f).symm

section
variable (M : StrictMonCat) {X Y Z T : M.Obj}

lemma interchange (f : M.Hom X Y) (g : M.Hom Z T) :
    M.comp (M.tensorHom f (M.id T)) (M.tensorHom (M.id X) g) = M.tensorHom f g ∧
    M.comp (M.tensorHom (M.id Y) g) (M.tensorHom f (M.id Z)) = M.tensorHom f g := by
  simp only [← M.tensor_comp, M.id_comp, M.comp_id, and_self]

def pad {X Y : M.Obj} (Z : M.Obj) (p : ZigZag M.toSmallCat X Y) :
    Pi1 M.toSmallCat (M.tensorObj X Z) (M.tensorObj Y Z) :=
  match p with
  | .nil _ => pi1Id _ _
  | .fwd f q => pi1Comp (pi1OfHom (M.tensorHom f (M.id Z))) (pad Z q)
  | .bwd f q => pi1Comp (pi1Inv (pi1OfHom (M.tensorHom f (M.id Z)))) (pad Z q)

lemma square (p : ZigZag M.toSmallCat X Y) (g : M.Hom Z T) :
    pi1Comp (pad M T p) (pi1OfHom (M.tensorHom (M.id X) g)) =
    pi1Comp (pi1OfHom (M.tensorHom (M.id Y) g)) (pad M Z p) := by
  have sq {U V} (f : M.Hom U V) := congrArg pi1OfHom
    ((interchange M f g).1.trans (interchange M f g).2.symm)
  simp only [mul] at sq
  induction p with
  | nil => simp only [pad, lid, rid]
  | fwd f p ih => rw [pad, pad, assoc, ih, ← assoc, sq f, assoc]
  | bwd f p ih =>
    rw [pad, pad]
    apply cancel (M.tensorHom f (M.id T))
    rw [assoc, right, ← assoc (pi1OfHom _), sq f, assoc, right, ih]

lemma unpad (p : ZigZag M.toSmallCat X Y) :
    pi1Comp (pi1OfHom (bridge (C := M.toSmallCat) (M.tensor_unit Y))) (pad M M.unit p) =
    pi1Comp (cl p) (pi1OfHom (bridge (C := M.toSmallCat) (M.tensor_unit X))) := by
  have sq {U V} (f : M.Hom U V) := move (C := M.toSmallCat) (M.tensor_unit U)
    (M.tensor_unit V) (M.tensorHom f (M.id M.unit))
  simp only [M.tensor_unit_hom] at sq
  induction p with
  | nil => exact (rid _).trans (lid _).symm
  | fwd f p ih =>
    change _ = pi1Comp (pi1Comp (pi1OfHom f) (cl p)) _
    rw [pad, ← assoc, ← mul, sq, mul, assoc, ih, assoc]
  | bwd f p ih =>
    change _ = pi1Comp (pi1Comp (pi1Inv (pi1OfHom f)) (cl p)) _
    apply cancel f
    rw [pad, ← assoc, ← mul, ← sq, mul, assoc, right, assoc, right, ih]
def u (Z : M.Obj) := bridge (C := M.toSmallCat) (M.unit_tensor Z)

lemma unitSq (g : M.Hom Z T) :
    pi1Comp (pi1OfHom (u M T)) (pi1OfHom (M.tensorHom (M.id M.unit) g)) =
    pi1Comp (pi1OfHom g) (pi1OfHom (u M Z)) := by
  rw [← mul, ← mul]
  unfold u
  rw [move (M.unit_tensor Z), M.unit_tensor_hom]

lemma comm (a b : Pi1 M.toSmallCat M.unit M.unit) :
    pi1Comp a b = pi1Comp b a := by
  induction a using Quot.ind with | _ p =>
  let s := fun Z => pi1Comp (pi1OfHom (u M Z))
    (pi1Comp (pad M Z p) (pi1Inv (pi1OfHom (u M Z))))
  have hs (Z) : pi1Comp (s Z) (pi1OfHom (u M Z)) =
      pi1Comp (pi1OfHom (u M Z)) (pad M Z p) := by
    unfold s
    rw [assoc, assoc]
    have h := left (u M Z) (pi1Id _ _)
    rw [rid] at h
    rw [h, rid]
  have rc {U V W : M.Obj} (f : M.Hom U V) {x y : Pi1 M.toSmallCat V W}
      (h : pi1Comp x (pi1OfHom f) = pi1Comp y (pi1OfHom f)) : x = y := by
    have e := right f (pi1Id _ _)
    rw [rid] at e
    simpa only [assoc, e, rid] using congrArg (fun z => pi1Comp z (pi1Inv (pi1OfHom f))) h
  have he : s M.unit = cl p := rc (u M M.unit) ((hs _).trans (unpad M p))
  change pi1Comp (cl p) b = pi1Comp b (cl p)
  rw [← he]
  apply natural
  intro U V g
  apply rc (u M U)
  rw [assoc, ← unitSq, ← assoc, hs, assoc, square, ← assoc, unitSq, assoc, assoc, hs]

lemma closed (f g : M.Hom M.unit M.unit) :
    pi1OfHom (M.comp f g) =
    pi1OfHom (M.toSmallCat.homCast (M.unit_tensor M.unit) (M.unit_tensor M.unit)
      (M.tensorHom f g)) := by
  have k := move (C := M.toSmallCat) (M.tensor_unit M.unit) (M.tensor_unit M.unit)
    (M.tensorHom f (M.id M.unit))
  rw [M.tensor_unit_hom] at k
  have j := move (C := M.toSmallCat) (M.unit_tensor M.unit) (M.unit_tensor M.unit)
    (M.tensorHom (M.id M.unit) g)
  rw [M.unit_tensor_hom] at j
  have h := move (C := M.toSmallCat) (M.unit_tensor M.unit) (M.unit_tensor M.unit)
    (M.tensorHom f g)
  conv at h => lhs; rw [← (interchange M f g).1, ← M.comp_assoc, k, M.comp_assoc, j, ← M.comp_assoc]
  have r := congrArg pi1OfHom h
  rw [mul, mul (C := M.toSmallCat) (M.toSmallCat.homCast _ _ _)] at r
  have e := right (u M M.unit) (pi1Id _ _)
  rw [rid] at e
  change pi1Comp _ (pi1OfHom (u M M.unit)) = pi1Comp _ (pi1OfHom (u M M.unit)) at r
  simpa only [assoc, e, rid] using congrArg
    (fun z => pi1Comp z (pi1Inv (pi1OfHom (u M M.unit)))) r
lemma frac (rev : ∀ {U V}, M.Hom U V → M.Hom V U)
    (p : ZigZag M.toSmallCat X Y) (a : M.Hom M.unit X) :
    ∃ (n : M.Hom M.unit Y) (d : M.Hom M.unit M.unit),
      pi1Comp (cl p) (pi1OfHom (M.comp a d)) = pi1OfHom n := by
  induction p with
  | nil => exact ⟨_, M.id _, lid _⟩
  | fwd f p ih =>
    obtain ⟨n,d,h⟩ := ih
    refine ⟨M.comp f n,d,?_⟩
    change pi1Comp (pi1Comp (pi1OfHom f) (cl p)) _ = _
    rw [assoc, h, mul f]
  | bwd f p ih =>
    obtain ⟨n,d,h⟩ := ih
    let m := M.comp (rev f) n
    let r := rev n
    let t := M.comp f m
    refine ⟨M.comp m (M.comp r n), M.comp d (M.comp r t), ?_⟩
    change pi1Comp (pi1Comp (pi1Inv (pi1OfHom f)) (cl p)) _ = _
    apply cancel f
    rw [assoc, right, ← M.comp_assoc a, mul (M.comp a d), ← assoc, h,
      ← mul f, ← M.comp_assoc f, mul t]
    apply cancel r
    rw [← assoc, ← mul, ← assoc (pi1OfHom r) (pi1OfHom t), ← mul, comm M]
    simp only [mul, assoc]

lemma fraction (rev : ∀ {U V}, M.Hom U V → M.Hom V U)
    (p : Pi1 M.toSmallCat M.unit M.unit) :
    ∃ n d : M.Hom M.unit M.unit, p = pi1Comp (pi1OfHom n) (pi1Inv (pi1OfHom d)) := by
  induction p using Quot.ind with | _ p =>
  obtain ⟨n,d,h⟩ := frac M rev p (M.id _)
  rw [M.id_comp] at h
  have e := right d (pi1Id _ _)
  rw [rid] at e
  exact ⟨n,d,by rw [← h, assoc, e, rid]⟩

lemma surj (rev : ∀ {U V}, M.Hom U V → M.Hom V U)
    (h : ∀ f : M.Hom M.unit M.unit, ∃ g : M.Hom M.unit M.unit,
      pi1Comp (pi1OfHom f) (pi1OfHom g) = pi1Id _ _) (p : Pi1 M.toSmallCat M.unit M.unit) :
    ∃ f : M.Hom M.unit M.unit, p = pi1OfHom f := by
  obtain ⟨n,d,rfl⟩ := fraction M rev p
  obtain ⟨g,hg⟩ := h d
  refine ⟨M.comp n g, ?_⟩
  rw [mul]
  congr 1
  apply cancel d
  rw [hg]
  simpa only [rid] using right d (pi1Id _ _)
end
abbrev K := cob2Cat.toSmallCat
abbrev L := Pi1 K (0 : Nat) (0 : Nat)
abbrev H (a b : Nat) := Cob2Expr a b
variable {a b c d : Nat}
def Q (e : H a b) : K.Hom a b := Quot.mk _ e
def P (e : H a b) : Pi1 K a b := pi1OfHom (Q e)
lemma pc (g : H b c) (f : H a b) :
    P (.comp g f) = pi1Comp (P g) (P f) := mul (Q g) (Q f)
lemma pid (a : Nat) : P (.id a) = pi1Id K a := eid (C := K) a
lemma rel {e f : H a b} (h : Cob2Rel e f) : P e = P f :=
  congrArg (pi1OfHom (C := K)) (show Q e = Q f from Quot.sound h)

local instance : Monoid L where
  mul := pi1Comp
  one := pi1Id K (0 : Nat)
  mul_assoc := assoc
  one_mul := lid
  mul_one := rid

def S : Lˣ where
  val := pi1OfHom s2Cob
  inv := pi1Inv (pi1OfHom s2Cob)
  val_inv := by have h := right s2Cob (pi1Id _ _); rw [rid] at h; exact h
  inv_val := by have h := left s2Cob (pi1Id _ _); rw [rid] at h; exact h

def powS (k : ℤ) : L := ↑(S ^ k)
lemma pzero : powS 0 = pi1Id K (0 : Nat) := by unfold powS; rw [zpow_zero]; rfl
lemma pone : powS 1 = P (.comp .cap .cup) := by unfold powS; rw [zpow_one]; rfl
lemma padd (i j : ℤ) : powS (i+j) = pi1Comp (powS i) (powS j) := by
  unfold powS
  rw [zpow_add]
  rfl

def cups : (n : Nat) → H 0 n
  | 0 => .id 0
  | n+1 => .tensor (cups n) .cup

lemma castRel {x y : Nat} (h : x = y) (f g : H 0 x) (r : Cob2Rel f g) :
    Cob2Rel (f.cast rfl h) (g.cast rfl h) := by subst y; exact r

lemma cupsAdd (a b : Nat) : Cob2Rel (.tensor (cups a) (cups b)) (cups (a+b)) := by
  induction b with
  | zero => exact .tensor_unit_hom _
  | succ b ih =>
    simp only [Nat.add_succ, cups]
    exact Cob2Rel.trans (Cob2Rel.tensor_assoc (cups a) (cups b) .cup).symm (.congrTensor ih (.refl _))
lemma factorL (f : H 0 a) (g : H 0 b) :
    P (.tensor f g) = pi1Comp (P (.tensor (.id a) g)) (P f) := by
  have h := (interchange cob2Cat (Q f) (Q g)).2
  have he : cob2Cat.tensorHom (Q f) (cob2Cat.id (0 : Nat)) = Q f := Quot.sound (.tensor_unit_hom f)
  rw [he] at h
  unfold P
  erw [← mul]
  exact congrArg pi1OfHom h.symm

lemma factorR (f : H 0 a) (g : H 0 b) :
    P (.tensor f g) = pi1Comp
      (pi1Comp (P (.tensor f (.id b))) (pi1Inv (pi1OfHom (u cob2Cat b)))) (P g) := by
  have h := unitSq cob2Cat (Q g)
  have he : pi1OfHom (u cob2Cat (0 : Nat)) = pi1Id K (0 : Nat) := eid (C := K) (0 : Nat)
  erw [he, rid] at h
  have r := congrArg (pi1Comp (pi1Inv (pi1OfHom (u cob2Cat b)))) h
  erw [left] at r
  erw [assoc]
  unfold P
  erw [← r, ← mul]
  exact congrArg pi1OfHom (interchange cob2Cat (Q f) (Q g)).1.symm
def wt : {a b : Nat} → H a b → ℤ
  | _, _, .id _ => 0
  | _, _, .comp g f => wt g + wt f
  | _, _, .tensor f g => wt f + wt g
  | _, _, .cup => 0
  | _, _, .cap => 1
  | _, _, .pair => 0
  | _, _, .copair => -1

lemma tens (f : H a b) (g : H c d)
    (i j : ℤ)
    (hf : pi1Comp (P f) (P (cups a)) = pi1Comp (P (cups b)) (powS i))
    (hg : pi1Comp (P g) (P (cups c)) = pi1Comp (P (cups d)) (powS j)) :
    pi1Comp (P (.tensor f g)) (P (cups (a+c))) =
      pi1Comp (P (cups (b+d))) (powS (i+j)) := by
  erw [← rel (cupsAdd a c), ← pc, ← rel (.tensor_comp f (cups a) g (cups c)),
    factorL, pc f, hf, ← assoc, ← factorL, factorR, pc g, hg, ← assoc,
    ← factorR, rel (cupsAdd b d), assoc, ← padd, add_comm j i]

lemma oneCup : P (cups 1) = P .cup := rel (.unit_tensor_hom .cup)

lemma baseCup : pi1Comp (P (.cup)) (P (cups 0)) = pi1Comp (P (cups 1)) (powS 0) := by
  erw [oneCup, pzero, show P (cups 0) = pi1Id K (0 : Nat) from pid 0]

lemma baseCap : pi1Comp (P (.cap)) (P (cups 1)) = pi1Comp (P (cups 0)) (powS 1) := by
  erw [oneCup, pone, show P (cups 0) = pi1Id K (0 : Nat) from pid 0, lid, pc]

lemma baseId (n : Nat) :
    pi1Comp (P (.id n)) (P (cups n)) = pi1Comp (P (cups n)) (powS 0) := by
  exact (congrArg (fun z => pi1Comp z (P (cups n))) (pid n)).trans ((lid _).trans (rid _).symm)

lemma normal (e : H a b) :
    pi1Comp (P e) (P (cups a)) = pi1Comp (P (cups b)) (powS (wt e)) := by
  induction e with
  | id n => exact baseId n
  | cup => exact baseCup
  | cap => exact baseCap
  | tensor f g hf hg => exact tens f g _ _ hf hg
  | comp g f hg hf => erw [pc, assoc, hf, ← assoc, hg, assoc, ← padd]; rfl
  | pair =>
    have h := tens .cup (.id 1) 0 0 baseCup (baseId 1)
    have r : P (.comp .pair (.tensor .cup (.id 1))) = P (.id 1) := rel .unit_law
    erw [zero_add (0 : ℤ), pzero, rid] at h
    erw [← h, ← assoc, ← pc, r, pid, lid]
  | copair =>
    have h := tens .cap (.id 1) 1 0 baseCap (baseId 1)
    have r : P (.comp (.tensor .cap (.id 1)) .copair) = P (.id 1) := rel .counit_law
    apply cancel (Q (.tensor .cap (.id 1)))
    change pi1Comp (P (.tensor .cap (.id 1))) _ = pi1Comp (P (.tensor .cap (.id 1))) _
    erw [← assoc, ← pc, r, pid, lid, ← assoc, h, assoc, ← padd,
      wt, show (1 : ℤ) + 0 + -1 = 0 by decide, pzero, rid]
lemma wtcast {x y : Nat} (ha : a = x) (hb : b = y) (f : H a b) :
    wt (f.cast ha hb) = wt f := by subst x y; rfl

lemma wtRel {f g : H a b} (r : Cob2Rel f g) : wt f = wt g := by
  induction r <;> (try simp only [wtcast, wt]) <;> omega

def valH {x y : K.Obj} (f : K.Hom x y) : ℤ :=
  Quot.lift wt (fun _ _ => wtRel) f

lemma valComp {x y z : K.Obj} (g : K.Hom y z) (f : K.Hom x y) :
    valH (K.comp g f) = valH g + valH f := by
  induction g using Quot.ind
  induction f using Quot.ind
  rfl

def score {x y : K.Obj} (p : ZigZag K x y) : ℤ :=
  match p with
  | .nil _ => 0
  | .fwd f q => valH f + score q
  | .bwd f q => score q - valH f

lemma scoreRel {x y : K.Obj} {p q : ZigZag K x y} (r : Pi1Rel K p q) :
    score p = score q := by
  have vi (z : K.Obj) : valH (K.id z) = 0 := rfl
  induction r <;> (try simp only [score, vi, valComp]) <;> omega

def phi {x y : K.Obj} (p : Pi1 K x y) : ℤ :=
  Quot.lift score (fun _ _ => scoreRel) p

lemma phiMul (p q : L) : phi (pi1Comp p q) = phi p + phi q := by
  induction p using Quot.ind with | _ p =>
  induction q using Quot.ind with | _ q =>
  change score (zzComp p q) = score p + score q
  suffices ∀ {x y z : K.Obj} (s : ZigZag K y z) (r : ZigZag K x y),
      score (zzComp s r) = score s + score r from this p q
  intro x y z s r
  induction s <;> simp_all only [zzComp, score] <;> omega

lemma step {x y : K.Obj} (f : K.Hom x y) :
    pi1Comp (pi1OfHom f) (P (cups x)) = pi1Comp (P (cups y)) (powS (valH f)) := by
  induction f using Quot.ind with | _ e => exact normal e

lemma reduce {x y : K.Obj} (p : ZigZag K x y) :
    pi1Comp (cl p) (P (cups x)) = pi1Comp (P (cups y)) (powS (score p)) := by
  induction p with
  | nil => erw [score, pzero, rid]; exact lid _
  | fwd f p ih =>
    change pi1Comp (pi1Comp (pi1OfHom f) (cl p)) _ = _
    erw [assoc, ih, ← assoc, step, assoc, ← padd, score]
  | bwd f p ih =>
    change pi1Comp (pi1Comp (pi1Inv (pi1OfHom f)) (cl p)) _ = _
    apply cancel f
    erw [assoc, right, ih, ← assoc, step, assoc, ← padd, score,
      show valH f + (score p - valH f) = score p by omega]

lemma classify (p : L) : p = powS (phi p) := by
  induction p using Quot.ind with | _ p =>
  have h := reduce p
  erw [show P (cups 0) = pi1Id K (0 : Nat) from pid 0, rid, lid] at h
  exact h

lemma inject (p q : L) (h : phi p = phi q) : p = q :=
  (classify p).trans ((congrArg powS h).trans (classify q).symm)

lemma phiP (e : H 0 0) : phi (P e) = wt e := Int.add_zero (wt e)

lemma genus (g : Nat) : phi (pi1OfHom (genusSurf g)) = 1 - Int.ofNat g := by
  have hh : wt (handlePow g) = - (g : ℤ) := by
    induction g <;> simp only [handlePow, wt, Nat.cast_succ, Nat.cast_zero] <;> omega
  change phi (P (.comp .cap (.comp (handlePow g) .cup))) = _
  rw [phiP, wt, wt, wt, hh, wt]
  change _ = 1 - (g : ℤ)
  omega

lemma chi (e : H a b) : 2 * wt e = chiExpr e + a - b := by
  induction e <;> simp only [wt, chiExpr, Nat.cast_add] <;> omega

lemma realize (k : ℤ) : ∃ f : K.Hom (0 : Nat) (0 : Nat), phi (pi1OfHom f) = k := by
  by_cases hk : k ≤ 1
  · exact ⟨genusSurf (1-k).toNat, (genus _).trans (by change 1 - ((1-k).toNat : ℤ) = k; omega)⟩
  have pos (n : ℕ) : ∃ e : H 0 0, wt e = n := by
    induction n with
    | zero => exact ⟨.id _, rfl⟩
    | succ n ih =>
      obtain ⟨e,h⟩ := ih
      exact ⟨.comp e (.comp .cap .cup), by simp only [wt, h, Nat.cast_succ]; omega⟩
  obtain ⟨e,h⟩ := pos k.toNat
  exact ⟨Q e, (phiP e).trans (h.trans (by omega))⟩

lemma sphere : phi (pi1OfHom s2Cob) = 1 := rfl
lemma torus : phi (pi1OfHom (genusSurf 1)) = 0 := (genus 1).trans rfl
lemma empty : phi (pi1Id K (0 : Nat)) = 0 := rfl

end OMA.Aux_mo_512737

open OMA.Aux_mo_512737

theorem OMA.solution : type_of% @OMA.S_mo_512737.main := by
  refine ⟨fun M => ⟨comm M, closed M⟩, fun M rev => ⟨fraction M rev, surj M rev⟩,
    inject _ _ (torus.trans empty.symm), inject _ _ ?_, ?_, phi, phiMul, inject,
    ?_, sphere, torus, genus, ?_⟩
  · exact (phiMul _ _).trans (by erw [genus, sphere, empty]; decide)
  · intro p
    obtain ⟨f,h⟩ := realize (phi p)
    exact ⟨f, inject _ _ h.symm⟩
  · intro k
    obtain ⟨f,h⟩ := realize k
    exact ⟨pi1OfHom f,h⟩
  · intro e
    change 2 * phi (P e) = _
    rw [phiP, chi]
    simp
