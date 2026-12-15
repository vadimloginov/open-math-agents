import OMAStatements.S_mo_110360
import Mathlib

-- Problem: mo-110360
-- Upstream: https://mathoverflow.net/questions/110360
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_110360.P

instance (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance acg (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem ae (A : AbGroup) (x y : A.Carrier) : A.add x y = x + y := rfl
theorem ng (A : AbGroup) (x : A.Carrier) : A.neg x = -x := rfl
theorem ze (A : AbGroup) : A.zero = 0 := rfl

def hom {A B : AbGroup} (f : AbHom A B) : A.Carrier →+ B.Carrier := AddMonoidHom.mk' f.toFun f.map_add
theorem hadd {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
theorem hneg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (-x) = -f.toFun x := (hom f).map_neg x
theorem hzero {A B : AbGroup} (f : AbHom A B) : f.toFun 0 = 0 := (hom f).map_zero

theorem cd_add (X : ChainComplex) {k l : Int} (h : k = l) (x y : (X.obj k).Carrier) :
    castDeg X h (x + y) = castDeg X h x + castDeg X h y := by cases h; rfl
theorem cd_neg (X : ChainComplex) {k l : Int} (h : k = l) (x : (X.obj k).Carrier) :
    castDeg X h (-x) = -castDeg X h x := by cases h; rfl
theorem cd_zero (X : ChainComplex) {k l : Int} (h : k = l) :
    castDeg X h (0 : (X.obj k).Carrier) = 0 := by cases h; rfl
theorem cd_rfl (X : ChainComplex) {k : Int} (h : k = k) (x : (X.obj k).Carrier) :
    castDeg X h x = x := rfl
theorem cd_trans (X : ChainComplex) {k l m : Int} (h : k = l) (h' : l = m) (x : (X.obj k).Carrier) :
    castDeg X h' (castDeg X h x) = castDeg X (h.trans h') x := by cases h; cases h'; rfl
theorem cd_f {X Y : ChainComplex} (f : ChainMap X Y) {k l : Int} (h : k = l) (x : (X.obj k).Carrier) :
    (f.f l).toFun (castDeg X h x) = castDeg Y h ((f.f k).toFun x) := by cases h; rfl
theorem cd_d (X : ChainComplex) {k l : Int} (h : k = l) (x : (X.obj k).Carrier) :
    (X.d l).toFun (castDeg X h x) = castDeg X (congrArg (· + 1) h) ((X.d k).toFun x) := by cases h; rfl
theorem cd_prod (F : Nat → ChainComplex) {k l : Int} (h : k = l) (x : ((prodComplex F).obj k).Carrier) (n : Nat) :
    (castDeg (prodComplex F) h x : ∀ n, ((F n).obj l).Carrier) n =
      castDeg (F n) h ((x : ∀ n, ((F n).obj k).Carrier) n) := by cases h; rfl
theorem cd_cone1 {X Y : ChainComplex} (f : ChainMap X Y) {k l : Int} (h : k = l)
    (x : (X.obj (k + 1)).Carrier × (Y.obj k).Carrier) :
    (castDeg (cone f) h x : (X.obj (l + 1)).Carrier × (Y.obj l).Carrier).1 =
      castDeg X (congrArg (· + 1) h) x.1 := by cases h; rfl
theorem cd_cone2 {X Y : ChainComplex} (f : ChainMap X Y) {k l : Int} (h : k = l)
    (x : (X.obj (k + 1)).Carrier × (Y.obj k).Carrier) :
    (castDeg (cone f) h x : (X.obj (l + 1)).Carrier × (Y.obj l).Carrier).2 =
      castDeg Y h x.2 := by cases h; rfl
theorem cc1 {X Y : ChainComplex} (f : ChainMap X Y) {a b c : Int} (h : b = c) (h' : a = b)
    (u : ((cone f).obj b).Carrier) (v : ((cone f).obj a).Carrier) :
    Prod.fst (α := (X.obj (c + 1)).Carrier) (β := (Y.obj c).Carrier)
      (castDeg (cone f) h (-(u + castDeg (cone f) h' v))) =
    castDeg X (congrArg (· + 1) h) (-(Prod.fst (α := (X.obj (b + 1)).Carrier) (β := (Y.obj b).Carrier) u +
      castDeg X (congrArg (· + 1) h') (Prod.fst (α := (X.obj (a + 1)).Carrier) (β := (Y.obj a).Carrier) v))) := by
  cases h; cases h'; rfl
theorem cc2 {X Y : ChainComplex} (f : ChainMap X Y) {a b c : Int} (h : b = c) (h' : a = b)
    (u : ((cone f).obj b).Carrier) (v : ((cone f).obj a).Carrier) :
    Prod.snd (α := (X.obj (c + 1)).Carrier) (β := (Y.obj c).Carrier)
      (castDeg (cone f) h (-(u + castDeg (cone f) h' v))) =
    castDeg Y h (-(Prod.snd (α := (X.obj (b + 1)).Carrier) (β := (Y.obj b).Carrier) u +
      castDeg Y h' (Prod.snd (α := (X.obj (a + 1)).Carrier) (β := (Y.obj a).Carrier) v))) := by
  cases h; cases h'; rfl
theorem cd_fib1 {X Y : ChainComplex} (f : ChainMap X Y) {k l : Int} (h : k = l)
    (x : (X.obj k).Carrier × (Y.obj (k - 1)).Carrier) :
    (castDeg (fib f) h x : (X.obj l).Carrier × (Y.obj (l - 1)).Carrier).1 =
      castDeg X h x.1 := by cases h; rfl
theorem cd_fib2 {X Y : ChainComplex} (f : ChainMap X Y) {k l : Int} (h : k = l)
    (x : (X.obj k).Carrier × (Y.obj (k - 1)).Carrier) :
    (castDeg (fib f) h x : (X.obj l).Carrier × (Y.obj (l - 1)).Carrier).2 =
      castDeg Y (congrArg (· - 1) h) x.2 := by cases h; rfl

section
variable {X Y : ChainComplex} (f : ChainMap X Y) (k : Int)
theorem c_add1 (p q : ((cone f).obj k).Carrier) :
    Prod.fst (α := (X.obj (k + 1)).Carrier) (β := (Y.obj k).Carrier) (p + q) =
    Prod.fst (α := (X.obj (k + 1)).Carrier) (β := (Y.obj k).Carrier) p +
    Prod.fst (α := (X.obj (k + 1)).Carrier) (β := (Y.obj k).Carrier) q := rfl
theorem c_add2 (p q : ((cone f).obj k).Carrier) :
    Prod.snd (α := (X.obj (k + 1)).Carrier) (β := (Y.obj k).Carrier) (p + q) =
    Prod.snd (α := (X.obj (k + 1)).Carrier) (β := (Y.obj k).Carrier) p +
    Prod.snd (α := (X.obj (k + 1)).Carrier) (β := (Y.obj k).Carrier) q := rfl
theorem c_neg1 (p : ((cone f).obj k).Carrier) :
    Prod.fst (α := (X.obj (k + 1)).Carrier) (β := (Y.obj k).Carrier) (-p) =
    -Prod.fst (α := (X.obj (k + 1)).Carrier) (β := (Y.obj k).Carrier) p := rfl
theorem c_neg2 (p : ((cone f).obj k).Carrier) :
    Prod.snd (α := (X.obj (k + 1)).Carrier) (β := (Y.obj k).Carrier) (-p) =
    -Prod.snd (α := (X.obj (k + 1)).Carrier) (β := (Y.obj k).Carrier) p := rfl
theorem c_d1 (p : (X.obj (k + 1)).Carrier × (Y.obj k).Carrier) :
    (((cone f).d k).toFun p : (X.obj (k + 1 + 1)).Carrier × (Y.obj (k + 1)).Carrier).1 =
      -(X.d (k + 1)).toFun p.1 := rfl
theorem c_d2 (p : (X.obj (k + 1)).Carrier × (Y.obj k).Carrier) :
    (((cone f).d k).toFun p : (X.obj (k + 1 + 1)).Carrier × (Y.obj (k + 1)).Carrier).2 =
      (f.f (k + 1)).toFun p.1 + (Y.d k).toFun p.2 := rfl
theorem f_add1 (p q : ((fib f).obj k).Carrier) :
    Prod.fst (α := (X.obj k).Carrier) (β := (Y.obj (k - 1)).Carrier) (p + q) =
    Prod.fst (α := (X.obj k).Carrier) (β := (Y.obj (k - 1)).Carrier) p +
    Prod.fst (α := (X.obj k).Carrier) (β := (Y.obj (k - 1)).Carrier) q := rfl
theorem f_add2 (p q : ((fib f).obj k).Carrier) :
    Prod.snd (α := (X.obj k).Carrier) (β := (Y.obj (k - 1)).Carrier) (p + q) =
    Prod.snd (α := (X.obj k).Carrier) (β := (Y.obj (k - 1)).Carrier) p +
    Prod.snd (α := (X.obj k).Carrier) (β := (Y.obj (k - 1)).Carrier) q := rfl
theorem f_neg1 (p : ((fib f).obj k).Carrier) :
    Prod.fst (α := (X.obj k).Carrier) (β := (Y.obj (k - 1)).Carrier) (-p) =
    -Prod.fst (α := (X.obj k).Carrier) (β := (Y.obj (k - 1)).Carrier) p := rfl
theorem f_neg2 (p : ((fib f).obj k).Carrier) :
    Prod.snd (α := (X.obj k).Carrier) (β := (Y.obj (k - 1)).Carrier) (-p) =
    -Prod.snd (α := (X.obj k).Carrier) (β := (Y.obj (k - 1)).Carrier) p := rfl
theorem f_d1 (p : (X.obj k).Carrier × (Y.obj (k - 1)).Carrier) :
    (((fib f).d k).toFun p : (X.obj (k + 1)).Carrier × (Y.obj (k + 1 - 1)).Carrier).1 =
      (X.d k).toFun p.1 := rfl
theorem f_d2 (p : (X.obj k).Carrier × (Y.obj (k - 1)).Carrier) :
    (((fib f).d k).toFun p : (X.obj (k + 1)).Carrier × (Y.obj (k + 1 - 1)).Carrier).2 =
      castDeg Y (Int.add_sub_cancel k 1).symm (-((f.f k).toFun p.1 +
        castDeg Y (Int.sub_add_cancel k 1) ((Y.d (k - 1)).toFun p.2))) := rfl
end

section
variable {A B C D : ChainComplex} (f : ChainMap A B) (g : ChainMap C D)
    (α : ChainMap A C) (β : ChainMap B D)
    (hsq : ∀ (k : Int) (a : (A.obj k).Carrier),
      (g.f k).toFun ((α.f k).toFun a) = (β.f k).toFun ((f.f k).toFun a)) (k : Int)
theorem cm1 (p : (A.obj (k + 1)).Carrier × (B.obj k).Carrier) :
    (((coneMap f g α β hsq).f k).toFun p : (C.obj (k + 1)).Carrier × (D.obj k).Carrier).1 =
      (α.f (k + 1)).toFun p.1 := rfl
theorem cm2 (p : (A.obj (k + 1)).Carrier × (B.obj k).Carrier) :
    (((coneMap f g α β hsq).f k).toFun p : (C.obj (k + 1)).Carrier × (D.obj k).Carrier).2 =
      (β.f k).toFun p.2 := rfl
theorem fm1 (p : (A.obj k).Carrier × (B.obj (k - 1)).Carrier) :
    (((fibMap f g α β hsq).f k).toFun p : (C.obj k).Carrier × (D.obj (k - 1)).Carrier).1 =
      (α.f k).toFun p.1 := rfl
theorem fm2 (p : (A.obj k).Carrier × (B.obj (k - 1)).Carrier) :
    (((fibMap f g α β hsq).f k).toFun p : (C.obj k).Carrier × (D.obj (k - 1)).Carrier).2 =
      (β.f (k - 1)).toFun p.2 := rfl
end

def mkIso {X Y : ChainComplex} (φ : ChainMap X Y) (g : ∀ k, (Y.obj k).Carrier → (X.obj k).Carrier)
    (hl : ∀ k x, g k ((φ.f k).toFun x) = x) (hr : ∀ k y, (φ.f k).toFun (g k y) = y) : ChainIso X Y where
  toMap := φ
  invMap :=
    { f := fun k => ⟨g k, fun x y => by
        have h := hl k ((X.obj k).add (g k x) (g k y))
        rw [(φ.f k).map_add, hr, hr] at h
        exact h⟩
      comm := fun k x => by
        have h := hl (k + 1) ((X.d k).toFun (g k x))
        rw [← φ.comm, hr] at h
        exact h.symm }
  left_inv := hl
  right_inv := hr

theorem part1a {A B C D : ChainComplex} (f : ChainMap A B) (g : ChainMap C D)
    (α : ChainMap A C) (β : ChainMap B D)
    (hsq : ∀ (k : Int) (a : (A.obj k).Carrier),
      (g.f k).toFun ((α.f k).toFun a) = (β.f k).toFun ((f.f k).toFun a)) :
    Nonempty (ChainIso (cone (coneMap f g α β hsq))
      (cone (coneMap α β f g (fun k a => (hsq k a).symm)))) := by
  refine ⟨mkIso
    { f := fun k => ⟨fun p => ((-p.1.1, p.2.1), (p.1.2, p.2.2)), fun p q => ?_⟩
      comm := fun k p => ?_ } (fun k p => ((-p.1.1, p.2.1), (p.1.2, p.2.2))) ?_ ?_⟩
  · exact Prod.ext (Prod.ext (neg_add p.1.1 q.1.1) rfl) rfl
  · obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [ae, ng, ze, c_add1, c_add2, c_neg1, c_neg2, c_d1, c_d2, cm1, cm2, hadd, hneg] <;> abel
  · exact fun k p => Prod.ext (Prod.ext (neg_neg p.1.1) rfl) rfl
  · exact fun k p => Prod.ext (Prod.ext (neg_neg p.1.1) rfl) rfl

theorem part1b {A B C D : ChainComplex} (f : ChainMap A B) (g : ChainMap C D)
    (α : ChainMap A C) (β : ChainMap B D)
    (hsq : ∀ (k : Int) (a : (A.obj k).Carrier),
      (g.f k).toFun ((α.f k).toFun a) = (β.f k).toFun ((f.f k).toFun a)) :
    Nonempty (ChainIso (cone (fibMap f g α β hsq))
      (fib (coneMap α β f g (fun k a => (hsq k a).symm)))) := by
  refine ⟨mkIso
    { f := fun k => ⟨fun p => ((p.1.1, p.2.1), (-castDeg B (by omega) p.1.2, p.2.2)), fun p q => ?_⟩
      comm := fun k p => ?_ } (fun k p => ((p.1.1, -castDeg B (by omega) p.2.1), (p.1.2, p.2.2))) ?_ ?_⟩
  · exact Prod.ext rfl (Prod.ext ((congrArg Neg.neg (cd_add B _ p.1.2 q.1.2)).trans (neg_add _ _)) rfl)
  · obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · rfl
    · rfl
    · refine (cc1 β _ _ _ _).trans ?_
      change castDeg B _ (-((f.f (k+1)).toFun a + castDeg B _ (-(B.d (k-1+1)).toFun (-castDeg B _ b)))) =
        -castDeg B _ (-(castDeg B _ (-((f.f (k+1)).toFun a + castDeg B _ ((B.d (k+1-1)).toFun b)))))
      simp only [cd_add, cd_neg, cd_trans, cd_d, hneg, neg_neg, neg_add]
    · refine (cc2 β _ _ _ _).trans ?_
      change castDeg D _ (-((g.f k).toFun c + castDeg D _ ((β.f (k-1+1)).toFun (-castDeg B _ b) + (D.d (k-1)).toFun d))) =
        (β.f (k+1-1)).toFun b + castDeg D _ (-((g.f k).toFun c + castDeg D _ ((D.d (k-1)).toFun d)))
      simp only [cd_add, cd_neg, cd_trans, cd_f, cd_rfl, hneg, neg_neg, neg_add]
      abel
  · exact fun k p => Prod.ext (Prod.ext rfl (by simp only [cd_neg, cd_trans, neg_neg, cd_rfl])) rfl
  · exact fun k p => Prod.ext rfl (Prod.ext (by simp only [cd_neg, cd_trans, neg_neg, cd_rfl]) rfl)

theorem coneEquiv {C X : ChainComplex} (s t : ChainMap C C) (S : ChainMap C X) (e : ChainMap X C)
    (hSs : ∀ k x, (S.f k).toFun ((s.f k).toFun x) = 0)
    (hSe : ∀ k x, (S.f k).toFun ((e.f k).toFun x) = x)
    (hts : ∀ k x, (t.f k).toFun ((s.f k).toFun x) = -x)
    (hst : ∀ k x, (s.f k).toFun ((t.f k).toFun x) = (e.f k).toFun ((S.f k).toFun x) + -x) :
    Nonempty (ChainHomotopyEquiv (cone s) X) := by
  refine ⟨{
    toMap := { f := fun k => ⟨fun p => (S.f k).toFun p.2, fun p q => (S.f k).map_add _ _⟩
               comm := fun k p => ?_ }
    invMap := ChainMap.comp (coneIncl s) e
    left_homotopy := { h := fun k => ⟨fun p => (castDeg C (by omega) ((t.f k).toFun p.2), 0), fun p q => ?_⟩
                       homotopy_eq := fun k p => ?_ }
    right_homotopy := { h := fun k => ⟨fun p => 0, fun p q => (zero_add _).symm⟩
                        homotopy_eq := fun k p => ?_ } }⟩
  · change _ = (S.f (k+1)).toFun ((s.f (k+1)).toFun p.1 + (C.d k).toFun p.2)
    rw [hadd, hSs, zero_add]; exact S.comm k p.2
  · refine Prod.ext ?_ (zero_add _).symm
    change castDeg C _ ((t.f k).toFun (p.2 + q.2)) = castDeg C _ _ + castDeg C _ _
    rw [hadd, cd_add]
  · obtain ⟨a, b⟩ := p
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (congrArg₂ (· + ·) (cd_cone1 s _ _) (cd_cone1 s _ _)).symm
      change (0 : (C.obj (k+1)).Carrier) + -a =
        castDeg C _ (-(C.d (k-1+1)).toFun (castDeg C _ ((t.f k).toFun b))) +
        castDeg C _ (castDeg C _ ((t.f (k+1)).toFun ((s.f (k+1)).toFun a + (C.d k).toFun b)))
      simp only [cd_neg, cd_d, cd_trans, cd_rfl, hadd, hts, t.comm]
      abel
    · refine Eq.trans ?_ (congrArg₂ (· + ·) (cd_cone2 s _ _) (cd_cone2 s _ _)).symm
      change (e.f k).toFun ((S.f k).toFun b) + -b =
        castDeg C _ ((s.f (k-1+1)).toFun (castDeg C _ ((t.f k).toFun b)) + (C.d (k-1)).toFun 0) +
        castDeg C _ (0 : (C.obj (k+1-1)).Carrier)
      simp only [cd_add, cd_f, cd_trans, cd_rfl, hst, hzero, cd_zero]
      abel
  · simp only [ae, ng, hzero, cd_zero]
    change (S.f k).toFun ((e.f k).toFun p) + -p = _
    rw [hSe]; abel

theorem fibEquiv {C X : ChainComplex} (s t : ChainMap C C) (S : ChainMap C X) (e : ChainMap X C)
    (hse : ∀ k x, (s.f k).toFun ((e.f k).toFun x) = 0)
    (hSe : ∀ k x, (S.f k).toFun ((e.f k).toFun x) = x)
    (hts : ∀ k x, (t.f k).toFun ((s.f k).toFun x) = x + -(e.f k).toFun ((S.f k).toFun x))
    (hst : ∀ k x, (s.f k).toFun ((t.f k).toFun x) = x) :
    Nonempty (ChainHomotopyEquiv (fib s) X) := by
  refine ⟨{
    toMap := { f := fun k => ⟨fun p => (S.f k).toFun p.1, fun p q => (S.f k).map_add _ _⟩
               comm := fun k p => S.comm k p.1 }
    invMap := { f := fun k => ⟨fun x => ((e.f k).toFun x, 0), fun p q => Prod.ext ((e.f k).map_add _ _) (zero_add _).symm⟩
                comm := fun k p => ?_ }
    left_homotopy := { h := fun k => ⟨fun p => ((t.f (k-1)).toFun p.2, 0), fun p q => Prod.ext ((t.f (k-1)).map_add _ _) (zero_add _).symm⟩
                       homotopy_eq := fun k p => ?_ }
    right_homotopy := { h := fun k => ⟨fun p => 0, fun p q => (zero_add _).symm⟩
                        homotopy_eq := fun k p => ?_ } }⟩
  · refine Prod.ext (e.comm k p) ?_
    simp only [f_d2, hse, hzero, cd_zero, add_zero, neg_zero]
  · obtain ⟨a, b⟩ := p
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (congrArg₂ (· + ·) (cd_fib1 s _ _) (cd_fib1 s _ _)).symm
      change (e.f k).toFun ((S.f k).toFun a) + -a =
        castDeg C _ ((C.d (k-1)).toFun ((t.f (k-1)).toFun b)) +
        castDeg C _ ((t.f (k+1-1)).toFun (castDeg C _ (-((s.f k).toFun a + castDeg C _ ((C.d (k-1)).toFun b)))))
      simp only [cd_f, cd_neg, cd_add, cd_trans, cd_rfl, hadd, hneg, hts, t.comm]
      abel
    · refine Eq.trans ?_ (congrArg₂ (· + ·) (cd_fib2 s _ _) (cd_fib2 s _ _)).symm
      change (0 : (C.obj (k-1)).Carrier) + -b =
        castDeg C _ (castDeg C _ (-((s.f (k-1)).toFun ((t.f (k-1)).toFun b) + castDeg C _ ((C.d (k-1-1)).toFun 0)))) +
        castDeg C _ (0 : (C.obj (k+1-1-1)).Carrier)
      simp only [cd_neg, cd_add, cd_trans, cd_rfl, hst, hzero, cd_zero]
      abel
  · simp only [ae, ng, hzero, cd_zero]
    change (S.f k).toFun ((e.f k).toFun p) + -p = _
    rw [hSe]; abel

theorem dR (Z : InverseTower) (k : Int) (x : ∀ n, ((Z.obj n).obj k).Carrier) (y : ∀ n, ((Z.obj n).obj (k-1)).Carrier) (n : Nat) :
    (((holim Z).d k).toFun (x, y) : (∀ n, ((Z.obj n).obj (k+1)).Carrier) × (∀ n, ((Z.obj n).obj (k+1-1)).Carrier)).2 n =
    castDeg (Z.obj n) (Int.add_sub_cancel k 1).symm (-((x n + -((Z.trans n).f k).toFun (x (n+1))) +
      castDeg (Z.obj n) (Int.sub_add_cancel k 1) (((Z.obj n).d (k-1)).toFun (y n)))) := by
  refine (cd_prod Z.obj _ _ n).trans ?_
  refine congrArg (castDeg (Z.obj n) _) (congrArg Neg.neg ?_)
  exact congrArg (_ + ·) (cd_prod Z.obj _ _ n)

def psum (A : AbGroup) (x : Nat → A.Carrier) (n : Nat) : A.Carrier := -∑ i ∈ Finset.range n, x i

theorem psum_add (A : AbGroup) (x y : Nat → A.Carrier) (n : Nat) :
    psum A (fun i => x i + y i) n = psum A x n + psum A y n := by
  unfold psum
  rw [Finset.sum_add_distrib, neg_add]

theorem psum_map {A B : AbGroup} (f : AbHom A B) (x : Nat → A.Carrier) (n : Nat) :
    f.toFun (psum A x n) = psum B (fun i => f.toFun (x i)) n := by
  unfold psum
  rw [hneg]
  exact congrArg Neg.neg (map_sum (hom f) _ _)

theorem psum_s (A : AbGroup) (x : Nat → A.Carrier) (n : Nat) :
    psum A (fun i => x i + -x (i+1)) n = x n + -x 0 := by
  unfold psum
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, neg_add, ih]; abel

theorem s_psum (A : AbGroup) (x : Nat → A.Carrier) (n : Nat) :
    psum A x n + -psum A x (n+1) = x n := by
  unfold psum
  rw [Finset.sum_range_succ]; abel

theorem holimConst (X : ChainComplex) :
    Nonempty (ChainHomotopyEquiv (holim (constInverseTower X)) X) := by
  let C := prodComplex (constInverseTower X).obj
  let t : ChainMap C C :=
    { f := fun k => ⟨fun x n => psum (X.obj k) x n, fun x y => funext fun n => psum_add (X.obj k) x y n⟩
      comm := fun k x => funext fun n => psum_map (X.d k) x n }
  let S : ChainMap C X := { f := fun k => ⟨fun x => x 0, fun _ _ => rfl⟩, comm := fun _ _ => rfl }
  let e : ChainMap X C := { f := fun k => ⟨fun x _ => x, fun _ _ => rfl⟩, comm := fun _ _ => rfl }
  refine fibEquiv (C := C) (holimShiftMap (constInverseTower X)) t S e ?_ (fun _ _ => rfl) ?_ ?_
  · exact fun k x => funext fun n => add_neg_cancel (G := (X.obj k).Carrier) x
  · exact fun k x => funext fun n => psum_s (X.obj k) x n
  · exact fun k x => funext fun n => s_psum (X.obj k) x n

def Fs (A : AbGroup) (x : Nat → A.Carrier) : Prop := ∃ N : Nat, ∀ n, N ≤ n → x n = 0

open Classical in
noncomputable def tot (A : AbGroup) (x : Nat → A.Carrier) : A.Carrier :=
  if h : Fs A x then ∑ i ∈ Finset.range (Classical.choose h), x i else 0

theorem tot_eq (A : AbGroup) (x : Nat → A.Carrier) (N : Nat) (h : ∀ n, N ≤ n → x n = 0) :
    tot A x = ∑ i ∈ Finset.range N, x i := by
  have hx : Fs A x := ⟨N, h⟩
  have h2 : ∀ n, Classical.choose hx ≤ n → x n = 0 := Classical.choose_spec hx
  unfold tot
  rw [dif_pos hx, ← Finset.eventually_constant_sum h (le_max_left N (Classical.choose hx)),
    ← Finset.eventually_constant_sum h2 (le_max_right N (Classical.choose hx))]

theorem tot_add (A : AbGroup) (x y : Nat → A.Carrier) (hx : Fs A x) (hy : Fs A y) :
    tot A (fun i => x i + y i) = tot A x + tot A y := by
  obtain ⟨N, hN⟩ := hx
  obtain ⟨M, hM⟩ := hy
  rw [tot_eq A x (max N M) (fun n hn => hN n (le_trans (le_max_left _ _) hn)),
    tot_eq A y (max N M) (fun n hn => hM n (le_trans (le_max_right _ _) hn)),
    tot_eq A (fun i => x i + y i) (max N M) (fun n hn => ?_), ← Finset.sum_add_distrib]
  change x n + y n = 0
  rw [hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn), add_zero]

theorem tot_map {A B : AbGroup} (f : AbHom A B) (x : Nat → A.Carrier) (hx : Fs A x) :
    f.toFun (tot A x) = tot B (fun i => f.toFun (x i)) := by
  obtain ⟨N, hN⟩ := hx
  rw [tot_eq A x N hN, tot_eq B (fun i => f.toFun (x i)) N (fun n hn => by
    change f.toFun (x n) = 0
    rw [hN n hn, hzero])]
  exact map_sum (hom f) _ _

noncomputable def tl (A : AbGroup) (x : Nat → A.Carrier) (n : Nat) : A.Carrier :=
  tot A x + -∑ i ∈ Finset.range (n+1), x i

theorem tl_fs (A : AbGroup) (x : Nat → A.Carrier) (hx : Fs A x) : Fs A (tl A x) := by
  obtain ⟨N, hN⟩ := hx
  refine ⟨N, fun n hn => ?_⟩
  unfold tl
  rw [tot_eq A x (n+1) (fun m hm => hN m (by omega)), add_neg_cancel]

theorem tl_add (A : AbGroup) (x y : Nat → A.Carrier) (hx : Fs A x) (hy : Fs A y) (n : Nat) :
    tl A (fun i => x i + y i) n = tl A x n + tl A y n := by
  unfold tl
  rw [tot_add A x y hx hy, Finset.sum_add_distrib]; abel

theorem tl_map {A B : AbGroup} (f : AbHom A B) (x : Nat → A.Carrier) (hx : Fs A x) (n : Nat) :
    f.toFun (tl A x n) = tl B (fun i => f.toFun (x i)) n := by
  unfold tl
  rw [hadd, hneg, tot_map f x hx]
  exact congrArg (fun z => _ + -z) (map_sum (hom f) _ _)

theorem shs (A : AbGroup) (x y : Nat → A.Carrier) (h0 : y 0 = x 0) (hs : ∀ m, y (m+1) = x (m+1) + -x m) (n : Nat) :
    ∑ i ∈ Finset.range (n+1), y i = x n := by
  induction n with
  | zero => rw [Finset.sum_range_one, h0]
  | succ n ih => rw [Finset.sum_range_succ, ih, hs]; abel

theorem tots (A : AbGroup) (x y : Nat → A.Carrier) (h0 : y 0 = x 0) (hs : ∀ m, y (m+1) = x (m+1) + -x m)
    (hx : Fs A x) (hy : Fs A y) : tot A y = 0 := by
  obtain ⟨N, hN⟩ := hx
  obtain ⟨M, hM⟩ := hy
  rw [tot_eq A y (max N M + 1) (fun n hn => hM n (by omega)), shs A x y h0 hs]
  exact hN _ (by omega)

theorem tl_s (A : AbGroup) (x y : Nat → A.Carrier) (h0 : y 0 = x 0) (hs : ∀ m, y (m+1) = x (m+1) + -x m)
    (hx : Fs A x) (hy : Fs A y) (n : Nat) : tl A y n = -x n := by
  unfold tl
  rw [tots A x y h0 hs hx hy, shs A x y h0 hs, zero_add]

theorem s_tl0 (A : AbGroup) (x : Nat → A.Carrier) : tl A x 0 = tot A x + -x 0 := by
  unfold tl
  rw [Finset.sum_range_one]

theorem s_tl (A : AbGroup) (x : Nat → A.Carrier) (n : Nat) : tl A x (n+1) + -tl A x n = 0 + -x (n+1) := by
  unfold tl
  rw [Finset.sum_range_succ _ (n+1)]; abel

def e0 (A : AbGroup) (x : A.Carrier) (n : Nat) : A.Carrier := if n = 0 then x else 0
theorem e0_b (A : AbGroup) (x : A.Carrier) (n : Nat) (hn : 1 ≤ n) : e0 A x n = 0 := if_neg (by omega)
theorem e0_add (A : AbGroup) (x y : A.Carrier) (n : Nat) : e0 A (x + y) n = e0 A x n + e0 A y n := by
  unfold e0
  split_ifs <;> simp
theorem e0_map {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) (n : Nat) :
    f.toFun (e0 A x n) = e0 B (f.toFun x) n := by
  unfold e0
  split_ifs
  · rfl
  · exact hzero f
theorem tot_e0 (A : AbGroup) (x : A.Carrier) : tot A (e0 A x) = x := by
  rw [tot_eq A _ 1 (e0_b A x), Finset.sum_range_one]; rfl

theorem hocolimConst (X : ChainComplex) :
    Nonempty (ChainHomotopyEquiv (hocolim (constDirectTower X)) X) := by
  let C := coprodComplex (constDirectTower X).obj
  let S : ChainMap C X :=
    { f := fun k => ⟨fun x => tot (X.obj k) x.1, fun x y => tot_add (X.obj k) x.1 y.1 x.2 y.2⟩
      comm := fun k x => tot_map (X.d k) x.1 x.2 }
  let t : ChainMap C C :=
    { f := fun k => ⟨fun x => ⟨tl (X.obj k) x.1, tl_fs (X.obj k) x.1 x.2⟩,
        fun x y => Subtype.ext (funext fun n => tl_add (X.obj k) x.1 y.1 x.2 y.2 n)⟩
      comm := fun k x => Subtype.ext (funext fun n => tl_map (X.d k) x.1 x.2 n) }
  let e : ChainMap X C :=
    { f := fun k => ⟨fun x => ⟨e0 (X.obj k) x, 1, e0_b (X.obj k) x⟩,
        fun x y => Subtype.ext (funext fun n => e0_add (X.obj k) x y n)⟩
      comm := fun k x => Subtype.ext (funext fun n => e0_map (X.d k) x n) }
  let s := hocolimShiftMap (constDirectTower X)
  refine coneEquiv (C := C) s t S e ?_ ?_ ?_ ?_
  · exact fun k x => tots (X.obj k) x.1 ((s.f k).toFun x).1 rfl (fun _ => rfl) x.2 ((s.f k).toFun x).2
  · exact fun k x => tot_e0 (X.obj k) x
  · exact fun k x => Subtype.ext (funext fun n =>
      tl_s (X.obj k) x.1 ((s.f k).toFun x).1 rfl (fun _ => rfl) x.2 ((s.f k).toFun x).2 n)
  · intro k x
    refine Subtype.ext (funext fun n => ?_)
    cases n with
    | zero => exact s_tl0 (X.obj k) x.1
    | succ n => exact s_tl (X.obj k) x.1 n

theorem i_ss (k : Int) (h : k ≠ 0) : Subsingleton (intDeg0.obj k).Carrier := by
  change Subsingleton (AbGroup.Carrier (if k = 0 then intAb else zeroAb))
  rw [if_neg h]
  exact inferInstanceAs (Subsingleton Unit)

theorem h_ss (k : Int) (h : k ≠ 0) (h' : k - 1 ≠ 0) : Subsingleton ((holim timesTwoTower).obj k).Carrier := by
  have := i_ss k h
  have := i_ss (k-1) h'
  exact inferInstanceAs (Subsingleton ((Nat → (intDeg0.obj k).Carrier) × (Nat → (intDeg0.obj (k-1)).Carrier)))

theorem tt_d (y : (Nat → Int) × (Nat → (intDeg0.obj (0-1)).Carrier)) (n : Nat) :
    @Eq Int ((((holim timesTwoTower).d 0).toFun y : (Nat → (intDeg0.obj (0+1)).Carrier) × (Nat → (intDeg0.obj (0+1-1)).Carrier)).2 n)
      (-(y.1 n + -(y.1 (n+1) + y.1 (n+1)))) := by
  have c0 : ∀ u : (intDeg0.obj 0).Carrier, castDeg intDeg0 (Int.add_sub_cancel 0 1).symm
      (-(u + castDeg intDeg0 (Int.sub_add_cancel 0 1) (0 : (intDeg0.obj (0-1+1)).Carrier))) = -u := by
    intro u
    rw [cd_zero, add_zero]; rfl
  exact (dR timesTwoTower 0 y.1 y.2 n).trans (c0 _)

theorem pi0 (a : Nat → Int) (h : ∀ n, -(a n + -(a (n+1) + a (n+1))) = 0) (n : Nat) : a n = 0 := by
  have key2 : ∀ m n, a n = 2 ^ m * a (n+m) := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      have h1 : a (n+m) = 2 * a (n+(m+1)) := by
        have := h (n+m)
        change -(a (n+m) + -(a (n+(m+1)) + a (n+(m+1)))) = 0 at this
        omega
      rw [ih n, h1, pow_succ, mul_assoc]
  by_contra hne
  have hd : (2:Int) ^ (Int.natAbs (a n)) ∣ a n := ⟨_, key2 _ n⟩
  have := Int.natAbs_dvd_natAbs.mpr hd
  have h3 := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) this
  rw [Int.natAbs_pow] at h3
  exact absurd h3 (not_le.mpr (Nat.lt_two_pow_self))

theorem pi1 (y : Nat → Int) (key : ∀ n, -(y n + -(y (n+1) + y (n+1))) = if n % 2 = 0 then 1 else 0) : False := by
  have k1 : ∀ m, 3 * y (2*m) - 1 = 4 * (3 * y (2*(m+1)) - 1) := by
    intro m
    have h1 := key (2*m)
    have h2 := key (2*m+1)
    rw [if_pos (by omega)] at h1
    rw [if_neg (by omega)] at h2
    change _ = 4 * (3 * y (2*m+1+1) - 1)
    omega
  have k2 : ∀ m, 3 * y (2*0) - 1 = 4 ^ m * (3 * y (2*m) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [ih, k1 m, pow_succ, mul_assoc]
  have hne : 3 * y (2*0) - 1 ≠ 0 := by omega
  have hd : (4:Int) ^ (Int.natAbs (3 * y (2*0) - 1)) ∣ 3 * y (2*0) - 1 := ⟨_, k2 _⟩
  have := Int.natAbs_dvd_natAbs.mpr hd
  have h3 := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) this
  rw [Int.natAbs_pow] at h3
  exact absurd h3 (not_le.mpr (Nat.lt_pow_self (by decide)))

theorem tt0 : HasZeroH0 (holim timesTwoTower) := by
  intro z hz
  obtain ⟨a, b⟩ := z
  have h0 := pi0 a (fun n => (tt_d (a, b) n).symm.trans
    (congrArg (fun z : (Nat → (intDeg0.obj (0+1)).Carrier) × (Nat → (intDeg0.obj (0+1-1)).Carrier) => z.2 n) hz))
  refine ⟨0, ?_⟩
  rw [hzero, cd_zero]
  exact Prod.ext (funext fun n => (h0 n).symm) (funext fun n => (i_ss (0-1) (by decide)).elim _ _)

theorem tt1 : HasNonzeroH1 (holim timesTwoTower) := by
  let w : Nat → Int := fun n => if n % 2 = 0 then 1 else 0
  refine ⟨((0 : ((prodComplex timesTwoTower.obj).obj 1).Carrier), w), ?_, ?_⟩
  · exact (h_ss 2 (by decide) (by decide)).elim _ _
  · rintro ⟨y, b⟩ h
    exact pi1 y (fun n => (tt_d (y, b) n).symm.trans
      (congrArg (fun z : (Nat → (intDeg0.obj (0+1)).Carrier) × (Nat → (intDeg0.obj (0+1-1)).Carrier) => z.2 n) h))

def cfst {X Y : DirectTower} (U : DirectTowerMap X Y) (k : Int)
    (x : (coprodAb (fun n => (cone (U.u n)).obj k)).Carrier) : (coprodAb (fun n => (X.obj n).obj (k+1))).Carrier :=
  ⟨fun n => (x.1 n).1, x.2.imp fun _ h n hn => congrArg Prod.fst (h n hn)⟩
def csnd {X Y : DirectTower} (U : DirectTowerMap X Y) (k : Int)
    (x : (coprodAb (fun n => (cone (U.u n)).obj k)).Carrier) : (coprodAb (fun n => (Y.obj n).obj k)).Carrier :=
  ⟨fun n => (x.1 n).2, x.2.imp fun _ h n hn => congrArg Prod.snd (h n hn)⟩
def cpair {X Y : DirectTower} (U : DirectTowerMap X Y) (k : Int)
    (x : (coprodAb (fun n => (X.obj n).obj (k+1))).Carrier) (y : (coprodAb (fun n => (Y.obj n).obj k)).Carrier) :
    (coprodAb (fun n => (cone (U.u n)).obj k)).Carrier :=
  ⟨fun n => (x.1 n, y.1 n), by
    obtain ⟨N, hN⟩ := x.2
    obtain ⟨M, hM⟩ := y.2
    exact ⟨max N M, fun n hn => Prod.ext (hN n (le_trans (le_max_left _ _) hn)) (hM n (le_trans (le_max_right _ _) hn))⟩⟩

def idIso (X : ChainComplex) : ChainIso X X := ⟨ChainMap.id X, ChainMap.id X, fun _ _ => rfl, fun _ _ => rfl⟩

def eZ2 {X Y : DirectTower} (U : DirectTowerMap X Y) :
    ChainIso (hocolim (coneDirectTower U)) (cone (hocolimMap U)) := by
  refine mkIso
    { f := fun k => ⟨fun p => ((-cfst U (k+1) p.1, cfst U k p.2), (csnd U (k+1) p.1, csnd U k p.2)), fun p q => ?_⟩
      comm := fun k p => ?_ } (fun k p => (cpair U (k+1) (-p.1.1) p.2.1, cpair U k p.1.2 p.2.2)) ?_ ?_
  · exact Prod.ext (Prod.ext (neg_add (cfst U (k+1) p.1) (cfst U (k+1) q.1)) rfl) rfl
  · obtain ⟨x, y⟩ := p
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> refine Subtype.ext (funext fun n => ?_)
    · change -(-((X.obj n).d (k+1+1)).toFun (-(x.1 n).1)) = -(-(-((X.obj n).d (k+1+1)).toFun (x.1 n).1))
      rw [hneg]
    · cases n with
      | zero =>
        change -(-(x.1 0).1 + ((X.obj 0).d (k+1)).toFun (y.1 0).1) = (x.1 0).1 + -((X.obj 0).d (k+1)).toFun (y.1 0).1
        abel
      | succ n =>
        change -((-(x.1 (n+1)).1 + -((X.trans n).f (k+1+1)).toFun (-(x.1 n).1)) + ((X.obj (n+1)).d (k+1)).toFun (y.1 (n+1)).1) = ((x.1 (n+1)).1 + -((X.trans n).f (k+1+1)).toFun (x.1 n).1) + -((X.obj (n+1)).d (k+1)).toFun (y.1 (n+1)).1
        rw [hneg]; abel
    · change ((U.u n).f (k+1+1)).toFun (-(x.1 n).1) + -((Y.obj n).d (k+1)).toFun (x.1 n).2 = -(((U.u n).f (k+1+1)).toFun (x.1 n).1 + ((Y.obj n).d (k+1)).toFun (x.1 n).2)
      rw [hneg]; abel
    · cases n with
      | zero =>
        change ((U.u 0).f (k+1)).toFun (y.1 0).1 + ((x.1 0).2 + ((Y.obj 0).d k).toFun (y.1 0).2) = (x.1 0).2 + (((U.u 0).f (k+1)).toFun (y.1 0).1 + ((Y.obj 0).d k).toFun (y.1 0).2)
        abel
      | succ n =>
        change ((U.u (n+1)).f (k+1)).toFun (y.1 (n+1)).1 + (((x.1 (n+1)).2 + -((Y.trans n).f (k+1)).toFun (x.1 n).2) + ((Y.obj (n+1)).d k).toFun (y.1 (n+1)).2) = ((x.1 (n+1)).2 + -((Y.trans n).f (k+1)).toFun (x.1 n).2) + (((U.u (n+1)).f (k+1)).toFun (y.1 (n+1)).1 + ((Y.obj (n+1)).d k).toFun (y.1 (n+1)).2)
        abel
  · exact fun k p => Prod.ext (Subtype.ext (funext fun n => Prod.ext (neg_neg (p.1.1 n).1) rfl)) rfl
  · exact fun k p => Prod.ext (Prod.ext (neg_neg p.1.1) rfl) rfl

theorem neg_z (A : AbGroup) : A.neg A.zero = A.zero := neg_zero (G := A.Carrier)

def tri2 {X Y : DirectTower} (U : DirectTowerMap X Y) :
    TriangleIso (hocolimTowerTriangle U) (standardTriangle (hocolimMap U)) where
  eX := idIso _
  eY := idIso _
  eZ := eZ2 U
  comm_u := fun _ _ => rfl
  comm_v := fun k y => Prod.ext (Prod.ext (Subtype.ext (funext fun n => (neg_z _).symm)) rfl) rfl
  comm_w := fun k y => rfl

def eZ3 {X Y : InverseTower} (U : InverseTowerMap X Y) :
    ChainIso (holim (coneInverseTower U)) (cone (holimMap U)) := by
  refine mkIso
    { f := fun k => ⟨fun p => ((fun n => (p.1 n).1, fun n => castDeg (X.obj n) (by omega) (-(p.2 n).1)), (fun n => (p.1 n).2, fun n => (p.2 n).2)), fun p q => ?_⟩
      comm := fun k p => ?_ } (fun k p => (fun n => (p.1.1 n, p.2.1 n), fun n => (-castDeg (X.obj n) (by omega) (p.1.2 n), p.2.2 n))) ?_ ?_
  · refine Prod.ext (Prod.ext rfl (funext fun n => ?_)) rfl
    change castDeg (X.obj n) _ (-((p.2 n).1 + (q.2 n).1)) = castDeg (X.obj n) _ (-(p.2 n).1) + castDeg (X.obj n) _ (-(q.2 n).1)
    rw [neg_add, cd_add]
  · obtain ⟨x, y⟩ := p
    have L := dR (coneInverseTower U) k x y
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> refine funext fun n => ?_
    · rfl
    · refine (congrArg Neg.neg (dR X (k+1) _ _ n)).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => castDeg (X.obj n) (by omega) (-z))
        ((congrArg Prod.fst (L n)).trans (cc1 (U.u n) _ _ _ _))).symm
      change -castDeg (X.obj n) _ (-(((x n).1 + -((X.trans n).f (k+1)).toFun (x (n+1)).1) + castDeg (X.obj n) _ (((X.obj n).d (k+1-1)).toFun (castDeg (X.obj n) _ (-(y n).1))))) =
        castDeg (X.obj n) _ (-castDeg (X.obj n) _ (-(((x n).1 + -((X.trans n).f (k+1)).toFun (x (n+1)).1) + castDeg (X.obj n) _ (-((X.obj n).d (k-1+1)).toFun (y n).1))))
      simp only [cd_add, cd_neg, cd_trans, cd_d, hneg, neg_neg, neg_add]
    · rfl
    · change ((U.u n).f (k+1-1)).toFun (castDeg (X.obj n) _ (-(y n).1)) + (((holim Y).d k).toFun (fun n => (x n).2, fun n => (y n).2)).2 n = _
      refine (congrArg (_ + ·) (dR Y k _ _ n)).trans ?_
      refine Eq.trans ?_ ((congrArg Prod.snd (L n)).trans (cc2 (U.u n) _ _ _ _)).symm
      change ((U.u n).f (k+1-1)).toFun (castDeg (X.obj n) _ (-(y n).1)) + castDeg (Y.obj n) _ (-(((x n).2 + -((Y.trans n).f k).toFun (x (n+1)).2) + castDeg (Y.obj n) _ (((Y.obj n).d (k-1)).toFun (y n).2))) =
        castDeg (Y.obj n) _ (-(((x n).2 + -((Y.trans n).f k).toFun (x (n+1)).2) + castDeg (Y.obj n) _ (((U.u n).f (k-1+1)).toFun (y n).1 + ((Y.obj n).d (k-1)).toFun (y n).2)))
      simp only [cd_add, cd_neg, cd_trans, cd_f, hneg, neg_neg, neg_add]
      abel
  · refine fun k p => Prod.ext rfl (funext fun n => Prod.ext ?_ rfl)
    change -castDeg (X.obj n) _ (castDeg (X.obj n) _ (-(p.2 n).1)) = (p.2 n).1
    simp only [cd_neg, cd_trans, neg_neg, cd_rfl]
  · refine fun k p => Prod.ext (Prod.ext rfl (funext fun n => ?_)) rfl
    change castDeg (X.obj n) _ (-(-castDeg (X.obj n) _ (p.1.2 n))) = p.1.2 n
    simp only [cd_trans, neg_neg, cd_rfl]

def tri3 {X Y : InverseTower} (U : InverseTowerMap X Y) :
    TriangleIso (holimTowerTriangle U) (standardTriangle (holimMap U)) where
  eX := idIso _
  eY := idIso _
  eZ := eZ3 U
  comm_u := fun _ _ => rfl
  comm_v := fun k y => by
    refine Prod.ext (Prod.ext rfl (funext fun n => ?_)) rfl
    change (0 : ((X.obj n).obj (k+1-1)).Carrier) = castDeg (X.obj n) _ (-(0 : ((X.obj n).obj (k-1+1)).Carrier))
    rw [neg_zero, cd_zero]
  comm_w := fun k y => rfl

end OMA.S_mo_110360.P

theorem OMA.solution : type_of% @OMA.S_mo_110360.main := by
  refine ⟨fun f g α β hsq => ⟨OMA.S_mo_110360.P.part1a f g α β hsq, OMA.S_mo_110360.P.part1b f g α β hsq⟩,
    ⟨fun U => ⟨⟨OMA.S_mo_110360.P.tri2 U⟩, _, _, _, ⟨OMA.S_mo_110360.P.tri2 U⟩⟩, OMA.S_mo_110360.P.hocolimConst⟩,
    ⟨fun U => ⟨⟨OMA.S_mo_110360.P.tri3 U⟩, _, _, _, ⟨OMA.S_mo_110360.P.tri3 U⟩⟩, OMA.S_mo_110360.P.holimConst,
      OMA.S_mo_110360.P.tt0, OMA.S_mo_110360.P.tt1⟩⟩
