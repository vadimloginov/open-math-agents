import OMAStatements.S_mo_109309
import Mathlib

-- Problem: mo-109309
-- Upstream: https://mathoverflow.net/questions/109309
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_109309
open OMA.S_mo_109309
noncomputable section

instance (R : RingData) : Ring R.A :=
  letI : Add R.A := ⟨R.add⟩
  letI : Mul R.A := ⟨R.mul⟩
  letI : Neg R.A := ⟨R.neg⟩
  letI : Zero R.A := ⟨R.zero⟩
  letI : One R.A := ⟨R.one⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.one_mul R.mul_one R.left_distrib R.right_distrib

variable {R : RingData}

def proj (P : FGProj R) : (Fin P.n → R.A) →ₗ[R.A] (Fin P.n → R.A) where
  toFun := P.p
  map_add' := P.p_add
  map_smul' := P.p_smul

def V (P : FGProj R) : Submodule R.A (Fin P.n → R.A) where
  carrier := {x | P.p x = x}
  zero_mem' := map_zero (proj P)
  add_mem' {x y} hx hy := (P.p_add x y).trans (congrArg₂ (vecAdd R) hx hy)
  smul_mem' r x hx := (P.p_smul r x).trans (congrArg (vecSmul R r) hx)

def pr (P : FGProj R) := (proj P).codRestrict (V P) P.p_idem

theorem fix {P : FGProj R} (x : V P) : P.p x = x.val := x.property

def free (R : RingData) (n : ℕ) : V (fgFree R n) ≃ₗ[R.A] (Fin n → R.A) where
  toFun x := x.val
  invFun x := ⟨x, rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {P Q T : FGProj R}

def mkIso (e : V P ≃ₗ[R.A] V Q) : FGProjIso R P Q where
  toFun x := (e (pr P x)).val
  invFun x := (e.symm (pr Q x)).val
  to_add x y := by
    change (e (pr P (x + y))).val = ↑(e (pr P x) + e (pr P y))
    rw [map_add, map_add]
  inv_add x y := by
    change (e.symm (pr Q (x + y))).val = ↑(e.symm (pr Q x) + e.symm (pr Q y))
    rw [map_add, map_add]
  to_smul r x := by
    change (e (pr P (r • x))).val = ↑(r • e (pr P x))
    rw [map_smul, map_smul]
  inv_smul r x := by
    change (e.symm (pr Q (r • x))).val = ↑(r • e.symm (pr Q x))
    rw [map_smul, map_smul]
  to_im _ := fix _
  inv_im _ := fix _
  left_inv x := by
    have h : ∀ {A : FGProj R} (z : V A), pr A z.val = z := fun z => Subtype.ext (fix z)
    change (e.symm (pr Q (e (pr P (pr P x).val)).val)).val = _
    rw [h, h, e.symm_apply_apply]
    rfl
  right_inv x := by
    have h : ∀ {A : FGProj R} (z : V A), pr A z.val = z := fun z => Subtype.ext (fix z)
    change (e (pr P (e.symm (pr Q (pr Q x).val)).val)).val = _
    rw [h, h, e.apply_symm_apply]
    rfl

def fromIso (e : FGProjIso R P Q) : V P ≃ₗ[R.A] V Q where
  toFun x := ⟨e.toFun x, by change Q.p _ = _; simpa only [fix] using e.to_im x.val⟩
  invFun x := ⟨e.invFun x, by change P.p _ = _; simpa only [fix] using e.inv_im x.val⟩
  left_inv x := Subtype.ext (by simpa only [fix] using e.left_inv x.val)
  right_inv x := Subtype.ext (by simpa only [fix] using e.right_inv x.val)
  map_add' x y := Subtype.ext (e.to_add _ _)
  map_smul' r x := Subtype.ext (e.to_smul _ _)

theorem vl {α : Type} {m n} (x : Fin m → α) (y : Fin n → α) :
    vecLeft (vecConcat x y) = x := by
  funext i
  simp [vecLeft, vecConcat, i.isLt]

theorem vr {α : Type} {m n} (x : Fin m → α) (y : Fin n → α) :
    vecRight (vecConcat x y) = y := by
  funext i
  simp [vecRight, vecConcat]

theorem vc {α : Type} {m n} (v : Fin (m+n) → α) :
    vecConcat (vecLeft (m := m) v) (vecRight (m := m) v) = v := by
  funext i
  dsimp [vecConcat, vecLeft, vecRight]
  split
  · rfl
  · congr 1
    exact Fin.ext (by dsimp; omega)

def pair (P Q : FGProj R) : V (P.oplus Q) ≃ₗ[R.A] V P × V Q where
  toFun x := (⟨vecLeft x.val, by
    have h := congrArg (vecLeft (m := P.n) (n := Q.n)) (fix x)
    exact (vl _ _).symm.trans h⟩, ⟨vecRight x.val, by
    have h := congrArg (vecRight (m := P.n) (n := Q.n)) (fix x)
    exact (vr _ _).symm.trans h⟩)
  invFun x := ⟨vecConcat x.1.val x.2.val, by
    change vecConcat (P.p (vecLeft _)) (Q.p (vecRight _)) = _
    rw [vl, vr, fix, fix]⟩
  left_inv x := Subtype.ext (vc (m := P.n) (n := Q.n) x.val)
  right_inv x := Prod.ext (Subtype.ext (vl _ _)) (Subtype.ext (vr _ _))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def E (P Q : FGProj R) := Nonempty (V P ≃ₗ[R.A] V Q)

theorem refl (P : FGProj R) : E P P := ⟨LinearEquiv.refl _ _⟩
theorem rev (h : E P Q) : E Q P := h.map LinearEquiv.symm
theorem tr (h : E P Q) (g : E Q T) : E P T := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := g
  exact ⟨e.trans f⟩

theorem plus {A B : FGProj R} (h : E P Q) (g : E A B) :
    E (P.oplus A) (Q.oplus B) := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := g
  exact ⟨(pair P A).trans ((e.prodCongr f).trans (pair Q B).symm)⟩

theorem swap (P Q : FGProj R) : E (P.oplus Q) (Q.oplus P) :=
  ⟨(pair P Q).trans ((LinearEquiv.prodComm _ _ _).trans (pair Q P).symm)⟩

theorem assoc (P Q T : FGProj R) : E ((P.oplus Q).oplus T) (P.oplus (Q.oplus T)) :=
  ⟨(pair _ T).trans (((pair P Q).prodCongr (LinearEquiv.refl _ _)).trans
    ((LinearEquiv.prodAssoc _ _ _ _).trans
      (((LinearEquiv.refl _ _).prodCongr (pair Q T).symm).trans (pair P _).symm)))⟩

theorem unitR (P : FGProj R) : E (P.oplus (fgFree R 0)) P :=
  ⟨(pair P _).trans (((LinearEquiv.refl _ _).prodCongr (free R 0)).trans
    LinearEquiv.prodUnique)⟩

theorem unitL (P : FGProj R) : E ((fgFree R 0).oplus P) P :=
  tr (swap _ _) (unitR P)

theorem fsum (R : RingData) (m n : ℕ) :
    (fgFree R m).oplus (fgFree R n) = fgFree R (m+n) := by
  have h : (fun v : Fin (m+n) → R.A =>
      vecConcat (vecLeft (m := m) v) (vecRight (m := m) v)) = id :=
    funext fun v => vc v
  unfold FGProj.oplus fgFree
  dsimp only
  congr 1

theorem merge (P : FGProj R) (m n : ℕ) :
    E ((P.oplus (fgFree R m)).oplus (fgFree R n)) (P.oplus (fgFree R (m+n))) := by
  rw [← fsum]
  exact assoc _ _ _

def SF (P : FGProj R) := ∃ m n, E (P.oplus (fgFree R m)) (fgFree R n)

theorem transport (h : K0TildeRel R P Q) (g : SF Q) : SF P := by
  obtain ⟨a,b,⟨e⟩⟩ := h
  obtain ⟨c,d,f⟩ := g
  refine ⟨a+c,d+b,tr (rev (merge P a c)) (tr (plus ⟨fromIso e⟩ (refl _)) ?_)⟩
  apply tr (merge Q b c)
  rw [Nat.add_comm b c, ← fsum R d b]
  exact tr (rev (merge Q c b)) (plus f (refl _))

theorem st (P : FGProj R) : k0TildeClass R P = k0TildeZero R ↔ SF P := by
  constructor
  · intro h
    let F : K0Tilde R → Prop := Quot.lift SF (by
      intro A B g
      apply propext
      constructor
      · apply transport
        obtain ⟨m,n,⟨e⟩⟩ := g
        exact ⟨n,m,⟨mkIso (fromIso e).symm⟩⟩
      · exact transport g)
    change F (k0TildeClass R P)
    rw [h]
    exact show SF (fgFree R 0) from ⟨0,0,unitR _⟩
  · rintro ⟨m,n,g⟩
    exact Quot.sound (show K0TildeRel R P (fgFree R 0) from
      ⟨m,n,(tr g (rev (unitL _))).map mkIso⟩)

theorem vanish (h : E P (fgFree R n)) : k0TildeClass R P = k0TildeZero R :=
  (st P).mpr ⟨0,n,tr (unitR _) h⟩

theorem kEq {A B : FGProj R} (h : E P A) (g : E Q B) :
    Quot.mk (K0Rel R) (P,Q) = Quot.mk (K0Rel R) (A,B) :=
  Quot.sound (show K0Rel R (P,Q) (A,B) from ⟨0,(plus (plus h (rev g)) (refl _)).map mkIso⟩)

theorem cancel (h : E P Q) : Quot.mk (K0Rel R) (P,Q) = k0Zero R :=
  Quot.sound (show K0Rel R (P,Q) (fgFree R 0,fgFree R 0) from
    ⟨0,(plus (tr (unitR _) (tr h (rev (unitL _)))) (refl _)).map mkIso⟩)

theorem cp (P : FGProj R) (x : Fin P.n → R.A) :
    P.compl.p x = x - proj P x := by
  rw [sub_eq_add_neg]
  rfl

theorem pc (P : FGProj R) (x : Fin P.n → R.A) : P.p (P.compl.p x) = 0 := by
  change proj P (P.compl.p x) = 0
  rw [cp, map_sub, show proj P (proj P x) = proj P x from P.p_idem x, sub_self]

theorem cp' (P : FGProj R) (x : Fin P.n → R.A) : P.compl.p (P.p x) = 0 := by
  rw [cp, show proj P (P.p x) = P.p x from P.p_idem x, sub_self]
  rfl

def splitE (P : FGProj R) : (V P × V P.compl) ≃ₗ[R.A] (Fin P.n → R.A) where
  toFun x := @Add.add (Fin P.n → R.A) _ x.1.val x.2.val
  invFun x := (pr P x, pr P.compl x)
  map_add' x y := add_add_add_comm _ _ _ _
  map_smul' r x := (smul_add r x.1.val (x.2.val : Fin P.n → R.A)).symm
  left_inv x := by
    have h : P.p x.2.val = 0 := (congrArg P.p (fix x.2)).symm.trans (pc P _)
    have g : P.compl.p x.1.val = 0 := (congrArg P.compl.p (fix x.1)).symm.trans (cp' P _)
    apply Prod.ext
    · apply Subtype.ext
      exact (map_add (proj P) x.1.val x.2.val).trans
        ((congrArg₂ (· + ·) (show proj P x.1.val = x.1.val from fix x.1)
          (show proj P x.2.val = 0 from h)).trans (add_zero _))
    · apply Subtype.ext
      exact (map_add (proj P.compl) x.1.val x.2.val).trans
        ((congrArg₂ (· + ·) (show proj P.compl x.1.val = 0 from g)
          (show proj P.compl x.2.val = x.2.val from fix x.2)).trans (zero_add _))
  right_inv x := by
    exact (congrArg (fun y : Fin P.n → R.A => proj P x + y) (cp P x)).trans
      ((add_comm _ _).trans (sub_add_cancel _ _))

theorem complement (P : FGProj R) : E (P.oplus P.compl) (fgFree R P.n) :=
  ⟨(pair _ _).trans ((splitE P).trans (free R _).symm)⟩

theorem shuffle (A B C D : FGProj R) :
    E ((A.oplus B).oplus (C.oplus D)) ((A.oplus C).oplus (B.oplus D)) :=
  tr (assoc _ _ _) (tr (plus (refl A)
    (tr (rev (assoc B C D)) (tr (plus (swap B C) (refl D)) (assoc C B D))))
      (rev (assoc _ _ _)))

theorem additive (xs ys : List (FGProj R)) :
    E (altPair (oplusTerms xs ys)).1 ((altPair xs).1.oplus (altPair ys).1) ∧
    E (altPair (oplusTerms xs ys)).2 ((altPair xs).2.oplus (altPair ys).2) := by
  induction xs generalizing ys with
  | nil => exact ⟨rev (unitL _), rev (unitL _)⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨rev (unitR _), rev (unitR _)⟩
    | cons y ys =>
      obtain ⟨a,b⟩ := ih ys
      exact ⟨tr (plus (refl (x.oplus y)) b) (shuffle _ _ _ _), a⟩

theorem shift (xs : List (FGProj R)) :
    E ((altPair xs).1.oplus (altPair (shiftTerms xs)).1)
      ((altPair xs).2.oplus (altPair (shiftTerms xs)).2) :=
  tr (plus (refl (altPair xs).1) (unitL (altPair xs).2)) (swap _ _)

theorem freeTerms (xs : List (FGProj R)) (h : ∀ P ∈ xs, P = fgFree R P.n) :
    (∃ n, (altPair xs).1 = fgFree R n) ∧ (∃ n, (altPair xs).2 = fgFree R n) := by
  induction xs with
  | nil => exact ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨a,⟨n,b⟩⟩ := ih (fun P hp => h P (List.mem_cons_of_mem _ hp))
    refine ⟨⟨x.n+n,?_⟩,a⟩
    change x.oplus (altPair xs).2 = _
    rw [b, ← fsum]
    exact congrArg (fun z => z.oplus (fgFree R n)) (h x (by simp))

theorem two (P : FGProj ringZ2) : ∃ n, Nonempty (FGProjIso ringZ2 P (fgFree ringZ2 n)) := by
  let L : (Fin P.n → ZMod 2) →ₗ[ZMod 2] (Fin P.n → ZMod 2) :=
    { toFun := P.p
      map_add' := P.p_add
      map_smul' := P.p_smul }
  let W := LinearMap.range L
  let e := (Module.finBasis (ZMod 2) W).equivFun
  let f := e.toLinearMap.comp L.rangeRestrict
  let g := W.subtype.comp e.symm.toLinearMap
  have fixed (v : W) : L v.val = v.val := by
    obtain ⟨x,h⟩ := v.property
    rw [← h]
    exact P.p_idem x
  have gf (x) : g (f x) = L x := by
    change (e.symm (e (L.rangeRestrict x))).val = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨_,⟨⟨f,g, f.map_add, f.map_smul, g.map_add, g.map_smul,
    fun _ => rfl, fun y => fixed (e.symm y), fun x => (gf (L x)).trans (P.p_idem x), ?_⟩⟩⟩
  intro y
  change e (L.rangeRestrict (e.symm y).val) = y
  rw [show L.rangeRestrict (e.symm y).val = e.symm y from Subtype.ext (fixed _)]
  exact e.apply_symm_apply y

def bv (b : Bool) : Fin 6 := if b then 3 else 0
def vb (a : Fin 6) : Bool := decide (a = 3)
def times3 (a : Fin 6) : Fin 6 := ringZ6.mul ⟨3, by decide⟩ a

def six : V projZ6_3 ≃ Bool where
  toFun x := vb (x.val (0 : Fin 1))
  invFun b := ⟨fun _ => bv b, by
    change projZ6_3.p _ = _
    funext i
    exact (show ∀ c, times3 (bv c) = bv c by decide) b⟩
  right_inv b := (show ∀ c, vb (bv c) = c by decide) b
  left_inv x := by
    apply Subtype.ext
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst i
    have h : ∀ a : Fin 6, times3 a = a → bv (vb a) = a := by decide
    exact h _ (congrFun (fix x) (0 : Fin 1))

theorem six_ne : k0TildeClass ringZ6 projZ6_3 ≠ k0TildeZero ringZ6 := by
  intro h
  obtain ⟨m,n,⟨e⟩⟩ := (st _).mp h
  have g := Nat.card_congr (((pair _ _).symm.trans (e.trans (free ringZ6 n))).toEquiv)
  have f (k : ℕ) : Nat.card (V (fgFree ringZ6 k)) = 6^k := by
    rw [Nat.card_congr (free ringZ6 k).toEquiv]
    change Nat.card (Fin k → Fin 6) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  rw [Nat.card_prod, Nat.card_congr six, f, show Nat.card Bool = 2 by simp] at g
  change 2 * 6^m = Nat.card (Fin n → Fin 6) at g
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin] at g
  rcases le_or_gt n m with hn | hn
  · have := Nat.pow_le_pow_right (by decide : 0 < 6) hn
    have hp : 0 < 6^m := Nat.pow_pos (by decide)
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 6) hn
    rw [pow_succ] at this
    have hp : 0 < 6^m := Nat.pow_pos (by decide)
    omega

theorem freeVan (C : ProjComplex R) (h : IsFreeComplex C) :
    wallObstructionTilde C.terms = k0TildeZero R := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := freeTerms C.terms h
  let A := (altPair C.terms).1
  let B := (altPair C.terms).2
  change k0TildeClass R (A.oplus B.compl) = _
  apply (st _).mpr
  refine ⟨b,a+B.n,tr (assoc _ _ _) ?_⟩
  have g : E (B.compl.oplus (fgFree R b)) (fgFree R B.n) := by
    rw [← hb]
    exact tr (swap _ _) (complement B)
  rw [← fsum]
  exact plus (show E A (fgFree R a) by rw [show A = _ from ha]; exact refl _) g

theorem inverse {H : HCat} {K X Y : H.Obj} {e : Idempotent H K}
    (a : Splitting e X) (b : Splitting e Y) :
    H.comp (H.comp a.retr b.sect) (H.comp b.retr a.sect) = H.id X := by
  rw [← H.comp_assoc, H.comp_assoc b.sect, b.sect_retr, ← a.sect_retr,
    ← H.comp_assoc, a.retr_sect, H.comp_id, a.retr_sect]

end
end OMA.Aux_mo_109309

open OMA.S_mo_109309 OMA.Aux_mo_109309

theorem OMA.solution : type_of% @OMA.S_mo_109309.main := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨fun _ => freeVan,?_,?_⟩,⟨?_,?_⟩,?_,two,?_,six_ne⟩
  · intro H X Y e
    exact ⟨⟨⟨e.toFun,e.invFun,e.left_inv⟩⟩,⟨⟨e.invFun,e.toFun,e.right_inv⟩⟩⟩
  · intro H X
    exact ⟨⟨H.id X,H.id X,H.id_comp _⟩⟩
  · intro H X Y Z a b
    refine ⟨⟨H.comp b.sect a.sect,H.comp a.retr b.retr,?_⟩⟩
    rw [← H.comp_assoc, H.comp_assoc b.retr, b.retr_sect, H.id_comp, a.retr_sect]
  · intro H X K d
    refine ⟨⟨_,?_⟩,rfl⟩
    rw [← H.comp_assoc, H.comp_assoc d.retr, d.retr_sect, H.id_comp]
  · intro H K X Y e a b
    exact ⟨⟨H.comp b.retr a.sect,H.comp a.retr b.sect,inverse a b,inverse b a⟩⟩
  · intro R xs ys
    exact kEq (additive xs ys).1 (additive xs ys).2
  · intro R xs
    exact cancel (shift xs)
  · intro R C
    obtain ⟨a,b⟩ := additive C.terms (shiftTerms C.terms)
    have h := tr a (tr (shift C.terms) (rev b))
    exact ⟨cancel h,vanish (tr (plus h (refl _)) (complement _))⟩
  · intro R P
    refine ⟨(complement P).map mkIso, pc P, cp' P, ?_, ?_⟩
    · intro x
      constructor
      · intro h
        refine ⟨x,?_⟩
        rw [cp, show proj P x = 0 from h, sub_zero]
      · rintro ⟨y,rfl⟩
        exact pc P y
    · intro x
      constructor
      · intro h
        refine ⟨x,?_⟩
        have g := (cp P x).symm.trans (show P.compl.p x = 0 from h)
        exact (sub_eq_zero.mp g).symm
      · rintro ⟨y,rfl⟩
        exact cp' P y
  · intro R P
    rw [st]
    constructor
    · rintro ⟨m,n,e⟩
      exact ⟨m,n,e.map mkIso⟩
    · rintro ⟨m,n,⟨e⟩⟩
      exact ⟨m,n,⟨fromIso e⟩⟩
  · refine Quot.ind ?_
    intro P
    obtain ⟨n,⟨e⟩⟩ := two P
    exact vanish ⟨fromIso e⟩
