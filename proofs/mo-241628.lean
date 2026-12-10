import OMAStatements.S_mo_241628
import Mathlib

-- Problem: mo-241628
-- Upstream: https://mathoverflow.net/questions/241628
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_241628
open OMA.S_mo_241628
open Matrix

local instance evenAdd (R : SuperCommRing) : AddCommGroup R.E0 where
  add := R.add0
  zero := R.zero0
  neg := R.neg0
  add_assoc := R.add0_assoc
  add_comm := R.add0_comm
  zero_add := R.zero0_add
  add_zero a := (R.add0_comm _ _).trans (R.zero0_add a)
  neg_add_cancel := R.add0_left_neg
  nsmul := @nsmulRec R.E0 ⟨R.zero0⟩ ⟨R.add0⟩
  zsmul := @zsmulRec R.E0 ⟨R.zero0⟩ ⟨R.add0⟩ ⟨R.neg0⟩ (@nsmulRec R.E0 ⟨R.zero0⟩ ⟨R.add0⟩)

local instance oddAdd (R : SuperCommRing) : AddCommGroup R.E1 where
  add := R.add1
  zero := R.zero1
  neg := R.neg1
  add_assoc := R.add1_assoc
  add_comm := R.add1_comm
  zero_add := R.zero1_add
  add_zero a := (R.add1_comm _ _).trans (R.zero1_add a)
  neg_add_cancel := R.add1_left_neg
  nsmul := @nsmulRec R.E1 ⟨R.zero1⟩ ⟨R.add1⟩
  zsmul := @zsmulRec R.E1 ⟨R.zero1⟩ ⟨R.add1⟩ ⟨R.neg1⟩ (@nsmulRec R.E1 ⟨R.zero1⟩ ⟨R.add1⟩)

variable (R : SuperCommRing)

lemma eDist (a b c : R.E0) : R.mul00 a (b+c) = R.mul00 a b + R.mul00 a c := R.mul00_add _ _ _
lemma eDist' (a b c : R.E0) : R.mul00 (a+b) c = R.mul00 a c + R.mul00 b c := by
  rw [R.mul00_comm (a+b), eDist, R.mul00_comm c a, R.mul00_comm c b]
lemma eZero (a : R.E0) : R.mul00 a 0 = 0 := by
  have h := eDist R a 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
lemma eZero' (a : R.E0) : R.mul00 0 a = 0 := (R.mul00_comm _ _).trans (eZero R a)
lemma eoDist (a : R.E0) (x y : R.E1) : R.mul01 a (x+y) = R.mul01 a x + R.mul01 a y := R.mul01_add1 _ _ _
lemma eoDist' (a b : R.E0) (x : R.E1) : R.mul01 (a+b) x = R.mul01 a x + R.mul01 b x := R.mul01_add0 _ _ _
lemma eoZero (a : R.E0) : R.mul01 a 0 = 0 := by
  have h := eoDist R a 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
lemma eoZero' (x : R.E1) : R.mul01 0 x = 0 := by
  have h := eoDist' R 0 0 x
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
lemma ooDist (x y z : R.E1) : R.mul11 x (y+z) = R.mul11 x y + R.mul11 x z := R.mul11_add_right _ _ _
lemma ooDist' (x y z : R.E1) : R.mul11 (x+y) z = R.mul11 x z + R.mul11 y z := R.mul11_add_left _ _ _
lemma ooZero (x : R.E1) : R.mul11 x 0 = 0 := by
  have h := ooDist R x 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
lemma ooZero' (x : R.E1) : R.mul11 0 x = 0 := by
  have h := ooDist' R 0 0 x
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
lemma eNeg (a b : R.E0) : R.mul00 a (-b) = -R.mul00 a b := by
  apply eq_neg_of_add_eq_zero_left
  rw [← eDist, neg_add_cancel, eZero]
lemma ooComm (x y : R.E1) : R.mul11 x y = -R.mul11 y x := R.mul11_anticomm _ _
lemma ooScalar (a : R.E0) (x y : R.E1) : R.mul11 x (R.mul01 a y) = R.mul00 a (R.mul11 x y) := by
  rw [ooComm R x, ← R.mul00_mul11, ooComm R y x, eNeg, neg_neg]

structure Total (R : SuperCommRing) where
  e : R.E0
  o : R.E1

local instance totalAdd : Add (Total R) := ⟨fun a b => ⟨a.e+b.e, a.o+b.o⟩⟩
local instance totalZero : Zero (Total R) := ⟨⟨0,0⟩⟩
local instance totalNeg : Neg (Total R) := ⟨fun a => ⟨-a.e,-a.o⟩⟩
local instance totalOne : One (Total R) := ⟨⟨R.one0,0⟩⟩
local instance totalMul : Mul (Total R) := ⟨fun a b =>
  ⟨R.mul00 a.e b.e + R.mul11 a.o b.o, R.mul01 a.e b.o + R.mul01 b.e a.o⟩⟩

lemma totalExt {a b : Total R} (he : a.e=b.e) (ho : a.o=b.o) : a=b := by
  cases a; cases b; simp_all

local instance totalRing : Ring (Total R) :=
  Ring.ofMinimalAxioms
    (by intro a b c; apply totalExt R <;> exact add_assoc _ _ _)
    (by intro a; apply totalExt R <;> exact zero_add _)
    (by intro a; apply totalExt R <;> exact neg_add_cancel _)
    (by
      intro a b c
      apply totalExt R
      · change R.mul00 (R.mul00 a.e b.e + R.mul11 a.o b.o) c.e +
          R.mul11 (R.mul01 a.e b.o + R.mul01 b.e a.o) c.o =
          R.mul00 a.e (R.mul00 b.e c.e + R.mul11 b.o c.o) +
          R.mul11 a.o (R.mul01 b.e c.o + R.mul01 c.e b.o)
        rw [eDist', eDist, ooDist', ooDist, R.mul00_assoc, R.mul00_comm (R.mul11 a.o b.o),
          ← R.mul00_mul11, ← R.mul00_mul11, ooScalar, ooScalar]
        abel
      · change R.mul01 (R.mul00 a.e b.e + R.mul11 a.o b.o) c.o +
          R.mul01 c.e (R.mul01 a.e b.o + R.mul01 b.e a.o) =
          R.mul01 a.e (R.mul01 b.e c.o + R.mul01 c.e b.o) +
          R.mul01 (R.mul00 b.e c.e + R.mul11 b.o c.o) a.o
        rw [eoDist', eoDist, eoDist, eoDist', R.mul01_assoc, R.mul00_comm b.e c.e,
          R.mul01_assoc, ← R.mul01_assoc c.e a.e, R.mul00_comm c.e a.e, R.mul01_assoc,
          R.mul10_mul11, R.mul10_eq]
        abel)
    (by
      intro a; apply totalExt R
      · change R.mul00 R.one0 a.e + R.mul11 0 a.o = a.e
        rw [R.one0_mul00, ooZero', add_zero]
      · change R.mul01 R.one0 a.o + R.mul01 a.e 0 = a.o
        rw [R.one0_mul01, eoZero, add_zero])
    (by
      intro a; apply totalExt R
      · change R.mul00 a.e R.one0 + R.mul11 a.o 0 = a.e
        rw [R.mul00_comm, R.one0_mul00, ooZero, add_zero]
      · change R.mul01 a.e 0 + R.mul01 R.one0 a.o = a.o
        rw [R.one0_mul01, eoZero, zero_add])
    (by
      intro a b c; apply totalExt R
      · change R.mul00 a.e (b.e+c.e) + R.mul11 a.o (b.o+c.o) = _
        change _ = (R.mul00 a.e b.e+R.mul11 a.o b.o)+(R.mul00 a.e c.e+R.mul11 a.o c.o)
        rw [eDist, ooDist]; abel
      · change R.mul01 a.e (b.o+c.o) + R.mul01 (b.e+c.e) a.o =
          (R.mul01 a.e b.o+R.mul01 b.e a.o)+(R.mul01 a.e c.o+R.mul01 c.e a.o)
        rw [eoDist, eoDist']; abel)
    (by
      intro a b c; apply totalExt R
      · change R.mul00 (a.e+b.e) c.e + R.mul11 (a.o+b.o) c.o =
          (R.mul00 a.e c.e+R.mul11 a.o c.o)+(R.mul00 b.e c.e+R.mul11 b.o c.o)
        rw [eDist', ooDist']; abel
      · change R.mul01 (a.e+b.e) c.o + R.mul01 c.e (a.o+b.o) =
          (R.mul01 a.e c.o+R.mul01 c.e a.o)+(R.mul01 b.e c.o+R.mul01 c.e b.o)
        rw [eoDist', eoDist]; abel)


def ev (a : R.E0) : Total R := ⟨a,0⟩
def od (x : R.E1) : Total R := ⟨0,x⟩

lemma ev_inj : Function.Injective (ev R) := fun _ _ h => congrArg Total.e h
lemma od_inj : Function.Injective (od R) := fun _ _ h => congrArg Total.o h
lemma ev_zero : ev R R.zero0 = 0 := rfl
lemma od_zero : od R R.zero1 = 0 := rfl
lemma ev_one : ev R R.one0 = 1 := rfl
lemma ev_add (a b : R.E0) : ev R (R.add0 a b) = ev R a + ev R b := by
  apply totalExt R
  · rfl
  · exact (zero_add 0).symm
lemma od_add (a b : R.E1) : od R (R.add1 a b) = od R a + od R b := by
  apply totalExt R
  · exact (zero_add 0).symm
  · rfl
lemma ev_neg (a : R.E0) : ev R (R.neg0 a) = -ev R a := by
  apply totalExt R
  · rfl
  · exact neg_zero.symm
lemma od_neg (a : R.E1) : od R (R.neg1 a) = -od R a := by
  apply totalExt R
  · exact neg_zero.symm
  · rfl
lemma ev_ev (a b : R.E0) : ev R (R.mul00 a b) = ev R a * ev R b := by
  apply totalExt R
  · change _ = R.mul00 a b + R.mul11 0 0
    rw [ooZero, add_zero]; rfl
  · change _ = R.mul01 a 0 + R.mul01 b 0
    rw [eoZero, eoZero, add_zero]; rfl
lemma ev_od (a : R.E0) (x : R.E1) : od R (R.mul01 a x) = ev R a * od R x := by
  apply totalExt R
  · change _ = R.mul00 a 0 + R.mul11 0 x
    rw [eZero, ooZero', add_zero]; rfl
  · change _ = R.mul01 a x + R.mul01 0 0
    rw [eoZero, add_zero]; rfl
lemma od_ev (x : R.E1) (a : R.E0) : od R (R.mul10 x a) = od R x * ev R a := by
  apply totalExt R
  · change _ = R.mul00 0 a + R.mul11 x 0
    rw [eZero', ooZero, add_zero]; rfl
  · change R.mul10 x a = R.mul01 0 0 + R.mul01 a x
    rw [eoZero, zero_add, R.mul10_eq]
lemma od_od (x y : R.E1) : ev R (R.mul11 x y) = od R x * od R y := by
  apply totalExt R
  · change _ = R.mul00 0 0 + R.mul11 x y
    rw [eZero, zero_add]; rfl
  · change _ = R.mul01 0 y + R.mul01 0 x
    rw [eoZero', eoZero', add_zero]; rfl

lemma sumMap {α β : Type} [AddCommMonoid β] (z : α) (add : α → α → α)
    (f : α → β) (hz : f z = 0) (ha : ∀ a b, f (add a b) = f a + f b)
    (n : Nat) (g : Fin n → α) : f (sumFin z add n g) = ∑ i, f (g i) := by
  induction n with
  | zero => simp [sumFin, hz]
  | succ n ih => rw [sumFin, ha, ih, Fin.sum_univ_castSucc]

def em {m n : Nat} (A : Mat0 R m n) : Matrix (Fin m) (Fin n) (Total R) :=
  fun i j => ev R (A i j)
def om {m n : Nat} (A : Mat1 R m n) : Matrix (Fin m) (Fin n) (Total R) :=
  fun i j => od R (A i j)

lemma em_inj {m n : Nat} : Function.Injective (em R (m:=m) (n:=n)) := by
  intro A B h
  funext i j
  exact ev_inj R (congrFun (congrFun h i) j)
lemma om_inj {m n : Nat} : Function.Injective (om R (m:=m) (n:=n)) := by
  intro A B h
  funext i j
  exact od_inj R (congrFun (congrFun h i) j)

lemma em_id (n : Nat) : em R (mat0Id R n) = 1 := by
  ext i j
  by_cases h : i=j <;> simp [em, mat0Id, Matrix.one_apply, h, ev_one, ev_zero]
lemma om_zero (m n : Nat) : om R (mat1Zero R m n) = 0 := rfl
lemma em_add {m n : Nat} (A B : Mat0 R m n) :
    em R (mat0Add R A B) = em R A + em R B := by
  ext i j
  exact ev_add R _ _
lemma om_add {m n : Nat} (A B : Mat1 R m n) :
    om R (mat1Add R A B) = om R A + om R B := by
  ext i j
  exact od_add R _ _
lemma em_neg {m n : Nat} (A : Mat0 R m n) : em R (mat0Neg R A) = -em R A := by
  ext i j
  exact ev_neg R _
lemma em_mul {m k n : Nat} (A : Mat0 R m k) (B : Mat0 R k n) :
    em R (mat00Mul R A B) = em R A * em R B := by
  ext i j
  simp only [em, mat00Mul, Matrix.mul_apply, sumMap R.zero0 R.add0 (ev R) (ev_zero R) (ev_add R), ev_ev]
lemma emom_mul {m k n : Nat} (A : Mat0 R m k) (B : Mat1 R k n) :
    om R (mat01Mul R A B) = em R A * om R B := by
  ext i j
  simp only [em, om, mat01Mul, Matrix.mul_apply, sumMap R.zero1 R.add1 (od R) (od_zero R) (od_add R), ev_od]
lemma omem_mul {m k n : Nat} (A : Mat1 R m k) (B : Mat0 R k n) :
    om R (mat10Mul R A B) = om R A * em R B := by
  ext i j
  simp only [em, om, mat10Mul, Matrix.mul_apply, sumMap R.zero1 R.add1 (od R) (od_zero R) (od_add R), od_ev]
lemma om_mul {m k n : Nat} (A : Mat1 R m k) (B : Mat1 R k n) :
    em R (mat11Mul R A B) = om R A * om R B := by
  ext i j
  simp only [om, em, mat11Mul, Matrix.mul_apply, sumMap R.zero0 R.add0 (ev R) (ev_zero R) (ev_add R), od_od]

def tot {m n k l : Nat} (M : EvenSuperMat R m n k l) :
    Matrix (Fin m ⊕ Fin n) (Fin k ⊕ Fin l) (Total R) :=
  fromBlocks (em R M.P) (om R M.Xi) (om R M.Theta) (em R M.Q)

lemma tot_inj {m n k l : Nat} : Function.Injective (tot R (m:=m) (n:=n) (k:=k) (l:=l)) := by
  intro A B h
  obtain ⟨hP, hXi, hTheta,hQ⟩ := Matrix.fromBlocks_inj.mp h
  have p := em_inj R hP
  have x := om_inj R hXi
  have t := om_inj R hTheta
  have q := em_inj R hQ
  cases A; cases B; simp_all

lemma tot_mul {m n k l r s : Nat} (A : EvenSuperMat R m n k l) (B : EvenSuperMat R k l r s) :
    tot R (smatMul A B) = tot R A * tot R B := by
  simp only [tot, smatMul, fromBlocks_multiply, em_add, om_add, em_mul, emom_mul, omem_mul, om_mul]
lemma tot_id (k l : Nat) : tot R (smatId R k l) = 1 := by
  simp only [tot, smatId, em_id, om_zero, fromBlocks_one]

lemma sassoc {m n k l r s t u : Nat} (A : EvenSuperMat R m n k l)
    (B : EvenSuperMat R k l r s) (C : EvenSuperMat R r s t u) :
    smatMul (smatMul A B) C = smatMul A (smatMul B C) := by
  apply tot_inj R
  simp only [tot_mul, Matrix.mul_assoc]
lemma sright {m n k l : Nat} (A : EvenSuperMat R m n k l) : smatMul A (smatId R k l) = A := by
  apply tot_inj R
  rw [tot_mul, tot_id, Matrix.mul_one]
lemma sleft {m n k l : Nat} (A : EvenSuperMat R m n k l) : smatMul (smatId R m n) A = A := by
  apply tot_inj R
  rw [tot_mul, tot_id, Matrix.one_mul]


lemma om_neg {m n : Nat} (A : Mat1 R m n) :
    om R (fun i j => R.neg1 (A i j)) = -om R A := by
  ext i j
  exact od_neg R _

lemma tot_pair {m n k l : Nat} (P : Mat0 R m k) (Q : Mat0 R n l) :
    tot R (embedPair P Q) = fromBlocks (em R P) 0 0 (em R Q) := by
  simp only [tot, embedPair, om_zero]

lemma diag_mul {m n k l r s : Nat} (P : Mat0 R m k) (Q : Mat0 R n l)
    (A : Mat0 R k r) (B : Mat0 R l s) :
    smatMul (embedPair P Q) (embedPair A B) = embedPair (mat00Mul R P A) (mat00Mul R Q B) := by
  apply tot_inj R
  simp [tot_mul, tot_pair, fromBlocks_multiply, em_mul]

def diagGL {k l : Nat} (A : GL0 R k) (B : GL0 R l) : GLSuper R k l where
  mat := embedPair A.mat B.mat
  inv := embedPair A.inv B.inv
  mul_inv := by rw [diag_mul, A.mul_inv, B.mul_inv]; rfl
  inv_mul := by rw [diag_mul, A.inv_mul, B.inv_mul]; rfl

def up {k l : Nat} (B : Mat1 R k l) : EvenSuperMat R k l k l :=
  ⟨mat0Id R k, B, mat1Zero R l k, mat0Id R l⟩
def down {k l : Nat} (C : Mat1 R l k) : EvenSuperMat R k l k l :=
  ⟨mat0Id R k, mat1Zero R k l, C, mat0Id R l⟩
lemma tot_up {k l : Nat} (B : Mat1 R k l) : tot R (up R B) = fromBlocks 1 (om R B) 0 1 := by
  simp only [tot, up, em_id, om_zero]
lemma tot_down {k l : Nat} (C : Mat1 R l k) : tot R (down R C) = fromBlocks 1 0 (om R C) 1 := by
  simp only [tot, down, em_id, om_zero]

def upGL {k l : Nat} (B : Mat1 R k l) : GLSuper R k l where
  mat := up R B
  inv := up R (fun i j => R.neg1 (B i j))
  mul_inv := by
    apply tot_inj R
    simp [tot_mul, tot_up, om_neg, tot_id, fromBlocks_multiply, ← fromBlocks_one]
  inv_mul := by
    apply tot_inj R
    simp [tot_mul, tot_up, om_neg, tot_id, fromBlocks_multiply, ← fromBlocks_one]

def downGL {k l : Nat} (C : Mat1 R l k) : GLSuper R k l where
  mat := down R C
  inv := down R (fun i j => R.neg1 (C i j))
  mul_inv := by
    apply tot_inj R
    simp [tot_mul, tot_down, om_neg, tot_id, fromBlocks_multiply, ← fromBlocks_one]
  inv_mul := by
    apply tot_inj R
    simp [tot_mul, tot_down, om_neg, tot_id, fromBlocks_multiply, ← fromBlocks_one]

def glMul {k l : Nat} (A B : GLSuper R k l) : GLSuper R k l where
  mat := smatMul A.mat B.mat
  inv := smatMul B.inv A.inv
  mul_inv := by
    rw [sassoc, ← sassoc R B.mat, B.mul_inv, sleft, A.mul_inv]
  inv_mul := by
    rw [sassoc, ← sassoc R A.inv, A.inv_mul, sleft, B.inv_mul]

def glInv {k l : Nat} (A : GLSuper R k l) : GLSuper R k l :=
  ⟨A.inv,A.mat,A.inv_mul,A.mul_inv⟩

def glId (k l : Nat) : GLSuper R k l :=
  ⟨smatId R k l,smatId R k l,sleft R _,sleft R _⟩

lemma schurMain {k l : Nat} (M : EvenSuperMat R k l k l) (D : GL0 R l) (S : GL0 R k)
    (hD : D.mat = M.Q)
    (hS : S.mat = mat0Add R M.P (mat0Neg R (mat11Mul R M.Xi (mat01Mul R D.inv M.Theta)))) :
    ∃ g : GLSuper R k l, g.mat = M := by
  let L := upGL R (mat10Mul R M.Xi D.inv)
  let U := downGL R (mat01Mul R D.inv M.Theta)
  refine ⟨glMul R (glMul R L (diagGL R S D)) U, ?_⟩
  apply tot_inj R
  have d1 := congrArg (em R) D.inv_mul
  have d2 := congrArg (em R) D.mul_inv
  have hs := congrArg (em R) hS
  simp only [em_mul, em_id] at d1 d2
  simp only [em_add, em_neg, om_mul, emom_mul] at hs
  change tot R (smatMul (smatMul (up R _) (embedPair S.mat D.mat)) (down R _)) = tot R M
  simp only [tot_mul, tot_up, tot_down, tot_pair, omem_mul, emom_mul, fromBlocks_multiply,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  unfold tot
  apply Matrix.fromBlocks_inj.mpr
  have hh : em R D.mat * (em R D.inv * om R M.Theta) = om R M.Theta := by
    rw [← Matrix.mul_assoc, d2, Matrix.one_mul]
  refine ⟨?_, ?_, hh, congrArg (em R) hD⟩
  · rw [Matrix.mul_assoc (om R M.Xi) (em R D.inv) (em R D.mat), d1, Matrix.mul_one, hs]; abel
  · rw [Matrix.mul_assoc, d1, Matrix.mul_one]


lemma smatExt {m n k l : Nat} {A B : EvenSuperMat R m n k l}
    (hp : A.P = B.P) (hx : A.Xi = B.Xi) (ht : A.Theta = B.Theta) (hq : A.Q = B.Q) : A = B := by
  cases A; cases B; simp_all

lemma top_mul {k l p q : Nat} (A : EvenSuperMat R (k+p) (l+q) k l)
    (B : EvenSuperMat R k l k l) :
    topBlock (smatMul A B) = smatMul (topBlock A) B := by rfl

def bot {α : Type} {k p n : Nat} (A : Fin (k+p) → Fin n → α) :
    Fin p → Fin n → α := fun i j => A ⟨k + i.val, by omega⟩ j

lemma top_canon {k l p q : Nat} (X : Mat0 R p k) (Y : Mat0 R q l)
    (B : Mat1 R p l) (C : Mat1 R q k) :
    topBlock (canonicalBigCell X Y B C) = smatId R k l := by
  apply smatExt R <;> funext i j <;> simp [topBlock, canonicalBigCell, smatId, mat1Zero]

lemma bot_canon {k p n : Nat} {α : Type} (A : Fin k → Fin n → α)
    (B : Fin p → Fin n → α) :
    bot (k:=k) (fun (i : Fin (k+p)) j =>
      if h : i.val < k then A ⟨i.val,h⟩ j else B ⟨i.val-k,by omega⟩ j) = B := by
  funext i j
  simp only [bot, Nat.not_lt_of_ge (Nat.le_add_right k i.val), dite_false,
    Nat.add_sub_cancel_left]

lemma bot_const {k p n : Nat} {α : Type} (a : α)
    (B : Fin p → Fin n → α) :
    bot (k:=k) (fun (i : Fin (k+p)) j =>
      if h : i.val < k then a else B ⟨i.val-k,by omega⟩ j) = B := by
  funext i j
  simp only [bot, Nat.not_lt_of_ge (Nat.le_add_right k i.val), dite_false,
    Nat.add_sub_cancel_left]

lemma canon_inj {k l p q : Nat} {X X' : Mat0 R p k} {Y Y' : Mat0 R q l}
    {B B' : Mat1 R p l} {C C' : Mat1 R q k}
    (h : canonicalBigCell X Y B C = canonicalBigCell X' Y' B' C') :
    X = X' ∧ Y = Y' ∧ B = B' ∧ C = C' := by
  have hp := congrArg (fun M => bot (k:=k) M.P) h
  have hq := congrArg (fun M => bot (k:=l) M.Q) h
  have hx := congrArg (fun M => bot (k:=k) M.Xi) h
  have ht := congrArg (fun M => bot (k:=l) M.Theta) h
  simp only [canonicalBigCell, bot_canon] at hp hq
  simp only [canonicalBigCell, bot_const] at hx ht
  exact ⟨hp,hq,hx,ht⟩

lemma row_reconstruct {α : Type} {k p n : Nat}
    (M : Fin (k+p) → Fin n → α) (A : Fin k → Fin n → α)
    (h : ∀ i j, M ⟨i.val, by omega⟩ j = A i j) :
    M = fun i j => if h : i.val < k then A ⟨i.val,h⟩ j else
      bot (k:=k) M ⟨i.val-k, by omega⟩ j := by
  funext i j
  split
  · rename_i hi
    exact h ⟨i.val,hi⟩ j
  · rename_i hi
    unfold bot
    congr 1
    apply Fin.ext
    change i.val = k + (i.val - k)
    omega

lemma reconstruct {k l p q : Nat} (M : EvenSuperMat R (k+p) (l+q) k l)
    (h : topBlock M = smatId R k l) :
    M = canonicalBigCell (bot (k:=k) M.P) (bot (k:=l) M.Q)
      (bot (k:=k) M.Xi) (bot (k:=l) M.Theta) := by
  apply smatExt R
  · exact row_reconstruct M.P (mat0Id R k) (fun i j => congrFun (congrFun (congrArg EvenSuperMat.P h) i) j)
  · exact row_reconstruct M.Xi (mat1Zero R k l) (fun i j => congrFun (congrFun (congrArg EvenSuperMat.Xi h) i) j)
  · exact row_reconstruct M.Theta (mat1Zero R l k) (fun i j => congrFun (congrFun (congrArg EvenSuperMat.Theta h) i) j)
  · exact row_reconstruct M.Q (mat0Id R l) (fun i j => congrFun (congrFun (congrArg EvenSuperMat.Q h) i) j)

lemma canon_equiv_eq {k l p q : Nat} {X X' : Mat0 R p k} {Y Y' : Mat0 R q l}
    {B B' : Mat1 R p l} {C C' : Mat1 R q k}
    (h : SuperFrameEquiv (canonicalBigCell X Y B C) (canonicalBigCell X' Y' B' C')) :
    canonicalBigCell X Y B C = canonicalBigCell X' Y' B' C' := by
  obtain ⟨g,hg⟩ := h
  have hh := congrArg topBlock hg
  rw [top_mul, top_canon, top_canon, sleft] at hh
  rwa [hh, sright] at hg

lemma equiv_symm {m n k l : Nat} {A B : EvenSuperMat R m n k l}
    (h : SuperFrameEquiv A B) : SuperFrameEquiv B A := by
  obtain ⟨g,hg⟩ := h
  refine ⟨glInv R g, ?_⟩
  change smatMul B g.inv = A
  rw [← hg, sassoc, g.mul_inv, sright]

lemma equiv_trans {m n k l : Nat} {A B C : EvenSuperMat R m n k l}
    (h : SuperFrameEquiv A B) (h' : SuperFrameEquiv B C) : SuperFrameEquiv A C := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨g',hg'⟩ := h'
  refine ⟨glMul R g g', ?_⟩
  change smatMul A (smatMul g.mat g'.mat) = C
  rw [← sassoc, hg, hg']

lemma bigMain {k l p q : Nat} (M : EvenSuperMat R (k+p) (l+q) k l)
    (h : InBigCell M) :
      ∃ X Y Xi Theta,
        SuperFrameEquiv M (canonicalBigCell X Y Xi Theta) ∧
        ∀ X' Y' Xi' Theta',
          SuperFrameEquiv M (canonicalBigCell X' Y' Xi' Theta') →
          X' = X ∧ Y' = Y ∧ Xi' = Xi ∧ Theta' = Theta := by
  obtain ⟨g,hg⟩ := h
  let N := smatMul M g.inv
  have hn : topBlock N = smatId R k l := by
    dsimp [N]
    rw [top_mul, ← hg, g.mul_inv]
  have he := reconstruct R N hn
  have eq : SuperFrameEquiv M (canonicalBigCell (bot (k:=k) N.P) (bot (k:=l) N.Q)
      (bot (k:=k) N.Xi) (bot (k:=l) N.Theta)) := ⟨glInv R g, he⟩
  refine ⟨_,_,_,_,eq,?_⟩
  intro X' Y' Xi' Theta' hh
  exact canon_inj R (canon_equiv_eq R (equiv_trans R (equiv_symm R hh) eq))


lemma pure_eq {m n k l : Nat} (h : ∀ x : R.E1, x = R.zero1)
    (M : EvenSuperMat R m n k l) : M = embedPair M.P M.Q := by
  apply smatExt R
  · rfl
  · funext i j; exact h _
  · funext i j; exact h _
  · rfl

lemma pureMain (m n k l : Nat) (h : ∀ x : R.E1, x = R.zero1) :
    (∀ M : EvenSuperMat R m n k l, M = embedPair M.P M.Q) ∧
    (∀ M₁ M₂ : EvenSuperMat R m n k l,
      SuperFrameEquiv M₁ M₂ ↔ PairFrameEquiv M₁.P M₁.Q M₂.P M₂.Q) := by
  refine ⟨pure_eq R h, ?_⟩
  intro M N
  constructor
  · rintro ⟨g,hg⟩
    have hi := g.mul_inv
    have hj := g.inv_mul
    rw [pure_eq R h g.mat, pure_eq R h g.inv, diag_mul] at hi hj
    let A : GL0 R k := ⟨g.mat.P,g.inv.P,congrArg EvenSuperMat.P hi,congrArg EvenSuperMat.P hj⟩
    let B : GL0 R l := ⟨g.mat.Q,g.inv.Q,congrArg EvenSuperMat.Q hi,congrArg EvenSuperMat.Q hj⟩
    rw [pure_eq R h M, pure_eq R h g.mat, diag_mul] at hg
    exact ⟨A,B,congrArg EvenSuperMat.P hg,congrArg EvenSuperMat.Q hg⟩
  · rintro ⟨A,B,hA,hB⟩
    refine ⟨diagGL R A B, ?_⟩
    change smatMul M (embedPair A.mat B.mat) = N
    rw [pure_eq R h M, diag_mul, hA,hB]
    exact (pure_eq R h N).symm

lemma faithful {k l p q : Nat} (X₁ X₂ : Mat0 R p k) (Y₁ Y₂ : Mat0 R q l) :
      SuperFrameEquiv
        (canonicalBigCell X₁ Y₁ (mat1Zero R p l) (mat1Zero R q k))
        (canonicalBigCell X₂ Y₂ (mat1Zero R p l) (mat1Zero R q k)) ↔
      X₁ = X₂ ∧ Y₁ = Y₂ := by
  constructor
  · intro h
    obtain ⟨hx,hy,_,_⟩ := canon_inj R (canon_equiv_eq R h)
    exact ⟨hx,hy⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨glId R k l, sright R _⟩

lemma eq_pair_odd_zero {k l p q : Nat} (M : EvenSuperMat R (k+p) (l+q) k l)
    (hM : topBlock M = smatId R k l) (P : Mat0 R (k+p) k) (Q : Mat0 R (l+q) l)
    (h : SuperFrameEquiv M (embedPair P Q)) :
    M.Xi = mat1Zero R (k+p) l ∧ M.Theta = mat1Zero R (l+q) k := by
  obtain ⟨g,hg⟩ := h
  have htop := congrArg topBlock hg
  rw [top_mul,hM,sleft] at htop
  have hdiag : g.mat = embedPair g.mat.P g.mat.Q := by
    apply smatExt R
    · rfl
    · have hh := congrArg EvenSuperMat.Xi htop; exact hh
    · have hh := congrArg EvenSuperMat.Theta htop; exact hh
    · rfl
  have ht := congrArg (tot R) hg
  have hi := congrArg (tot R) g.mul_inv
  rw [tot_mul, hdiag, tot_pair, tot_pair] at ht
  rw [tot_mul, hdiag, tot_pair, tot_id, ← fromBlocks_one] at hi
  unfold tot at ht hi
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at ht hi
  obtain ⟨_, hx, hy, _⟩ := fromBlocks_inj.mp ht
  obtain ⟨ha, _, _, hb⟩ := fromBlocks_inj.mp hi
  constructor
  · apply om_inj R
    rw [om_zero]
    calc
      om R M.Xi = om R M.Xi * (em R g.mat.Q * em R g.inv.Q) := by rw [hb, Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc, hx, Matrix.zero_mul]
  · apply om_inj R
    rw [om_zero]
    calc
      om R M.Theta = om R M.Theta * (em R g.mat.P * em R g.inv.P) := by rw [ha, Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc, hy, Matrix.zero_mul]

lemma obstruction (k l p q : Nat) (h : ∃ θ : R.E1, θ ≠ R.zero1)
    (hd : 0 < p*l+q*k) :
    ∃ M : EvenSuperMat R (k+p) (l+q) k l, InBigCell M ∧
      ∀ (P : Mat0 R (k+p) k) (Q : Mat0 R (l+q) l),
        ¬ SuperFrameEquiv M (embedPair P Q) := by
  obtain ⟨θ,hθ⟩ := h
  let M := canonicalBigCell (R:=R) (k:=k) (l:=l) (p:=p) (q:=q)
    (fun _ _ => R.zero0) (fun _ _ => R.zero0) (fun _ _ => θ) (fun _ _ => θ)
  have hM : topBlock M = smatId R k l := top_canon R _ _ _ _
  refine ⟨M, ⟨glId R k l, hM.symm⟩, ?_⟩
  intro P Q h
  obtain ⟨hx,hy⟩ := eq_pair_odd_zero R M hM P Q h
  have hp : (0 < p ∧ 0 < l) ∨ (0 < q ∧ 0 < k) := by
    by_contra hh
    push Not at hh
    have h1 : p*l=0 := by
      rcases Nat.eq_zero_or_pos p with hp|hp
      · simp [hp]
      · have : l=0 := by omega
        simp [this]
    have h2 : q*k=0 := by
      rcases Nat.eq_zero_or_pos q with hq|hq
      · simp [hq]
      · have : k=0 := by omega
        simp [this]
    omega
  apply hθ
  rcases hp with ⟨hp,hl⟩ | ⟨hq,hk⟩
  · have hh := congrFun (congrFun hx ⟨k,by omega⟩) ⟨0,hl⟩
    simpa [M,canonicalBigCell,mat1Zero] using hh
  · have hh := congrFun (congrFun hy ⟨l,by omega⟩) ⟨0,hk⟩
    simpa [M,canonicalBigCell,mat1Zero] using hh


def concrete : SuperCommRing where
  E0 := ℤ
  E1 := ℤ
  zero0 := 0
  one0 := 1
  add0 := (· + ·)
  neg0 := Neg.neg
  zero1 := 0
  add1 := (· + ·)
  neg1 := Neg.neg
  mul00 := (· * ·)
  mul01 := (· * ·)
  mul10 := (· * ·)
  mul11 := fun _ _ => 0
  add0_assoc := add_assoc
  add0_comm := add_comm
  zero0_add := zero_add
  add0_left_neg := neg_add_cancel
  add1_assoc := add_assoc
  add1_comm := add_comm
  zero1_add := zero_add
  add1_left_neg := neg_add_cancel
  mul00_assoc := mul_assoc
  mul00_comm := mul_comm
  one0_mul00 := one_mul
  mul00_add := mul_add
  mul01_assoc := mul_assoc
  one0_mul01 := one_mul
  mul01_add0 := add_mul
  mul01_add1 := mul_add
  mul10_eq := mul_comm
  mul11_anticomm := by intros; simp
  mul11_add_left := by intros; simp
  mul11_add_right := by intros; simp
  mul00_mul11 := by intros; simp
  mul10_mul11 := by intros; simp

end OMA.Aux_mo_241628

open OMA.S_mo_241628 OMA.Aux_mo_241628 in
theorem OMA.solution : type_of% @OMA.S_mo_241628.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R k l M D hD
    rintro ⟨S,hS⟩
    exact schurMain R M D S hD hS
  · intro R k l p q M h
    exact bigMain R M h
  · intro R m n k l h
    exact pureMain R m n k l h
  · intro R k l p q X₁ X₂ Y₁ Y₂
    exact faithful R X₁ X₂ Y₁ Y₂
  · intro R k l p q h hd
    exact obstruction R k l p q h hd
  · have h : ∃ θ : concrete.E1, θ ≠ concrete.zero1 := by
      refine ⟨(1 : ℤ), ?_⟩
      change (1 : ℤ) ≠ 0
      decide
    obtain ⟨M,hM,hP⟩ := obstruction concrete 1 1 1 1 h (by decide)
    exact ⟨concrete,M,hM,hP⟩
