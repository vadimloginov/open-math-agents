import OMAStatements.S_mo_505948
import Mathlib

-- Problem: mo-505948
-- Upstream: https://mathoverflow.net/questions/505948
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_505948
open OMA.S_mo_505948

theorem az (G : AbGroup) (x : G.carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

theorem an (G : AbGroup) (x : G.carrier) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

theorem mz {G H : AbGroup} (f : AbHom G H) : f.toFun G.zero = H.zero := by
  have e := f.map_add G.zero G.zero
  rw [G.zero_add] at e
  have h := congrArg (H.add (H.neg (f.toFun G.zero))) e
  rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at h
  exact h.symm

theorem affine {G H : AbGroup} (f : AbHom G H) (x b : G.carrier) (v e : H.carrier) :
    H.add (H.add (f.toFun x) v) (H.neg e) =
    H.add (f.toFun (G.add x (G.neg b))) (H.add (H.add (f.toFun b) v) (H.neg e)) := by
  rw [f.map_add, H.add_assoc (f.toFun x) (f.toFun (G.neg b)), H.add_assoc (f.toFun b), ← H.add_assoc (f.toFun (G.neg b)),
    ← f.map_add (G.neg b), G.add_left_neg, mz, H.zero_add, H.add_assoc]

variable {A B C D : Chain2} {j : ChainMap2 A B} {k : ChainMap2 C D}

theorem fe {x y : FibCocycle j} (a : x.alpha = y.alpha) (b : x.h = y.h) : x = y := by
  cases x
  cases y
  congr

theorem leq {n : B.deg0.carrier} {x y : LiftCocycle j n}
    (a : x.xi = y.xi) (b : x.h = y.h) : x = y := by
  cases x
  cases y
  congr

theorem selfDiff {n : B.deg0.carrier} (b : LiftCocycle j n) :
    diffCocycle b b = fibZeroCocycle j := fe (an _ _) (an _ _)

variable (f : PullbackMap j k) (m : B.deg0.carrier) (n : D.deg0.carrier)
  (v : LiftCocycle k (D.deg0.add n (D.deg0.neg (f.fB.f0.toFun m))))
  (b : LiftCocycle j m) (e : LiftCocycle k n)

theorem law (x : HoLift j m) :
    normalPhi k n e (pullbackLift f m n v x) =
    fibAdd k (pullbackFib f (normalPhi j m b x)) (defect f m n v b e) := by
  induction x using Quot.ind with
  | _ x =>
    change Quot.mk (FibRel k) (diffCocycle e (pullbackLiftCocycle f m n v x)) =
      Quot.mk _ (fibAddCocycle (pullbackFibCocycle f (diffCocycle b x))
        (diffCocycle e (pullbackLiftCocycle f m n v b)))
    exact congrArg (Quot.mk _) (fe (affine f.fA.f0 x.xi b.xi v.xi e.xi)
      (affine f.fB.f1 x.h b.h v.h e.h))

theorem commute (h : defect f m n v b e = fibZero k) (x : HoLift j m) :
    normalPhi k n e (pullbackLift f m n v x) = pullbackFib f (normalPhi j m b x) := by
  rw [law f m n v b e, h]
  generalize pullbackFib _ _ = y
  induction y using Quot.ind with
  | _ y =>
    change Quot.mk (FibRel k) (fibAddCocycle y (fibZeroCocycle k)) = Quot.mk _ y
    exact congrArg (Quot.mk _) (fe (az _ _) (az _ _))

abbrev Z : AbGroup := ⟨ℤ, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, neg_add_cancel⟩
def z : AbHom Z Z := ⟨fun _ => 0, fun _ _ => rfl⟩
abbrev T : Chain2 := ⟨Z, Z, z⟩
def J : ChainMap2 T T := ⟨z, z, fun _ => rfl⟩
def I : ChainMap2 T T := ⟨⟨id, fun _ _ => rfl⟩, ⟨id, fun _ _ => rfl⟩, fun _ => rfl⟩
def F : PullbackMap J J := ⟨I, I, fun _ => rfl, fun _ => rfl⟩
def L (x : ℤ) : LiftCocycle J 0 := ⟨x, 0, rfl⟩
def Y (x : ℤ) : HoFib J := Quot.mk _ (⟨x, 0, rfl⟩ : FibCocycle J)
def X (x : ℤ) : HoLift J 0 := Quot.mk _ (L x)

def readY : HoFib J → ℤ := Quot.lift (fun c : FibCocycle J => c.alpha) (by
  rintro a b ⟨u,h,_⟩
  change (0 : ℤ) = a.alpha + -b.alpha at h
  exact sub_eq_zero.mp h.symm)
def readX : HoLift J 0 → ℤ := Quot.lift (fun c : LiftCocycle J 0 => c.xi) (by
  rintro a b ⟨u,h,_⟩
  change (0 : ℤ) = a.xi + -b.xi at h
  exact sub_eq_zero.mp h.symm)

end OMA.Aux_mo_505948

open OMA.S_mo_505948 OMA.Aux_mo_505948

theorem OMA.solution : type_of% @OMA.S_mo_505948.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B j n b
    constructor
    · intro x
      induction x using Quot.ind with
      | _ x =>
        change Quot.mk (LiftRel j n) (shiftCocycle b (diffCocycle b x)) = Quot.mk _ x
        apply congrArg (Quot.mk _)
        apply leq <;> simp only [shiftCocycle, diffCocycle, AbGroup.add_assoc,
          AbGroup.add_left_neg, az]
    · intro y
      induction y using Quot.ind with
      | _ y =>
        change Quot.mk (FibRel j) (diffCocycle b (shiftCocycle b y)) = Quot.mk _ y
        apply congrArg (Quot.mk _)
        apply fe <;> simp only [shiftCocycle, diffCocycle, AbGroup.add_assoc, an, az]
  · intro A B C D j k f m n v b e
    refine ⟨law f m n v b e, ?_, commute f m n v b e⟩
    intro h
    refine (h (Quot.mk _ b)).trans ?_
    change Quot.mk (FibRel k) (pullbackFibCocycle f (diffCocycle b b)) =
      Quot.mk _ (fibZeroCocycle k)
    rw [selfDiff]
    exact congrArg (Quot.mk _) (fe (mz f.fA.f0) (mz f.fB.f1))
  · intro A B C D j k f m n v b
    apply commute f m n v b
    exact congrArg (Quot.mk (FibRel k)) (selfDiff (pullbackLiftCocycle f m n v b))
  · refine ⟨T,T,T,T,J,J,F,0,0,L 0,L 0,L 0,X 0,X 1,?_,?_,?_⟩
    · intro h
      exact zero_ne_one (α := ℤ) (congrArg readX h)
    · intro h
      exact zero_ne_one (α := ℤ) (congrArg readX h)
    · exact commute F 0 0 (L 0) (L 0) (L 0) rfl
  · refine ⟨T,T,T,T,J,J,F,0,0,L 1,L 0,L 0,?_,?_⟩
    · intro h
      exact one_ne_zero (α := ℤ) (congrArg readY h)
    · intro x
      induction x using Quot.ind with
      | _ x =>
        intro h
        have q := congrArg readY h
        change (x.xi : ℤ) + 1 + -0 = x.xi + -0 at q
        exact one_ne_zero (α := ℤ) (add_left_cancel (a := (x.xi : ℤ)) (by simp at q))
  · refine ⟨T,T,J,1,Y 0,Y 1,?_,?_⟩
    · intro h
      exact zero_ne_one (α := ℤ) (congrArg readY h)
    · intro x
      induction x using Quot.ind with
      | _ x =>
        have h := x.cond
        change (0 : ℤ) = 0 + -1 at h
        omega
