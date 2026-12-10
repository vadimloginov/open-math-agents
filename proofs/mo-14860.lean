import OMAStatements.S_mo_14860
import Mathlib

-- Problem: mo-14860
-- Upstream: https://mathoverflow.net/questions/14860
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_14860
open OMA.S_mo_14860

instance (A : AssocAlg) : Std.Associative A.add := ⟨A.add_assoc⟩
instance (A : AssocAlg) : Std.Commutative A.add := ⟨A.add_comm⟩

theorem ac_test (A : AssocAlg) (x y z : A.car) : A.add (A.add x y) z = A.add (A.add z y) x := by ac_rfl

theorem add_neg_left (A : AssocAlg) (x : A.car) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg_cancel]

theorem add_cancel_left (A : AssocAlg) {x y z : A.car} (h : A.add x y = A.add x z) : y = z := by
  have hh := congrArg (A.add (A.neg x)) h
  simpa only [← A.add_assoc, add_neg_left, A.zero_add] using hh

theorem neg_unique (A : AssocAlg) {x y : A.car} (h : A.add x y = A.zero) : y = A.neg x := by
  apply add_cancel_left A (x := x)
  rw [h, A.add_neg_cancel]

theorem neg_zero (A : AssocAlg) : A.neg A.zero = A.zero := by
  exact (neg_unique A (A.zero_add _)).symm

theorem neg_neg (A : AssocAlg) (x : A.car) : A.neg (A.neg x) = x :=
  (neg_unique A (add_neg_left A x)).symm

theorem neg_add (A : AssocAlg) (x y : A.car) : A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  symm
  apply neg_unique
  calc
    _ = A.add (A.add x (A.neg x)) (A.add y (A.neg y)) := by ac_rfl
    _ = _ := by simp only [A.add_neg_cancel, A.zero_add]

theorem zero_mul (A : AssocAlg) (x : A.car) : A.mul A.zero x = A.zero := by
  apply add_cancel_left A (x := A.mul A.zero x)
  rw [← A.right_distrib, A.zero_add, A.add_zero]

theorem mul_zero (A : AssocAlg) (x : A.car) : A.mul x A.zero = A.zero := by
  apply add_cancel_left A (x := A.mul x A.zero)
  rw [← A.left_distrib, A.zero_add, A.add_zero]

theorem mul_neg (A : AssocAlg) (x y : A.car) : A.mul x (A.neg y) = A.neg (A.mul x y) := by
  apply neg_unique
  rw [← A.left_distrib, A.add_neg_cancel, mul_zero]

theorem neg_mul (A : AssocAlg) (x y : A.car) : A.mul (A.neg x) y = A.neg (A.mul x y) := by
  apply neg_unique
  rw [← A.right_distrib, A.add_neg_cancel, zero_mul]

theorem der_zero (A : AssocAlg) {f : A.car → A.car} (hf : IsDer A f) : f A.zero = A.zero := by
  apply add_cancel_left A (x := f A.zero)
  rw [← hf.1, A.zero_add, A.add_zero]

theorem der_neg (A : AssocAlg) {f : A.car → A.car} (hf : IsDer A f) (x : A.car) : f (A.neg x) = A.neg (f x) := by
  apply neg_unique
  rw [← hf.1, A.add_neg_cancel, der_zero A hf]

theorem der_one (A : AssocAlg) {f : A.car → A.car} (hf : IsDer A f) : f A.one = A.zero := by
  apply add_cancel_left A (x := f A.one)
  have hh := hf.2 A.one A.one
  simpa only [A.one_mul, A.mul_one, A.add_zero] using hh.symm

open Lean Meta Elab Tactic

partial def summands (A e : Expr) : List Expr :=
  let (n, xs) := e.getAppFnArgs
  if n == ``AssocAlg.add && xs.size == 3 && xs[0]! == A then
    summands A xs[1]! ++ summands A xs[2]!
  else [e]

def negExpr (A e : Expr) : Expr := mkApp2 (mkConst ``AssocAlg.neg) A e
def addExpr (A e f : Expr) : Expr := mkApp3 (mkConst ``AssocAlg.add) A e f

partial def pairTerms (A : Expr) (xs : List Expr) : List Expr :=
  match xs with
  | [] => []
  | x :: ys =>
    if ys.contains (negExpr A x) then
      addExpr A x (negExpr A x) :: pairTerms A (ys.erase (negExpr A x))
    else
      let (n, args) := x.getAppFnArgs
      if n == ``AssocAlg.neg && args.size == 2 && args[0]! == A && ys.contains args[1]! then
        addExpr A args[1]! x :: pairTerms A (ys.erase args[1]!)
      else x :: pairTerms A ys

def sumExpr (A : Expr) (xs : List Expr) : Expr :=
  match xs with
  | [] => mkApp (mkConst ``AssocAlg.zero) A
  | [x] => x
  | x :: ys => addExpr A x (sumExpr A ys)

def cancelAdd : TacticM Unit := do
  let g ← getMainGoal
  let (l, r, A) ← g.withContext do
    let some (_, l, r) := (← g.getType).eq? | throwError (MessageData.ofExpr (← g.getType))
    let A := (← getLocalDeclFromUserName `A).toExpr
    pure (l, r, A)
  let l' := sumExpr A (pairTerms A (summands A l))
  let r' := sumExpr A (pairTerms A (summands A r))
  let gs ← g.withContext do
    let p ← mkFreshExprMVar (← mkEq l l')
    let q ← mkFreshExprMVar (← mkEq l' r')
    let s ← mkFreshExprMVar (← mkEq r' r)
    g.assign (← mkEqTrans p (← mkEqTrans q s))
    pure [p.mvarId!, q.mvarId!, s.mvarId!]
  setGoals gs
  evalTactic (← `(tactic| all_goals first | ac_rfl | (simp only [AssocAlg.add_neg_cancel, AssocAlg.add_zero, AssocAlg.zero_add] <;> ac_rfl)))

theorem cancel_test (A : AssocAlg) (x y z : A.car) :
    A.add x (A.add y (A.add (A.neg x) z)) = A.add z y := by
  run_tac cancelAdd

theorem inner_der (A : AssocAlg) (a : A.car) : IsDer A (delta0 A a) := by
  constructor <;> intro x y
  · simp only [delta0, AssocAlg.sub, A.left_distrib, A.right_distrib, neg_add]
    run_tac cancelAdd
  · simp only [delta0, AssocAlg.sub, A.left_distrib, A.right_distrib, mul_neg, neg_mul, A.mul_assoc]
    run_tac cancelAdd

theorem part1 : part1_gerstenhaber := by
  intro A
  refine ⟨?_, inner_der A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a x y
    simp only [delta1, AssocAlg.sub, (inner_der A a).2, neg_add]
    run_tac cancelAdd
  · intro f g hf hg
    constructor <;> intro x y
    · simp only [gBracket11, AssocAlg.sub, hf.1, hg.1, neg_add]
      run_tac cancelAdd
    · simp only [gBracket11, AssocAlg.sub, hf.1, hg.1, hf.2, hg.2,
        A.left_distrib, A.right_distrib, neg_add, mul_neg, neg_mul]
      run_tac cancelAdd
  · intro f x
    exact A.add_neg_cancel _
  · intro f g x
    simp only [gBracket11, AssocAlg.sub, neg_add, neg_neg]
    ac_rfl
  · intro f g h x hf hg hh
    simp only [gBracket11, AssocAlg.sub, hf.1, hg.1, hh.1,
      der_neg A hf, der_neg A hg, der_neg A hh, neg_add, neg_neg]
    run_tac cancelAdd
  · intro f a hf x
    simp only [gBracket11, delta0, gBracket10, AssocAlg.sub, hf.1, hf.2, der_neg A hf,
      neg_add, neg_neg]
    run_tac cancelAdd
  · intro f a hf ha x
    have h := congrArg f (ha x)
    rw [hf.2, hf.2, ha (f x), A.add_comm (A.mul x (f a))] at h
    exact add_cancel_left A h
  · intro a f ha hf
    constructor <;> intro x y
    · simp only [gCup01, hf.1, A.left_distrib]
    · simp only [gCup01, hf.2, A.left_distrib, ← A.mul_assoc, ha x]
  · intro a b ha x
    simp only [gCup01, delta0, AssocAlg.sub, A.left_distrib, mul_neg, ← A.mul_assoc, ha x]
  · intro f g a hf hg ha x
    simp only [gBracket11, gCup01, gBracket10, addC1, AssocAlg.sub, hf.2, A.left_distrib, mul_neg]
    ac_rfl

def corner (A : AssocAlg) (x : A.car) : (mat2Of A).car :=
  ⟨x, A.zero, A.zero, A.zero⟩
def e11 (A : AssocAlg) := corner A A.one
def e12 (A : AssocAlg) : (mat2Of A).car := ⟨A.zero, A.one, A.zero, A.zero⟩
def e21 (A : AssocAlg) : (mat2Of A).car := ⟨A.zero, A.zero, A.one, A.zero⟩
def e22 (A : AssocAlg) : (mat2Of A).car := ⟨A.zero, A.zero, A.zero, A.one⟩

theorem mat_center (A : AssocAlg) (X : (mat2Of A).car) (hX : IsCenter (mat2Of A) X) :
    phi0 A (psi0 A X) = X := by
  have h11 := hX (e11 A)
  have h12 := hX (e12 A)
  cases X with
  | mk a b c d =>
    simp only [e11, e12, corner, mat2Of, mul_zero, zero_mul, A.add_zero, A.zero_add,
      A.mul_one, A.one_mul, Mat2.mk.injEq] at h11 h12
    obtain ⟨_, hb, hc, _⟩ := h11
    obtain ⟨_, hd, _, _⟩ := h12
    subst b
    subst c
    subst d
    rfl

theorem phi_der (A : AssocAlg) (f : A.car → A.car) (hf : IsDer A f) :
    IsDer (mat2Of A) (phi1 A f) := by
  constructor <;> intro X Y <;> cases X <;> cases Y
  · simp only [phi1, mat2Of, hf.1]
  · simp only [phi1, mat2Of, hf.1, hf.2, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ac_rfl

theorem phi_inner (A : AssocAlg) (a : A.car) (X : (mat2Of A).car) :
    phi1 A (delta0 A a) X = delta0 (mat2Of A) (phi0 A a) X := by
  cases X
  simp only [phi1, delta0, AssocAlg.sub, phi0, mat2Of, mul_zero, zero_mul, A.add_zero, A.zero_add]

theorem phi_inner_iff (A : AssocAlg) (f : A.car → A.car) :
    IsInnerDer (mat2Of A) (phi1 A f) ↔ IsInnerDer A f := by
  constructor
  · intro h
    obtain ⟨W, hW⟩ := h
    refine ⟨W.m11, ?_⟩
    intro x
    have h := congrArg Mat2.m11 (hW (corner A x))
    simpa only [corner, phi1, delta0, AssocAlg.sub, mat2Of, zero_mul, mul_zero, A.add_zero] using h
  · intro h
    obtain ⟨w, hw⟩ := h
    have hf : f = delta0 A w := funext hw
    subst f
    exact ⟨phi0 A w, phi_inner A w⟩

theorem sub_der (A : AssocAlg) {f g : A.car → A.car}
    (hf : IsDer A f) (hg : IsDer A g) : IsDer A (fun x => A.sub (f x) (g x)) := by
  constructor <;> intro x y
  · simp only [AssocAlg.sub, hf.1, hg.1, neg_add]
    ac_rfl
  · simp only [AssocAlg.sub, hf.2, hg.2, A.left_distrib, A.right_distrib, mul_neg, neg_mul, neg_add]
    ac_rfl

theorem e11_idem (A : AssocAlg) : (mat2Of A).mul (e11 A) (e11 A) = e11 A := by
  simp only [e11, corner, mat2Of, A.one_mul, zero_mul, A.zero_add, A.add_zero]

theorem e11_e21 (A : AssocAlg) : (mat2Of A).mul (e11 A) (e21 A) = (mat2Of A).zero := by
  simp only [e11, e21, corner, mat2Of, A.one_mul, zero_mul, A.zero_add]

theorem e21_e11 (A : AssocAlg) : (mat2Of A).mul (e21 A) (e11 A) = e21 A := by
  simp only [e11, e21, corner, mat2Of, A.one_mul, zero_mul, A.zero_add, A.add_zero]

theorem e21_sq (A : AssocAlg) : (mat2Of A).mul (e21 A) (e21 A) = (mat2Of A).zero := by
  simp only [e21, mat2Of, A.one_mul, zero_mul, A.zero_add]

theorem e12_e21 (A : AssocAlg) : (mat2Of A).mul (e12 A) (e21 A) = e11 A := by
  simp only [e11, e12, e21, corner, mat2Of, A.one_mul, zero_mul, A.zero_add]

theorem e21_e12 (A : AssocAlg) : (mat2Of A).mul (e21 A) (e12 A) = e22 A := by
  simp only [e22, e12, e21, mat2Of, A.one_mul, zero_mul, A.zero_add, A.add_zero]

theorem e11_e12 (A : AssocAlg) : (mat2Of A).mul (e11 A) (e12 A) = e12 A := by
  simp only [e11, e12, corner, mat2Of, A.one_mul, zero_mul, A.zero_add, A.add_zero]

theorem e12_e11 (A : AssocAlg) : (mat2Of A).mul (e12 A) (e11 A) = (mat2Of A).zero := by
  simp only [e11, e12, corner, mat2Of, A.one_mul, zero_mul, A.zero_add]

theorem der_e11_diag (A : AssocAlg) (E : (mat2Of A).car → (mat2Of A).car)
    (hE : IsDer (mat2Of A) E) :
    (E (e11 A)).m11 = A.zero ∧ (E (e11 A)).m22 = A.zero := by
  have h := hE.2 (e11 A) (e11 A)
  rw [e11_idem A] at h
  have h1 := congrArg Mat2.m11 h
  have h2 := congrArg Mat2.m22 h
  simp only [e11, corner, mat2Of, A.one_mul, A.mul_one, zero_mul, mul_zero,
    A.zero_add, A.add_zero] at h1 h2
  exact ⟨add_cancel_left A (h := h1.symm.trans (A.add_zero _).symm), h2⟩

theorem der_e21_entries (A : AssocAlg) (E : (mat2Of A).car → (mat2Of A).car)
    (hE : IsDer (mat2Of A) E) :
    (E (e21 A)).m11 = A.neg (E (e11 A)).m12 ∧
    (E (e21 A)).m12 = A.zero ∧
    (E (e21 A)).m22 = (E (e11 A)).m12 := by
  have h := hE.2 (e11 A) (e21 A)
  rw [e11_e21 A, der_zero _ hE] at h
  have h1 := congrArg Mat2.m11 h
  have h2 := congrArg Mat2.m12 h
  have h3 := hE.2 (e21 A) (e11 A)
  rw [e21_e11 A] at h3
  have h4 := congrArg Mat2.m22 h3
  simp only [e11, e21, corner, mat2Of, A.one_mul, A.mul_one, zero_mul, mul_zero,
    A.zero_add, A.add_zero] at h1 h2 h4
  refine ⟨?_, h2.symm, h4⟩
  exact neg_unique A (by rw [A.add_comm]; exact h1.symm)

theorem mat_ext {α : Type} {X Y : Mat2 α}
    (h1 : X.m11 = Y.m11) (h2 : X.m12 = Y.m12) (h3 : X.m21 = Y.m21) (h4 : X.m22 = Y.m22) :
    X = Y := by
  cases X
  cases Y
  simp_all

theorem kill_units (A : AssocAlg) (E : (mat2Of A).car → (mat2Of A).car)
    (hE : IsDer (mat2Of A) E) :
    ∃ W : (mat2Of A).car,
      (∀ U ∈ [e11 A, e21 A, e12 A, e22 A], E U = delta0 (mat2Of A) W U) := by
  let W : (mat2Of A).car :=
    ⟨A.zero, A.neg (E (e11 A)).m12, (E (e11 A)).m21, (E (e21 A)).m21⟩
  have hd := der_e11_diag A E hE
  have he := der_e21_entries A E hE
  have hw11 : delta0 (mat2Of A) W (e11 A) =
      Mat2.mk A.zero (E (e11 A)).m12 (E (e11 A)).m21 A.zero := by
    simp only [delta0, AssocAlg.sub, W, mat2Of, e11, corner, A.one_mul, A.mul_one, zero_mul, mul_zero,
      A.zero_add, A.add_zero, neg_zero, neg_neg]
  have h11 : E (e11 A) = delta0 (mat2Of A) W (e11 A) := by
    rw [hw11]
    exact mat_ext hd.1 rfl rfl hd.2
  have hw21 : delta0 (mat2Of A) W (e21 A) =
      Mat2.mk (A.neg (E (e11 A)).m12) A.zero (E (e21 A)).m21 (E (e11 A)).m12 := by
    simp only [delta0, AssocAlg.sub, W, mat2Of, e21, A.one_mul, A.mul_one, zero_mul, mul_zero,
      A.zero_add, A.add_zero, neg_zero, neg_neg]
  have h21 : E (e21 A) = delta0 (mat2Of A) W (e21 A) := by
    rw [hw21]
    exact mat_ext he.1 he.2.1 rfl he.2.2
  let F : (mat2Of A).car → (mat2Of A).car := fun X => (mat2Of A).sub (E X) (delta0 (mat2Of A) W X)
  have hF : IsDer (mat2Of A) F := sub_der _ hE (inner_der _ W)
  have f11 : F (e11 A) = (mat2Of A).zero := by
    unfold F AssocAlg.sub
    rw [h11, (mat2Of A).add_neg_cancel]
  have f21 : F (e21 A) = (mat2Of A).zero := by
    unfold F AssocAlg.sub
    rw [h21, (mat2Of A).add_neg_cancel]
  have f12 : F (e12 A) = (mat2Of A).zero := by
    have h := hF.2 (e11 A) (e12 A)
    rw [e11_e12, f11, zero_mul, (mat2Of A).add_zero] at h
    have h' := hF.2 (e12 A) (e11 A)
    rw [e12_e11, der_zero _ hF, f11, mul_zero, (mat2Of A).zero_add] at h'
    have h'' := hF.2 (e12 A) (e21 A)
    rw [e12_e21, f11, f21, mul_zero, (mat2Of A).zero_add] at h''
    have d11 := congrArg Mat2.m11 h'
    have d12 := congrArg Mat2.m11 h''
    have d21 := congrArg Mat2.m21 h
    have d22 := congrArg Mat2.m22 h
    simp only [e11, e12, e21, corner, mat2Of, A.one_mul, A.mul_one, zero_mul, mul_zero,
      A.zero_add, A.add_zero] at d11 d12 d21 d22
    exact mat_ext d11.symm d12.symm d21 d22
  have f22 : F (e22 A) = (mat2Of A).zero := by
    have h := hF.2 (e21 A) (e12 A)
    rw [e21_e12, f12, f21, mul_zero, zero_mul, (mat2Of A).add_zero] at h
    exact h
  have aux : ∀ U, F U = (mat2Of A).zero → E U = delta0 (mat2Of A) W U := by
    intro U h
    have hh : (mat2Of A).add (E U) ((mat2Of A).neg (delta0 (mat2Of A) W U)) = (mat2Of A).zero := h
    rw [(mat2Of A).add_comm] at hh
    exact (neg_unique _ hh).trans (neg_neg _ _)
  refine ⟨W, ?_⟩
  intro U h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · exact h ▸ h11
  · exact h ▸ h21
  · exact h ▸ aux _ f12
  · exact h ▸ aux _ f22

theorem sandwich11 (A : AssocAlg) (X : (mat2Of A).car) :
    (mat2Of A).mul ((mat2Of A).mul (e11 A) X) (e11 A) = corner A X.m11 := by
  cases X
  simp only [mat2Of, e11, corner, A.one_mul, A.mul_one, zero_mul, mul_zero, A.zero_add, A.add_zero]

theorem sandwich12 (A : AssocAlg) (X : (mat2Of A).car) :
    (mat2Of A).mul ((mat2Of A).mul (e11 A) X) (e21 A) = corner A X.m12 := by
  cases X
  simp only [mat2Of, e11, e21, corner, A.one_mul, A.mul_one, zero_mul, mul_zero, A.zero_add, A.add_zero]

theorem sandwich21 (A : AssocAlg) (X : (mat2Of A).car) :
    (mat2Of A).mul ((mat2Of A).mul (e12 A) X) (e11 A) = corner A X.m21 := by
  cases X
  simp only [mat2Of, e12, e11, corner, A.one_mul, A.mul_one, zero_mul, mul_zero, A.zero_add, A.add_zero]

theorem sandwich22 (A : AssocAlg) (X : (mat2Of A).car) :
    (mat2Of A).mul ((mat2Of A).mul (e12 A) X) (e21 A) = corner A X.m22 := by
  cases X
  simp only [mat2Of, e12, e21, corner, A.one_mul, A.mul_one, zero_mul, mul_zero, A.zero_add]

theorem corner_add (A : AssocAlg) (x y : A.car) :
    corner A (A.add x y) = (mat2Of A).add (corner A x) (corner A y) := by
  simp only [corner, mat2Of, A.zero_add]

theorem corner_mul (A : AssocAlg) (x y : A.car) :
    corner A (A.mul x y) = (mat2Of A).mul (corner A x) (corner A y) := by
  simp only [corner, mat2Of, zero_mul, mul_zero, A.add_zero]

theorem sandwich_der (A : AssocAlg) (F : A.car → A.car) (hF : IsDer A F)
    (u v X : A.car) (hu : F u = A.zero) (hv : F v = A.zero) :
    F (A.mul (A.mul u X) v) = A.mul (A.mul u (F X)) v := by
  simp only [hF.2, hu, hv, zero_mul, mul_zero, A.zero_add, A.add_zero]

theorem transfer_surj (A : AssocAlg) (E : (mat2Of A).car → (mat2Of A).car)
    (hE : IsDer (mat2Of A) E) :
    ∃ D : A.car → A.car, ∃ W : (mat2Of A).car,
      IsDer A D ∧ ∀ X, E X = addC1 (mat2Of A) (phi1 A D) (delta0 (mat2Of A) W) X := by
  obtain ⟨W, hW⟩ := kill_units A E hE
  let F : (mat2Of A).car → (mat2Of A).car := fun X => (mat2Of A).sub (E X) (delta0 (mat2Of A) W X)
  have hF : IsDer (mat2Of A) F := sub_der _ hE (inner_der _ W)
  have hk : ∀ U ∈ [e11 A, e21 A, e12 A, e22 A], F U = (mat2Of A).zero := by
    intro U h
    unfold F AssocAlg.sub
    rw [hW U h, (mat2Of A).add_neg_cancel]
  have f11 : F (e11 A) = (mat2Of A).zero := hk _ (by simp)
  have f21 : F (e21 A) = (mat2Of A).zero := hk _ (by simp)
  have f12 : F (e12 A) = (mat2Of A).zero := hk _ (by simp)
  let D : A.car → A.car := fun x => (F (corner A x)).m11
  have hD : IsDer A D := by
    constructor <;> intro x y
    · have h := congrArg Mat2.m11 (hF.1 (corner A x) (corner A y))
      rw [← corner_add] at h
      exact h
    · have h := congrArg Mat2.m11 (hF.2 (corner A x) (corner A y))
      rw [← corner_mul] at h
      simp only [corner, mat2Of, zero_mul, mul_zero, A.add_zero] at h
      exact h
  have hphi : ∀ X, F X = phi1 A D X := by
    intro X
    have h11 := sandwich_der (mat2Of A) F hF (e11 A) (e11 A) X f11 f11
    have h12 := sandwich_der (mat2Of A) F hF (e11 A) (e21 A) X f11 f21
    have h21 := sandwich_der (mat2Of A) F hF (e12 A) (e11 A) X f12 f11
    have h22 := sandwich_der (mat2Of A) F hF (e12 A) (e21 A) X f12 f21
    rw [sandwich11, sandwich11] at h11
    rw [sandwich12, sandwich12] at h12
    rw [sandwich21, sandwich21] at h21
    rw [sandwich22, sandwich22] at h22
    exact mat_ext (congrArg Mat2.m11 h11).symm (congrArg Mat2.m11 h12).symm
      (congrArg Mat2.m11 h21).symm (congrArg Mat2.m11 h22).symm
  refine ⟨D, W, hD, ?_⟩
  intro X
  unfold addC1
  rw [← hphi X]
  change _ = (mat2Of A).add ((mat2Of A).add (E X) ((mat2Of A).neg (delta0 (mat2Of A) W X))) _
  rw [(mat2Of A).add_assoc, add_neg_left, (mat2Of A).add_zero]

theorem part2 : part2_morita_invariance := by
  intro A
  refine ⟨?_, ?_, ?_, mat_center A, ?_, phi_der A, phi_inner A, ?_, ?_, ?_, ?_, transfer_surj A⟩
  · intro a ha X
    cases X
    simp only [phi0, mat2Of, zero_mul, mul_zero, A.zero_add, A.add_zero]
    exact mat_ext (ha _) (ha _) (ha _) (ha _)
  · intro X hX x
    have h := congrArg Mat2.m11 (hX (corner A x))
    simpa only [psi0, corner, mat2Of, zero_mul, mul_zero, A.add_zero] using h
  · intro a
    rfl
  · intro a b
    simp only [phi0, mat2Of, zero_mul, mul_zero, A.zero_add, A.add_zero]
  · intro f g X
    rfl
  · intro f a hf
    simp only [phi0, gBracket10, phi1, der_zero A hf]
    rfl
  · intro a f X
    cases X
    simp only [phi0, phi1, gCup01, mat2Of, zero_mul, A.zero_add, A.add_zero]
  · intro f hf
    exact phi_inner_iff A f

theorem dual_comm (x y : dualNumAlg.car) : dualNumAlg.mul x y = dualNumAlg.mul y x := by
  cases x
  cases y
  simp only [dualNumAlg, DualNum.mk.injEq]
  exact ⟨Int.mul_comm _ _, by ac_rfl⟩

theorem dual_inner_zero (a x : dualNumAlg.car) : delta0 dualNumAlg a x = dualNumAlg.zero := by
  unfold delta0 AssocAlg.sub
  rw [dual_comm a x, dualNumAlg.add_neg_cancel]

theorem euler_is_der : IsDer dualNumAlg eulerDer := by
  constructor <;> intro x y <;> cases x <;> cases y
  · simp [eulerDer, dualNumAlg]
  · simp [eulerDer, dualNumAlg]

theorem euler_not_inner : ¬ IsInnerDer dualNumAlg eulerDer := by
  intro h
  obtain ⟨a, ha⟩ := h
  have hh := (ha dualX).trans (dual_inner_zero a dualX)
  have hf := congrArg DualNum.b hh
  change (1 : Int) = 0 at hf
  contradiction

theorem part3 : part3_witnesses := by
  refine ⟨dual_comm dualX, euler_is_der, euler_not_inner,
    phi_der _ _ euler_is_der, ?_, ?_, ?_, dual_inner_zero, ?_, ?_⟩
  · exact fun h => euler_not_inner ((phi_inner_iff _ _).mp h)
  · rfl
  · intro h
    have hh := congrArg (fun X => X.m11.b) h
    change (1 : Int) = 0 at hh
    contradiction
  · exact ⟨dualE12, fun _ => rfl⟩
  · intro h
    have hh := congrArg (fun X => X.m11.a) h
    change (1 : Int) = 0 at hh
    contradiction

end OMA.Aux_mo_14860

theorem OMA.solution : type_of% @OMA.S_mo_14860.main := by
  exact ⟨OMA.Aux_mo_14860.part1, OMA.Aux_mo_14860.part2, OMA.Aux_mo_14860.part3⟩
