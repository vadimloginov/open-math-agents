import OMAStatements.S_mo_14860
import Mathlib

-- Problem: mo-14860
-- Upstream: https://mathoverflow.net/questions/14860
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_14860
open OMA.S_mo_14860

local instance (A : AssocAlg) : Ring A.car :=
  letI : Add A.car := ⟨A.add⟩
  letI : Mul A.car := ⟨A.mul⟩
  letI : Neg A.car := ⟨A.neg⟩
  letI : Zero A.car := ⟨A.zero⟩
  letI : One A.car := ⟨A.one⟩
  Ring.ofMinimalAxioms A.add_assoc A.zero_add
    (fun x => (A.add_comm _ _).trans (A.add_neg_cancel x))
    A.mul_assoc A.one_mul A.mul_one A.left_distrib A.right_distrib

theorem zero_mul' (A : AssocAlg) (x : A.car) : A.mul A.zero x = A.zero :=
  zero_mul x

theorem mul_zero' (A : AssocAlg) (x : A.car) : A.mul x A.zero = A.zero :=
  mul_zero x

theorem der_zero (A : AssocAlg) (f : A.car → A.car) (h : IsDer A f) : f A.zero = A.zero := by
  have h0 := h.1 A.zero A.zero
  rw [A.zero_add] at h0
  change f 0 = f 0 + f 0 at h0
  exact (left_eq_add.mp h0)

theorem der_neg (A : AssocAlg) (f : A.car → A.car) (h : IsDer A f) (x : A.car) :
    f (A.neg x) = A.neg (f x) := by
  have h0 := h.1 x (A.neg x)
  rw [A.add_neg_cancel, der_zero A f h] at h0
  change (0 : A.car) = f x + f (-x) at h0
  change f (-x) = - f x
  exact eq_neg_of_add_eq_zero_right (h0.symm)

theorem der_sub (A : AssocAlg) (f : A.car → A.car) (h : IsDer A f) (x y : A.car) :
    f (A.sub x y) = A.sub (f x) (f y) := by
  rw [AssocAlg.sub, h.1, der_neg A f h, AssocAlg.sub]

theorem neg_add' (A : AssocAlg) (x y : A.car) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) :=
  neg_add x y

theorem mul_neg' (A : AssocAlg) (x y : A.car) : A.mul x (A.neg y) = A.neg (A.mul x y) :=
  mul_neg x y

theorem neg_mul' (A : AssocAlg) (x y : A.car) : A.mul (A.neg x) y = A.neg (A.mul x y) :=
  neg_mul x y

theorem add_cancel' (A : AssocAlg) (x y : A.car) :
    A.add x (A.add (A.neg x) y) = y := by
  rw [← A.add_assoc, A.add_neg_cancel, A.zero_add]

theorem neg_neg' (A : AssocAlg) (x : A.car) : A.neg (A.neg x) = x := neg_neg x

theorem inner_der (A : AssocAlg) (a : A.car) : IsDer A (delta0 A a) := by
  constructor
  · intro x y
    simp only [delta0, AssocAlg.sub, A.left_distrib, A.right_distrib, neg_add' A]
    change a*x + a*y + (-(x*a) + -(y*a)) = a*x + -(x*a) + (a*y + -(y*a))
    ac_rfl
  · intro x y
    simp only [delta0, AssocAlg.sub, A.left_distrib, A.right_distrib, mul_neg' A, neg_mul' A, A.mul_assoc]
    change a*(x*y) + -(x*(y*a)) =
      x*(a*y) + -(x*(y*a)) + (a*(x*y) + -(x*(a*y)))
    calc
      _ = x*(a*y) + -(x*(a*y)) + (a*(x*y) + -(x*(y*a))) := by rw [add_neg_cancel, zero_add]
      _ = _ := by ac_rfl


theorem bracket_der (A : AssocAlg) (f g : A.car → A.car) (hf : IsDer A f) (hg : IsDer A g) :
    IsDer A (gBracket11 A f g) := by
  constructor
  · intro x y
    simp only [gBracket11, AssocAlg.sub, hg.1, hf.1, neg_add' A]
    change f (g x) + f (g y) + (-g (f x) + -g (f y)) =
      f (g x) + -g (f x) + (f (g y) + -g (f y))
    ac_rfl
  · intro x y
    simp only [gBracket11, AssocAlg.sub, hg.2, hf.2, hg.1, hf.1,
      neg_add' A, A.left_distrib, A.right_distrib, mul_neg' A, neg_mul' A]
    change x * f (g y) + f x * g y + (g x * f y + f (g x) * y) +
      ((-(x * g (f y)) + -(g x * f y)) + (-(f x * g y) + -(g (f x) * y))) =
      x * f (g y) + -(x * g (f y)) + (f (g x) * y + -(g (f x) * y))
    calc
      _ = (f x * g y + -(f x * g y)) + (g x * f y + -(g x * f y)) +
        (x * f (g y) + -(x * g (f y)) + (f (g x) * y + -(g (f x) * y))) := by ac_rfl
      _ = _ := by rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]

theorem part_one : part1_gerstenhaber := by
  intro A
  refine ⟨?_, inner_der A, bracket_der A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a x y
    have h := (inner_der A a).2 x y
    rw [delta1, h, AssocAlg.sub, neg_add' A]
    change x * delta0 A a y + (-(x * delta0 A a y) + -(delta0 A a x * y)) + delta0 A a x * y = 0
    rw [← add_assoc, add_neg_cancel, zero_add, neg_add_cancel]
  · intro f x
    exact A.add_neg_cancel _
  · intro f g x
    simp only [gBracket11, AssocAlg.sub, neg_add' A, neg_neg' A]
    exact A.add_comm _ _
  · intro f g h x hf hg hh
    simp only [gBracket11, AssocAlg.sub, hf.1, hg.1, hh.1,
      der_neg A f hf, der_neg A g hg, der_neg A h hh, neg_add' A, neg_neg' A]
    change (f (g (h x)) + -f (h (g x)) + (-g (h (f x)) + h (g (f x)))) +
      ((g (h (f x)) + -g (f (h x)) + (-h (f (g x)) + f (h (g x)))) +
      (h (f (g x)) + -h (g (f x)) + (-f (g (h x)) + g (f (h x))))) = 0
    calc
      _ = (f (g (h x)) + -f (g (h x))) + (f (h (g x)) + -f (h (g x))) +
        (g (h (f x)) + -g (h (f x))) + (g (f (h x)) + -g (f (h x))) +
        (h (f (g x)) + -h (f (g x))) + (h (g (f x)) + -h (g (f x))) := by ac_rfl
      _ = _ := by simp only [add_neg_cancel, zero_add]
  · intro f a hf x
    simp only [gBracket11, delta0, gBracket10, AssocAlg.sub, hf.1, hf.2,
      der_neg A f hf, neg_add' A, neg_neg' A]
    change (a * f x + f a * x) + (-(x * f a) + -(f x * a)) +
      (-(a * f x) + f x * a) = f a * x + -(x * f a)
    calc
      _ = (a * f x + -(a * f x)) + (f x * a + -(f x * a)) + (f a * x + -(x * f a)) := by ac_rfl
      _ = _ := by rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]
  · intro f a hf ha x
    have h := congrArg f (ha x)
    rw [hf.2, hf.2, ha (f x)] at h
    change f x * a + f a * x = x * f a + f x * a at h
    rw [add_comm (f x * a)] at h
    exact add_right_cancel h
  · intro a f ha hf
    constructor
    · intro x y
      simp only [gCup01, hf.1, A.left_distrib]
    · intro x y
      simp only [gCup01, hf.2, A.left_distrib, ← A.mul_assoc, ha x]
  · intro a b ha x
    simp only [gCup01, delta0, AssocAlg.sub, A.left_distrib, mul_neg' A, ← A.mul_assoc, ha x]
  · intro f g a hf _ _ x
    simp only [gBracket11, gCup01, gBracket10, addC1, AssocAlg.sub, hf.2,
      A.left_distrib, mul_neg' A]
    change a * f (g x) + f a * g x + -(a * g (f x)) =
      f a * g x + (a * f (g x) + -(a * g (f x)))
    ac_rfl


theorem shuffle (A : AssocAlg) (a b c d : A.car) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  change a + b + (c + d) = a + c + (b + d)
  ac_rfl

def pUnit (A : AssocAlg) : (mat2Of A).car := ⟨A.one, A.zero, A.zero, A.zero⟩
def qUnit (A : AssocAlg) : (mat2Of A).car := ⟨A.zero, A.one, A.zero, A.zero⟩
def rUnit (A : AssocAlg) : (mat2Of A).car := ⟨A.zero, A.zero, A.one, A.zero⟩
def sUnit (A : AssocAlg) : (mat2Of A).car := ⟨A.zero, A.zero, A.zero, A.one⟩
def corner (A : AssocAlg) (x : A.car) : (mat2Of A).car := ⟨x, A.zero, A.zero, A.zero⟩

theorem diag_center (A : AssocAlg) (a : A.car) (ha : IsCenter A a) :
    IsCenter (mat2Of A) (phi0 A a) := by
  intro X
  change ∀ x : A.car, A.mul a x = A.mul x a at ha
  simp only [mat2Of, phi0, zero_mul' A, mul_zero' A, A.zero_add, A.add_zero, ha]

theorem center_psi (A : AssocAlg) (X : (mat2Of A).car) (hX : IsCenter (mat2Of A) X) :
    IsCenter A (psi0 A X) := by
  intro x
  have h := congrArg Mat2.m11 (hX (corner A x))
  simpa only [mat2Of, corner, psi0, mul_zero' A, zero_mul' A, A.add_zero] using h

theorem center_diag (A : AssocAlg) (X : (mat2Of A).car) (hX : IsCenter (mat2Of A) X) :
    phi0 A (psi0 A X) = X := by
  have h := hX (pUnit A)
  have h12 := congrArg Mat2.m12 h
  have h21 := congrArg Mat2.m21 h
  have h' := congrArg Mat2.m12 (hX (qUnit A))
  simp only [mat2Of, pUnit, qUnit, zero_mul' A, mul_zero' A,
    A.one_mul, A.mul_one, A.zero_add, A.add_zero] at h12 h21 h'
  cases X
  simp only [phi0, psi0, mat2Of, Mat2.mk.injEq]
  exact ⟨trivial, h12, h21.symm, h'⟩

theorem diag_mul (A : AssocAlg) (a b : A.car) :
    phi0 A (A.mul a b) = (mat2Of A).mul (phi0 A a) (phi0 A b) := by
  simp only [phi0, mat2Of, zero_mul' A, mul_zero' A, A.add_zero, A.zero_add]

theorem phi_der (A : AssocAlg) (f : A.car → A.car) (hf : IsDer A f) :
    IsDer (mat2Of A) (phi1 A f) := by
  constructor
  · intro X Y
    simp only [phi1, mat2Of, hf.1]
  · intro X Y
    simp only [phi1, mat2Of, hf.1, hf.2, Mat2.mk.injEq]
    exact ⟨shuffle A _ _ _ _, shuffle A _ _ _ _, shuffle A _ _ _ _, shuffle A _ _ _ _⟩

theorem phi_inner (A : AssocAlg) (a : A.car) (X : (mat2Of A).car) :
    phi1 A (delta0 A a) X = delta0 (mat2Of A) (phi0 A a) X := by
  simp only [phi1, delta0, AssocAlg.sub, mat2Of, phi0,
    zero_mul' A, mul_zero' A, A.add_zero, A.zero_add]

theorem phi_bracket (A : AssocAlg) (f g : A.car → A.car) (X : (mat2Of A).car) :
    phi1 A (gBracket11 A f g) X = gBracket11 (mat2Of A) (phi1 A f) (phi1 A g) X := rfl

theorem phi_action (A : AssocAlg) (f : A.car → A.car) (a : A.car) (hf : IsDer A f) :
    phi0 A (gBracket10 f a) = gBracket10 (phi1 A f) (phi0 A a) := by
  simp only [gBracket10, phi0, phi1, der_zero A f hf]
  rfl

theorem phi_cup (A : AssocAlg) (a : A.car) (f : A.car → A.car) (X : (mat2Of A).car) :
    phi1 A (gCup01 A a f) X = gCup01 (mat2Of A) (phi0 A a) (phi1 A f) X := by
  simp only [gCup01, phi1, phi0, mat2Of, zero_mul' A, A.add_zero, A.zero_add]

theorem phi_inner_iff (A : AssocAlg) (f : A.car → A.car) :
    IsInnerDer (mat2Of A) (phi1 A f) ↔ IsInnerDer A f := by
  constructor
  · rintro ⟨W, hW⟩
    refine ⟨W.m11, fun x => ?_⟩
    have h := congrArg Mat2.m11 (hW (phi0 A x))
    simpa only [phi1, phi0, delta0, AssocAlg.sub, mat2Of, zero_mul' A, mul_zero' A, A.add_zero] using h
  · rintro ⟨a, ha⟩
    refine ⟨phi0 A a, fun X => ?_⟩
    rw [show f = delta0 A a from funext ha]
    exact phi_inner A a X


theorem der_diff (A : AssocAlg) (f g : A.car → A.car) (hf : IsDer A f) (hg : IsDer A g) :
    IsDer A (fun x => A.sub (f x) (g x)) := by
  constructor
  · intro x y
    simp only [AssocAlg.sub, hf.1, hg.1, neg_add' A]
    exact shuffle A _ _ _ _
  · intro x y
    simp only [AssocAlg.sub, hf.2, hg.2, neg_add' A, A.left_distrib, A.right_distrib,
      mul_neg' A, neg_mul' A]
    exact shuffle A _ _ _ _

theorem sub_self' (A : AssocAlg) (x : A.car) : A.sub x x = A.zero := A.add_neg_cancel x

theorem sub_add' (A : AssocAlg) (x y : A.car) : A.add (A.sub x y) y = x := by
  change x - y + y = x
  exact sub_add_cancel x y

theorem neg_add_eq_zero' (A : AssocAlg) (x y : A.car) (h : A.add x y = A.zero) :
    y = A.neg x := by
  change x + y = 0 at h
  exact eq_neg_of_add_eq_zero_right h

theorem double_eq' (A : AssocAlg) (x : A.car) (h : x = A.add x x) : x = A.zero := by
  change x = x + x at h
  exact left_eq_add.mp h

theorem neg_zero' (A : AssocAlg) : A.neg A.zero = A.zero := by
  change -(0 : A.car) = 0
  exact neg_zero

theorem add_eq_neg' (A : AssocAlg) (x y : A.car) : A.add x (A.neg y) = A.zero ↔ x = y := by
  change x - y = 0 ↔ x = y
  exact sub_eq_zero

theorem sub_zero' (A : AssocAlg) (x : A.car) : A.sub x A.zero = x := by
  change x - 0 = x
  exact sub_zero x

theorem p_p (A : AssocAlg) :
    (mat2Of A).mul (pUnit A) (pUnit A) = pUnit A := by
  simp only [mat2Of, pUnit, zero_mul' A, mul_zero' A, A.one_mul, A.zero_add, A.add_zero]

theorem p_q (A : AssocAlg) :
    (mat2Of A).mul (pUnit A) (qUnit A) = qUnit A := by
  simp only [mat2Of, pUnit, qUnit, zero_mul' A, mul_zero' A, A.one_mul, A.zero_add, A.add_zero]

theorem q_p (A : AssocAlg) :
    (mat2Of A).mul (qUnit A) (pUnit A) = (mat2Of A).zero := by
  simp only [mat2Of, qUnit, pUnit, zero_mul' A, mul_zero' A, A.zero_add]

theorem p_r (A : AssocAlg) :
    (mat2Of A).mul (pUnit A) (rUnit A) = (mat2Of A).zero := by
  simp only [mat2Of, pUnit, rUnit, zero_mul' A, mul_zero' A, A.zero_add]

theorem q_r (A : AssocAlg) :
    (mat2Of A).mul (qUnit A) (rUnit A) = pUnit A := by
  simp only [mat2Of, pUnit, qUnit, rUnit, zero_mul' A, mul_zero' A, A.one_mul, A.zero_add]

theorem normalizePQ (A : AssocAlg) (E : (mat2Of A).car → (mat2Of A).car) (hE : IsDer (mat2Of A) E) :
    ∃ W : (mat2Of A).car, E (pUnit A) = delta0 (mat2Of A) W (pUnit A) ∧
      E (qUnit A) = delta0 (mat2Of A) W (qUnit A) := by
  have hp := hE.2 (pUnit A) (pUnit A)
  rw [p_p A] at hp
  have hp11 := congrArg Mat2.m11 hp
  have hp22 := congrArg Mat2.m22 hp
  simp only [mat2Of, pUnit, zero_mul' A, mul_zero' A, A.one_mul, A.mul_one,
    A.zero_add, A.add_zero] at hp11 hp22
  have h11 := double_eq' A _ hp11
  have h22 := hp22
  have hpq := hE.2 (pUnit A) (qUnit A)
  rw [p_q A] at hpq
  have hqp := hE.2 (qUnit A) (pUnit A)
  rw [q_p A, der_zero (mat2Of A) E hE] at hqp
  have hq21 := congrArg Mat2.m21 hpq
  have hq22 := congrArg Mat2.m22 hpq
  have hq11 := congrArg Mat2.m11 hqp
  simp only [mat2Of, pUnit, qUnit, zero_mul' A, mul_zero' A, A.one_mul, A.mul_one,
    A.zero_add, A.add_zero] at hq21 hq22 hq11
  have hq11' := neg_add_eq_zero' A _ _ hq11.symm
  let W : (mat2Of A).car := ⟨(E (qUnit A)).m12, A.neg (E (pUnit A)).m12, (E (pUnit A)).m21, A.zero⟩
  refine ⟨W, ?_, ?_⟩
  · have h : E (pUnit A) = ⟨(E (pUnit A)).m11, (E (pUnit A)).m12, (E (pUnit A)).m21,
      (E (pUnit A)).m22⟩ := by cases E (pUnit A); rfl
    rw [h]
    simp only [delta0, AssocAlg.sub, W, mat2Of, pUnit, zero_mul' A, mul_zero' A,
      A.one_mul, A.mul_one, A.zero_add, A.add_zero, neg_zero' A, neg_neg' A,
      A.add_neg_cancel, h11, h22]
  · have h : E (qUnit A) = ⟨(E (qUnit A)).m11, (E (qUnit A)).m12, (E (qUnit A)).m21,
      (E (qUnit A)).m22⟩ := by cases E (qUnit A); rfl
    rw [h]
    simp only [delta0, AssocAlg.sub, W, mat2Of, qUnit, zero_mul' A, mul_zero' A,
      A.one_mul, A.mul_one, A.zero_add, A.add_zero, neg_zero' A,
      hq11', hq21, hq22]
    rfl


theorem matrix_ext (A : AssocAlg) (X Y : (mat2Of A).car)
    (h11 : X.m11 = Y.m11) (h12 : X.m12 = Y.m12) (h21 : X.m21 = Y.m21) (h22 : X.m22 = Y.m22) :
    X = Y := by
  cases X
  cases Y
  cases h11
  cases h12
  cases h21
  cases h22
  rfl

theorem vanishesR (A : AssocAlg) (F : (mat2Of A).car → (mat2Of A).car)
    (hF : IsDer (mat2Of A) F) (hp : F (pUnit A) = (mat2Of A).zero)
    (hq : F (qUnit A) = (mat2Of A).zero) :
    F (rUnit A) = (mat2Of A).zero := by
  have hpr := hF.2 (pUnit A) (rUnit A)
  rw [p_r A, der_zero (mat2Of A) F hF, hp, zero_mul' (mat2Of A), (mat2Of A).add_zero] at hpr
  have hqr := hF.2 (qUnit A) (rUnit A)
  rw [q_r A, hp, hq, zero_mul' (mat2Of A), (mat2Of A).add_zero] at hqr
  have h11 := congrArg Mat2.m11 hpr
  have h12 := congrArg Mat2.m12 hpr
  have h21 := congrArg Mat2.m11 hqr
  have h22 := congrArg Mat2.m12 hqr
  simp only [mat2Of, pUnit, qUnit, A.one_mul, zero_mul' A, A.add_zero, A.zero_add] at h11 h12 h21 h22
  exact matrix_ext A _ _ h11.symm h12.symm h21.symm h22.symm

theorem p_corner (A : AssocAlg) (x : A.car) :
    (mat2Of A).mul (pUnit A) (corner A x) = corner A x := by
  simp only [mat2Of, pUnit, corner, A.one_mul, zero_mul' A, A.zero_add, A.add_zero]

theorem corner_p (A : AssocAlg) (x : A.car) :
    (mat2Of A).mul (corner A x) (pUnit A) = corner A x := by
  simp only [mat2Of, pUnit, corner, A.mul_one, mul_zero' A, A.zero_add, A.add_zero]

theorem corner_add (A : AssocAlg) (x y : A.car) :
    corner A (A.add x y) = (mat2Of A).add (corner A x) (corner A y) := by
  simp only [corner, mat2Of, A.zero_add]

theorem corner_mul (A : AssocAlg) (x y : A.car) :
    corner A (A.mul x y) = (mat2Of A).mul (corner A x) (corner A y) := by
  simp only [corner, mat2Of, mul_zero' A, zero_mul' A, A.zero_add, A.add_zero]

theorem corner_image (A : AssocAlg) (F : (mat2Of A).car → (mat2Of A).car)
    (hF : IsDer (mat2Of A) F) (hp : F (pUnit A) = (mat2Of A).zero) (x : A.car) :
    F (corner A x) = corner A (F (corner A x)).m11 := by
  have hpx := hF.2 (pUnit A) (corner A x)
  rw [p_corner A, hp, zero_mul' (mat2Of A), (mat2Of A).add_zero] at hpx
  have hxp := hF.2 (corner A x) (pUnit A)
  rw [corner_p A, hp, mul_zero' (mat2Of A), (mat2Of A).zero_add] at hxp
  have h12 := congrArg Mat2.m12 hxp
  have h21 := congrArg Mat2.m21 hpx
  have h22 := congrArg Mat2.m22 hpx
  simp only [mat2Of, pUnit, mul_zero' A, zero_mul' A, A.zero_add] at h12 h21 h22
  exact matrix_ext A _ _ rfl h12 h21 h22

theorem corner_der (A : AssocAlg) (F : (mat2Of A).car → (mat2Of A).car)
    (hF : IsDer (mat2Of A) F) :
    IsDer A (fun x => (F (corner A x)).m11) := by
  constructor
  · intro x y
    have h := congrArg Mat2.m11 (hF.1 (corner A x) (corner A y))
    rw [← corner_add A] at h
    exact h
  · intro x y
    have h := congrArg Mat2.m11 (hF.2 (corner A x) (corner A y))
    rw [← corner_mul A] at h
    simp only [corner, mat2Of, mul_zero' A, zero_mul' A, A.add_zero] at h
    exact h

theorem split_mat (A : AssocAlg) (X : (mat2Of A).car) :
    X = (mat2Of A).add
      ((mat2Of A).add (corner A X.m11) ((mat2Of A).mul (corner A X.m12) (qUnit A)))
      ((mat2Of A).add ((mat2Of A).mul (rUnit A) (corner A X.m21))
        ((mat2Of A).mul ((mat2Of A).mul (rUnit A) (corner A X.m22)) (qUnit A))) := by
  cases X
  simp only [mat2Of, corner, qUnit, rUnit, A.one_mul, A.mul_one, mul_zero' A, zero_mul' A,
    A.zero_add, A.add_zero]

theorem entrywise_of_vanish (A : AssocAlg) (F : (mat2Of A).car → (mat2Of A).car)
    (hF : IsDer (mat2Of A) F) (hp : F (pUnit A) = (mat2Of A).zero)
    (hq : F (qUnit A) = (mat2Of A).zero) :
    ∀ X, F X = phi1 A (fun x => (F (corner A x)).m11) X := by
  have hr := vanishesR A F hF hp hq
  intro X
  have h := congrArg F (split_mat A X)
  simp only [hF.1, hF.2, hq, hr, mul_zero' (mat2Of A), zero_mul' (mat2Of A),
    (mat2Of A).add_zero, (mat2Of A).zero_add] at h
  have h1 := corner_image A F hF hp X.m11
  have h2 := corner_image A F hF hp X.m12
  have h3 := corner_image A F hF hp X.m21
  have h4 := corner_image A F hF hp X.m22
  rw [h1, h2, h3, h4] at h
  simp only [mat2Of, corner, qUnit, rUnit, A.one_mul, A.mul_one, mul_zero' A, zero_mul' A,
    A.zero_add, A.add_zero] at h
  exact h

theorem surj (A : AssocAlg) (E : (mat2Of A).car → (mat2Of A).car) (hE : IsDer (mat2Of A) E) :
    ∃ D : A.car → A.car, ∃ W : (mat2Of A).car,
      IsDer A D ∧ ∀ X, E X = addC1 (mat2Of A) (phi1 A D) (delta0 (mat2Of A) W) X := by
  obtain ⟨W, hWp, hWq⟩ := normalizePQ A E hE
  let F := fun X => (mat2Of A).sub (E X) (delta0 (mat2Of A) W X)
  have hF : IsDer (mat2Of A) F := der_diff (mat2Of A) E _ hE (inner_der (mat2Of A) W)
  have hp : F (pUnit A) = (mat2Of A).zero := by
    dsimp only [F]
    rw [hWp, sub_self']
  have hq : F (qUnit A) = (mat2Of A).zero := by
    dsimp only [F]
    rw [hWq, sub_self']
  let D : A.car → A.car := fun x => (F (corner A x)).m11
  refine ⟨D, W, corner_der A F hF, fun X => ?_⟩
  have hh : F X = phi1 A D X := entrywise_of_vanish A F hF hp hq X
  change E X = (mat2Of A).add (phi1 A D X) (delta0 (mat2Of A) W X)
  rw [← hh]
  exact (sub_add' (mat2Of A) (E X) (delta0 (mat2Of A) W X)).symm

theorem part_two : part2_morita_invariance := by
  intro A
  exact ⟨diag_center A, center_psi A, fun _ => rfl, center_diag A, diag_mul A, phi_der A,
    phi_inner A, phi_bracket A, phi_action A, phi_cup A, fun f _ => phi_inner_iff A f, surj A⟩


theorem dual_comm (a b : dualNumAlg.car) :
    dualNumAlg.mul a b = dualNumAlg.mul b a := by
  change DualNum.mk (a.a * b.a) (a.a * b.b + a.b * b.a) =
    DualNum.mk (b.a * a.a) (b.a * a.b + b.b * a.a)
  congr 1
  · exact Int.mul_comm _ _
  · rw [Int.mul_comm a.a b.b, Int.mul_comm a.b b.a, Int.add_comm]

theorem dual_inner_zero (a x : dualNumAlg.car) :
    delta0 dualNumAlg a x = dualNumAlg.zero := by
  rw [delta0, dual_comm a x, sub_self']

theorem euler_is_der : IsDer dualNumAlg eulerDer := by
  constructor
  · intro x y
    change DualNum.mk 0 (x.b + y.b) = DualNum.mk (0 + 0) (x.b + y.b)
    rfl
  · intro x y
    change DualNum.mk 0 (x.a * y.b + x.b * y.a) =
      DualNum.mk (x.a * 0 + 0 * y.a) (x.a * y.b + x.b * 0 + (0 * y.b + x.b * y.a))
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]

theorem dual_not_inner : ¬ IsInnerDer dualNumAlg eulerDer := by
  rintro ⟨a, ha⟩
  have h := (ha dualX).trans (dual_inner_zero a dualX)
  have hb := congrArg DualNum.b h
  change (1 : Int) = 0 at hb
  exact (by decide : (1 : Int) ≠ 0) hb

theorem part_three : part3_witnesses := by
  refine ⟨dual_comm dualX, euler_is_der, dual_not_inner,
    phi_der dualNumAlg eulerDer euler_is_der,
    fun h => dual_not_inner ((phi_inner_iff dualNumAlg eulerDer).1 h),
    rfl, ?_, dual_inner_zero, ⟨⟨dualE12, fun _ => rfl⟩, ?_⟩⟩
  · intro h
    have hb := congrArg (fun X : (mat2Of dualNumAlg).car => X.m11.b) h
    change (1 : Int) = 0 at hb
    exact (by decide : (1 : Int) ≠ 0) hb
  · intro h
    have ha := congrArg (fun X : (mat2Of dualNumAlg).car => X.m11.a) h
    change (1 : Int) = 0 at ha
    exact (by decide : (1 : Int) ≠ 0) ha

end OMA.Aux_mo_14860

theorem OMA.solution : type_of% @OMA.S_mo_14860.main := by
  exact ⟨OMA.Aux_mo_14860.part_one, OMA.Aux_mo_14860.part_two, OMA.Aux_mo_14860.part_three⟩
