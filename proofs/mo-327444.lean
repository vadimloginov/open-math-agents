import OMAStatements.S_mo_327444
import Mathlib

-- Problem: mo-327444
-- Upstream: https://mathoverflow.net/questions/327444
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.P327444

open OMA.S_mo_327444

universe v

section Alg
variable (D : S1DGA.{v})

theorem kadd_zero (x : D.A) : D.add x D.zero = x := by
  rw [D.add_comm]; exact D.zero_add x

theorem kadd_neg (x : D.A) : D.add x (D.neg x) = D.zero := by
  rw [D.add_comm]; exact D.add_left_neg x

theorem kadd_left_comm (x y z : D.A) : D.add x (D.add y z) = D.add y (D.add x z) := by
  rw [← D.add_assoc, D.add_comm x y, D.add_assoc]

theorem kadd_left_cancel {a b c : D.A} (h : D.add a b = D.add a c) : b = c := by
  have h2 := congrArg (D.add (D.neg a)) h
  rw [← D.add_assoc, ← D.add_assoc, D.add_left_neg, D.zero_add, D.zero_add] at h2
  exact h2

theorem keq_neg_of_add {a b : D.A} (h : D.add a b = D.zero) : a = D.neg b := by
  apply kadd_left_cancel D (a := b)
  rw [D.add_comm b a, h, kadd_neg D]

theorem kneg_zero : D.neg D.zero = D.zero :=
  (keq_neg_of_add D (D.zero_add D.zero)).symm

theorem kneg_neg (x : D.A) : D.neg (D.neg x) = x :=
  (keq_neg_of_add D (kadd_neg D x)).symm

theorem kneg_add (x y : D.A) : D.neg (D.add x y) = D.add (D.neg x) (D.neg y) := by
  have h : D.add (D.add (D.neg x) (D.neg y)) (D.add x y) = D.zero := by
    rw [D.add_assoc, kadd_left_comm D (D.neg y) x y, ← D.add_assoc, D.add_left_neg,
      D.add_left_neg, D.zero_add]
  exact (keq_neg_of_add D h).symm

theorem kmul_zero (x : D.A) : D.mul x D.zero = D.zero := by
  apply kadd_left_cancel D (a := D.mul x D.zero)
  rw [← D.left_distrib, D.zero_add, kadd_zero D]

theorem kzero_mul (x : D.A) : D.mul D.zero x = D.zero := by
  apply kadd_left_cancel D (a := D.mul D.zero x)
  rw [← D.right_distrib, D.zero_add, kadd_zero D]

theorem kmul_neg (x y : D.A) : D.mul x (D.neg y) = D.neg (D.mul x y) := by
  apply keq_neg_of_add D
  rw [← D.left_distrib, D.add_left_neg, kmul_zero D]

theorem kneg_mul (x y : D.A) : D.mul (D.neg x) y = D.neg (D.mul x y) := by
  apply keq_neg_of_add D
  rw [← D.right_distrib, D.add_left_neg, kzero_mul D]

theorem kd_zero : D.d D.zero = D.zero := by
  apply kadd_left_cancel D (a := D.d D.zero)
  rw [← D.d_add, D.zero_add, kadd_zero D]

theorem kd_neg (x : D.A) : D.d (D.neg x) = D.neg (D.d x) := by
  apply keq_neg_of_add D
  rw [← D.d_add, D.add_left_neg, kd_zero D]

theorem kiota_zero : D.iota D.zero = D.zero := by
  apply kadd_left_cancel D (a := D.iota D.zero)
  rw [← D.iota_add, D.zero_add, kadd_zero D]

theorem kiota_neg (x : D.A) : D.iota (D.neg x) = D.neg (D.iota x) := by
  apply keq_neg_of_add D
  rw [← D.iota_add, D.add_left_neg, kiota_zero D]

theorem kd_one : D.d D.one = D.zero := by
  have h := D.d_mul (p := 0) (x := D.one) (y := D.one) D.deg_one
  rw [D.one_mul, if_neg (show ¬ (0 % 2 = 1) by decide), D.mul_one, D.one_mul] at h
  apply kadd_left_cancel D (a := D.d D.one)
  rw [kadd_zero D, ← h]

theorem ksub_eq_zero_iff (x y : D.A) : sub D x y = D.zero ↔ x = y := by
  constructor
  · intro h
    have h2 := keq_neg_of_add D h
    rw [kneg_neg D] at h2
    exact h2
  · intro h
    rw [h]
    exact kadd_neg D y

theorem kneg_eq_zero_iff (x : D.A) : D.neg x = D.zero ↔ x = D.zero := by
  constructor
  · intro h
    rw [← kneg_neg D x, h, kneg_zero D]
  · intro h
    rw [h, kneg_zero D]

theorem keq_of_add_zero {L R : D.A} (z : D.A) (hz : z = D.zero) (h : L = D.add R z) : L = R := by
  rw [h, hz, kadd_zero D]

theorem kzz (t m : D.A) : D.add (D.add t (D.neg t)) (D.add m (D.neg m)) = D.zero := by
  rw [kadd_neg D, kadd_neg D, D.zero_add]

theorem klie_zero : lie D D.zero = D.zero := by
  simp only [lie, kiota_zero D, kd_zero D, D.zero_add]

theorem klie_add (x y : D.A) : lie D (D.add x y) = D.add (lie D x) (lie D y) := by
  simp only [lie, D.d_add, D.iota_add]
  have : Std.Associative D.add := ⟨D.add_assoc⟩
  have : Std.Commutative D.add := ⟨D.add_comm⟩
  ac_rfl

theorem klie_neg (x : D.A) : lie D (D.neg x) = D.neg (lie D x) := by
  simp only [lie, kd_neg D, kiota_neg D, kneg_add D]

theorem klie_d (x : D.A) : lie D (D.d x) = D.d (lie D x) := by
  simp only [lie, D.d_sq, D.d_add, kiota_zero D, kadd_zero D, D.zero_add]

theorem klie_iota (x : D.A) : lie D (D.iota x) = D.iota (lie D x) := by
  simp only [lie, D.iota_sq, D.iota_add, kd_zero D, D.zero_add, kadd_zero D]

theorem kiota_d_inv {x : D.A} (h : lie D x = D.zero) :
    D.iota (D.d x) = D.neg (D.d (D.iota x)) := by
  apply keq_neg_of_add D
  rw [D.add_comm]
  exact h

theorem kcomm_even {p q : Nat} {x y : D.A} (hx : D.Deg p x) (hy : D.Deg q y)
    (h : ¬ (p % 2 = 1 ∧ q % 2 = 1)) : D.mul x y = D.mul y x := by
  rw [D.graded_comm hx hy, if_neg h]

theorem kL_mul {p : Nat} {x : D.A} (y : D.A) (hx : D.Deg p x) :
    lie D (D.mul x y) = D.add (D.mul (lie D x) y) (D.mul x (lie D y)) := by
  have hA : D.d (D.mul (D.iota x) y) = D.add (D.mul (D.d (D.iota x)) y)
      (if (p + 1) % 2 = 1 then D.neg (D.mul (D.iota x) (D.d y)) else D.mul (D.iota x) (D.d y)) := by
    cases p with
    | zero =>
      simp only [D.iota_deg0 hx, kzero_mul D, kd_zero D, D.zero_add, kneg_zero D, ite_self]
    | succ k =>
      rw [D.d_mul (D.deg_iota hx)]
      have hk : (k + 1 + 1) % 2 = k % 2 := by omega
      rw [hk]
  have hz : D.add (D.add (D.mul (D.iota x) (D.d y)) (D.neg (D.mul (D.iota x) (D.d y))))
      (D.add (D.mul (D.d x) (D.iota y)) (D.neg (D.mul (D.d x) (D.iota y)))) = D.zero :=
    kzz D _ _
  refine keq_of_add_zero D _ hz ?_
  have : Std.Associative D.add := ⟨D.add_assoc⟩
  have : Std.Commutative D.add := ⟨D.add_comm⟩
  unfold lie
  rw [D.iota_mul hx, D.d_add, hA, D.d_mul hx, D.iota_add, D.iota_mul (D.deg_d hx)]
  by_cases hs : p % 2 = 1
  · have hs' : ¬ ((p + 1) % 2 = 1) := by omega
    simp only [if_pos hs, if_neg hs', kd_neg D, kiota_neg D, D.d_mul hx, D.iota_mul hx,
      kneg_add D, kneg_neg D, D.right_distrib, D.left_distrib]
    ac_rfl
  · have hs' : (p + 1) % 2 = 1 := by omega
    simp only [if_pos hs', if_neg hs, D.d_mul hx, D.iota_mul hx, D.right_distrib,
      D.left_distrib]
    ac_rfl

theorem kbL {x : D.A} (h : IsBasic D x) : lie D x = D.zero := h.1
theorem kbI {x : D.A} (h : IsBasic D x) : D.iota x = D.zero := h.2
theorem kiL {x : D.A} (h : IsInv D x) : lie D x = D.zero := h

theorem kbasic_mk {x : D.A} (h1 : lie D x = D.zero) (h2 : D.iota x = D.zero) : IsBasic D x :=
  ⟨h1, h2⟩

theorem kbasic_add {x y : D.A} (hx : IsBasic D x) (hy : IsBasic D y) : IsBasic D (D.add x y) :=
  kbasic_mk D (by rw [klie_add D, kbL D hx, kbL D hy, D.zero_add])
    (by rw [D.iota_add, kbI D hx, kbI D hy, D.zero_add])

theorem kbasic_neg {x : D.A} (hx : IsBasic D x) : IsBasic D (D.neg x) :=
  kbasic_mk D (by rw [klie_neg D, kbL D hx, kneg_zero D])
    (by rw [kiota_neg D, kbI D hx, kneg_zero D])

theorem kbasic_d {x : D.A} (hx : IsBasic D x) : IsBasic D (D.d x) := by
  refine kbasic_mk D ?_ ?_
  · rw [klie_d D, kbL D hx, kd_zero D]
  · rw [kiota_d_inv D (kbL D hx), kbI D hx, kd_zero D, kneg_zero D]

theorem kbasic_mul {p : Nat} {x y : D.A} (hd : D.Deg p x) (hx : IsBasic D x) (hy : IsBasic D y) :
    IsBasic D (D.mul x y) := by
  refine kbasic_mk D ?_ ?_
  · rw [kL_mul D y hd, kbL D hx, kbL D hy, kzero_mul D, kmul_zero D, D.zero_add]
  · simp only [D.iota_mul hd, kbI D hx, kbI D hy, kzero_mul D, kmul_zero D, kneg_zero D,
      ite_self, D.zero_add]

variable (C : S1Connection D)

theorem kiotaF : D.iota (D.d C.theta) = D.zero := by
  rw [kiota_d_inv D C.inv_theta, C.iota_theta, kd_one D, kneg_zero D]

theorem klieF : lie D (D.d C.theta) = D.zero := by
  rw [klie_d D, kiL D C.inv_theta, kd_zero D]

theorem kbasicF : IsBasic D (D.d C.theta) := kbasic_mk D (klieF D C) (kiotaF D C)

theorem kdegF : D.Deg 2 (D.d C.theta) := D.deg_d C.deg_theta

theorem kiota_theta_mul (z : D.A) :
    D.iota (D.mul C.theta z) = D.add z (D.neg (D.mul C.theta (D.iota z))) := by
  rw [D.iota_mul C.deg_theta, C.iota_theta, D.one_mul, if_pos (show 1 % 2 = 1 by decide)]

theorem kd_theta_mul (z : D.A) :
    D.d (D.mul C.theta z) = D.add (D.mul (D.d C.theta) z) (D.neg (D.mul C.theta (D.d z))) := by
  rw [D.d_mul C.deg_theta, if_pos (show 1 % 2 = 1 by decide)]

theorem klie_theta_mul (z : D.A) : lie D (D.mul C.theta z) = D.mul C.theta (lie D z) := by
  rw [kL_mul D z C.deg_theta, kiL D C.inv_theta, kzero_mul D, D.zero_add]

theorem kiota_hor (x : D.A) : D.iota (hor D C x) = D.zero := by
  simp only [hor, sub, D.iota_add, kiota_neg D, kiota_theta_mul D C, D.iota_sq, kmul_zero D,
    kneg_zero D, kadd_zero D, kadd_neg D]

theorem klie_hor {x : D.A} (h : lie D x = D.zero) : lie D (hor D C x) = D.zero := by
  simp only [hor, sub, klie_add D, klie_neg D, klie_theta_mul D C, klie_iota D, h, kiota_zero D,
    kmul_zero D, kneg_zero D, D.zero_add]

theorem kbasic_hor {x : D.A} (h : IsInv D x) : IsBasic D (hor D C x) :=
  kbasic_mk D (klie_hor D C h) (kiota_hor D C x)

theorem khor_of_iota_zero {y : D.A} (h : D.iota y = D.zero) : hor D C y = y := by
  simp only [hor, sub, h, kmul_zero D, kneg_zero D, kadd_zero D]

theorem kd_hor {x : D.A} (h : lie D x = D.zero) :
    D.d (hor D C x) = D.add (hor D C (D.d x)) (D.neg (D.mul (D.d C.theta) (D.iota x))) := by
  simp only [hor, sub, D.d_add, kd_neg D, kd_theta_mul D C, kneg_add D, kneg_neg D,
    kiota_d_inv D h, kmul_neg D]
  have : Std.Associative D.add := ⟨D.add_assoc⟩
  have : Std.Commutative D.add := ⟨D.add_comm⟩
  ac_rfl

theorem khor_sub_iota (y z : D.A) :
    hor D C (sub D y (D.iota z)) = sub D (hor D C y) (D.iota z) := by
  simp only [hor, sub, D.iota_add, kiota_neg D, D.iota_sq, kneg_zero D, kadd_zero D]
  have : Std.Associative D.add := ⟨D.add_assoc⟩
  have : Std.Commutative D.add := ⟨D.add_comm⟩
  ac_rfl

theorem kdeg_hor1 {a : D.A} (h : D.Deg 1 a) : D.Deg 1 (hor D C a) :=
  D.deg_add h (D.deg_neg (D.deg_mul C.deg_theta (D.deg_iota (p := 0) h)))

theorem kdeg_hor2 {a : D.A} (h : D.Deg 2 a) : D.Deg 2 (hor D C a) :=
  D.deg_add h (D.deg_neg (D.deg_mul C.deg_theta (D.deg_iota (p := 1) h)))

theorem kdeg_hor3 {a : D.A} (h : D.Deg 3 a) : D.Deg 3 (hor D C a) :=
  D.deg_add h (D.deg_neg (D.deg_mul C.deg_theta (D.deg_iota (p := 2) h)))

end Alg

theorem ff_absurd {P : Prop} (h : false = true) : P := absurd h (by decide)
theorem tf_absurd {P : Prop} (h : true = false) : P := absurd h (by decide)

def qzero : Bool × Bool × Bool × Bool := (false, false, false, false)
def qone : Bool × Bool × Bool × Bool := (true, false, false, false)
def qadd (x y : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  (bne x.1 y.1, bne x.2.1 y.2.1, bne x.2.2.1 y.2.2.1, bne x.2.2.2 y.2.2.2)
def qneg (x : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool := x
def qmul (x y : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  (x.1 && y.1, bne (x.1 && y.2.1) (x.2.1 && y.1), bne (x.1 && y.2.2.1) (x.2.2.1 && y.1),
    bne (bne (x.1 && y.2.2.2) (x.2.2.2 && y.1)) (bne (x.2.1 && y.2.2.1) (x.2.2.1 && y.2.1)))
def qd (x : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool := (false, false, x.2.1, false)
def qi (x : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool := (x.2.1, false, x.2.2.2, false)
def qdeg (p : Nat) (x : Bool × Bool × Bool × Bool) : Prop :=
  (x.1 = true → p = 0) ∧ (x.2.1 = true → p = 1) ∧ (x.2.2.1 = true → p = 2) ∧
    (x.2.2.2 = true → p = 3)

theorem qadd_assoc (x y z : Bool × Bool × Bool × Bool) : qadd (qadd x y) z = qadd x (qadd y z) := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨b0, b1, b2, b3⟩ := y
  obtain ⟨c0, c1, c2, c3⟩ := z
  revert a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
  decide +kernel

theorem qadd_comm (x y : Bool × Bool × Bool × Bool) : qadd x y = qadd y x := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨b0, b1, b2, b3⟩ := y
  revert a0 a1 a2 a3 b0 b1 b2 b3
  decide +kernel

theorem qzero_add (x : Bool × Bool × Bool × Bool) : qadd qzero x = x := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  revert a0 a1 a2 a3
  decide +kernel

theorem qadd_left_neg (x : Bool × Bool × Bool × Bool) : qadd (qneg x) x = qzero := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  revert a0 a1 a2 a3
  decide +kernel

theorem qmul_assoc (x y z : Bool × Bool × Bool × Bool) : qmul (qmul x y) z = qmul x (qmul y z) := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨b0, b1, b2, b3⟩ := y
  obtain ⟨c0, c1, c2, c3⟩ := z
  revert a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
  decide +kernel

theorem qone_mul (x : Bool × Bool × Bool × Bool) : qmul qone x = x := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  revert a0 a1 a2 a3
  decide +kernel

theorem qmul_one (x : Bool × Bool × Bool × Bool) : qmul x qone = x := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  revert a0 a1 a2 a3
  decide +kernel

theorem qleft_distrib (x y z : Bool × Bool × Bool × Bool) :
    qmul x (qadd y z) = qadd (qmul x y) (qmul x z) := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨b0, b1, b2, b3⟩ := y
  obtain ⟨c0, c1, c2, c3⟩ := z
  revert a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
  decide +kernel

theorem qright_distrib (x y z : Bool × Bool × Bool × Bool) :
    qmul (qadd x y) z = qadd (qmul x z) (qmul y z) := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨b0, b1, b2, b3⟩ := y
  obtain ⟨c0, c1, c2, c3⟩ := z
  revert a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
  decide +kernel

theorem qmul_comm (x y : Bool × Bool × Bool × Bool) : qmul x y = qmul y x := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨b0, b1, b2, b3⟩ := y
  revert a0 a1 a2 a3 b0 b1 b2 b3
  decide +kernel

theorem qd_mul_aux (x y : Bool × Bool × Bool × Bool) :
    qd (qmul x y) = qadd (qmul (qd x) y) (qmul x (qd y)) := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨b0, b1, b2, b3⟩ := y
  revert a0 a1 a2 a3 b0 b1 b2 b3
  decide +kernel

theorem qi_mul_aux (x y : Bool × Bool × Bool × Bool) :
    qi (qmul x y) = qadd (qmul (qi x) y) (qmul x (qi y)) := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨b0, b1, b2, b3⟩ := y
  revert a0 a1 a2 a3 b0 b1 b2 b3
  decide +kernel

theorem qdeg_zero (p : Nat) : qdeg p qzero :=
  ⟨fun h => ff_absurd h, fun h => ff_absurd h, fun h => ff_absurd h, fun h => ff_absurd h⟩

theorem qdeg_one : qdeg 0 qone :=
  ⟨fun _ => rfl, fun h => ff_absurd h, fun h => ff_absurd h, fun h => ff_absurd h⟩

theorem qdeg_add {p : Nat} {x y : Bool × Bool × Bool × Bool} (hx : qdeg p x) (hy : qdeg p y) :
    qdeg p (qadd x y) := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨b0, b1, b2, b3⟩ := y
  obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
  obtain ⟨hy0, hy1, hy2, hy3⟩ := hy
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases a0 <;> cases b0 <;> first | exact ff_absurd h | exact hx0 rfl | exact hy0 rfl
  · cases a1 <;> cases b1 <;> first | exact ff_absurd h | exact hx1 rfl | exact hy1 rfl
  · cases a2 <;> cases b2 <;> first | exact ff_absurd h | exact hx2 rfl | exact hy2 rfl
  · cases a3 <;> cases b3 <;> first | exact ff_absurd h | exact hx3 rfl | exact hy3 rfl

theorem qdeg_mul {p q : Nat} {x y : Bool × Bool × Bool × Bool} (hx : qdeg p x) (hy : qdeg q y) :
    qdeg (p + q) (qmul x y) := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨b0, b1, b2, b3⟩ := y
  obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
  obtain ⟨hy0, hy1, hy2, hy3⟩ := hy
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases b0 <;> cases b1 <;> cases b2 <;>
    cases b3 <;> simp_all [qdeg, qmul]

theorem qgraded_comm {p q : Nat} {x y : Bool × Bool × Bool × Bool} (_ : qdeg p x) (_ : qdeg q y) :
    qmul x y = if p % 2 = 1 ∧ q % 2 = 1 then qneg (qmul y x) else qmul y x := by
  rw [qmul_comm x y]
  split <;> rfl

theorem qodd_sq_zero {x : Bool × Bool × Bool × Bool} (hx : qdeg 1 x) : qmul x x = qzero := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨h0, -, -, -⟩ := hx
  cases a0
  · cases a1 <;> cases a2 <;> cases a3 <;> rfl
  · exact absurd (h0 rfl) (by decide)

theorem qdeg_d {p : Nat} {x : Bool × Bool × Bool × Bool} (hx : qdeg p x) : qdeg (p + 1) (qd x) := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨-, h1, -, -⟩ := hx
  refine ⟨fun h => ff_absurd h, fun h => ff_absurd h, fun h => ?_, fun h => ff_absurd h⟩
  have := h1 h
  omega

theorem qd_mul {p : Nat} {x y : Bool × Bool × Bool × Bool} (_ : qdeg p x) :
    qd (qmul x y) = qadd (qmul (qd x) y)
      (if p % 2 = 1 then qneg (qmul x (qd y)) else qmul x (qd y)) := by
  rw [qd_mul_aux x y]
  split <;> rfl

theorem qiota_deg0 {x : Bool × Bool × Bool × Bool} (hx : qdeg 0 x) : qi x = qzero := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨-, h1, -, h3⟩ := hx
  cases a1 <;> cases a3 <;>
    first | rfl | exact absurd (h1 rfl) (by decide) | exact absurd (h3 rfl) (by decide)

theorem qdeg_iota {p : Nat} {x : Bool × Bool × Bool × Bool} (hx : qdeg (p + 1) x) :
    qdeg p (qi x) := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨-, h1, -, h3⟩ := hx
  refine ⟨fun h => ?_, fun h => ff_absurd h, fun h => ?_, fun h => ff_absurd h⟩
  · have := h1 h
    omega
  · have := h3 h
    omega

theorem qi_mul {p : Nat} {x y : Bool × Bool × Bool × Bool} (_ : qdeg p x) :
    qi (qmul x y) = qadd (qmul (qi x) y)
      (if p % 2 = 1 then qneg (qmul x (qi y)) else qmul x (qi y)) := by
  rw [qi_mul_aux x y]
  split <;> rfl

def qH : S1DGA.{0} where
  A := Bool × Bool × Bool × Bool
  zero := qzero
  one := qone
  add := qadd
  neg := qneg
  mul := qmul
  add_assoc := qadd_assoc
  add_comm := qadd_comm
  zero_add := qzero_add
  add_left_neg := qadd_left_neg
  mul_assoc := qmul_assoc
  one_mul := qone_mul
  mul_one := qmul_one
  left_distrib := qleft_distrib
  right_distrib := qright_distrib
  Deg := qdeg
  deg_zero := qdeg_zero
  deg_one := qdeg_one
  deg_add := qdeg_add
  deg_neg := fun h => h
  deg_mul := qdeg_mul
  graded_comm := qgraded_comm
  odd_sq_zero := qodd_sq_zero
  d := qd
  d_add := fun _ _ => rfl
  d_sq := fun _ => rfl
  deg_d := qdeg_d
  d_mul := qd_mul
  iota := qi
  iota_add := fun _ _ => rfl
  iota_sq := fun _ => rfl
  iota_deg0 := qiota_deg0
  deg_iota := qdeg_iota
  iota_mul := qi_mul

theorem qθdeg : qdeg 1 (false, true, false, false) :=
  ⟨fun h => ff_absurd h, fun _ => rfl, fun h => ff_absurd h, fun h => ff_absurd h⟩

def qC : S1Connection qH where
  theta := (false, true, false, false)
  deg_theta := qθdeg
  inv_theta := rfl
  iota_theta := rfl

end OMA.P327444

open OMA.P327444 OMA.S_mo_327444 in
theorem OMA.solution : type_of% @OMA.S_mo_327444.main := by
  refine ⟨fun D => ?_, fun D C => ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact kbasic_mk D (klie_zero D) (kiota_zero D)
    · refine kbasic_mk D ?_ (D.iota_deg0 D.deg_one)
      simp only [lie, D.iota_deg0 D.deg_one, kd_one D, kd_zero D, kiota_zero D, D.zero_add]
    · intro x y hx hy
      exact kbasic_add D hx hy
    · intro x hx
      exact kbasic_neg D hx
    · intro p q x y hpx _ hx hy
      exact kbasic_mul D hpx hx hy
    · intro x hx
      exact kbasic_d D hx
    · intro f1 f2 f3 h1 h2 h3 b1 b2 b3
      exact ⟨D.deg_mul h1 (D.deg_mul (D.deg_d h2) (D.deg_d h3)),
        kbasic_mul D h1 b1 (kbasic_mul D (D.deg_d h2) (kbasic_d D b2) (kbasic_d D b3))⟩
    · intro f1 f2 f3 f4 h1 h2 h3 h4 b1 b2 b3 b4
      exact ⟨D.deg_mul h1 (D.deg_mul (D.deg_d h2) (D.deg_mul (D.deg_d h3) (D.deg_d h4))),
        kbasic_mul D h1 b1 (kbasic_mul D (D.deg_d h2) (kbasic_d D b2)
          (kbasic_mul D (D.deg_d h3) (kbasic_d D b3) (kbasic_d D b4)))⟩
    · intro a0 hd0 hi0
      refine ⟨D.deg_d hd0, ?_, ?_⟩
      · show lie D (D.d a0) = D.zero
        rw [klie_d D, kiL D hi0, kd_zero D]
      · show (D.d (D.d a0), D.neg (D.iota (D.d a0))) = (D.zero, D.zero)
        simp only [D.d_sq, kiota_d_inv D (kiL D hi0), D.iota_deg0 hd0, kd_zero D, kneg_zero D]
    · intro a1 hd1 hi1
      refine ⟨D.deg_d hd1, ?_, D.deg_neg (D.deg_iota (p := 0) hd1), ?_, ?_⟩
      · show lie D (D.d a1) = D.zero
        rw [klie_d D, kiL D hi1, kd_zero D]
      · show lie D (D.neg (D.iota a1)) = D.zero
        rw [klie_neg D, klie_iota D, kiL D hi1, kiota_zero D, kneg_zero D]
      · show (D.d (D.d a1), sub D (D.d (D.neg (D.iota a1))) (D.iota (D.d a1))) = (D.zero, D.zero)
        rw [D.d_sq, kd_neg D, kiota_d_inv D (kiL D hi1)]
        exact congrArg (Prod.mk D.zero) (kadd_neg D _)
    · intro a2 a0 hd2 hi2 hd0 hi0
      have hι0 : D.iota (D.d a0) = D.zero := by
        rw [kiota_d_inv D (kiL D hi0), D.iota_deg0 hd0, kd_zero D, kneg_zero D]
      refine ⟨D.deg_d hd2, ?_, D.deg_add (D.deg_d hd0) (D.deg_neg (D.deg_iota (p := 1) hd2)),
        ?_, ?_⟩
      · show lie D (D.d a2) = D.zero
        rw [klie_d D, kiL D hi2, kd_zero D]
      · show lie D (sub D (D.d a0) (D.iota a2)) = D.zero
        simp only [sub, klie_add D, klie_neg D, klie_d D, klie_iota D, kiL D hi0, kiL D hi2,
          kd_zero D, kiota_zero D, kneg_zero D, D.zero_add]
      · show (D.d (D.d a2), sub D (D.d (sub D (D.d a0) (D.iota a2))) (D.iota (D.d a2)),
            D.neg (D.iota (sub D (D.d a0) (D.iota a2)))) = (D.zero, D.zero, D.zero)
        simp only [sub, D.d_sq, D.d_add, kd_neg D, kiota_d_inv D (kiL D hi2), D.iota_add,
          kiota_neg D, hι0, D.iota_sq, kneg_zero D, kneg_neg D, D.zero_add, D.add_left_neg]
    · intro a2 a0
      show (D.d a2, sub D (D.d a0) (D.iota a2)) = (D.zero, D.zero) ↔ _
      rw [Prod.mk.injEq, ksub_eq_zero_iff D]
    · intro a3 a1 hi1
      show (D.d a3, sub D (D.d a1) (D.iota a3), D.neg (D.iota a1)) = (D.zero, D.zero, D.zero) ↔ _
      rw [Prod.mk.injEq, Prod.mk.injEq, ksub_eq_zero_iff D, kneg_eq_zero_iff D]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, hi1, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, h3.2⟩
  · have hθ := C.deg_theta
    have hF := kdegF D C
    have hFb := kbasicF D C
    have hdF : D.d (D.d C.theta) = D.zero := D.d_sq _
    refine ⟨⟨hF, hFb, hdF⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a1 hd1 hi1
      refine ⟨kdeg_hor1 D C hd1, kbasic_hor D C hi1, ?_⟩
      show D.d (hor D C a1) = D.add (hor D C (D.d a1)) (D.mul (D.neg (D.iota a1)) (D.d C.theta))
      rw [kd_hor D C (kiL D hi1), kneg_mul D, kcomm_even D (D.deg_iota (p := 0) hd1) hF (by decide)]
    · intro a2 a0 hd2 hi2 hd0 hi0
      have hb0 : IsBasic D a0 := kbasic_mk D hi0 (D.iota_deg0 hd0)
      refine ⟨D.deg_add (kdeg_hor2 D C hd2) (D.deg_mul hd0 hF),
        kbasic_add D (kbasic_hor D C hi2) (kbasic_mul D hd0 hb0 hFb), ?_⟩
      have hι : D.iota (sub D (D.d a0) (D.iota a2)) = D.zero := by
        simp only [sub, D.iota_add, kiota_neg D, D.iota_sq, kiota_d_inv D (kiL D hi0),
          D.iota_deg0 hd0, kd_zero D, kneg_zero D, D.zero_add]
      show D.d (D.add (hor D C a2) (D.mul a0 (D.d C.theta))) =
        D.add (hor D C (D.d a2)) (D.mul (hor D C (sub D (D.d a0) (D.iota a2))) (D.d C.theta))
      rw [D.d_add, kd_hor D C (kiL D hi2), khor_of_iota_zero D C hι, D.d_mul hd0, hdF, kmul_zero D,
        kneg_zero D, ite_self, kadd_zero D]
      simp only [sub, D.right_distrib, kneg_mul D]
      rw [kcomm_even D (D.deg_iota (p := 1) hd2) hF (by decide)]
      have : Std.Associative D.add := ⟨D.add_assoc⟩
      have : Std.Commutative D.add := ⟨D.add_comm⟩
      ac_rfl
    · intro a3 a1 hd3 hi3 hd1 hi1
      refine ⟨D.deg_add (kdeg_hor3 D C hd3) (D.deg_mul (kdeg_hor1 D C hd1) hF),
        kbasic_add D (kbasic_hor D C hi3)
          (kbasic_mul D (kdeg_hor1 D C hd1) (kbasic_hor D C hi1) hFb), ?_⟩
      have e1 : D.mul (D.iota a1) (D.mul (D.d C.theta) (D.d C.theta)) =
          D.mul (D.mul (D.d C.theta) (D.iota a1)) (D.d C.theta) := by
        rw [← D.mul_assoc, kcomm_even D (D.deg_iota (p := 0) hd1) hF (by decide)]
      have e2 : D.mul (D.iota a3) (D.d C.theta) = D.mul (D.d C.theta) (D.iota a3) :=
        kcomm_even D (D.deg_iota (p := 2) hd3) hF (by decide)
      show D.d (D.add (hor D C a3) (D.mul (hor D C a1) (D.d C.theta))) =
        D.add (D.add (hor D C (D.d a3)) (D.mul (hor D C (sub D (D.d a1) (D.iota a3))) (D.d C.theta)))
          (D.mul (D.neg (D.iota a1)) (D.mul (D.d C.theta) (D.d C.theta)))
      rw [D.d_add, kd_hor D C (kiL D hi3), D.d_mul (kdeg_hor1 D C hd1), hdF, kmul_zero D,
        kneg_zero D, ite_self, kadd_zero D, kd_hor D C (kiL D hi1), khor_sub_iota D C]
      simp only [sub, D.right_distrib, kneg_mul D, e1, e2]
      have : Std.Associative D.add := ⟨D.add_assoc⟩
      have : Std.Commutative D.add := ⟨D.add_comm⟩
      ac_rfl
    · intro β hβ
      constructor
      · show D.add (hor D C β) (D.mul D.zero (D.d C.theta)) = β
        rw [khor_of_iota_zero D C (kbI D hβ), kzero_mul D, kadd_zero D]
      · show D.add (hor D C β) (D.mul (hor D C D.zero) (D.d C.theta)) = β
        rw [khor_of_iota_zero D C (kbI D hβ), khor_of_iota_zero D C (kiota_zero D), kzero_mul D,
          kadd_zero D]
    · intro a2 a0 hd0 hi0 h
      have hc : sub D (D.d a0) (D.iota a2) = D.zero := congrArg Prod.snd h
      have hc' : D.d a0 = D.iota a2 := (ksub_eq_zero_iff D _ _).mp hc
      refine ⟨D.neg (D.mul C.theta a0), D.deg_neg (D.deg_mul hθ hd0), ?_, ?_, ?_⟩
      · show lie D (D.neg (D.mul C.theta a0)) = D.zero
        rw [klie_neg D, klie_theta_mul D C, kiL D hi0, kmul_zero D, kneg_zero D]
      · show a2 = D.add (D.add (hor D C a2) (D.mul a0 (D.d C.theta)))
          (D.d (D.neg (D.mul C.theta a0)))
        rw [kcomm_even D hd0 hF (by decide)]
        symm
        refine keq_of_add_zero D _ (kzz D (D.mul C.theta (D.iota a2)) (D.mul (D.d C.theta) a0)) ?_
        simp only [hor, sub, kd_neg D, kd_theta_mul D C, kneg_add D, kneg_neg D, hc']
        have : Std.Associative D.add := ⟨D.add_assoc⟩
        have : Std.Commutative D.add := ⟨D.add_comm⟩
        ac_rfl
      · show a0 = D.neg (D.iota (D.neg (D.mul C.theta a0)))
        simp only [kiota_neg D, kneg_neg D, kiota_theta_mul D C, D.iota_deg0 hd0, kmul_zero D,
          kneg_zero D, kadd_zero D]
    · intro a3 a1 hd1 hi1 h
      have hc : sub D (D.d a1) (D.iota a3) = D.zero := congrArg (fun t => t.2.1) h
      have hc' : D.d a1 = D.iota a3 := (ksub_eq_zero_iff D _ _).mp hc
      have hn : D.neg (D.iota a1) = D.zero := congrArg (fun t => t.2.2) h
      have hι1 : D.iota a1 = D.zero := (kneg_eq_zero_iff D _).mp hn
      refine ⟨D.neg (D.mul C.theta a1), D.zero, D.deg_neg (D.deg_mul hθ hd1), ?_,
        D.deg_zero 0, klie_zero D, ?_, ?_⟩
      · show lie D (D.neg (D.mul C.theta a1)) = D.zero
        rw [klie_neg D, klie_theta_mul D C, kiL D hi1, kmul_zero D, kneg_zero D]
      · show a3 = D.add (D.add (hor D C a3) (D.mul (hor D C a1) (D.d C.theta)))
          (D.d (D.neg (D.mul C.theta a1)))
        rw [khor_of_iota_zero D C hι1, kcomm_even D hd1 hF (by decide)]
        symm
        refine keq_of_add_zero D _ (kzz D (D.mul C.theta (D.iota a3)) (D.mul (D.d C.theta) a1)) ?_
        simp only [hor, sub, kd_neg D, kd_theta_mul D C, kneg_add D, kneg_neg D, hc']
        have : Std.Associative D.add := ⟨D.add_assoc⟩
        have : Std.Commutative D.add := ⟨D.add_comm⟩
        ac_rfl
      · show a1 = sub D (D.d D.zero) (D.iota (D.neg (D.mul C.theta a1)))
        simp only [sub, kd_zero D, kiota_neg D, kneg_neg D, kiota_theta_mul D C, hι1, kmul_zero D,
          kneg_zero D, kadd_zero D, D.zero_add]
  · refine ⟨qH, qC, ?_⟩
    intro F
    refine ⟨?_, ⟨fun h => ff_absurd h, fun h => ff_absurd h, fun _ => rfl, fun h => ff_absurd h⟩,
      ⟨rfl, rfl⟩, rfl, ?_, ?_, rfl, rfl, ⟨(false, true, false, false), qθdeg, rfl, rfl, rfl⟩,
      ?_, ?_⟩
    · intro h
      exact tf_absurd (congrArg (fun (t : Bool × Bool × Bool × Bool) => t.2.2.1) h)
    · rintro ⟨⟨b0, b1, b2, b3⟩, -, hb, he⟩
      have e1 : b1 = false := congrArg Prod.fst (kbI qH hb)
      have e2 : b1 = true := congrArg (fun (t : Bool × Bool × Bool × Bool) => t.2.2.1) he
      rw [e1] at e2
      exact ff_absurd e2
    · rintro ⟨⟨e0, e1, e2, e3⟩, ⟨c0, c1, c2, c3⟩, f3, -, h2, -, -, -, -, he⟩
      obtain ⟨-, h21, -, -⟩ := h2
      have hc1 : c1 = false := by
        cases c1
        · rfl
        · exact absurd (h21 rfl) (by decide)
      subst hc1
      have k := congrArg (fun (t : Bool × Bool × Bool × Bool) => t.2.2.1) he
      cases e0 <;> cases e2 <;> exact ff_absurd k
    · rintro ⟨⟨b0, b1, b2, b3⟩, -, -, he⟩
      have e1 : b1 = true := congrArg
        (fun (t : (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool)) => t.1.2.2.1) he
      have e2 : b1 = false := congrArg
        (fun (t : (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool)) => t.2.1) he
      rw [e1] at e2
      exact tf_absurd e2
    · rintro ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩ ⟨hx0, hx1, hx2, -⟩ ⟨hy0, -, hy2, hy3⟩ he
      have ey1 : y1 = false := congrArg (fun (t : (Bool × Bool × Bool × Bool) ×
        (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool)) => t.2.2.1) he
      have k := congrArg (fun (t : (Bool × Bool × Bool × Bool) ×
        (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool)) => t.2.1.2.2.1) he
      subst ey1
      have ex3 : x3 = false := by
        cases x3
        · rfl
        · exact tf_absurd k
      have ex0 : x0 = false := by
        cases x0 <;> first | rfl | exact absurd (hx0 rfl) (by decide)
      have ex1 : x1 = false := by
        cases x1 <;> first | rfl | exact absurd (hx1 rfl) (by decide)
      have ex2 : x2 = false := by
        cases x2 <;> first | rfl | exact absurd (hx2 rfl) (by decide)
      have ey0 : y0 = false := by
        cases y0 <;> first | rfl | exact absurd (hy0 rfl) (by decide)
      have ey2 : y2 = false := by
        cases y2 <;> first | rfl | exact absurd (hy2 rfl) (by decide)
      have ey3 : y3 = false := by
        cases y3 <;> first | rfl | exact absurd (hy3 rfl) (by decide)
      subst ex0 ex1 ex2 ex3 ey0 ey2 ey3
      exact ⟨qH.zero, qH.zero, qH.deg_zero 2, rfl, qH.deg_zero 0, rfl, rfl⟩
