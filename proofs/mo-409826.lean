import OMAStatements.S_mo_409826
import Mathlib

-- Problem: mo-409826
-- Upstream: https://mathoverflow.net/questions/409826
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_409826

namespace OMA.Aux_mo_409826

lemma cancelG (G : GroupData) (a b c : G.Carrier)
    (h : G.mul a b = G.mul a c) : b = c := by
  have e := congrArg (G.mul (G.inv a)) h
  rwa [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at e

lemma unitG (G : GroupData) (a : G.Carrier) : G.mul a G.one = a := by
  apply cancelG G (G.inv a)
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]

lemma preserves {G H : GroupData} (f : GroupHom G H) : f.toFun G.one = H.one := by
  apply cancelG H (f.toFun G.one)
  rw [← f.map_mul, G.one_mul, unitG]

lemma criterion (S : ExactSeqWithSec) (H : GroupData) (ρ : GroupHom S.G H) :
    FactorsThrough S.π ρ ↔ ∀ k, ρ.toFun (S.ι.toFun k) = H.one := by
  constructor
  · rintro ⟨f, hf⟩ k
    rw [← hf, S.π_ι, preserves]
  intro h
  have same (x y : S.G.Carrier) (e : S.π.toFun x = S.π.toFun y) :
      ρ.toFun x = ρ.toFun y := by
    have z : S.π.toFun (S.G.mul (S.G.inv x) y) = S.Q.one := by
      rw [S.π.map_mul, ← e, ← S.π.map_mul, S.G.mul_left_inv, preserves]
    obtain ⟨k, hk⟩ := S.exact _ z
    apply cancelG H (ρ.toFun (S.G.inv x))
    rw [← ρ.map_mul, ← ρ.map_mul, S.G.mul_left_inv, preserves, ← hk, h]
  refine ⟨⟨fun q => ρ.toFun (S.sec q), ?_⟩, fun g => same _ g (S.π_sec _)⟩
  intro x y
  rw [← ρ.map_mul]
  apply same
  rw [S.π_sec, S.π.map_mul, S.π_sec, S.π_sec]

lemma nz (E : CharZeroFieldData) (m : Nat) (hm : 0 < m) :
    natCastF E m ≠ E.zero := by
  have eq : natCastF E m = Nat.rec E.zero (fun _ acc => E.add acc E.one) m := by
    clear hm
    induction m with
    | zero => rfl
    | succ n ih => exact congrArg (fun x => E.add x E.one) ih
  rw [eq]
  exact E.char_zero m hm

lemma vanish (E : CharZeroFieldData) (A : UnitalEAlg E) (T : A.Carrier) (m N : Nat)
    (hm : 0 < m) (ht : algPow A T m = A.one)
    (hn : algPow A (A.add T (A.neg A.one)) N = A.zero) : T = A.one := by
  have cancel (a b c : A.Carrier) (h : A.add a b = A.add a c) : b = c := by
    have e := congrArg (A.add (A.neg a)) h
    rwa [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at e
  have az (x) : A.add x A.zero = x := by rw [A.add_comm, A.zero_add]
  have mz (x) : A.mul x A.zero = A.zero := by
    apply cancel (A.mul x A.zero)
    rw [← A.left_distrib, A.zero_add, az]
  have sz (r) : A.smul r A.zero = A.zero := by
    apply cancel (A.smul r A.zero)
    rw [← A.smul_add, A.zero_add, az]
  have zs (x) : A.smul E.zero x = A.zero := by
    apply cancel (A.smul E.zero x)
    rw [← A.add_smul, E.zero_add, az]
  let D := A.add T (A.neg A.one)
  have tx (x) : A.mul T x = A.add (A.mul D x) x := by
    have e : A.add D A.one = T := by
      unfold D
      rw [A.add_assoc, A.add_left_neg, az]
    exact calc
      _ = A.mul (A.add D A.one) x := by rw [e]
      _ = _ := by rw [A.right_distrib, A.one_mul]
  have step (x) (hx : A.mul D (A.mul D x) = A.zero) : A.mul D x = A.zero := by
    have fix : A.mul T (A.mul D x) = A.mul D x := by rw [tx, hx, A.zero_add]
    have lin (n : Nat) : A.mul (algPow A T n) x =
        A.add x (A.smul (natCastF E n) (A.mul D x)) := by
      induction n with
      | zero => rw [algPow, A.one_mul, natCastF, zs, az]
      | succ n ih =>
        rw [algPow, A.mul_assoc, ih, A.left_distrib, A.smul_mul_right, fix,
          tx x, natCastF, A.add_smul, A.one_smul, A.add_comm (A.mul D x) x,
          A.add_assoc, A.add_comm (A.mul D x)]
    have e := lin m
    rw [ht, A.one_mul] at e
    have z := cancel x _ _ (e.symm.trans (az x).symm)
    have w := congrArg (A.smul (E.inv (natCastF E m))) z
    rwa [← A.mul_smul, E.mul_comm, E.mul_inv_cancel _ (nz E m hm), A.one_smul, sz] at w
  have d : D = A.zero := by
    have h : algPow A D (N+1) = A.zero := by rw [algPow, show algPow A D N = A.zero from hn, mz]
    clear hn
    induction N with
    | zero => rwa [algPow, algPow, A.mul_one] at h
    | succ n ih =>
      apply ih
      rw [algPow]
      apply step
      rwa [algPow, algPow] at h
  apply cancel (A.neg A.one)
  rw [A.add_left_neg, A.add_comm]
  exact d

lemma cancelF (E : CharZeroFieldData) (a b c : E.Carrier)
    (h : E.add a b = E.add a c) : b = c := by
  have e := congrArg (E.add (E.neg a)) h
  rwa [← E.add_assoc, ← E.add_assoc, E.add_left_neg, E.zero_add, E.zero_add] at e

lemma az (E : CharZeroFieldData) (x) : E.add x E.zero = x := by
  rw [E.add_comm, E.zero_add]

lemma mz (E : CharZeroFieldData) (x) : E.mul x E.zero = E.zero := by
  apply cancelF E (E.mul x E.zero)
  rw [← E.left_distrib, E.zero_add, az]

lemma zm (E : CharZeroFieldData) (x) : E.mul E.zero x = E.zero := by
  rw [E.mul_comm, mz]

lemma mo (E : CharZeroFieldData) (x) : E.mul x E.one = x := by
  rw [E.mul_comm, E.one_mul]

lemma tauPow (E : CharZeroFieldData) (n : Nat) :
    mat2Pow (tateTau E) n = ⟨E.one, natCastF E n, E.zero, E.one⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mat2Pow, ih]
    simp only [tateTau, mat2Mul, natCastF, E.one_mul, zm, az, E.zero_add]

end OMA.Aux_mo_409826

open OMA.Aux_mo_409826

theorem OMA.solution : type_of% @OMA.S_mo_409826.main := by
  refine ⟨?_, vanish, ?_, ?_, ?_⟩
  · intro S H ρ
    refine ⟨criterion S H ρ, fun sp => ?_⟩
    rw [criterion]
    constructor
    · exact fun h => ⟨fun _ => h _, fun _ => h _⟩
    rintro ⟨hp, ht⟩ k
    obtain ⟨p, t, rfl⟩ := sp.gen k
    rw [S.ι.map_mul, ρ.map_mul, hp, ht, H.one_mul]
  · intro E q hq
    have hi := E.mul_inv_cancel _ (nz E q hq)
    have hj := (E.mul_comm _ _).trans hi
    have hn (x) : E.add x (E.neg x) = E.zero := by rw [E.add_comm, E.add_left_neg]
    have hz : E.neg E.zero = E.zero := (az E _).symm.trans (E.add_left_neg _)
    rw [tauPow]
    refine ⟨?_, ?_, ?_, ?_, fun h => E.zero_ne_one (congrArg Mat2.b h.symm)⟩ <;>
      simp only [tatePhi, tatePhiInv, tateTau, mat2Pow, mat2Mul, mat2Add, mat2Neg,
        mat2One, mat2Zero, hi, hj, hz, hn, E.one_mul, mo, zm, mz, az, E.zero_add]
  · rintro ⟨f, hf⟩
    have e : false = true := (hf (false, 0)).symm.trans (hf (true, 0))
    contradiction
  · intro E
    have sq : E.mul (E.neg E.one) (E.neg E.one) = E.one := by
      apply cancelF E (E.neg E.one)
      rw [E.add_left_neg]
      calc
        _ = E.mul (E.neg E.one) (E.add E.one (E.neg E.one)) := by
          rw [E.left_distrib, mo]
        _ = E.zero := by rw [E.add_comm, E.add_left_neg, mz]
    refine ⟨?_, fun h => E.zero_ne_one (congrArg Mat2.a h)⟩
    simp only [wildMat3, mat2Pow, mat2Mul, mat2One, sq, E.one_mul, mo, zm, mz,
      az, E.zero_add, E.add_left_neg]
