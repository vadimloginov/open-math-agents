import OMAStatements.S_mo_280144
import Mathlib

-- Problem: mo-280144
-- Upstream: https://mathoverflow.net/questions/280144
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_280144

lemma twice {C : Type} [CommRing C] (A B : C) (h : A^2 = 0) (k : ℕ) :
    (B+A+A)^k + B^k = (B+A)^k + (B+A)^k := by
  have aux (i : ℕ) : (B+A)^i * A = B^i * A := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ]
      calc
        _ = B * ((B+A)^i * A) + (B+A)^i * A^2 := by ring
        _ = _ := by rw [ih, h]; ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ]
    linear_combination (B+A+A) * ih + 2 * aux k

end OMA.Aux_mo_280144

theorem OMA.solution : type_of% @OMA.S_mo_280144.main := by
  intro n m hn hm C R V _ _ _ target source f ι q c d A B a b hA hB ht hd hf fa fb hc hq hp
  have hm2 : 2 ≤ m := by omega
  have hz (x : V) (X : C) (hx : f X = ι x) (h : X^(3*n) = 0) : q x = 0 := by
    by_contra hnz
    apply mul_ne_zero hc (pow_ne_zero m hnz)
    rw [← hq, ← hx, hm, ← map_pow, h, map_zero, map_zero]
  have qa := hz a A fa (pow_eq_zero_of_le (by omega : 2 ≤ 3*n) hA)
  have qb := hz b B fb hB
  have H (x : V) (X : C) (hx : f X = ι x) :
      c * q x ^ m = d * target (X^(3*n)) := by
    rw [← hq, ← hx, hm, ← map_pow, hf]
  have h1 := H (b+a) (B+A) (by rw [map_add, fb, fa, map_add])
  have h2 := H (b+a+a) (B+A+A) (by simp only [map_add, fb, fa])
  have eq := congrArg target (OMA.Aux_mo_280144.twice A B hA (3*n))
  simp only [map_add, hB, add_zero] at eq
  have p := hp (b+a) a
  rw [add_sub_cancel_right, qa, qb] at p
  have e : q (b+a+a) = 2*q (b+a) := by linarith
  rw [e, mul_pow, eq] at h2
  have nz : d * target ((B+A)^(3*n)) ≠ 0 := mul_ne_zero hd (by rwa [add_comm B A])
  have bad : (2 : ℚ)^m = 2 := by
    apply mul_right_cancel₀ nz
    linear_combination h2 - (2 : ℚ)^m * h1
  have lt : (2 : ℚ)^1 < 2^m := pow_lt_pow_right₀ (by norm_num) hm2
  rw [bad, pow_one] at lt
  exact lt_irrefl _ lt
