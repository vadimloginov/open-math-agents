import OMAStatements.S_mo_194924
import Mathlib

-- Problem: mo-194924
-- Upstream: https://mathoverflow.net/questions/194924
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_194924

namespace OMA.Aux_mo_194924

lemma consSig (x : Int) (xs : List Int) :
    signature (x :: xs) = x.sign + signature xs := by
  simp only [signature, posCount, negCount, Nat.cast_add]
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h, if_neg (not_lt.mpr h.le), if_pos h]
    omega
  · subst x
    simp
  · rw [Int.sign_eq_one_of_pos h, if_pos h, if_neg (not_lt.mpr h.le)]
    omega

lemma appendSig (xs ys : List Int) :
    signature (xs ++ ys) = signature xs + signature ys := by
  induction xs with
  | nil => simp [signature, posCount, negCount]
  | cons x xs ih => rw [List.cons_append, consSig, ih, consSig, add_assoc]

lemma neutral (xs : List Int) : signature (xs ++ negForm xs) = 0 := by
  rw [appendSig]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change signature (x :: xs) + signature (-x :: negForm xs) = 0
    rw [consSig, consSig, Int.sign_neg]
    omega

lemma scaleSig (x : Int) (ys : List Int) :
    signature (ys.map fun y => x * y) = x.sign * signature ys := by
  induction ys with
  | nil => simp [signature, posCount, negCount]
  | cons y ys ih => rw [List.map_cons, consSig, ih, Int.sign_mul, consSig, mul_add]

lemma tensorSig (xs ys : List Int) :
    signature (tensorForm xs ys) = signature xs * signature ys := by
  induction xs with
  | nil => simp [tensorForm, signature, posCount, negCount]
  | cons x xs ih => rw [tensorForm, appendSig, scaleSig, ih, consSig, add_mul]

lemma sumEq {n : Nat} (f : Fin n → Int) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, ih, Fin.sum_univ_castSucc]
    rfl

lemma entry {m n : Nat} (c : Fin m → Fin n → Int) (i : Fin m) (j : Fin n) :
    kroneckerProd c (fun k => if k = i then 1 else 0)
      (fun k => if k = j then 1 else 0) = c i j := by
  simp [kroneckerProd, sumEq, mul_ite]

end OMA.Aux_mo_194924

open OMA.Aux_mo_194924

theorem OMA.solution : type_of% @OMA.S_mo_194924.main := by
  refine ⟨?_, fun xs ys => ⟨appendSig xs ys, neutral xs, tensorSig xs ys⟩, ?_, ?_⟩
  · intro p1 p2 p3 q1 q2 q3
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [hirzebruchL1, hirzebruchL2, hirzebruchL3] <;> ring
  · intro m n c d h i j
    rw [← entry c i j, ← entry d i j, h]
  · intro m n u v w f g off hu hv hw
    have e (i : Fin m) (j : Fin n) : w i j = u i * v j := by
      rw [hw, appendSig, neutral, add_zero, tensorSig, hu, hv]
    refine ⟨?_, e⟩
    intro a b
    simp only [kroneckerProd, kronecker, sumEq, e]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
