import OMAStatements.S_mo_221885
import Mathlib

-- Problem: mo-221885
-- Upstream: https://mathoverflow.net/questions/221885
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_221885
open OMA.S_mo_221885

lemma count (n : Nat) (a d : Int) :
    natSumInt n (fun k => if (2 * k : Int) - a = d then 1 else 0) =
    if 0 ≤ d + a ∧ d + a < 2 * n ∧ (d + a) % 2 = 0 then 1 else 0 := by
  induction n with
  | zero => rw [natSumInt]; split <;> omega
  | succ n ih => rw [natSumInt, ih]; split_ifs <;> omega

lemma coeff (M : Nat) (d : Int) :
    kauffmanSOCoeff M d = (if d = 0 then 1 else 0) +
      (if 0 ≤ d + ↑(M - 2) ∧ d + ↑(M - 2) < 2 * ↑(M - 1) ∧
        (d + ↑(M - 2)) % 2 = 0 then 1 else 0) := by
  unfold kauffmanSOCoeff
  rw [count]

lemma total (n a : Nat) :
    natSumInt n (fun j => (if j = a then 1 else 0) + (if j % 2 = 0 then 1 else 0)) =
    (if a < n then 1 else 0) + (↑((n + 1) / 2 : Nat) : Int) := by
  induction n with
  | zero => simp [natSumInt]
  | succ n ih => rw [natSumInt, ih]; split_ifs <;> omega

end OMA.Aux_mo_221885

open OMA.S_mo_221885 OMA.Aux_mo_221885 in
theorem OMA.solution : type_of% @OMA.S_mo_221885.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    cases j <;> simp [mulOneMinusQ, homflyUnknotCoeff]
    split_ifs <;> omega
  · intro N j
    simp [homflyEulerSpec, homflyUnknotCoeff]
    split_ifs <;> omega
  · intro i j k
    cases j <;> simp [mulOneMinusQ, kauffmanUnknotCoeff, homflyUnknotCoeff]
    split_ifs <;> omega
  · intro M h d
    unfold mulQMinusQInv
    rw [coeff, coeff]
    split_ifs <;> omega
  · intro M h d
    rw [coeff, coeff]
    split_ifs <;> omega
  · intro M h
    unfold kauffmanSOTotalDim
    have e : (fun j : Nat => kauffmanSOCoeff M ((j : Int) - ↑(M - 2))) =
        (fun j : Nat => (if j = M - 2 then (1 : Int) else 0) +
          (if j % 2 = 0 ∧ j < 2 * (M - 1) then 1 else 0)) := by
      funext j
      rw [coeff]
      split_ifs <;> omega
    rw [e]
    have aux (n : Nat) (hn : n ≤ 2 * M - 3) :
        natSumInt n (fun j => (if j = M - 2 then 1 else 0) +
          (if j % 2 = 0 ∧ j < 2 * (M - 1) then 1 else 0)) =
        natSumInt n (fun j => (if j = M - 2 then 1 else 0) +
          (if j % 2 = 0 then 1 else 0)) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [natSumInt, natSumInt, ih (by omega)]
        simp [show n < 2 * (M - 1) by omega]
    rw [aux _ le_rfl, total]
    split <;> omega
  · intro N h
    constructor
    · rw [coeff]; split_ifs <;> omega
    · intro d hd
      rw [coeff]; split_ifs <;> omega
  · intro N h
    constructor
    · rw [coeff]; split_ifs <;> omega
    · intro d hd he
      rw [coeff]; split_ifs <;> omega
