import OMAStatements.S_mo_473419
import Mathlib

-- Problem: mo-473419
-- Upstream: https://mathoverflow.net/questions/473419
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_473419

namespace OMA.Aux_mo_473419

lemma parity (m : ℤ) : m % 2 = 0 ∨ m % 2 = 1 := by omega

lemma signMul (m n : ℤ) :
    koszulSign (m * n) = koszulSign (m % 2 * (n % 2)) := by
  unfold koszulSign
  rw [Int.mul_emod m n]

lemma signSum (m n p : ℤ) :
    koszulSign (m * (n + p)) = koszulSign (m % 2 * (n % 2 + p % 2)) := by
  unfold koszulSign
  rw [Int.mul_emod m, Int.add_emod n p, Int.mul_emod (m % 2) (n % 2 + p % 2), Int.emod_emod]

end OMA.Aux_mo_473419

open OMA.Aux_mo_473419

theorem OMA.solution : type_of% @OMA.S_mo_473419.main := by
  intro k A _ _ _ h2 P d h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n a b
    unfold gradedComm
    rw [mul_comm n m]
    unfold koszulSign
    split <;> simp
    abel
  · intro m n p a b c
    unfold gradedComm
    rw [signSum m n p, signSum n p m, signSum p m n,
      signMul m p, signMul n m, signMul p n, signMul n p, signMul p m, signMul m n]
    rcases parity m with hm | hm <;> rcases parity n with hn | hn <;>
      rcases parity p with hp | hp <;>
      norm_num [hm, hn, hp, koszulSign, mul_sub, sub_mul, mul_add, add_mul, mul_assoc] <;> abel
  · intro m n a b ha hb
    unfold gradedComm
    rw [mul_comm (m + 1), signSum n m 1, signSum m n 1, signMul m n]
    rcases parity m with hm | hm <;> rcases parity n with hn | hn <;>
      norm_num [hm, hn, koszulSign, h m a b ha, h n b a hb] <;> abel
  · intro x
    have hx : gradedComm 1 1 x x = x * x + x * x := by
      norm_num [gradedComm, koszulSign]
    rw [hx]
    constructor
    · exact (two_mul _).symm
    · rw [← two_smul k (x * x), inv_smul_smul₀ h2]
