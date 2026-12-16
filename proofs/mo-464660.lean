import OMAStatements.S_mo_464660
import Mathlib

-- Problem: mo-464660
-- Upstream: https://mathoverflow.net/questions/464660
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_464660
namespace OMA.Aux_mo_464660

lemma sums (a e n : ℕ) :
    2 * ((sumNat n (fun j => h0P1 (↑a - ↑(j * e))) : ℤ) -
      ↑(sumNat n (fun j => h1P1 (↑a - ↑(j * e))))) =
    (↑n + 1 : ℤ) * (2 * (↑a + 1) - ↑n * ↑e) := by
  have point (d : ℤ) : (h0P1 d : ℤ) - h1P1 d = d + 1 := by
    unfold h0P1 h1P1
    split_ifs <;> omega
  induction n with
  | zero => simp [sumNat, point]
  | succ n ih =>
    rw [sumNat, sumNat, Nat.cast_add, Nat.cast_add, add_sub_add_comm,
      mul_add, ih, point]
    push_cast
    ring

lemma rr (e m : ℕ) (hm : 1 ≤ m) :
    Int.ofNat (h2HirzPluricanon e m) - Int.ofNat (h1HirzPluricanon e m) =
    Int.ofNat ((2 * m - 1) * (2 * m - 1)) := by
  unfold h2HirzPluricanon h1HirzPluricanon
  simp only [Int.ofNat_eq_natCast]
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  rw [sums]
  push_cast [Nat.cast_sub (show 2 ≤ 2 * m by omega), Nat.cast_sub hm,
    Nat.cast_sub (show 1 ≤ 2 * m by omega)]
  ring

lemma flat (m : ℕ) (_hm : 2 ≤ m) : h1HirzPluricanon 0 m = 0 := by
  unfold h1HirzPluricanon
  generalize 2 * m - 2 = n
  induction n with
  | zero => simp [sumNat, h1P1]; omega
  | succ n ih => rw [sumNat, ih]; simp [h1P1]; omega

lemma jump (m : ℕ) (hm : 2 ≤ m) :
    2 * m - 3 ≤ h1HirzPluricanon 4 m ∧ 1 ≤ h1HirzPluricanon 4 m := by
  have last (n : ℕ) (f : ℕ → ℕ) : f n ≤ sumNat n f := by
    cases n <;> simp [sumNat]
  unfold h1HirzPluricanon
  have h := last (2 * m - 2)
    (fun j => h1P1 (Int.ofNat ((m - 1) * (2 + 4)) - Int.ofNat (j * 4)))
  simp only [h1P1, Int.ofNat_eq_natCast] at h ⊢
  split at h <;> omega

end OMA.Aux_mo_464660
open OMA.Aux_mo_464660

theorem OMA.solution : type_of% @OMA.S_mo_464660.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, flat, jump, by decide, rr, ?_⟩
  · unfold IsRegInf
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k hk <;>
      simp [birkhoffC, laurZero, laurMono, show k ≠ 0 by omega, show k ≠ -2 by omega]
  · unfold IsReg0
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k hk <;>
      simp [birkhoffA, laurZero, laurMono, show k ≠ 0 by omega, show k ≠ 2 by omega]
  · intro k
    by_cases h : k = 0 <;> simp [glueE, laurMono, h, polyEvalZero, polyT, polyZero]
  · intro z w t h
    have hz : z * z * (w * w) = 1 := by
      calc
        _ = (z * w) ^ 2 := by ring
        _ = 1 := by rw [h]; decide
    simp [mat2IntDet, mat2IntMul, glueEval, birkhoffCEval, birkhoffAEval,
      hz, mul_comm (w * w) (z * z)]
    ring
  · let c := laurMono 0 (polyConst (-1))
    refine ⟨(laurZero, laurZero, c), (laurZero, laurZero, c),
      ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩, ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩, ?_⟩
    · intro k hk
      simp [c, laurMono, show k ≠ 0 by omega]
    · intro k hk
      simp [c, laurMono, show k ≠ 0 by omega]
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext k d <;>
        simp only [cechDiff, vec3Sub, applyM, vec3MulT, omegaVec, laurSub,
          laurAdd, laurShiftZ, laurMulT, laurScale, c, laurMono, laurZero,
          polySub, polyAdd, polyScale] <;>
        split_ifs <;> try omega
      all_goals
        cases d with
        | zero => simp [polyMulT, polyZero]
        | succ d =>
          cases d <;> simp [polyMulT, polyZero, polyConst, polyT, apply_ite Neg.neg]
  · rintro n hn ⟨p, q, hp, hq, he⟩
    have h := congrArg (fun v : Vec3 => v.2.1 (-2) 0) he
    change p.2.1 (-2) 0 - (q.2.1 2 0 + 2 * 0) = n * 2 at h
    rw [hp.2.1 _ (by decide), hq.2.1 _ (by decide)] at h
    simp [polyZero] at h
    omega
  · intro i m _hi hm
    have h := (jump m hm).2
    have h₀ := flat m hm
    have a := rr 0 m (by omega)
    have b := rr 4 m (by omega)
    simp only [Int.ofNat_eq_natCast] at a b
    have le : h2HirzPluricanon 0 m ≤ h2HirzPluricanon 4 m := by omega
    unfold kunnethJumpDim
    exact Nat.add_lt_add_of_lt_of_le (by omega) (by split; exacts [Nat.mul_le_mul_left _ le, le_rfl])
