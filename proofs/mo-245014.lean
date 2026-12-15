import OMAStatements.S_mo_245014
import Mathlib

-- Problem: mo-245014
-- Upstream: https://mathoverflow.net/questions/245014
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_245014
namespace OMA.Aux_mo_245014

lemma xd (f : Series) (i : Nat) : xMul (dOp f) i = (i : Int) * f i := by
  cases i <;> simp [xMul, dOp]

lemma hc (a : Int) (f : Series) (i : Nat) :
    hOp a f i = (a - 2 * i) * f i := by
  simp only [hOp, pSub, pScale, xd]
  ring

lemma fc (a : Int) (f : Series) (i : Nat) :
    fOp a f (i+1) = (a - i) * f i := by
  change a * f i - xMul (dOp f) i = _
  rw [xd]
  ring

lemma fz (a : Int) (f : Series) : fOp a f 0 = 0 := by
  simp [fOp, pSub, pScale, xMul]

lemma deriv (n : Nat) (f : Series) (hn : 1 ≤ n) :
    dOp (xPowMul n f) = pAdd (pScale (n : Int) (xPowMul (n - 1) f)) (xPowMul n (dOp f)) := by
  funext i
  simp only [dOp, xPowMul, pAdd, pScale]
  by_cases h : i < n - 1
  · rw [if_pos (show i+1 < n by omega), if_pos h, if_pos (show i < n by omega)]
    ring
  rw [if_neg (show ¬ i+1 < n by omega), if_neg h, show i - (n-1) = i+1-n by omega]
  split
  · rw [show i+1 = n by omega, add_zero]
  · rw [show i+1-n = i-n+1 by omega, Nat.cast_add, Nat.cast_one, Nat.cast_add,
      Nat.cast_one, Nat.cast_sub (by omega : n ≤ i)]
    ring

lemma flat (n k : Nat) (hn : 1 ≤ n) :
    fermatOp n ((k*n : Nat) : Int) (oneMinusXPow n k) = zeroSeries := by
  induction k with
  | zero =>
    funext i
    simp [fermatOp, pAdd, pSub, pScale, oneMinusXPow, dOp, unitSeries, xPowMul, zeroSeries]
  | succ k ih =>
    let f := oneMinusXPow n k
    have dh (i : Nat) : dOp (oneMinusXPow n (k+1)) i =
        -(((k+1)*n : Nat) : Int) * xPowMul (n-1) f i := by
      have h : dOp f i - xPowMul n (dOp f) i + ((k*n : Nat) : Int) * xPowMul (n-1) f i = 0 :=
        congrFun ih i
      change ((i+1 : Nat) : Int) * (f (i+1) - xPowMul n f (i+1)) = _
      rw [mul_sub]
      change dOp f i - dOp (xPowMul n f) i = _
      rw [deriv n f hn]
      simp only [pAdd, pScale, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h ⊢
      linear_combination h
    funext i
    simp only [fermatOp, pAdd, pSub, pScale, zeroSeries, dh]
    unfold xPowMul
    simp only [dh, xPowMul]
    rw [oneMinusXPow]
    simp only [pSub, xPowMul, f, Nat.sub_sub, add_comm n (n-1)]
    split_ifs <;> first | omega | ring

end OMA.Aux_mo_245014
open OMA.Aux_mo_245014

theorem OMA.solution : type_of% @OMA.S_mo_245014.main := by
  refine ⟨⟨?_, deriv⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, flat⟩
  · intro f
    funext i
    change ((i+1 : Nat) : Int) * f i - xMul (dOp f) i = _
    rw [xd, Nat.cast_add, Nat.cast_one]
    ring
  · intro a f
    funext i
    simp only [commOp, pSub, hc, eOp, dOp, pScale, Nat.cast_add, Nat.cast_one]
    ring
  · intro a f
    funext i
    cases i <;> simp only [commOp, pSub, hc, fc, fz, pScale, Nat.cast_add, Nat.cast_one] <;> ring
  · intro a f
    funext i
    cases i <;> simp only [commOp, pSub, hc, eOp, dOp, fc, fz, Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring
  · intro a f
    funext i
    cases i <;> simp only [casimirOp, pAdd, pScale, hc, fc, fz, eOp, dOp, Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring
  · intro a f h
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp [eOp, dOp, h (i+1) (by omega)]
    · intro i hi
      simp [hc, h i hi]
    · intro i hi
      cases i with
      | zero => exact fz _ _
      | succ i =>
        rw [fc]
        by_cases he : a = i
        · simp [he]
        · simp [h i (by omega)]
  · intro n x y z hn hx hy hz
    have aux (a : Int) (ha : (n : Int) * intPow a (n-1) = 0) : a = 0 := by
      by_contra h
      have hp (m : Nat) : intPow a m ≠ 0 := by
        induction m with
        | zero => simp [intPow]
        | succ m ih => exact mul_ne_zero h ih
      exact mul_ne_zero (by omega : (n : Int) ≠ 0) (hp _) ha
    exact ⟨aux x hx, aux y hy, aux z (neg_eq_zero.mp hz)⟩
  · intro n x y z hn
    cases n with
    | zero => omega
    | succ n => simp only [Nat.add_sub_cancel, intPow]; ring
  · intro n x y z
    constructor
    · ring
    constructor <;> ring
