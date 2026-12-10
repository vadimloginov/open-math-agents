import OMAStatements.S_mo_458327
import Mathlib

-- Problem: mo-458327
-- Upstream: https://mathoverflow.net/questions/458327
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_458327
open OMA.S_mo_458327

def Good (p : IntPoly) (n : Nat) (L M : Int) : Prop :=
  (∀ k, n < k → p k = 0) ∧ p n = L ∧ (if n = 0 then 0 else p (n - 1)) = M

theorem base : Good polyOne 0 1 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    simp only [polyOne]
    rw [if_neg (by omega)]
  · rfl
  · rfl

theorem step {p : IntPoly} {n : Nat} {L M : Int} {a : Nat} (h : Good p n L M) (ha : 1 ≤ a) :
    Good (polyMulOneMinus p a) (n + a) (-L) ((if a = 1 then L else 0) - M) := by
  obtain ⟨hz, hL, hM⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    simp only [polyMulOneMinus]
    rw [if_neg (by omega), hz k (by omega), hz (k - a) (by omega), sub_self]
  · simp only [polyMulOneMinus]
    rw [if_neg (by omega), hz (n + a) (by omega), Nat.add_sub_cancel, hL, zero_sub]
  · rw [if_neg (by omega)]
    simp only [polyMulOneMinus]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl] at hM
      rw [if_pos (by omega)]
      by_cases ha1 : a = 1
      · subst ha1
        simp [hL, ← hM]
      · rw [if_neg ha1, hz _ (by omega), ← hM, sub_self]
    · rw [if_neg hn] at hM
      rw [if_neg (by omega)]
      have e : n + a - 1 - a = n - 1 := by omega
      rw [e, hM]
      by_cases ha1 : a = 1
      · subst ha1
        rw [if_pos rfl]
        simp [hL]
      · rw [if_neg ha1, hz _ (by omega)]

end OMA.Aux_mo_458327

open OMA.S_mo_458327 in
theorem OMA.solution : type_of% @OMA.S_mo_458327.main := by
  have P3 : ∀ a : Fin 5 → Nat, (∀ i : Fin 5, a i ≥ 1) →
      weightDenom a 0 = 1 ∧
      (∀ k : Nat, k ≥ weightSum a → remainderNum a k = 0) ∧
      remainderNum a 0 = 1 - (countWeightOne a : Int) := by
    intro a ha
    have h0 := ha 0
    have h1 := ha 1
    have h2 := ha 2
    have h3 := ha 3
    have h4 := ha 4
    have hD0 : weightDenom a 0 = 1 := by
      simp only [weightDenom, polyMulOneMinus]
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
        if_pos (by omega)]
      rfl
    have hG := OMA.Aux_mo_458327.step (OMA.Aux_mo_458327.step (OMA.Aux_mo_458327.step
      (OMA.Aux_mo_458327.step (OMA.Aux_mo_458327.step OMA.Aux_mo_458327.base h0) h1) h2) h3) h4
    obtain ⟨hz, hL, hM⟩ := hG
    change ∀ k, 0 + a 0 + a 1 + a 2 + a 3 + a 4 < k → weightDenom a k = 0 at hz
    change weightDenom a (0 + a 0 + a 1 + a 2 + a 3 + a 4) = _ at hL
    change (if 0 + a 0 + a 1 + a 2 + a 3 + a 4 = 0 then 0
      else weightDenom a (0 + a 0 + a 1 + a 2 + a 3 + a 4 - 1)) = _ at hM
    rw [if_neg (by omega)] at hM
    have hs : 0 + a 0 + a 1 + a 2 + a 3 + a 4 = weightSum a := by
      unfold weightSum
      omega
    rw [hs] at hz hL hM
    have hs5 : 5 ≤ weightSum a := by
      unfold weightSum
      omega
    have hc : (countWeightOne a : Int) =
        (if a 4 = 1 then -(-(-(-(1 : Int)))) else 0) -
          ((if a 3 = 1 then -(-(-(1 : Int))) else 0) -
            ((if a 2 = 1 then -(-(1 : Int)) else 0) -
              ((if a 1 = 1 then -(1 : Int) else 0) - ((if a 0 = 1 then (1 : Int) else 0) - 0)))) := by
      unfold countWeightOne
      push_cast
      split_ifs <;> norm_num
    rw [← hc] at hM
    refine ⟨hD0, ?_, ?_⟩
    · intro k hk
      have hk0 : k ≠ 0 := by omega
      simp only [remainderNum, oneMinusXPow, polyMulXPlusC, if_neg hk0]
      rcases (by omega : k = weightSum a ∨ k = weightSum a + 1 ∨ weightSum a + 2 ≤ k) with h | h | h
      · rw [if_neg (by omega), h, hM, hL]
        ring
      · rw [if_pos h, h, Nat.add_sub_cancel, hL, hz _ (by omega)]
        ring
      · rw [if_neg (by omega), hz _ (by omega), hz _ (by omega)]
        ring
    · simp [remainderNum, oneMinusXPow, polyMulXPlusC, hD0]
  refine ⟨?_, ⟨?_, ?_⟩, P3, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h01 h02 h
    subst h
    unfold surfaceChi
    constructor
    · push_cast
      omega
    · push_cast
      omega
  · decide
  · intro d hd
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
    have e1 : 6 + e - 1 = e + 5 := by omega
    unfold p4HypersurfaceChi choose4
    rw [e1]
    push_cast
    have he : (0 : Int) ≤ (e : Int) := Int.natCast_nonneg e
    generalize (e : Int) = m at he
    have a1 : 20 ≤ (m + 5) * (m + 5 - 1) := by nlinarith
    have a2 : 60 ≤ (m + 5) * (m + 5 - 1) * (m + 5 - 2) := by nlinarith
    have a3 : 5 * 24 ≤ (m + 5) * (m + 5 - 1) * (m + 5 - 2) * (m + 5 - 3) := by nlinarith
    have a4 : 5 ≤ (m + 5) * (m + 5 - 1) * (m + 5 - 2) * (m + 5 - 3) / 24 :=
      (Int.le_ediv_iff_mul_le (by norm_num)).mpr a3
    omega
  · unfold IsWellFormedWeights
    decide
  · decide
  · decide
  · rintro x ⟨h0, h1, h2, h3, h4⟩ i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
  · refine ⟨by norm_num, ?_⟩
    intro k h1 h2
    interval_cases k
    norm_num
  · refine ⟨by norm_num, ?_⟩
    intro k h1 h2
    interval_cases k <;> norm_num
  · decide
  · decide
