import OMAStatements.S_mo_255650
import Mathlib

-- Problem: mo-255650
-- Upstream: https://mathoverflow.net/questions/255650
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_255650
open OMA.S_mo_255650

lemma interior (l : List Nat) (h : ∀ d ∈ l, 4 ≤ d) :
    negCurvExcess l + 4 * l.length = listSum l ∧
    countGe5 l ≤ negCurvExcess l ∧ countEq4 l + countGe5 l = l.length := by
  unfold negCurvExcess
  induction l with
  | nil => simp [listSum, countGe5, countEq4]
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    specialize ih h.2
    simp only [List.map_cons, listSum, List.length_cons, countGe5, countEq4]
    split_ifs <;> omega

lemma boundary (l : List Nat) (h : ∀ d ∈ l, 1 ≤ d) :
    l.length ≤ listSum l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    specialize ih h.2
    simp only [List.length_cons, listSum]
    omega

lemma zeroBlock (l : List Nat) (h : listSum l < l.length) : ∃ b ∈ l, b = 0 := by
  by_contra hn
  apply Nat.not_le_of_lt h
  apply boundary
  intro d hd
  have : d ≠ 0 := fun e => hn ⟨d, hd, e⟩
  omega

end OMA.Aux_mo_255650

open OMA.Aux_mo_255650 in
theorem OMA.solution : type_of% @OMA.S_mo_255650.main := by
  refine ⟨?_, ?_, ⟨zeroBlock, ?_⟩, ?_⟩
  · intro l b A e h₁ h₂ h₃ hl
    have := interior l hl
    omega
  · intro l b A e h₁ h₂ h₃ hl hb
    have hi := interior l hl
    have hd := boundary b hb
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro p q hp ha
    have hf : 2 * A ≤ 2 * OMA.S_mo_255650.countEq4 l + 3 * b.length := by omega
    linarith only [ha, Nat.mul_le_mul_right b.length hp, Nat.mul_le_mul_left q hf]
  · intro l b blocks A e h₁ h₂ h₃ hl hb hs hk
    have hi := interior l hl
    have hd := boundary b hb
    apply zeroBlock
    omega
  · intro blocks A n p q k s r hk hb ha hr hp hq
    refine ⟨zeroBlock blocks (by omega), ?_⟩
    linarith only [hp, hq, Nat.mul_le_mul_left q ha, Nat.mul_le_mul_left q hr]
