import OMAStatements.S_mo_222107
import Mathlib

-- Problem: mo-222107
-- Upstream: https://mathoverflow.net/questions/222107
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_222107

theorem OMA.solution : type_of% @OMA.S_mo_222107.main := by
  have dom {Λ I : Type} (D : BGGReciprocityData Λ I) (l : Λ)
      (hp : VermaIsProjective D l) : IsDominant D l := by
    intro i hi
    have hz := hp _ (D.dotRefl_ne_of_neg l i hi)
    rw [D.bgg_reciprocity] at hz
    have := D.verma_embed l i hi
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Λ I D
    refine ⟨dom D, ?_, ?_⟩
    · intro l
      simp only [VermaIsProjective, D.bgg_reciprocity]
    · intro upper l
      refine ⟨dom D l, ?_⟩
      intro hd μ hne
      rw [D.bgg_reciprocity]
      exact Nat.eq_zero_of_not_pos fun h => upper μ l h hne hd
  · intro μ v
    refine ⟨?_, ?_, ?_⟩
    · funext k
      simp [seqBracket, seqSmul, sl2H, sl2E]
      grind
    · funext k
      cases k <;> simp [seqBracket, seqSmul, sl2H, sl2F] <;> grind
    · funext k
      cases k <;> simp [seqBracket, sl2H, sl2E, sl2F] <;> grind
  · intro l hl
    let m := (-(l + 1)).toNat
    have hm : (m : Int) = -(l + 1) := by omega
    have shift (v : Nat → Int) (k : Nat) : vermaEmbed l v (m + k) = v k := by
      change (if m + k < m then 0 else v (m + k - m)) = _
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
    have low (v : Nat → Int) (k : Nat) (hk : k < m) : vermaEmbed l v k = 0 :=
      if_pos hk
    refine ⟨?_, ?_, ?_⟩
    · intro v w h
      funext k
      rw [← shift v k, h, shift]
    · funext k
      simp only [vermaEmbed, pbwBasis]
      grind
    · intro v
      refine ⟨?_, ?_, ?_⟩
      · funext k
        by_cases hk : k < m
        · simp [sl2H, low _ k hk]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
        rw [shift]
        simp [sl2H, shift, hm]
        grind
      · funext k
        cases k with
        | zero => exact low _ 0 (by omega)
        | succ k =>
          change vermaEmbed l (sl2F v) (k + 1) = vermaEmbed l v k
          by_cases hk : k < m
          · rw [low _ k hk]
            by_cases h : k + 1 < m
            · exact low _ _ h
            rw [show k + 1 = m + 0 by omega, shift]
            rfl
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
          rw [Nat.add_assoc, shift, shift]
          rfl
      · funext k
        by_cases hk : k < m
        · rw [low _ k hk]
          unfold sl2E
          by_cases h : k + 1 < m
          · rw [low _ _ h, Int.mul_zero]
          rw [show -l - 2 - Int.ofNat k = 0 by change -l - 2 - (k : Int) = 0; omega, Int.mul_zero, Int.zero_mul]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
        rw [shift]
        unfold sl2E
        rw [Nat.add_assoc, shift]
        simp [hm]
        grind
  · intro l μ k hl hk h
    cases k with
    | zero => omega
    | succ k =>
      have hz := congrFun h k
      simp only [sl2E, pbwBasis, if_true, Int.mul_one] at hz
      have hz' := Int.mul_eq_zero.mp hz
      change ((k + 1 : Nat) : Int) = 0 ∨ μ - (k : Int) = 0 at hz'
      change μ - 2 * ((k + 1 : Nat) : Int) ≠ l
      omega
  · have hd (l : Int) : IsDominant sl2BGGData l ↔ -1 ≤ l := by
      simp [IsDominant, sl2BGGData]
      omega
    have hp (l : Int) : VermaIsProjective sl2BGGData l ↔ -1 ≤ l := by
      refine ⟨fun h => (hd l).mp (dom _ _ h), ?_⟩
      intro hl μ hne
      exact if_neg (by omega)
    exact ⟨hd, hp, (hp 0).mpr (by omega), (hp (-1)).mpr (by omega),
      fun h => by have := (hp (-2)).mp h; omega⟩
