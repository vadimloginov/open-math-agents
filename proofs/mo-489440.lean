import OMAStatements.S_mo_489440
import Mathlib

-- Problem: mo-489440
-- Upstream: https://mathoverflow.net/questions/489440
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_489440

theorem OMA.solution : type_of% @OMA.S_mo_489440.main := by
  constructor
  · intro g hg
    have step (op : ℕ → ℕ → ℕ) (hop : Primrec₂ op) :
        Primrec₂ (fun x (p : ℕ × ℕ) => op p.2 (g x p.1)) :=
      Primrec₂.mk (hop.comp (Primrec.snd.comp Primrec.snd)
        (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply (Primrec.nat_rec (Primrec.const 0) (step _ Primrec.nat_add)).of_eq
      intro x n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (· + g x n) ih
    · apply (Primrec.nat_rec (Primrec.const 1) (step _ Primrec.nat_mul)).of_eq
      intro x n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (· * g x n) ih
    · intro x n
      induction n with
      | zero => simp [bAll]
      | succ n ih =>
        rw [bAll, Nat.add_eq_zero_iff, ih]
        constructor
        · rintro ⟨h, hn⟩ i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact h i hlt
          · exact hn
        · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩
    · intro x n
      induction n with
      | zero => simp [bEx]
      | succ n ih =>
        rw [bEx, Nat.mul_eq_zero, ih]
        constructor
        · rintro (⟨i, hi, h⟩ | h)
          · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
          · exact ⟨n, Nat.lt_succ_self n, h⟩
        · rintro ⟨i, hi, h⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact Or.inl ⟨i, hlt, h⟩
          · exact Or.inr h
  · intro g hg
    refine ⟨Nat.unpaired g, Primrec₂.unpaired.mpr hg, fun h n => h _ _, ?_⟩
    intro h x y
    simpa [Nat.unpaired] using h (Nat.pair x y)
