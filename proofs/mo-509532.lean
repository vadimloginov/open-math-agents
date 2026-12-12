import OMAStatements.S_mo_509532
import Mathlib

-- Problem: mo-509532
-- Upstream: https://mathoverflow.net/questions/509532
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_509532.main := by
  intro W hW
  choose g hg hgt using fun n a => (hW n).exists_gt a
  let f : ℕ → ℕ := Nat.rec (g 0 0) (fun n x => g (n + 1) (x + 1))
  have mem (n : ℕ) : f n ∈ W n := by
    cases n with
    | zero => exact hg 0 0
    | succ k => exact hg (k + 1) (f k + 1)
  have gap (n : ℕ) : f n + 1 < f (n + 1) := hgt (n + 1) (f n + 1)
  have inc : StrictMono f :=
    strictMono_nat_of_lt_succ fun n => lt_trans (Nat.lt_succ_self _) (gap n)
  refine ⟨Set.range (fun n => f n + 1), Set.infinite_of_forall_exists_gt ?_, ?_⟩
  · intro i
    exact ⟨f i + 1, ⟨i, rfl⟩, Nat.lt_succ_of_le (inc.id_le i)⟩
  · intro n h
    obtain ⟨m, hm⟩ := h (mem n)
    change f m + 1 = f n at hm
    rcases le_or_gt n m with hnm | hmn
    · exact (Nat.ne_of_lt (lt_of_le_of_lt (inc.monotone hnm) (Nat.lt_succ_self _))) hm.symm
    · exact (Nat.ne_of_lt (lt_of_lt_of_le (gap m) (inc.monotone hmn))) hm
