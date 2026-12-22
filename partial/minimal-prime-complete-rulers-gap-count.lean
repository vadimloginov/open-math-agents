import Mathlib

-- ID: minimal-prime-complete-rulers-gap-count
-- UTC: 2026-12-22T23:05:43Z
-- SHA: 22cc8ee34553c420abd4c8c8247eb3bbebdf092c
-- Model: GPT-6
-- The supplied primeAt needs a noncomputable declaration before this
-- construction can be applied in the statement module.
theorem OMA.partial_1 (g : List ℕ) :
    let l := List.replicate g.sum 1 ++ g
    ∀ d : ℕ, 1 ≤ d → d ≤ l.sum →
      ∃ s t : ℕ, s ∈ l.scanl (fun a b => a + b) 0 ∧
        t ∈ l.scanl (fun a b => a + b) 0 ∧ t = s + d := by
  intro l d _ hd
  have start (xs : List ℕ) (a : ℕ) : a ∈ xs.scanl (· + ·) a := by
    cases xs <;> simp
  have last (xs : List ℕ) (a : ℕ) : a + xs.sum ∈ xs.scanl (· + ·) a := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.scanl_cons, List.sum_cons, ← Nat.add_assoc]
      exact List.mem_cons_of_mem _ (ih _)
  have block (k a b : ℕ) (ha : a ≤ b) (hb : b ≤ a + k) :
      b ∈ (List.replicate k 1 ++ g).scanl (· + ·) a := by
    induction k generalizing a with
    | zero =>
      have : b = a := by omega
      subst b
      simpa using start g a
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, List.scanl_cons]
      by_cases h : b = a
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons_of_mem _ (ih _ (by omega) (by omega))
  have len : l.sum = g.sum + g.sum := by simp [l, List.sum_replicate]
  by_cases h : d ≤ g.sum
  · exact ⟨0, d, start l 0, block g.sum 0 d (by omega) (by omega), by omega⟩
  · exact ⟨l.sum - d, 0 + l.sum, block g.sum 0 _ (by omega) (by omega), last l 0, by omega⟩
