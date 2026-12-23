import OMAStatements.S_kolakoski_recurrent
-- ID: kolakoski-recurrent
-- UTC: 2026-12-23T21:33:31Z
-- SHA: 861fa30e871c5b6e1708b33d494720c3305e9ab5
-- Model: GPT-6

open OMA.S_kolakoski_recurrent

-- It remains to exclude recurrent prefixes whose late starts are all odd.
theorem OMA.partial_1 (K : ℕ → ℕ) (hK : IsKolakoski K) :
    (∀ i n N : ℕ, ∃ j, N ≤ j ∧ ∀ t, t < n → K (j + t) = K (i + t)) ↔
    (∀ n : ℕ, (∀ N : ℕ, ∃ j, N ≤ j ∧ ∀ t, t < n → K (j + t) = K t) →
      ∀ N : ℕ, ∃ j, N ≤ j ∧ j % 2 = 0 ∧ ∀ t, t < n → K (j + t) = K t) := by
  constructor
  · intro all n pref N
    obtain ⟨a, ha, ca⟩ := pref N
    by_cases pa : a % 2 = 0
    · exact ⟨a, ha, pa, ca⟩
    obtain ⟨b, hb, cb⟩ := all 0 (a + n) N
    by_cases pb : b % 2 = 0
    · refine ⟨b, hb, pb, fun t ht => ?_⟩
      simpa using cb t (by omega)
    refine ⟨b + a, by omega, by omega, fun t ht => ?_⟩
    rw [Nat.add_assoc, cb (a + t) (by omega), Nat.zero_add, ca t ht]
  intro parity
  obtain ⟨pos, s, zero, step, run⟩ := hK
  have lower (m : ℕ) : m ≤ s m := by
    induction m with
    | zero => omega
    | succ m ih => have := pos m; rw [step]; omega
  have pref (n N : ℕ) : ∃ j, N ≤ j ∧ ∀ t, t < n → K (j + t) = K t := by
    induction n generalizing N with
    | zero => exact ⟨N, Nat.le_refl _, fun t ht => by omega⟩
    | succ n ih =>
      obtain ⟨j, hj, even, copy⟩ := parity n ih N
      refine ⟨s j, Nat.le_trans hj (lower j), ?_⟩
      have shift (m : ℕ) (hm : m ≤ n) : s (j + m) = s j + s m := by
        induction m with
        | zero => simp [zero]
        | succ m ih =>
          rw [← Nat.add_assoc, step, ih (by omega), step, copy m (by omega), Nat.add_assoc]
      have cover (t : ℕ) (ht : t ≤ s n) : ∃ m, m ≤ n ∧ s m ≤ t ∧ t < s (m + 1) := by
        suffices ∀ b : ℕ, t < s (b + 1) → ∃ m, m ≤ b ∧ s m ≤ t ∧ t < s (m + 1) by
          apply this n
          rw [step]
          have := pos n
          omega
        intro b
        induction b with
        | zero => exact fun hh => ⟨0, Nat.le_refl _, by omega, hh⟩
        | succ b ih =>
          intro hh
          by_cases hb : t < s (b + 1)
          · obtain ⟨m, hm, h₁, h₂⟩ := ih hb
            exact ⟨m, by omega, h₁, h₂⟩
          · exact ⟨b + 1, Nat.le_refl _, by omega, hh⟩
      intro t ht
      obtain ⟨m, hm, h₁, h₂⟩ := cover t (by have := lower n; omega)
      have left := shift m hm
      have right : s j + t < s (j + m + 1) := by
        by_cases he : m = n
        · subst m
          rw [step]
          have := pos (j + n)
          have := lower n
          omega
        · rw [Nat.add_assoc, shift (m + 1) (by omega)]
          omega
      rw [run (j + m) _ (by omega) right, run m _ h₁ h₂]
      split <;> split <;> omega
  intro i n N
  obtain ⟨j, hj, copy⟩ := pref (i + n) N
  refine ⟨j + i, by omega, fun t ht => ?_⟩
  rw [Nat.add_assoc, copy (i + t) (by omega)]

