import OMAStatements.S_kolakoski_complement
-- ID: kolakoski-complement
-- UTC: 2026-12-23T21:35:25Z
-- SHA: f4357f8139511e9627c91e9bf91cfa89688828cd
-- Model: GPT-6

open OMA.S_kolakoski_complement

-- The remaining problem is to find odd starting positions for arbitrarily long prefixes.
theorem OMA.partial_1 (K : ℕ → ℕ) (hK : IsKolakoski K) :
    (∀ i n : ℕ, ∃ j : ℕ, ∀ t : ℕ, t < n → K (i + t) + K (j + t) = 3) ↔
    (∀ n : ℕ, ∃ j : ℕ, j % 2 = 1 ∧ ∀ t : ℕ, t < n → K (j + t) = K t) := by
  obtain ⟨pos, s, zero, step, run⟩ := hK
  have lower (m : ℕ) : m ≤ s m := by
    induction m with
    | zero => omega
    | succ m ih => have := pos m; rw [step]; omega
  have edge (m : ℕ) : K (s m) = if m % 2 = 0 then 1 else 2 := by
    apply run m _ (Nat.le_refl _)
    rw [step]
    exact Nat.lt_add_of_pos_right (pos m)
  have mono : ∀ {x y : ℕ}, x < y → s x < s y := by
    intro x y h
    induction y with
    | zero => omega
    | succ y ih =>
      rw [step]
      have := pos y
      by_cases e : x = y
      · subst x; omega
      · have := ih (by omega); omega
  have locate (t : ℕ) : ∃ m, s m ≤ t ∧ t < s (m + 1) := by
    suffices ∀ b : ℕ, t < s (b + 1) → ∃ m, s m ≤ t ∧ t < s (m + 1) by
      exact this t (lower (t + 1))
    intro b
    induction b with
    | zero => exact fun hh => ⟨0, by omega, hh⟩
    | succ b ih =>
      intro hh
      by_cases hb : t < s (b + 1)
      · exact ih hb
      · exact ⟨b + 1, by omega, hh⟩
  constructor
  · intro comp n
    have flip (l : ℕ) : ∃ b, ∀ t, t < l → K t + K (b + t) = 3 := by
      simpa using comp 0 l
    obtain ⟨b, hb⟩ := flip (n + 1)
    obtain ⟨c, hc⟩ := flip (b + n + 1)
    let a := c + b
    have ha : 0 < a := by
      have h := hb 0 (by omega)
      simp only [Nat.add_zero] at h
      have : b ≠ 0 := by intro e; rw [e] at h; omega
      omega
    have ca (t : ℕ) (ht : t < n) : K (a + t) = K t := by
      unfold a
      rw [Nat.add_assoc]
      have := hb t (by omega)
      have := hc (b + t) (by omega)
      omega
    by_cases odd : a % 2 = 1
    · exact ⟨a, odd, ca⟩
    obtain ⟨d, hd⟩ := flip (s (a + n) + 1)
    obtain ⟨j, jl, jr⟩ := locate (d + s a)
    have bound (m : ℕ) (hm : m ≤ n) : s (a + m) ≤ s (a + n) := by
      by_cases e : m = n
      · rw [e]
      · exact Nat.le_of_lt (mono (by omega))
    have top : s a ≤ s (a + n) := bound 0 (Nat.zero_le _)
    have hj := hd (s a) (by omega)
    rw [edge, run j _ jl jr] at hj
    have pj : j % 2 = 1 := by split at hj <;> split at hj <;> omega
    have start : s j = d + s a := by
      by_contra ne
      have sa := lower a
      have prev := hd (s a - 1) (by omega)
      have low := mono (show a - 1 < a by omega)
      have same : a - 1 + 1 = a := by omega
      rw [run (a - 1) _ (by omega) (by rw [same]; omega),
          run j _ (by omega) (by omega)] at prev
      split at prev <;> split at prev <;> omega
    have align (m : ℕ) (hm : m ≤ n) : s (j + m) = d + s (a + m) := by
      induction m with
      | zero => exact start
      | succ m ih =>
        rw [← Nat.add_assoc, ← Nat.add_assoc a]
        have eq := ih (by omega)
        have hi := bound (m + 1) hm
        rw [← Nat.add_assoc] at hi
        have lo := mono (show a + m < a + m + 1 by omega)
        have lj := mono (show j + m < j + m + 1 by omega)
        rcases Nat.lt_trichotomy (s (j + m + 1)) (d + s (a + m + 1)) with h|h|h
        · have e := hd (s (j + m + 1) - d) (by omega)
          rw [run (a + m) _ (by omega) (by omega),
            show d + (s (j + m + 1) - d) = s (j + m + 1) by omega, edge] at e
          split at e <;> split at e <;> omega
        · exact h
        · have e := hd (s (a + m + 1)) (by omega)
          rw [edge, run (j + m) _ (by omega) h] at e
          split at e <;> split at e <;> omega
    refine ⟨j, pj, fun t ht => ?_⟩
    have l := align t (by omega)
    have r := align (t + 1) ht
    rw [← Nat.add_assoc, ← Nat.add_assoc a, step, step (a + t), ca t ht] at r
    omega
  · intro parity i k
    let n := i + k
    obtain ⟨j, odd, copy⟩ := parity n
    refine ⟨s j + i, fun u hu => ?_⟩
    rw [Nat.add_assoc]
    have shift (m : ℕ) (hm : m ≤ n) : s (j + m) = s j + s m := by
      induction m with
      | zero => simp [zero]
      | succ m ih =>
        rw [← Nat.add_assoc, step, ih (by omega), step, copy m (by omega), Nat.add_assoc]
    obtain ⟨m, h₁, h₂⟩ := locate (i + u)
    have hm : m < n := by have := lower m; omega
    have left := shift m (by omega)
    have right := shift (m + 1) hm
    rw [← Nat.add_assoc] at right
    rw [run m _ h₁ h₂, run (j + m) _ (by omega) (by omega)]
    split <;> split <;> omega

