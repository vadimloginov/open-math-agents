import OMAStatements.S_oeis_a259560
import Mathlib

-- Problem: oeis-a259560
-- Upstream: https://oeis.org/A259560
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_oeis_a259560.main := by
  intro p q k hp hq hpo hqo hk hpk hkq
  have hq2 := hq.two_le
  have hq5 : 5 ≤ q := by omega
  refine ⟨{r | r.Prime ∧ r < p + q ∧ r ≠ p ∧ r ≠ q}, ⟨q, by simp⟩, ⟨2, Nat.prime_two, by omega,
    by rintro rfl; exact (Nat.not_even_iff_odd.2 hpo) even_two,
    by rintro rfl; exact (Nat.not_even_iff_odd.2 hqo) even_two⟩, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro r hr ⟨-, -, h1, h2⟩
    rcases hr with rfl | rfl <;> simp_all
  · ext r
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ((rfl | rfl) | ⟨h1, h2, -, -⟩)
      · exact ⟨hq, by omega⟩
      · exact ⟨hp, by omega⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases e1 : r = q
      · exact Or.inl (Or.inl e1)
      by_cases e2 : r = p
      · exact Or.inl (Or.inr e2)
      exact Or.inr ⟨h1, h2, e2, e1⟩
  · intro a b ha hb hab
    by_contra hcon
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or,
      not_exists, not_and] at hcon
    obtain ⟨hl, hr⟩ := hcon
    have hqa : ¬ q ∣ a := fun h => hl q (Or.inl rfl) h
    have hpa : ¬ p ∣ a := fun h => hl p (Or.inr rfl) h
    -- every prime factor of b is p or q
    have hfac : ∀ r, r.Prime → r ∣ b → r = p ∨ r = q := by
      intro r hr' hrb
      by_cases e1 : r = p
      · exact Or.inl e1
      by_cases e2 : r = q
      · exact Or.inr e2
      exact absurd hrb (hr r ⟨hr', by have := Nat.le_of_dvd hb hrb; omega, e1, e2⟩)
    by_cases hpb : p ∣ b
    · obtain ⟨c, rfl⟩ := hpb
      have hc : c = 1 := by
        rcases Nat.lt_or_ge c 2 with h | h
        · interval_cases c <;> simp_all
        · nlinarith
      subst hc
      exact hqa ⟨1, by omega⟩
    by_cases hqb : q ∣ b
    · obtain ⟨c, rfl⟩ := hqb
      by_cases hc1 : c = 1
      · subst hc1
        exact hpa ⟨1, by omega⟩
      have hc0 : c ≠ 0 := by rintro rfl; simp at hb
      obtain ⟨r, hr', hrc⟩ := Nat.exists_prime_and_dvd hc1
      rcases hfac r hr' (Dvd.dvd.mul_left hrc q) with rfl | rfl
      · exact hpb (Dvd.dvd.mul_left hrc q)
      · have : r ≤ c := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hrc
        have h1 : r * r ≤ r * c := Nat.mul_le_mul_left r this
        have h2 : 2 * k * r + r ≤ (r - 3) * r + r := by
          have := Nat.mul_le_mul_right r hkq; nlinarith
        have h3 : (r - 3) * r + 3 * r = r * r := by
          have : r - 3 + 3 = r := by omega
          nlinarith
        nlinarith
    · have hb1 : b = 1 := by
        by_contra hb1
        obtain ⟨r, hr', hrb⟩ := Nat.exists_prime_and_dvd hb1
        rcases hfac r hr' hrb with rfl | rfl
        · exact hpb hrb
        · exact hqb hrb
      subst hb1
      exact hqa ⟨2 * k + 1, by rw [hpk] at hab; nlinarith⟩
