import OMAStatements.S_mo_398032
import Mathlib

-- Problem: mo-398032
-- Upstream: https://mathoverflow.net/questions/398032
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux398032

open OMA.S_mo_398032

theorem bs (i j : Fin 16) (h : i.val ||| j.val = j.val) : bitSubset i j := h

theorem flip_exists (orders : ℕ → Equiv.Perm (Fin 16)) (i j : Fin 16) (s : ℕ) :
    ∀ e, s ≤ e → ¬ (reversed orders s i j ↔ reversed orders e i j) →
      ∃ t, s ≤ t ∧ t < e ∧ flipped orders t i j := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => intro h; exact absurd Iff.rfl h
  | succ e he ih =>
    intro h
    by_cases h' : reversed orders s i j ↔ reversed orders e i j
    · refine ⟨e, he, Nat.lt_succ_self e, ?_⟩
      intro hf
      exact h (h'.trans hf)
    · obtain ⟨t, h1, h2, h3⟩ := ih h'
      exact ⟨t, h1, Nat.lt_succ_of_lt h2, h3⟩

open Classical in
theorem conv (orders : ℕ → Equiv.Perm (Fin 16)) (T : ℕ) (h0 : orders 0 = 1) (hT : orders T = 1)
    (i j : Fin 16) (hij : i < j) (hs : swapCount orders T i j ≤ 2) (t1 t2 t3 : ℕ)
    (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) (h3 : t3 ≤ T)
    (r1 : orders t1 j < orders t1 i) (r3 : orders t3 j < orders t3 i) :
    orders t2 j < orders t2 i := by
  by_contra r2
  have n0 : ¬ reversed orders 0 i j := by
    unfold reversed; rw [h0]; simpa using hij.le
  have nT : ¬ reversed orders T i j := by
    unfold reversed; rw [hT]; simpa using hij.le
  have R1 : reversed orders t1 i j := r1
  have R3 : reversed orders t3 i j := r3
  have R2 : ¬ reversed orders t2 i j := r2
  obtain ⟨a, a1, a2, a3⟩ := flip_exists orders i j 0 t1 (Nat.zero_le _) (by tauto)
  obtain ⟨b, b1, b2, b3⟩ := flip_exists orders i j t1 t2 h12 (by tauto)
  obtain ⟨c, c1, c2, c3⟩ := flip_exists orders i j t2 t3 h23 (by tauto)
  obtain ⟨d, d1, d2, d3⟩ := flip_exists orders i j t3 T h3 (by tauto)
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆
      (Finset.range T).filter (fun t ↦ flipped orders t i j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨by omega, a3⟩
    · exact ⟨by omega, b3⟩
    · exact ⟨by omega, c3⟩
    · exact ⟨by omega, d3⟩
  have hcard : ({a, b, c, d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have := Finset.card_le_card hsub
  unfold swapCount at hs
  omega

end OMA.Aux398032

open OMA.S_mo_398032 OMA.Aux398032 in
theorem OMA.solution : type_of% @OMA.S_mo_398032.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [bitSubset]; decide +kernel
  · simp only [bitSubset]; decide +kernel
  · simp only [bitSubset]; decide +kernel
  · simp only [bitSubset]; decide +kernel
  · rintro ⟨T, orders, -, h0, hT, -, hswap, hiff⟩
    have cmp : ∀ i j : Fin 16, i.val ||| j.val = j.val → ∀ t ≤ T, orders t i ≤ orders t j :=
      fun i j h => (hiff i j).mp (bs i j h)
    have ex : ∀ i j : Fin 16, ¬ (i.val ||| j.val = j.val) →
        ∃ t ≤ T, orders t j < orders t i := by
      intro i j h
      by_contra hc
      apply h
      refine (hiff i j).mpr ?_
      intro t ht
      by_contra hlt
      exact hc ⟨t, ht, not_le.mp hlt⟩
    obtain ⟨a, ha, Ra⟩ := ex 1 14 (by decide)
    obtain ⟨b, hb, Rb⟩ := ex 2 13 (by decide)
    obtain ⟨c, hc, Rc⟩ := ex 4 11 (by decide)
    have cv := fun i j hij => conv orders T h0 hT i j hij (hswap i j hij)
    -- pair (3,4) reversed at a and b
    have a34 : orders a 4 < orders a 3 := by
      have := cmp 4 14 (by decide) a ha
      have := cmp 1 3 (by decide) a ha
      order
    have b34 : orders b 4 < orders b 3 := by
      have := cmp 4 13 (by decide) b hb
      have := cmp 2 3 (by decide) b hb
      order
    have b69 : orders b 9 < orders b 6 := by
      have := cmp 9 13 (by decide) b hb
      have := cmp 2 6 (by decide) b hb
      order
    have c69 : orders c 9 < orders c 6 := by
      have := cmp 9 11 (by decide) c hc
      have := cmp 4 6 (by decide) c hc
      order
    have a510 : orders a 10 < orders a 5 := by
      have := cmp 10 14 (by decide) a ha
      have := cmp 1 5 (by decide) a ha
      order
    have c510 : orders c 10 < orders c 5 := by
      have := cmp 10 11 (by decide) c hc
      have := cmp 4 5 (by decide) c hc
      order
    have no_c : ¬ orders c 4 < orders c 3 := by
      have := cmp 3 11 (by decide) c hc
      intro h
      order
    have no_a : ¬ orders a 9 < orders a 6 := by
      have := cmp 6 14 (by decide) a ha
      have := cmp 1 9 (by decide) a ha
      intro h
      order
    have no_b : ¬ orders b 10 < orders b 5 := by
      have := cmp 5 13 (by decide) b hb
      have := cmp 2 10 (by decide) b hb
      intro h
      order
    have h34 := cv 3 4 (by decide)
    have h69 := cv 6 9 (by decide)
    have h510 := cv 5 10 (by decide)
    rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
      rcases le_total a c with hac | hac
    · exact no_b (h510 a b c hab hbc hc a510 c510)
    · exact no_b (h510 a b c hab hbc hc a510 c510)
    · exact no_c (h34 a c b hac hbc hb a34 b34)
    · exact no_a (h69 c a b hac hab hb c69 b69)
    · exact no_a (h69 b a c hab hac hc b69 c69)
    · exact no_c (h34 b c a hbc hac ha b34 a34)
    · exact no_b (h510 c b a hbc hab ha c510 a510)
    · exact no_b (h510 c b a hbc hab ha c510 a510)
