import OMAStatements.S_mo_29427
import Mathlib

-- Problem: mo-29427
-- Upstream: https://mathoverflow.net/questions/29427
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_29427

theorem ram : ∀ k l : ℕ, ∃ N : ℕ, ∀ (n : ℕ) (c : Fin n → Fin n → Bool),
    (∀ x y, c x y = c y x) → ∀ V : Finset (Fin n), N ≤ V.card →
      (∃ s ⊆ V, s.card = k ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x y = true) ∨
      (∃ s ⊆ V, s.card = l ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x y = false) := by
  intro k
  induction k with
  | zero =>
    intro l
    exact ⟨0, fun n c _ V _ => Or.inl ⟨∅, Finset.empty_subset _, rfl, by simp⟩⟩
  | succ k ihk =>
    intro l
    induction l with
    | zero => exact ⟨0, fun n c _ V _ => Or.inr ⟨∅, Finset.empty_subset _, rfl, by simp⟩⟩
    | succ l ihl =>
      obtain ⟨N1, h1⟩ := ihk (l + 1)
      obtain ⟨N2, h2⟩ := ihl
      refine ⟨N1 + N2 + 1, fun n c hc V hV => ?_⟩
      have hne : V.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      set T := (V.erase v).filter (fun y => c v y = true) with hT
      set F := (V.erase v).filter (fun y => ¬ c v y = true) with hF
      have hcard : T.card + F.card = V.card - 1 := by
        rw [hT, hF, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hTV : T ⊆ V := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hFV : F ⊆ V := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hvT : ∀ y ∈ T, y ≠ v ∧ c v y = true := by
        intro y hy
        rw [hT, Finset.mem_filter, Finset.mem_erase] at hy
        exact ⟨hy.1.1, hy.2⟩
      have hvF : ∀ y ∈ F, y ≠ v ∧ c v y = false := by
        intro y hy
        rw [hF, Finset.mem_filter, Finset.mem_erase] at hy
        exact ⟨hy.1.1, by simpa using hy.2⟩
      by_cases hc1 : N1 ≤ T.card
      · rcases h1 n c hc T hc1 with ⟨s, hsT, hsk, hs⟩ | ⟨s, hsT, hsl, hs⟩
        · left
          refine ⟨insert v s, Finset.insert_subset hv (hsT.trans hTV), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (fun h => (hvT v (hsT h)).1 rfl), hsk]
          · intro x hx y hy hxy
            rw [Finset.mem_insert] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · exact absurd (hx.trans hy.symm) hxy
            · rw [hx]; exact (hvT y (hsT hy)).2
            · rw [hy, hc]; exact (hvT x (hsT hx)).2
            · exact hs x hx y hy hxy
        · right; exact ⟨s, hsT.trans hTV, hsl, hs⟩
      · have hc2 : N2 ≤ F.card := by omega
        rcases h2 n c hc F hc2 with ⟨s, hsF, hsk, hs⟩ | ⟨s, hsF, hsl, hs⟩
        · left; exact ⟨s, hsF.trans hFV, hsk, hs⟩
        · right
          refine ⟨insert v s, Finset.insert_subset hv (hsF.trans hFV), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (fun h => (hvF v (hsF h)).1 rfl), hsl]
          · intro x hx y hy hxy
            rw [Finset.mem_insert] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · exact absurd (hx.trans hy.symm) hxy
            · rw [hx]; exact (hvF y (hsF hy)).2
            · rw [hy, hc]; exact (hvF x (hsF hx)).2
            · exact hs x hx y hy hxy

end OMA.Aux_mo_29427

theorem OMA.solution : type_of% @OMA.S_mo_29427.main := by
  intro k l
  obtain ⟨N, hN⟩ := OMA.Aux_mo_29427.ram k l
  refine ⟨N, fun n hn c hc => ?_⟩
  rcases hN n c hc Finset.univ (by simpa using hn) with ⟨s, -, h1, h2⟩ | ⟨s, -, h1, h2⟩
  · exact Or.inl ⟨s, h1, h2⟩
  · exact Or.inr ⟨s, h1, h2⟩
