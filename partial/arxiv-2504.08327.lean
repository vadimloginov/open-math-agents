import OMAStatements.S_arxiv_2504_08327

-- ID: arxiv-2504.08327
-- UTC: 2026-12-26T17:09:50Z
-- SHA: 9c6a1c86748df30f629500aada52143cd9c788b6
-- Model: GPT-6
-- In a counterexample every 3-coloring after deleting the crossing pair
-- forces a bichromatic rim with all four sides present. This leaves the
-- complete rim case and graphs admitting no such 3-coloring.
theorem OMA.partial_1 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin 4 ↪ Fin n)
    (bad : ¬ ∃ c : Fin n → Fin 4, ∀ a b, G.Adj a b → c a ≠ c b)
    (c : Fin n → Fin 3)
    (hc : ∀ a b, G.Adj a b → s(a,b) ≠ s(v 0,v 2) → s(a,b) ≠ s(v 1,v 3) → c a ≠ c b) :
    c (v 0) = c (v 2) ∧ c (v 1) = c (v 3) ∧
    ∀ x y, (x = v 0 ∨ x = v 2) → (y = v 1 ∨ y = v 3) → G.Adj x y := by
  classical
  have force (x y : Fin n) (hx : x = v 0 ∨ x = v 2) (hy : y = v 1 ∨ y = v 3) :
      c (v 0) = c (v 2) ∧ c (v 1) = c (v 3) ∧ G.Adj x y := by
    let P := fun a => (a = x ∧ c (v 0) = c (v 2)) ∨ (a = y ∧ c (v 1) = c (v 3))
    by_contra h
    apply bad
    refine ⟨fun a => if P a then 0 else (c a).succ, ?_⟩
    intro a b hab
    dsimp only
    split_ifs with ha hb
    · exfalso
      rcases ha with ⟨rfl,h1⟩ | ⟨rfl,h1⟩ <;> rcases hb with ⟨e,h2⟩ | ⟨e,h2⟩ <;>
        subst b <;> first | exact hab.ne rfl | exact h ⟨h1,h2,hab⟩ | exact h ⟨h2,h1,hab.symm⟩
    · exact Ne.symm (Fin.succ_ne_zero _)
    · exact Fin.succ_ne_zero _
    · intro he
      have eq := Fin.succ_injective _ he
      refine hc a b hab ?_ ?_ eq
      · intro e
        rw [Sym2.eq_iff] at e
        unfold P at *
        grind
      · intro e
        rw [Sym2.eq_iff] at e
        unfold P at *
        grind
  have h := force (v 0) (v 1) (.inl rfl) (.inl rfl)
  exact ⟨h.1,h.2.1,fun x y hx hy => (force x y hx hy).2.2⟩
#print axioms OMA.partial_1
