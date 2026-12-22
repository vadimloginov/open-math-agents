import OMAStatements.S_mo_249637
-- ID: mo-249637
-- UTC: 2026-12-22T10:37:09Z
-- Source: d62861b1191a86ca38982ab16722b4e0c76206bf
-- Model: GPT-6
-- For sphere Betti numbers perfection forces exactly two critical points.
-- Existence of the required function, in particular in dimension four, remains open.
open OMA.S_mo_249637
universe u

theorem OMA.partial_1 {n : ℕ} (hn : 0 < n) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M → ℝ}
    (hf : IsPerfectMorseFunction n f)
    (h : ∀ k, Module.rank ℤ (integralHomology M k) = if k = 0 ∨ k = n then 1 else 0) :
    ∃ a b : M, a ≠ b ∧ morseIndex n f a = 0 ∧ morseIndex n f b = n ∧
      ∀ p, IsCriticalPoint n f p ↔ p = a ∨ p = b := by
  let C := fun k => {p : M // IsCriticalPoint n f p ∧ morseIndex n f p = k}
  have one (k : ℕ) (hk : k = 0 ∨ k = n) : Nonempty (C k ≃ PUnit.{u+1}) := by
    apply Cardinal.eq.mp
    rw [Cardinal.mk_eq_one PUnit]
    exact (hf.2 k).trans ((h k).trans (if_pos hk))
  obtain ⟨e⟩ := one 0 (Or.inl rfl)
  obtain ⟨d⟩ := one n (Or.inr rfl)
  let a := e.symm PUnit.unit
  let b := d.symm PUnit.unit
  refine ⟨a.val, b.val, ?_, a.property.2, b.property.2, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · intro hab
    exact hn.ne (a.property.2.symm.trans ((congrArg (morseIndex n f) hab).trans b.property.2))
  · by_cases hk : morseIndex n f p = 0 ∨ morseIndex n f p = n
    · rcases hk with h0 | hN
      · exact Or.inl (congrArg Subtype.val (e.injective
          (Subsingleton.elim (e ⟨p, hp, h0⟩) (e a))))
      · exact Or.inr (congrArg Subtype.val (d.injective
          (Subsingleton.elim (d ⟨p, hp, hN⟩) (d b))))
    · have he : IsEmpty (C (morseIndex n f p)) :=
        Cardinal.mk_eq_zero_iff.mp ((hf.2 _).trans ((h _).trans (if_neg hk)))
      exact (he.false ⟨p, hp, rfl⟩).elim
  · rintro (rfl | rfl)
    · exact a.property.1
    · exact b.property.1
#print axioms OMA.partial_1
