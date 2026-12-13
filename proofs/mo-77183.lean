import OMAStatements.S_mo_77183
import Mathlib

-- Problem: mo-77183
-- Upstream: https://mathoverflow.net/questions/77183
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_77183.main := by
  intro V instV decV E depth D val hE hD
  let B := {p : ↥E × Fin D // depth p.1.val.1 < p.2.val}
  let d : V ⊕ B → ℕ := Sum.elim depth (fun b => b.val.2.val)
  let f : V ⊕ B → Bool := Sum.elim val (fun b => val b.val.1.val.1)
  let R : V ⊕ B → V ⊕ B → Prop := fun a b =>
    d b = d a + 1 ∧ ((∀ v : V, Sum.inl v ≠ b) → f b = f a)
  have supply (e : ↥E) (n : ℕ) (lo : depth e.val.1 < n) (hi : n ≤ D) :
      ∃ a : V ⊕ B, n = d a + 1 ∧ f a = val e.val.1 := by
    by_cases h : n = depth e.val.1 + 1
    · exact ⟨Sum.inl e.val.1, h, rfl⟩
    · let b : B := ⟨(e, ⟨n - 1, by omega⟩), by
        change depth e.val.1 < n - 1
        omega⟩
      refine ⟨Sum.inr b, ?_, rfl⟩
      change n = n - 1 + 1
      omega
  refine ⟨V ⊕ B, inferInstance, R, d, f, Sum.inl, Sum.inl_injective,
    fun _ => ⟨rfl, rfl⟩, ?_, fun _ _ h => h.1, ?_, ?_, ?_⟩
  · rintro (v | b)
    · exact hD v
    · exact b.val.2.isLt.le
  · intro e he
    obtain ⟨a, ha, hf⟩ := supply ⟨e, he⟩ _ (hE e he) (hD e.2)
    exact ⟨a, ⟨ha, fun h => (h e.2 rfl).elim⟩, hf⟩
  · rintro (v | b) hb
    · exact (hb v rfl).elim
    · obtain ⟨a, ha, hf⟩ := supply b.val.1 _ b.property b.val.2.isLt.le
      exact ⟨⟨a, ha, fun _ => hf.symm⟩, fun _ h => h.2 hb⟩
  · rw [Fintype.card_sum]
    apply Nat.add_le_add_left
    calc
      Fintype.card B ≤ Fintype.card (↥E × Fin D) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = E.card * D := by simp
