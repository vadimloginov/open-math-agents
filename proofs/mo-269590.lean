import OMAStatements.S_mo_269590
import Mathlib

-- Problem: mo-269590
-- Upstream: https://mathoverflow.net/questions/269590
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_269590.main := by
  have P1 : ∀ (I : Type) (X : I → OMA.S_mo_269590.SSet), ∃ Y : OMA.S_mo_269590.SSet,
      ∀ i, ¬ ∃ f : Y.obj 0 → (X i).obj 0, ∀ a b, f a = f b → a = b := by
    intro I X
    refine ⟨⟨fun _ => (Σ i, (X i).obj 0) → Prop, fun _ x => x, fun _ _ => rfl,
      fun _ _ _ => rfl⟩, ?_⟩
    intro i ⟨f, hf⟩
    let g : ((Σ i, (X i).obj 0) → Prop) → (Σ i, (X i).obj 0) := fun A => ⟨i, f A⟩
    have hg : ∀ A B, g A = g B → A = B := by
      intro A B h
      apply hf
      simp only [g, Sigma.mk.injEq, heq_eq_eq, true_and] at h
      exact h
    let D : (Σ i, (X i).obj 0) → Prop := fun s => ∃ A, g A = s ∧ ¬ A s
    have h1 : ¬ D (g D) := by
      intro ⟨A, hA, hn⟩
      have hAD : A = D := hg _ _ hA
      apply hn
      rw [hAD]
      exact ⟨A, hA, hn⟩
    exact h1 ⟨D, rfl, h1⟩
  refine ⟨P1, ?_, ?_⟩
  · intro J obj hobj I p hp
    obtain ⟨Y, hY⟩ := P1 I (fun i => obj (p i))
    obtain ⟨j, hj⟩ := hobj Y
    obtain ⟨i, hi⟩ := hp j
    subst hi
    subst hj
    exact hY i ⟨fun a => a, fun _ _ h => h⟩
  · intro w
    refine ⟨⟨OMA.S_mo_269590.SSet, OMA.S_mo_269590.MapS, OMA.S_mo_269590.idS,
      OMA.S_mo_269590.compS, ?_, ?_, ?_, w.mem, w.ids, w.comp⟩, rfl,
      fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
    · intro X Y f; cases f; rfl
    · intro X Y f; cases f; rfl
    · intro V X Y Z h g f; rfl
