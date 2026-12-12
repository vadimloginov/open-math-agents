import OMAStatements.S_mo_473326
import Mathlib

-- Problem: mo-473326
-- Upstream: https://mathoverflow.net/questions/473326
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_473326
open OMA.S_mo_473326

theorem tracking {k : ℕ} (φ : ArithNNF k) (ρ : Fin k → ℕ) :
    (∃ f : ℕ → ℕ, Tracks f ρ φ) ↔ evalNNF ρ φ := by
  induction φ with
  | eq s t => simp [Tracks, evalNNF]
  | neq s t => simp [Tracks, evalNNF]
  | and a b ha hb =>
    rw [evalNNF, ← ha ρ, ← hb ρ]
    simp only [Tracks]
    constructor
    · rintro ⟨f, h, i⟩
      exact ⟨⟨_, h⟩, ⟨_, i⟩⟩
    · rintro ⟨⟨f, h⟩, ⟨g, i⟩⟩
      let F := fun n : ℕ => if n % 2 = 0 then f (n / 2) else g (n / 2)
      have he : (fun x => F (2 * x)) = f := by
        funext x
        simp only [F, if_pos (show 2 * x % 2 = 0 by omega),
          show 2 * x / 2 = x by omega]
      have ho : (fun x => F (2 * x + 1)) = g := by
        funext x
        simp only [F, if_neg (show (2 * x + 1) % 2 ≠ 0 by omega),
          show (2 * x + 1) / 2 = x by omega]
      exact ⟨F, he.symm ▸ h, ho.symm ▸ i⟩
  | or a b ha hb =>
    rw [evalNNF, ← ha ρ, ← hb ρ]
    simp only [Tracks]
    constructor
    · rintro ⟨f, (⟨_, h⟩ | ⟨_, h⟩)⟩
      · exact Or.inl ⟨_, h⟩
      · exact Or.inr ⟨_, h⟩
    · rintro (⟨f, h⟩ | ⟨f, h⟩)
      · exact ⟨fun x => Nat.casesOn (motive := fun _ => ℕ) x 0 f, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨fun x => Nat.casesOn (motive := fun _ => ℕ) x 1 f, Or.inr ⟨rfl, h⟩⟩
  | ex a ha =>
    simp only [Tracks, evalNNF, ← ha]
    constructor
    · rintro ⟨f, h⟩
      exact ⟨f 0, _, h⟩
    · rintro ⟨n, f, h⟩
      exact ⟨fun x => Nat.casesOn (motive := fun _ => ℕ) x n f, h⟩
  | all a ha =>
    simp only [Tracks, evalNNF, ← ha]
    constructor
    · rintro ⟨f, h⟩ n
      exact ⟨_, h n⟩
    · intro h
      choose f hf using h
      refine ⟨fun x => f x.unpair.1 x.unpair.2, ?_⟩
      simpa only [Nat.unpair_pair] using hf

end OMA.Aux_mo_473326

theorem OMA.solution : type_of% @OMA.S_mo_473326.main := by
  exact fun φ => OMA.Aux_mo_473326.tracking φ Fin.elim0
