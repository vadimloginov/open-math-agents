import OMAStatements.S_mo_91483
import Mathlib

-- Problem: mo-91483
-- Upstream: https://mathoverflow.net/questions/91483
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_91483

def edges : List (Fin 6 × Fin 6) :=
  [(0,1), (1,2), (2,3), (3,4), (2,5), (3,5)]

def G : SimpleGraph (Fin 6) where
  Adj x y := (x,y) ∈ edges ∨ (y,x) ∈ edges
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun x y =>
  inferInstanceAs (Decidable ((x,y) ∈ edges ∨ (y,x) ∈ edges))

def d (x : Fin 6) : ℕ := if x = 0 ∨ x = 4 then 1 else if x = 1 ∨ x = 5 then 2 else 3

lemma degrees : ∀ x, G.degree x = d x := by decide

lemma distinguish : ∀ x y, d x = d y →
    (∀ z, G.Adj x z → ∃ w, G.Adj y w ∧ d z = d w) →
    (∀ z, G.Adj y z → ∃ w, G.Adj x w ∧ d z = d w) → x = y := by
  decide

end OMA.Aux_mo_91483

open OMA.Aux_mo_91483

theorem OMA.solution : type_of% @OMA.S_mo_91483.main := by
  refine ⟨G, fun f => ?_⟩
  have hd (x : Fin 6) : d x = d (f x) := by
    rw [← degrees, ← degrees, f.degree_eq]
  apply RelIso.ext
  intro x
  change f x = x
  exact (distinguish x (f x) (hd x) (fun z hz =>
    ⟨f z, f.map_adj_iff.mpr hz, hd z⟩) (by
      intro z hz
      obtain ⟨w, rfl⟩ := f.surjective z
      exact ⟨w, f.map_adj_iff.mp hz, (hd w).symm⟩)).symm
