import OMAStatements.S_mo_483548
import Mathlib

-- Problem: mo-483548
-- Upstream: https://mathoverflow.net/questions/483548
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_483548

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483548.main) := by
  have hc : IsUnit (companion (ZMod 2)).det := by
    simp [companion, Matrix.det_fin_two]
  rintro (h | ⟨P, hp, h⟩)
  · let X : Mat₂ (ZMod 2) := !![0, 1; 1, 0]
    have hx := (h (ZMod 2) (RingHom.id _) X).mpr (by simp [X, Matrix.det_fin_two])
    have e := hx.2 (ZMod 2) (RingHom.id _) (companion _) ⟨hc, rfl⟩
    have := congrArg (fun M : Mat₂ (ZMod 2) => M 0 1) e
    simp [X, companion, Matrix.mul_apply, Fin.sum_univ_two] at this
  · have hx : companion (ZMod 2) ∈ centralizerPoints (ZMod 2) := by
      refine ⟨hc, ?_⟩
      intro B _ f Y hy
      have e : (companion (ZMod 2)).map f = companion B := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [companion]
      rw [e]
      exact hy.2.symm
    obtain ⟨_, a, b, e⟩ := (h (ZMod 2) (RingHom.id _) _).mp hx
    have u := congrArg (fun M : Mat₂ (ZMod 2) => M 0 0) e
    have v := congrArg (fun M : Mat₂ (ZMod 2) => M 1 0) e
    simp [companion, Matrix.mul_apply, Fin.sum_univ_two] at u v
    have z : P 0 0 = 0 ∧ P 1 0 = 0 := by
      have ha : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases ha a with rfl | rfl <;> simp_all
    simp [Matrix.det_fin_two, z] at hp
