import OMAStatements.S_mo_448682
import Mathlib

-- Problem: mo-448682
-- Upstream: https://mathoverflow.net/questions/448682
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_448682.main := by
  intro k M _ _ α _ n
  refine ⟨?_, ?_, ?_⟩
  · intro lengths
    refine ⟨MvPolynomial.aeval (fun i => α (lengths (OMA.S_mo_448682.nodeGenerator i))), ?_, ?_⟩
    · intro i
      simp
    · intro g hg
      apply MvPolynomial.algHom_ext
      intro i
      rw [hg i]
      simp
  · intro lengths f hf
    constructor
    · rintro rfl i
      rw [← hf i]
      simp [OMA.S_mo_448682.origin]
    · intro h
      apply MvPolynomial.algHom_ext
      intro i
      rw [hf i, h i]
      simp [OMA.S_mo_448682.origin]
  · intro hn
    refine ⟨1, MvPolynomial.aeval (fun _ => (1 : k)), ?_, ?_⟩
    · intro i
      simp
    · intro h
      have := congrArg (fun g => g (MvPolynomial.X (⟨0, hn⟩ : Fin n))) h
      simp [OMA.S_mo_448682.origin] at this
