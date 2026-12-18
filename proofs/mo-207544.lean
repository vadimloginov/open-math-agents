import OMAStatements.S_mo_207544
import Mathlib

-- Problem: mo-207544
-- Upstream: https://mathoverflow.net/questions/207544
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_207544.main := by
  intro R A _ _ _ n _ e hn σ hσ
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, -, hp⟩
    have : Module.Free R A := Module.Free.of_equiv e.symm
    have : Module.Finite R A := Module.Finite.equiv e.symm
    have e2 := LinearEquiv.ofBijective p hp
    have h := e2.finrank_eq
    rw [Module.finrank_linearMap, Module.finrank_pi_fintype, e.finrank_eq] at h
    simp at h
    rcases n with _ | n
    · omega
    · nlinarith
  · refine ⟨(Module.Free.chooseBasis A (Fin n → A)).toDualEquiv.toLinearMap, ?_⟩
    exact (Module.Free.chooseBasis A (Fin n → A)).toDualEquiv.bijective
  · intro G p q
    have hsurj : Function.Surjective G.toLin' := G.toLin'.surjective
    refine ⟨⟨fun h => by subst h; intro v w; rfl, fun h => LinearMap.ext fun v => LinearMap.ext fun w => h v w⟩, ?_⟩
    unfold OMA.S_mo_207544.Compatible OMA.S_mo_207544.changeFrame
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.restrictScalars_apply]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun a v w => ?_, fun v w => ?_⟩
      · obtain ⟨v', rfl⟩ := hsurj v
        obtain ⟨w', rfl⟩ := hsurj w
        have := h1 a v' w'
        simpa [map_smul] using this
      · obtain ⟨v', rfl⟩ := hsurj v
        obtain ⟨w', rfl⟩ := hsurj w
        exact h2 v' w'
    · rintro ⟨h1, h2⟩
      refine ⟨fun a v w => ?_, fun v w => h2 _ _⟩
      simpa [map_smul] using h1 a (G.toLin' v) (G.toLin' w)
