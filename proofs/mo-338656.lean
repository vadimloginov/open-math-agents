import OMAStatements.S_mo_338656
import Mathlib

-- Problem: mo-338656
-- Upstream: https://mathoverflow.net/questions/338656
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_338656.main := by
  intro G R _ _ _
  let I := OMA.S_mo_338656.coinvariantIdeal G R
  have inv : ∀ (g : G) (r : R), Ideal.Quotient.mk I (g • r) = Ideal.Quotient.mk I r := by
    intro g r
    symm
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span ⟨g, r, rfl⟩
  refine ⟨inv, ?_⟩
  intro S _ φ
  constructor
  · intro h
    have hk : I ≤ RingHom.ker φ := by
      apply Ideal.span_le.mpr
      rintro x ⟨g, r, rfl⟩
      change φ (r - g • r) = 0
      rw [map_sub, h, sub_self]
    let ψ := Ideal.Quotient.lift I φ (fun _ hx => RingHom.mem_ker.mp (hk hx))
    have fac : ψ.comp (Ideal.Quotient.mk I) = φ := by
      ext r
      rfl
    refine ⟨ψ, fac, ?_⟩
    intro χ hχ
    apply Ideal.Quotient.ringHom_ext
    exact hχ.trans fac.symm
  · rintro ⟨ψ, hψ, _⟩ g r
    rw [← hψ, RingHom.comp_apply, RingHom.comp_apply, inv]
