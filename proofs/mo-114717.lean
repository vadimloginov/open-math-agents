import OMAStatements.S_mo_114717
import Mathlib

-- Problem: mo-114717
-- Upstream: https://mathoverflow.net/questions/114717
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_114717.main := by
  intro E F _ _ _ _ _ h hh
  let K := (LinearMap.ker h)ᗮ
  have hc : IsCompl (LinearMap.ker h) K := (LinearMap.ker h).isCompl_orthogonal
  have hb : Function.Bijective (h.domRestrict K) :=
    ⟨LinearMap.injective_domRestrict_iff.mpr hc.symm.disjoint,
      (LinearMap.surjective_domRestrict_iff hh).mpr hc.symm.codisjoint⟩
  let e := LinearEquiv.ofBijective (h.domRestrict K) hb
  refine ⟨hc, hb, K.subtype ∘ₗ e.symm.toLinearMap, ?_, ?_⟩
  · ext y
    exact e.apply_symm_apply y
  · rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.symm.surjective,
      Submodule.map_top, Submodule.range_subtype]
