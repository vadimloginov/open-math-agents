import OMAStatements.S_mo_439157
import Mathlib

-- Problem: mo-439157
-- Upstream: https://mathoverflow.net/questions/439157
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_439157.main := by
  constructor
  · intro F _ I h
    obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact I.eq_top_of_isUnit_mem hx (isUnit_iff_ne_zero.mpr hn)
  intro H A B C D _ _ _ _ _ P Q _ d e f g _ _ _
  have hs : Function.Surjective Q.subtype := by
    intro x
    have hx : x ∈ P := Submodule.Quotient.mk_eq_zero P |>.mp
      (e.injective (Subsingleton.elim _ _))
    have hy : (⟨x, hx⟩ : P) ∈ Q.comap P.subtype :=
      (Submodule.Quotient.mk_eq_zero _).mp (f.injective (Subsingleton.elim _ _))
    exact ⟨⟨x, hy⟩, rfl⟩
  have hi : Function.Injective d.range.mkQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, LinearMap.range_eq_bot]
    ext x
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  have hq : Function.Bijective Q.subtype := ⟨Q.subtype_injective, hs⟩
  have hd : Function.Bijective d.range.mkQ := ⟨hi, d.range.mkQ_surjective⟩
  exact hq.comp (g.bijective.comp hd)
