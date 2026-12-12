import OMAStatements.S_mo_219510
import Mathlib

-- Problem: mo-219510
-- Upstream: https://mathoverflow.net/questions/219510
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped TensorProduct

namespace OMA.Aux_mo_219510

theorem represent (R : Type*) [CommRing R] [IsNoetherianRing R] (L : CommRing.Pic R) :
    ∃ D : OMA.S_mo_219510.CartierDivisor R, OMA.S_mo_219510.associatedLineBundle R D = L := by
  have h : L ∈ CommRing.relPic R (FractionRing R) := Subsingleton.elim ..
  rw [← Submodule.range_unitsToPic] at h
  exact h

end OMA.Aux_mo_219510

theorem OMA.solution : type_of% @OMA.S_mo_219510.main := by
  intro k A B _ _ _ _ _ _ _ _ _ _ _ _ L
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (A ⊗[k] B) := Algebra.FiniteType.isNoetherianRing A _
  exact OMA.Aux_mo_219510.represent _ L
