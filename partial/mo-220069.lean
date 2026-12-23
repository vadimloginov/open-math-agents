import OMAStatements.S_mo_220069
import Mathlib
-- ID: mo-220069
-- UTC: 2026-12-23T01:49:01Z
-- SHA: da6d583fe3b96a3424e1e10d9a8efc64834b64a9
-- Model: GPT-6
-- Finite permutation tests suffice. A computable stopping criterion
-- for positive instances is still missing.
open OMA.S_mo_220069 Pointwise

theorem OMA.partial_1 {G : Type} [Group G] (S : Set G) (g : G) :
    g ∈ profiniteClosure S ↔ ∀ m : ℕ, ∀ f : G →* Equiv.Perm (Fin m), f g ∈ f '' S := by
  classical
  constructor
  · intro h m f
    obtain ⟨s, hs, he⟩ := h f.ker inferInstance (Subgroup.finiteIndex_ker f)
    exact ⟨s, hs, (inv_mul_eq_one.mp (by simpa only [map_mul, map_inv] using
      (MonoidHom.mem_ker.mp he)))⟩
  · intro h N hn hi
    let Q := G ⧸ N
    let e := Finite.equivFin Q
    let ρ := MulAction.toPermHom Q Q
    let q := QuotientGroup.mk' N
    obtain ⟨s, hs, he⟩ := h _ (e.permCongrHom.toMonoidHom.comp (ρ.comp q))
    have he' : ρ (q s) = ρ (q g) := e.permCongrHom.injective he
    have eq : q s = q g := by
      have hh : q s * (1 : Q) = q g * 1 := congrArg (fun p : Equiv.Perm Q => p 1) he'
      simpa using hh
    exact ⟨s, hs, QuotientGroup.eq.mp eq⟩
