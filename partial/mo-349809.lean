import OMAStatements.S_mo_349809
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.GroupTheory.Subgroup.Centralizer

-- ID: mo-349809
-- UTC: 2026-12-26T17:05:35Z
-- SHA: 9c6a1c86748df30f629500aada52143cd9c788b6
-- Model: GPT-6
-- Every reflection needs a noncommuting reflection. Existence of a group
-- satisfying the two exclusions over C and H remains unresolved.
open OMA.S_mo_349809

theorem OMA.partial_1 {D G : Type} [DivisionRing D] [Group G] {n : ℕ}
    {ρ : G →* (Space D n ≃ₗ[D] Space D n)}
    (hn : 2 ≤ n) (h : IsPrimitiveReflectionRepresentation D n G ρ)
    (r : G) (hr : Module.finrank D (fixedSpace D n (ρ r)) + 1 = n) :
    ∃ s : G, Module.finrank D (fixedSpace D n (ρ s)) + 1 = n ∧ s * r ≠ r * s := by
  by_contra! hc
  have ht : (⊤ : Subgroup G) ≤ Subgroup.centralizer {r} := by
    rw [← h.2.1]
    rw [Subgroup.closure_le]
    intro s hs
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    obtain rfl : a = r := ha
    exact (hc s hs).symm
  have hi := h.2.2.1 (fixedSpace D n (ρ r)) (by
    intro g x hx
    obtain ⟨y, hy, rfl⟩ := hx
    change y ∈ fixedSpace D n (ρ r) at hy
    have eq := Subgroup.mem_centralizer_iff.mp (ht (Subgroup.mem_top g)) r (by simp)
    simp only [fixedSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, sub_eq_zero] at hy ⊢
    rw [← LinearEquiv.mul_apply, ← map_mul, eq, map_mul, LinearEquiv.mul_apply, hy])
  rcases hi with e | e <;> rw [e] at hr <;> simp [Space] at hr <;> omega
