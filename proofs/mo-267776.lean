import OMAStatements.S_mo_267776
import Mathlib

-- Problem: mo-267776
-- Upstream: https://mathoverflow.net/questions/267776
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_267776

theorem OMA.solution : type_of% @OMA.S_mo_267776.main := by
  intro G R _ _ _ _ ρ F hF
  have stable (g : G) : Ideal.span F ≤ Ideal.comap (ρ g).toRingEquiv.toRingHom (Ideal.span F) :=
    Ideal.span_le.mpr fun f hf => Ideal.subset_span (hF g f hf)
  have inv (p : R) (g : G) : ρ g (reynolds ρ p) = reynolds ρ p := by
    unfold reynolds
    rw [map_smul, map_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => by
      change ρ g (ρ x p) = ρ (g * x) p
      rw [map_mul]
      rfl
  have fixp (p : R) (hp : ∀ g : G, ρ g p = p) : reynolds ρ p = p := by
    have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold reynolds
    simp only [hp, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc]
  refine ⟨fun g _ hp => stable g hp, inv, fixp, fun p => fixp _ (inv p), ?_⟩
  intro p hp
  unfold reynolds
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun g _ => stable g hp)
