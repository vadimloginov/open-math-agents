import OMAStatements.S_mo_141050
import Mathlib

-- Problem: mo-141050
-- Upstream: https://mathoverflow.net/questions/141050
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_141050.main := by
  intro A G _ _ _ _ _
  let R := FixedPoints.subring A G
  let K := FractionRing A
  let f : FractionRing R →ₐ[R] K :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId R K)
      (FaithfulSMul.algebraMap_injective R K)
  have hf (r : R) : f (algebraMap R (FractionRing R) r) = algebraMap A K r.val :=
    (f.commutes r).trans (IsScalarTower.algebraMap_apply R A K r)
  apply (isIntegrallyClosed_iff (FractionRing R)).mpr
  intro x hx
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral A (f x) from (hx.map f).tower_top)
  obtain ⟨b, c, hc, hbc⟩ := IsFractionRing.div_surjective R x
  have hc' : c.val ≠ 0 := fun h => nonZeroDivisors.ne_zero hc (Subtype.ext h)
  have he : a * c.val = b.val := by
    apply IsFractionRing.injective A K
    rw [map_mul, ha, ← hbc, map_div₀, hf, hf, div_mul_cancel₀ _ (map_ne_zero_of_mem_nonZeroDivisors
      (algebraMap A K) (IsFractionRing.injective A K) (mem_nonZeroDivisors_of_ne_zero hc'))]
  have hfix : a ∈ R := by
    intro g
    apply mul_right_cancel₀ hc'
    rw [← show g • c.val = c.val from c.property g, ← smul_mul']
    rw [he, show g • b.val = b.val from b.property g, show g • c.val = c.val from c.property g, he]
  refine ⟨⟨a, hfix⟩, f.injective ?_⟩
  exact (hf ⟨a, hfix⟩).trans ha
