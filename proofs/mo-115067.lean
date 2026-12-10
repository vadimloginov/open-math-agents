import OMAStatements.S_mo_115067
import Mathlib

-- Problem: mo-115067
-- Upstream: https://mathoverflow.net/questions/115067
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_115067

open LinearMap Module

private theorem mul_eq_zero_of_idempotent_sum
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Module.End ℂ V)
    (hf : ∀ i, IsIdempotentElem (f i)) (hs : IsIdempotentElem (∑ i, f i))
    {i j : ι} (hij : i ≠ j) : f i * f j = 0 := by
  let S : Module.End ℂ V := ∑ i, f i
  have hd : finrank ℂ (range S) = finrank ℂ (∀ i, range (f i)) := by
    rw [Module.finrank_pi_fintype]
    apply Nat.cast_injective (R := ℂ)
    calc
      (finrank ℂ (range S) : ℂ) = trace ℂ V S := hs.isProj_range.trace.symm
      _ = ∑ i, trace ℂ V (f i) := map_sum _ _ _
      _ = ↑(∑ i, finrank ℂ (range (f i))) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => (hf i).isProj_range.trace
  let C : range S →ₗ[ℂ] (∀ i, range (f i)) :=
    LinearMap.pi fun i => (f i).rangeRestrict.comp (range S).subtype
  have reconstruct (z : range S) : (∑ i, (C z i : V)) = (z : V) := by
    change (∑ i, f i (z : V)) = (z : V)
    rw [← LinearMap.sum_apply]
    exact hs.mem_range_iff.mp z.property
  have hC : Function.Injective C := by
    intro x y hxy
    apply Subtype.ext
    rw [← reconstruct x, ← reconstruct y, hxy]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hC
  ext x
  change f i (f j x) = 0
  let v : ∀ i, range (f i) := Pi.single j ((f j).rangeRestrict x)
  obtain ⟨z, hz⟩ := hsurj v
  have hzj : (z : V) = f j x := by
    rw [← reconstruct z, hz, Finset.sum_eq_single j]
    · simp [v]
    · intro l _ hlj
      simp [v, Pi.single_eq_of_ne hlj]
    · simp
  rw [← hzj]
  have hzi : (C z i : V) = 0 := by
    rw [hz]
    simp [v, Pi.single_eq_of_ne hij]
  exact hzi

end OMA.Aux_mo_115067

theorem OMA.solution : type_of% @OMA.S_mo_115067.main := by
  intro n k E hE
  constructor
  · intro hsum i j hij
    let e : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ) :=
      Matrix.toLinAlgEquiv'
    have hF (i : Fin k) : IsIdempotentElem (e (E i)) := by
      change e (E i) * e (E i) = e (E i)
      rw [← map_mul, hE i]
    have hS : IsIdempotentElem (∑ i, e (E i)) := by
      change (∑ i, e (E i)) * (∑ i, e (E i)) = ∑ i, e (E i)
      rw [← map_sum, ← map_mul, hsum]
    apply e.injective
    simpa only [map_mul, map_zero] using
      OMA.Aux_mo_115067.mul_eq_zero_of_idempotent_sum (fun i => e (E i)) hF hS hij
  · intro h
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact hE i
    · exact fun j _ hji => h i j hji.symm
    · simp
