import OMAStatements.S_mo_254325
import Mathlib

-- Problem: mo-254325
-- Upstream: https://mathoverflow.net/questions/254325
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_254325 MvPowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_254325.main := by
  intro k inst a d b f _ hf _ h _
  have eq : coordinate b 0 * coordinate b 1 = baseScalar b (parameter b) := by
    unfold coordinate baseScalar
    rw [RingHom.comp_apply, ← map_mul, Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have he := congrArg f eq
  have comm (z : DualNumber k) : f (baseScalar b z) = baseScalar a z :=
    f.commutes z
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h
  rw [map_mul, comm, ← hu, ← mul_assoc] at he
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (f (coordinate b 0) * u)
  have hz : (constantCoeff v).fst = 0 := by
    change residue a (Ideal.Quotient.mk (nodeIdeal a) v) = 0
    rw [hv, map_mul]
    change ((residue a).comp f.toRingHom) (coordinate b 0) * _ = 0
    rw [hf]
    simp [residue, coordinate, seriesResidue]
  rw [← hv] at he
  unfold epsilon baseScalar at he
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, Ideal.Quotient.eq] at he
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp he
  let π := (TrivSqZeroExt.fstHom k k k).toRingHom
  have red := congrArg (MvPowerSeries.map π) hw
  have nx (i : Fin 2) : (X i : MvPowerSeries (Fin 2) k) ≠ 0 := by
    intro hi
    have hc := congrArg (coeff (Finsupp.single i 1)) hi
    simp [coeff_X] at hc
  have zw : MvPowerSeries.map π w = 0 := by
    simp [relation, π, parameter, DualNumber.eps, -DualNumber.inr_eq_smul_eps, nx] at red
    exact red
  have hw0 : (constantCoeff w).fst = 0 := by
    change π (constantCoeff w) = 0
    rw [← constantCoeff_map, zw, map_zero]
  have hc := congrArg (fun t : Series k => (constantCoeff t).snd) hw
  simp [relation, parameter, DualNumber.eps, -DualNumber.inr_eq_smul_eps, TrivSqZeroExt.snd_mul, hw0, hz] at hc
  subst b
  exact ⟨AlgEquiv.refl⟩
