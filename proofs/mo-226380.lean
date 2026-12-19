import OMAStatements.S_mo_226380
import Mathlib

-- Problem: mo-226380
-- Upstream: https://mathoverflow.net/questions/226380
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_226380 in
theorem OMA.solution : type_of% @OMA.S_mo_226380.main := by
  intro X _ _ p ι _ dim point
  have hb : boundaries X p ≤ LinearMap.ker (boundary X p) := by
    rw [boundaries, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, faces, map_add, map_sub, boundary,
      Finsupp.linearCombination_single, one_smul, ContinuousMap.comp_apply]
    simp only [edge01, edge12, edge02, ContinuousMap.coe_mk]
    abel
  refine ⟨hb, ?_, ?_⟩
  · let aug : (X →₀ ZMod p) →ₗ[ZMod p] ZMod p :=
      Finsupp.linearCombination (ZMod p) (fun _ : X => (1 : ZMod p))
    have ha : aug ∘ₗ boundary X p = 0 := by
      apply Finsupp.lhom_ext
      intro γ a
      simp [aug, boundary, Finsupp.linearCombination_single]
    have he : aug (eulerCycle X p dim point) = ∑ i, (-1 : ZMod p) ^ dim i := by
      simp [aug, eulerCycle, map_sum, Finsupp.linearCombination_single]
    constructor
    · rintro ⟨c, γ, -, hγ⟩
      rw [← he, ← hγ]
      exact LinearMap.congr_fun ha γ
    · intro hs
      obtain ⟨x0⟩ := (inferInstance : Nonempty X)
      let path : ι → C(unitInterval, X) := fun i =>
        (PathConnectedSpace.somePath x0 (point i)).toContinuousMap
      refine ⟨(boundaries X p).mkQ (∑ i, (-1 : ZMod p) ^ dim i • Finsupp.single (path i) 1),
        _, rfl, ?_⟩
      have : boundary X p (∑ i, (-1 : ZMod p) ^ dim i • Finsupp.single (path i) 1)
          = eulerCycle X p dim point - (∑ i, (-1 : ZMod p) ^ dim i) • Finsupp.single x0 1 := by
        simp [map_sum, boundary, Finsupp.linearCombination_single, eulerCycle, path,
          Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]
      rw [this, hs, zero_smul, sub_zero]
  · rintro c ⟨γc, hc, hγc⟩ d
    constructor
    · rintro ⟨γd, hd, hγd⟩
      refine ⟨d - c, ⟨⟨γd - γc, by rw [map_sub, hd, hc], by rw [map_sub, hγd, hγc, sub_self]⟩,
        by abel⟩, ?_⟩
      rintro h ⟨-, hh⟩
      rw [← hh]; abel
    · rintro ⟨h, ⟨⟨γh, hh, hγh⟩, rfl⟩, -⟩
      exact ⟨γh + γc, by rw [map_add, hh, hc], by rw [map_add, hγh, hγc, zero_add]⟩
